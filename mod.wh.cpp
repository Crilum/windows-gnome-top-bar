// ==WindhawkMod==
// @id              gnome-top-bar-overlay
// @name            GNOME Top Bar Overlay
// @description     GNOME-inspired top bar with configurable color, opacity, and Windows backdrop material.
// @version         8.1
// @author          Custom
// @include         explorer.exe
// @compilerOptions -lgdi32 -luser32 -lgdiplus -lwlanapi -lole32 -lshell32 -luuid -ldwmapi -ladvapi32
// ==/WindhawkMod==

// ==WindhawkModSettings==
/*
- backgroundColor: "#000000"
  $name: Background color
  #! $format: colorRgb
- opacity: 100
  $name: Bar opacity
  #! $min: 20
  #! $max: 100
  #! $format: slider
- cornerRefreshIntervalMs: 10000
  $name: Rounded corner color refresh interval (ms)
  #! $min: 1000
  #! $max: 60000
  #! $format: slider
- backdrop: "acrylic"
  $name: Blur material
  $options:
    - "none": None
    - "acrylic": Acrylic
    - "mica": Mica
- clockFormat: "12"
  $name: Clock format
  $options:
    - "12": 12-hour
    - "24": 24-hour
*/
// ==/WindhawkModSettings==

#include <windows.h>
#include <shellapi.h>
#include <gdiplus.h>
#include <wlanapi.h>
#include <mmdeviceapi.h>
#include <endpointvolume.h>
#include <strsafe.h>
#include <math.h>
#include <commctrl.h>
#include <dwmapi.h>
#include <cstring>

using namespace Gdiplus;

#define BAR_HEIGHT 28
#define CORNER_RADIUS 12
#define TOTAL_WND_HEIGHT (BAR_HEIGHT + CORNER_RADIUS)

#define TIMER_CLOCK_ID 1
#define TIMER_STATUS_ID 2
#define TIMER_ANIM_ID 3
#define TIMER_BACKDROP_ID 4
#define APPBAR_CALLBACK_MSG (WM_USER + 100)
#define WM_APPLY_MOD_SETTINGS (WM_APP + 20)

HWND g_hBarWnd = NULL;
HANDLE g_hThread = NULL;
DWORD g_dwThreadId = 0;
HWINEVENTHOOK g_windowMoveStartHook = NULL;
HWINEVENTHOOK g_windowMoveEndHook = NULL;
HWINEVENTHOOK g_windowLocationHook = NULL;
HWND g_windowBeingMoved = NULL;

bool g_bHoverActivities = false;
bool g_bTrackingMouse = false;
float g_animProgress = 0.0f;

// Hit-test pill boundaries
int g_actLeft = 6, g_actRight = 64;

// Hardware states
int g_wifiSignal = 0;
bool g_wifiConnected = false;
int g_batteryPercent = 100;
bool g_batteryCharging = false;
bool g_energySaverOn = false;
int g_volumePercent = 50;
int g_savedVolumePercent = 50;
bool g_volumeMuted = false;

// Work area & fullscreen states
bool g_appBarRegistered = false;
bool g_isFullscreenHidden = false;
COLORREF g_backgroundColor = RGB(0, 0, 0);
BYTE g_backgroundOpacity = 255;
int g_backdropType = 3; // Acrylic by default on supported Windows 11 builds.
bool g_clock24Hour = false;
UINT g_cornerRefreshIntervalMs = 10000;
COLORREF g_desktopLeftEdge[CORNER_RADIUS] = {};
COLORREF g_desktopRightEdge[CORNER_RADIUS] = {};
bool g_desktopEdgeCaptured = false;

// ---------------------------------------------------------
// Cleanup any ghost windows from earlier Windhawk compiles
// ---------------------------------------------------------
void CleanupGhostBars() {
    const wchar_t* oldClasses[] = {
        L"WindhawkGnomeTopBar",
        L"WindhawkGnomeTopBarV2",
        L"WindhawkGnomeTopBarV3",
        L"WindhawkGnomeTopBarV4",
        L"WindhawkGnomeTopBarV5",
        L"WindhawkGnomeTopBarV6"
    };
    for (int i = 0; i < 6; i++) {
        HWND hOld = NULL;
        while ((hOld = FindWindowExW(NULL, hOld, oldClasses[i], NULL)) != NULL) {
            if (hOld != g_hBarWnd) {
                SendMessageTimeoutW(hOld, WM_CLOSE, 0, 0, SMTO_ABORTIFHUNG, 500, NULL);
            }
        }
    }
}

// ---------------------------------------------------------
// Stable Work Area & AppBar Registration (No Feedback Loops)
// ---------------------------------------------------------
void UpdateAppBarPosition(HWND hwnd) {
    if (!g_appBarRegistered) return;

    int screenW = GetSystemMetrics(SM_CXSCREEN);
    APPBARDATA abd = { sizeof(APPBARDATA) };
    abd.hWnd = hwnd;
    abd.uEdge = ABE_TOP;
    // Reserve only the painted strip; the remaining window height is the
    // transparent rounded-corner area below it.
    abd.rc.left = 0; abd.rc.top = 0; abd.rc.right = screenW; abd.rc.bottom = BAR_HEIGHT;
    SHAppBarMessage(ABM_QUERYPOS, &abd);
    abd.rc.bottom = abd.rc.top + BAR_HEIGHT;
    SHAppBarMessage(ABM_SETPOS, &abd);
    SetWindowPos(hwnd, HWND_TOPMOST, abd.rc.left, abd.rc.top,
        abd.rc.right - abd.rc.left, TOTAL_WND_HEIGHT,
        SWP_NOACTIVATE | SWP_SHOWWINDOW);
}

void RegisterBarSpace(HWND hwnd, bool registerBar) {
    APPBARDATA abd = { sizeof(APPBARDATA) };
    abd.hWnd = hwnd;

    if (registerBar) {
        if (!g_appBarRegistered) {
            abd.uCallbackMessage = APPBAR_CALLBACK_MSG;
            g_appBarRegistered = SHAppBarMessage(ABM_NEW, &abd) != 0;
        }
        if (g_appBarRegistered) UpdateAppBarPosition(hwnd);
    } else {
        if (g_appBarRegistered) {
            SHAppBarMessage(ABM_REMOVE, &abd);
            g_appBarRegistered = false;
        }
    }
}

// ---------------------------------------------------------
// Fullscreen Auto-Hide Detection
// ---------------------------------------------------------
BOOL CALLBACK FindTaskViewWindow(HWND hwnd, LPARAM resultPtr) {
    bool* found = (bool*)resultPtr;
    if (!IsWindowVisible(hwnd)) return TRUE;

    wchar_t className[96] = {};
    GetClassNameW(hwnd, className, ARRAYSIZE(className));
    if (wcscmp(className, L"MultitaskingViewFrame") == 0 ||
        wcscmp(className, L"TaskSwitcherWnd") == 0 ||
        wcscmp(className, L"TaskViewDesktopHost") == 0 ||
        wcscmp(className, L"TaskViewWindow") == 0) {
        *found = true;
        return FALSE;
    }

    // Some Windows builds host the Task View surface in a full-screen XAML
    // window while leaving the previously focused app foregrounded.
    if (wcscmp(className, L"Windows.UI.Core.CoreWindow") == 0 ||
        wcscmp(className, L"XamlExplorerHostIslandWindow") == 0) {
        RECT rect;
        if (GetWindowRect(hwnd, &rect) &&
            rect.left <= 0 && rect.top <= 0 &&
            rect.right >= GetSystemMetrics(SM_CXSCREEN) &&
            rect.bottom >= GetSystemMetrics(SM_CYSCREEN)) {
            *found = true;
            return FALSE;
        }
    }

    wchar_t title[128] = {};
    GetWindowTextW(hwnd, title, ARRAYSIZE(title));
    if (_wcsicmp(title, L"Task View") == 0) {
        *found = true;
        return FALSE;
    }
    return TRUE;
}

bool IsTaskViewOpen() {
    bool found = false;
    EnumWindows(FindTaskViewWindow, (LPARAM)&found);
    return found;
}

bool IsForegroundWindowFullscreen() {
    // Task View may be a full-screen shell overlay while the previously
    // focused app remains the foreground window. Do not auto-hide for it.
    if (IsTaskViewOpen()) return false;

    HWND hFg = GetForegroundWindow();
    if (!hFg || hFg == g_hBarWnd) return false;

    wchar_t className[64] = {0};
    GetClassNameW(hFg, className, 64);
    if (wcscmp(className, L"Progman") == 0 ||
        wcscmp(className, L"WorkerW") == 0 ||
        wcscmp(className, L"Shell_TrayWnd") == 0 ||
        wcscmp(className, L"Windows.UI.Core.CoreWindow") == 0 ||
        wcscmp(className, L"XamlExplorerHostIslandWindow") == 0 ||
        wcscmp(className, L"MultitaskingViewFrame") == 0 ||
        wcscmp(className, L"TaskSwitcherWnd") == 0 ||
        wcscmp(className, L"TaskViewDesktopHost") == 0) {
        return false;
    }

    RECT rcWnd;
    if (!GetWindowRect(hFg, &rcWnd)) return false;

    int screenW = GetSystemMetrics(SM_CXSCREEN);
    int screenH = GetSystemMetrics(SM_CYSCREEN);

    return (rcWnd.left <= 0 && rcWnd.top <= 0 &&
            rcWnd.right >= screenW && rcWnd.bottom >= screenH);
}

void UpdateFullscreenVisibility(HWND hwnd) {
    // Task View can be a shell overlay while the previously focused app remains
    // foregrounded. Reassert topmost while it is open so Explorer cannot cover
    // the bar, even if Task View did not cause a visibility-state transition.
    if (IsTaskViewOpen()) {
        g_isFullscreenHidden = false;
        if (!IsWindowVisible(hwnd)) ShowWindow(hwnd, SW_SHOWNA);
        SetWindowPos(hwnd, HWND_TOPMOST, 0, 0, 0, 0,
                     SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
        return;
    }

    bool isFs = IsForegroundWindowFullscreen();
    if (isFs != g_isFullscreenHidden) {
        g_isFullscreenHidden = isFs;
        ShowWindow(hwnd, isFs ? SW_HIDE : SW_SHOWNA);
        if (!isFs) {
            SetWindowPos(hwnd, HWND_TOPMOST, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
        }
    }
}

void CALLBACK ClampWindowAboveBar(HWINEVENTHOOK, DWORD event, HWND hwnd,
                                  LONG idObject, LONG idChild,
                                  DWORD, DWORD) {
    if (event == EVENT_SYSTEM_MOVESIZESTART) {
        g_windowBeingMoved = (hwnd && hwnd != g_hBarWnd) ? hwnd : NULL;
        return;
    }
    if (event == EVENT_SYSTEM_MOVESIZEEND) {
        if (!hwnd || hwnd == g_windowBeingMoved) g_windowBeingMoved = NULL;
        return;
    }
    if (event != EVENT_OBJECT_LOCATIONCHANGE || !hwnd ||
        hwnd != g_windowBeingMoved || hwnd == g_hBarWnd ||
        idObject != OBJID_WINDOW || idChild != CHILDID_SELF ||
        !IsWindowVisible(hwnd) || IsIconic(hwnd) ||
        GetAncestor(hwnd, GA_ROOT) != hwnd) {
        return;
    }

    if (hwnd == GetForegroundWindow() && IsForegroundWindowFullscreen()) return;

    RECT rect;
    if (!GetWindowRect(hwnd, &rect) || rect.top >= TOTAL_WND_HEIGHT) return;
    SetWindowPos(hwnd, NULL, rect.left, TOTAL_WND_HEIGHT, 0, 0,
                 SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE | SWP_NOOWNERZORDER);
}

void CaptureDesktopEdgePixels(HWND hwnd) {
    RECT windowRect;
    if (!GetWindowRect(hwnd, &windowRect)) return;
    bool wasVisible = IsWindowVisible(hwnd) != FALSE;
    if (wasVisible) ShowWindow(hwnd, SW_HIDE);
    DwmFlush();

    HDC screenDC = GetDC(NULL);
    if (screenDC) {
        for (int i = 0; i < CORNER_RADIUS; ++i) {
            COLORREF left = GetPixel(screenDC, windowRect.left + i,
                                     windowRect.top + BAR_HEIGHT - 1);
            COLORREF right = GetPixel(screenDC, windowRect.right - CORNER_RADIUS + i,
                                      windowRect.top + BAR_HEIGHT - 1);
            g_desktopLeftEdge[i] = (left == CLR_INVALID) ? g_backgroundColor : left;
            g_desktopRightEdge[i] = (right == CLR_INVALID) ? g_backgroundColor : right;
        }
        ReleaseDC(NULL, screenDC);
    } else {
        for (int i = 0; i < CORNER_RADIUS; ++i) {
            g_desktopLeftEdge[i] = g_backgroundColor;
            g_desktopRightEdge[i] = g_backgroundColor;
        }
    }
    g_desktopEdgeCaptured = true;
    if (wasVisible && !g_isFullscreenHidden) ShowWindow(hwnd, SW_SHOWNA);
}

bool RefreshDesktopEdgePixelsFromBar(HWND hwnd) {
    // An opaque bar already has the exact same configured color as its corners;
    // sampling cannot improve that. For translucent bars, recover the desktop
    // pixels from the still-visible top row without hiding or flashing the bar.
    if (!g_desktopEdgeCaptured || g_backgroundOpacity >= 250) return false;

    RECT windowRect;
    if (!GetWindowRect(hwnd, &windowRect)) return false;
    HDC screenDC = GetDC(NULL);
    if (!screenDC) return false;

    bool changed = false;
    const int alpha = g_backgroundOpacity;
    const int inverseAlpha = 255 - alpha;
    for (int i = 0; i < CORNER_RADIUS; ++i) {
        COLORREF shownLeft = GetPixel(screenDC, windowRect.left + i,
                                      windowRect.top + BAR_HEIGHT - 1);
        COLORREF shownRight = GetPixel(screenDC,
            windowRect.right - CORNER_RADIUS + i,
            windowRect.top + BAR_HEIGHT - 1);

        COLORREF* samples[2] = { &g_desktopLeftEdge[i], &g_desktopRightEdge[i] };
        COLORREF shown[2] = { shownLeft, shownRight };
        for (int side = 0; side < 2; ++side) {
            if (shown[side] == CLR_INVALID) continue;
            int r = ((int)GetRValue(shown[side]) * 255 -
                     (int)GetRValue(g_backgroundColor) * alpha + inverseAlpha / 2) /
                    inverseAlpha;
            int g = ((int)GetGValue(shown[side]) * 255 -
                     (int)GetGValue(g_backgroundColor) * alpha + inverseAlpha / 2) /
                    inverseAlpha;
            int b = ((int)GetBValue(shown[side]) * 255 -
                     (int)GetBValue(g_backgroundColor) * alpha + inverseAlpha / 2) /
                    inverseAlpha;
            if (r < 0) r = 0; else if (r > 255) r = 255;
            if (g < 0) g = 0; else if (g > 255) g = 255;
            if (b < 0) b = 0; else if (b > 255) b = 255;
            COLORREF desktopPixel = RGB(r, g, b);
            if (*samples[side] != desktopPixel) {
                *samples[side] = desktopPixel;
                changed = true;
            }
        }
    }
    ReleaseDC(NULL, screenDC);
    return changed;
}

// ---------------------------------------------------------
// Hardware Polling: Wi-Fi, Battery, & Volume
// ---------------------------------------------------------
void PollWifiStatus() {
    HANDLE hClient = NULL;
    DWORD dwCurVersion = 0;
    g_wifiConnected = false;
    g_wifiSignal = 0;

    if (WlanOpenHandle(2, NULL, &dwCurVersion, &hClient) == ERROR_SUCCESS) {
        PWLAN_INTERFACE_INFO_LIST pIfList = NULL;
        if (WlanEnumInterfaces(hClient, NULL, &pIfList) == ERROR_SUCCESS) {
            for (DWORD i = 0; i < pIfList->dwNumberOfItems; i++) {
                if (pIfList->InterfaceInfo[i].isState == wlan_interface_state_connected) {
                    PWLAN_CONNECTION_ATTRIBUTES pConnInfo = NULL;
                    DWORD connectInfoSize = sizeof(WLAN_CONNECTION_ATTRIBUTES);
                    if (WlanQueryInterface(hClient, &pIfList->InterfaceInfo[i].InterfaceGuid,
                        wlan_intf_opcode_current_connection, NULL, &connectInfoSize,
                        (PVOID*)&pConnInfo, NULL) == ERROR_SUCCESS) {
                        g_wifiConnected = true;
                        g_wifiSignal = pConnInfo->wlanAssociationAttributes.wlanSignalQuality;
                        WlanFreeMemory(pConnInfo);
                        break;
                    }
                }
            }
            WlanFreeMemory(pIfList);
        }
        WlanCloseHandle(hClient, NULL);
    }
}

void PollBatteryStatus() {
    SYSTEM_POWER_STATUS sps;
    if (GetSystemPowerStatus(&sps)) {
        // Many laptop firmware/ACPI implementations don't reliably set the
        // BatteryFlag charging bit. Use the adapter status so the green state
        // follows the charger being connected, including when charging pauses
        // temporarily at a high battery percentage.
        g_batteryCharging = (sps.ACLineStatus == 1);
        g_energySaverOn = (sps.SystemStatusFlag & 1) != 0;
        g_batteryPercent = (sps.BatteryLifePercent <= 100) ? sps.BatteryLifePercent : 100;
    }

    // Windows 11 24H2+ Energy Saver has a distinct state from the legacy
    // Battery Saver flag. Use its current system state when that value exists.
    HKEY powerKey = NULL;
    if (RegOpenKeyExW(HKEY_LOCAL_MACHINE,
            L"SYSTEM\\CurrentControlSet\\Control\\Power", 0,
            KEY_QUERY_VALUE, &powerKey) == ERROR_SUCCESS) {
        DWORD energySaverState = 0;
        DWORD dataSize = sizeof(energySaverState);
        DWORD valueType = 0;
        if (RegQueryValueExW(powerKey, L"EnergySaverState", NULL, &valueType,
                (LPBYTE)&energySaverState, &dataSize) == ERROR_SUCCESS &&
            valueType == REG_DWORD) {
            if (energySaverState == 1) g_energySaverOn = true;
            else if (energySaverState == 2) g_energySaverOn = false;
        }
        RegCloseKey(powerKey);
    }
}

void PollVolumeStatus() {
    IMMDeviceEnumerator* pEnumerator = NULL;
    IMMDevice* pDevice = NULL;
    IAudioEndpointVolume* pVolume = NULL;

    HRESULT hr = CoCreateInstance(
        __uuidof(MMDeviceEnumerator), NULL, CLSCTX_INPROC_SERVER,
        __uuidof(IMMDeviceEnumerator), (void**)&pEnumerator
    );
    if (SUCCEEDED(hr) && pEnumerator) {
        hr = pEnumerator->GetDefaultAudioEndpoint(eRender, eConsole, &pDevice);
        if (SUCCEEDED(hr) && pDevice) {
            hr = pDevice->Activate(__uuidof(IAudioEndpointVolume), CLSCTX_INPROC_SERVER, NULL, (void**)&pVolume);
            if (SUCCEEDED(hr) && pVolume) {
                float level = 0.0f;
                BOOL muted = FALSE;
                if (SUCCEEDED(pVolume->GetMasterVolumeLevelScalar(&level))) {
                    g_volumePercent = (int)(level * 100.0f + 0.5f);
                }
                if (SUCCEEDED(pVolume->GetMute(&muted))) {
                    g_volumeMuted = (muted != FALSE);
                }
                pVolume->Release();
            }
            pDevice->Release();
        }
        pEnumerator->Release();
    }
}

// ---------------------------------------------------------
// Activities shortcut and Windhawk appearance settings
// ---------------------------------------------------------
void TriggerWinShortcut(BYTE vkKey) {
    keybd_event(VK_LWIN, 0, 0, 0);
    keybd_event(vkKey, 0, 0, 0);
    keybd_event(vkKey, 0, KEYEVENTF_KEYUP, 0);
    keybd_event(VK_LWIN, 0, KEYEVENTF_KEYUP, 0);
}

COLORREF ParseRgbSetting(PCWSTR value, COLORREF fallback) {
    if (!value || value[0] != L'#' || wcslen(value) != 7) return fallback;
    wchar_t* end = NULL;
    unsigned long rgb = wcstoul(value + 1, &end, 16);
    if (!end || *end) return fallback;
    return RGB((rgb >> 16) & 0xFF, (rgb >> 8) & 0xFF, rgb & 0xFF);
}

void LoadModSettings() {
    PCWSTR color = Wh_GetStringSetting(L"backgroundColor");
    g_backgroundColor = ParseRgbSetting(color, RGB(0, 0, 0));
    Wh_FreeStringSetting(color);
    int opacity = Wh_GetIntSetting(L"opacity");
    if (opacity < 20 || opacity > 100) opacity = 100;
    g_backgroundOpacity = (BYTE)((opacity * 255 + 50) / 100);
    PCWSTR backdrop = Wh_GetStringSetting(L"backdrop");
    if (backdrop && wcscmp(backdrop, L"mica") == 0) g_backdropType = 2;
    else if (backdrop && wcscmp(backdrop, L"none") == 0) g_backdropType = 1;
    else g_backdropType = 3;
    Wh_FreeStringSetting(backdrop);
    PCWSTR clockFormat = Wh_GetStringSetting(L"clockFormat");
    g_clock24Hour = clockFormat && wcscmp(clockFormat, L"24") == 0;
    Wh_FreeStringSetting(clockFormat);
    int cornerRefreshIntervalMs = Wh_GetIntSetting(L"cornerRefreshIntervalMs");
    if (cornerRefreshIntervalMs < 1000 || cornerRefreshIntervalMs > 60000) {
        cornerRefreshIntervalMs = 10000;
    }
    g_cornerRefreshIntervalMs = (UINT)cornerRefreshIntervalMs;
}

void ApplyBackdrop(HWND hwnd) {
    if (!hwnd) return;
    // DWM system backdrops paint an opaque client surface on this layered
    // popup on some Windows builds. Keep the client surface transparent and
    // let the per-pixel background below control its color and opacity.
    const DWORD DWMWA_SYSTEMBACKDROP_TYPE_VALUE = 38;
    const int noBackdrop = 1; // DWMSBT_NONE
    DwmSetWindowAttribute(hwnd, DWMWA_SYSTEMBACKDROP_TYPE_VALUE,
                          &noBackdrop, sizeof(noBackdrop));
    // Do not let DWM add the default light-colored outline around the popup.
    const DWORD DWMWA_BORDER_COLOR_VALUE = 34;
    const COLORREF DWMWA_COLOR_NONE_VALUE = 0xFFFFFFFE;
    DwmSetWindowAttribute(hwnd, DWMWA_BORDER_COLOR_VALUE,
                          &DWMWA_COLOR_NONE_VALUE, sizeof(DWMWA_COLOR_NONE_VALUE));
}

// ---------------------------------------------------------
// Custom GNOME Vector Icons (Larger & More Spaced Out)
// ---------------------------------------------------------
void AddRoundedRect(GraphicsPath& path, REAL x, REAL y, REAL width, REAL height, REAL radius) {
    if (radius <= 0.0f) {
        path.AddRectangle(RectF(x, y, width, height));
        return;
    }
    REAL d = radius * 2.0f;
    if (d > width) d = width;
    if (d > height) d = height;
    path.AddArc(x, y, d, d, 180, 90);
    path.AddArc(x + width - d, y, d, d, 270, 90);
    path.AddArc(x + width - d, y + height - d, d, d, 0, 90);
    path.AddArc(x, y + height - d, d, d, 90, 90);
    path.CloseFigure();
}

// 1. Larger GNOME Solid Filled Wedge Wi-Fi Icon (4 Signal Levels)
void DrawGnomeFilledWifi(Graphics& g, REAL cx, REAL bottomY, bool connected, int signal) {
    REAL maxR = 13.5f; // Scaled up for crisp visibility
    SolidBrush dimWedgeBrush(Color(85, 255, 255, 255));
    SolidBrush whiteWedgeBrush(Color(255, 255, 255, 255));

    int level = 0;
    if (connected) {
        if (signal >= 75) level = 4;
        else if (signal >= 50) level = 3;
        else if (signal >= 25) level = 2;
        else level = 1;
    }

    if (level < 4) {
        g.FillPie(&dimWedgeBrush, cx - maxR, bottomY - maxR, maxR * 2.0f, maxR * 2.0f, 225.0f, 90.0f);
    }

    if (level > 0) {
        REAL activeR = (maxR * (REAL)level) / 4.0f;
        g.FillPie(&whiteWedgeBrush, cx - activeR, bottomY - activeR, activeR * 2.0f, activeR * 2.0f, 225.0f, 90.0f);
    }
}

// 2. Larger GNOME Symbolic Speaker + Soundwaves Icon
void DrawGnomeSpeaker(Graphics& g, REAL x, REAL cy, bool muted, int volume) {
    SolidBrush whiteBrush(Color(255, 255, 255, 255));

    // Scaled up speaker body + cone
    PointF speakerPts[6] = {
        PointF(x,        cy - 2.6f),
        PointF(x + 3.0f, cy - 2.6f),
        PointF(x + 7.2f, cy - 6.2f),
        PointF(x + 7.2f, cy + 6.2f),
        PointF(x + 3.0f, cy + 2.6f),
        PointF(x,        cy + 2.6f)
    };
    g.FillPolygon(&whiteBrush, speakerPts, 6);

    if (muted || volume == 0) {
        Pen mutePen(Color(255, 255, 255, 255), 1.6f);
        g.DrawLine(&mutePen, x + 9.5f,  cy - 3.0f, x + 14.0f, cy + 3.0f);
        g.DrawLine(&mutePen, x + 14.0f, cy - 3.0f, x + 9.5f,  cy + 3.0f);
        return;
    }

    int waves = (volume >= 66) ? 3 : ((volume >= 33) ? 2 : 1);
    for (int i = 1; i <= 3; i++) {
        Pen wavePen((i <= waves) ? Color(255, 255, 255, 255) : Color(70, 255, 255, 255), 1.5f);
        wavePen.SetStartCap(LineCapRound);
        wavePen.SetEndCap(LineCapRound);
        REAL r = 2.6f + (i * 2.8f);
        g.DrawArc(&wavePen, x + 5.0f - r, cy - r, r * 2.0f, r * 2.0f, -40.0f, 80.0f);
    }
}

// 3. Larger GNOME Vertical Rounded Battery Icon
void DrawGnomeVerticalBattery(Graphics& g, REAL x, REAL cy, int percent, bool charging) {
    SolidBrush whiteBrush(Color(255, 255, 255, 255));
    SolidBrush dimBodyBrush(Color(85, 255, 255, 255));
    Pen outlinePen(Color(230, 255, 255, 255), 1.3f);

    REAL batX = x;
    if (charging) {
        PointF bolt[6] = {
            PointF(x + 4.2f, cy - 6.0f),
            PointF(x + 0.0f, cy + 0.5f),
            PointF(x + 3.0f, cy + 0.5f),
            PointF(x + 1.8f, cy + 6.5f),
            PointF(x + 6.5f, cy - 0.5f),
            PointF(x + 3.5f, cy - 0.5f)
        };
        g.FillPolygon(&whiteBrush, bolt, 6);
        batX += 8.5f;
    }

    // Slightly enlarged vertical battery: 10px wide, 14px tall body + top cap.
    REAL bodyW = 10.0f;
    REAL bodyH = 14.0f;
    REAL topY = cy - 5.8f;

    // Top positive terminal nub
    g.FillRectangle(&whiteBrush, batX + 2.7f, topY - 2.4f, 4.6f, 2.4f);

    // Outer vertical rounded body
    GraphicsPath bodyPath;
    AddRoundedRect(bodyPath, batX, topY, bodyW, bodyH, 2.3f);
    g.FillPath(&dimBodyBrush, &bodyPath);
    g.DrawPath(&outlinePen, &bodyPath);

    // Inner vertical fill rising from the bottom
    REAL maxFillH = bodyH - 3.0f;
    REAL fillH = (maxFillH * (REAL)percent) / 100.0f;
    if (fillH < 1.4f) fillH = 1.4f;
    REAL fillY = (topY + bodyH - 1.5f) - fillH;

    Color fillCol;
    if (charging) fillCol = Color(255, 159, 216, 159);             // #9FD89F
    else if (g_energySaverOn) fillCol = Color(255, 234, 163, 0);   // #EAA300
    else if (percent <= 20) fillCol = Color(255, 246, 97, 81);
    else fillCol = Color(255, 255, 255, 255);
    SolidBrush fillBrush(fillCol);
    g.FillRectangle(&fillBrush, batX + 1.5f, fillY, bodyW - 3.0f, fillH);
}

// ---------------------------------------------------------
// Main Render Routine
// ---------------------------------------------------------
void DrawBar(HWND hwnd, int width, int height) {
    if (width <= 0 || height <= 0) return;

    // Cache the unobscured desktop pixels directly above the corner extensions.
    // They let the extensions match the bar's visible desktop-composited color,
    // rather than changing color when a window happens to sit behind them.
    if (!g_desktopEdgeCaptured) CaptureDesktopEdgePixels(hwnd);

    // Render into a premultiplied-alpha surface. Only the bar's background
    // carries the configured opacity; foreground glyphs remain fully opaque.
    Bitmap bitmap(width, height, PixelFormat32bppPARGB);
    Graphics g(&bitmap);
    g.SetSmoothingMode(SmoothingModeAntiAlias);
    g.SetPixelOffsetMode(PixelOffsetModeHighQuality);
    g.SetTextRenderingHint(TextRenderingHintAntiAliasGridFit);

    g.Clear(Color(0, 0, 0, 0));
    SolidBrush bgBrush(Color(g_backgroundOpacity,
        GetRValue(g_backgroundColor), GetGValue(g_backgroundColor), GetBValue(g_backgroundColor)));
    // Draw the bar and its lower corners as one continuous shape so alpha is
    // applied once everywhere. The lower center stays transparent.
    if (height > BAR_HEIGHT && width > 2 * CORNER_RADIUS) {
        REAL r = (REAL)CORNER_RADIUS;
        REAL bottom = (REAL)height;
        const REAL k = r * 0.55228475f;
        GraphicsPath barShape;
        barShape.StartFigure();
        barShape.AddLine(PointF(0.0f, 0.0f), PointF((REAL)width, 0.0f));
        barShape.AddLine(PointF((REAL)width, 0.0f),
                         PointF((REAL)width, bottom));
        barShape.AddBezier(PointF((REAL)width, bottom),
                           PointF((REAL)width, bottom - k),
                           PointF((REAL)width - r + k, (REAL)BAR_HEIGHT),
                           PointF((REAL)width - r, (REAL)BAR_HEIGHT));
        barShape.AddLine(PointF((REAL)width - r, (REAL)BAR_HEIGHT),
                         PointF(r, (REAL)BAR_HEIGHT));
        barShape.AddBezier(PointF(r, (REAL)BAR_HEIGHT),
                           PointF(r - k, (REAL)BAR_HEIGHT),
                           PointF(0.0f, bottom - k),
                           PointF(0.0f, bottom));
        barShape.AddLine(PointF(0.0f, bottom), PointF(0.0f, 0.0f));
        barShape.CloseFigure();
        g.FillPath(&bgBrush, &barShape);
    } else {
        g.FillRectangle(&bgBrush, 0, 0, width, BAR_HEIGHT);
    }

    SolidBrush whiteBrush(Color(255, 255, 255, 255));
    SolidBrush hoverPillBrush(Color(255, 48, 48, 48));

    // Slightly heavier and larger for cleaner small-size rendering.
    FontFamily* pTextFamily = new FontFamily(L"Segoe UI Variable Text Semibold");
    int textStyle = FontStyleBold;
    if (!pTextFamily->IsAvailable()) {
        delete pTextFamily;
        pTextFamily = new FontFamily(L"Segoe UI Semibold");
        if (!pTextFamily->IsAvailable()) {
            delete pTextFamily;
            pTextFamily = new FontFamily(L"Segoe UI");
        }
    }
    Font barFont(pTextFamily, 8.75f, textStyle, UnitPoint);

    // ---------------------------------------------------------
    // 2. Left: Longer GNOME Activities Pill + Workspace Dot
    // ---------------------------------------------------------
    g_actLeft = 6;
    g_actRight = 64;

    if (g_animProgress > 0.01f) {
        BYTE alpha = (BYTE)(g_animProgress * 255.0f);
        SolidBrush animHoverBrush(Color(alpha, 48, 48, 48));
        GraphicsPath actHoverPath;
        AddRoundedRect(actHoverPath, 6.0f, 3.0f, 58.0f, 22.0f, 11.0f);
        g.FillPath(&animHoverBrush, &actHoverPath);
    }

    REAL pillW = 26.0f + (4.0f * g_animProgress);
    REAL pillX = 14.0f - (1.0f * g_animProgress);
    GraphicsPath activePill;
    AddRoundedRect(activePill, pillX, 10.5f, pillW, 7.0f, 3.5f);
    g.FillPath(&whiteBrush, &activePill);

    BYTE dotGray = (BYTE)(130 + (int)(110.0f * g_animProgress));
    SolidBrush dotBrush(Color(255, dotGray, dotGray, dotGray));
    REAL dotSize = 5.5f + (1.0f * g_animProgress);
    REAL dotY = 14.0f - (dotSize / 2.0f);
    g.FillEllipse(&dotBrush, 46.0f + (2.0f * g_animProgress), dotY, dotSize, dotSize);

    // ---------------------------------------------------------
    // 3. Center: Sleek 8.5pt GNOME Date & Time Pill
    // ---------------------------------------------------------
    SYSTEMTIME st;
    GetLocalTime(&st);
    wchar_t dateBuf[32], timeBuf[32], fullClock[64];
    GetDateFormatEx(LOCALE_NAME_USER_DEFAULT, 0, &st, L"MMM d", dateBuf, 32, NULL);
    const wchar_t* timePattern = g_clock24Hour ? L"HH':'mm" : L"hh':'mm tt";
    GetTimeFormatEx(LOCALE_NAME_USER_DEFAULT, TIME_NOSECONDS, &st,
                    timePattern, timeBuf, 32);
    StringCchPrintfW(fullClock, 64, L"%s   %s", dateBuf, timeBuf);

    RectF clockBounds;
    g.MeasureString(fullClock, -1, &barFont, PointF(0, 0), &clockBounds);
    REAL clockPillW = clockBounds.Width + 22.0f;
    REAL clockPillX = (width / 2.0f) - (clockPillW / 2.0f);
    StringFormat centerFormat;
    centerFormat.SetAlignment(StringAlignmentCenter);
    centerFormat.SetLineAlignment(StringAlignmentCenter);
    RectF clockRect(0, 0, (REAL)width, (REAL)BAR_HEIGHT);
    g.DrawString(fullClock, -1, &barFont, clockRect, &centerFormat, &whiteBrush);

    // ---------------------------------------------------------
    // 4. Right: Larger, Spaced-Out GNOME Symbolic Icons
    // ---------------------------------------------------------
    REAL extraChargeW = g_batteryCharging ? 8.5f : 0.0f;
    REAL statusPillW = 92.0f + extraChargeW;
    REAL statusPillX = (REAL)width - statusPillW - 6.0f;
    REAL cy = BAR_HEIGHT / 2.0f;

    // A) Larger Solid Filled Wedge Wi-Fi Icon (4 Levels)
    DrawGnomeFilledWifi(g, statusPillX + 19.0f, cy + 6.5f, g_wifiConnected, g_wifiSignal);

    // B) Larger GNOME Speaker + Soundwaves Icon (Spaced well apart from Wi-Fi)
    DrawGnomeSpeaker(g, statusPillX + 39.0f, cy, g_volumeMuted, g_volumePercent);

    // C) Larger GNOME Vertical Rounded Battery Icon (Spaced well apart from Speaker)
    DrawGnomeVerticalBattery(g, statusPillX + 68.0f, cy, g_batteryPercent, g_batteryCharging);

    delete pTextFamily;

    BitmapData bitmapData = {};
    Rect lockRect(0, 0, width, height);
    if (bitmap.LockBits(&lockRect, ImageLockModeRead, PixelFormat32bppPARGB,
                        &bitmapData) != Ok) return;

    // Match the corner extensions to the bar's appearance over the desktop.
    // Their interiors use the sampled desktop+bar color; antialiased edges
    // retain fractional coverage so the curves stay smooth.
    const int opacity = g_backgroundOpacity;
    for (int y = BAR_HEIGHT; y < height; ++y) {
        BYTE* row = (BYTE*)bitmapData.Scan0 + y * bitmapData.Stride;
        for (int x = 0; x < width; ++x) {
            int edgeIndex = -1;
            if (x < CORNER_RADIUS) edgeIndex = x;
            else if (x >= width - CORNER_RADIUS) edgeIndex = x - (width - CORNER_RADIUS);
            if (edgeIndex < 0) continue;

            BYTE* pixel = row + x * 4; // premultiplied BGRA
            BYTE oldAlpha = pixel[3];
            if (!oldAlpha) continue;
            COLORREF desktop = (x < CORNER_RADIUS)
                ? g_desktopLeftEdge[edgeIndex] : g_desktopRightEdge[edgeIndex];
            BYTE targetR = (BYTE)((GetRValue(g_backgroundColor) * opacity +
                                   GetRValue(desktop) * (255 - opacity) + 127) / 255);
            BYTE targetG = (BYTE)((GetGValue(g_backgroundColor) * opacity +
                                   GetGValue(desktop) * (255 - opacity) + 127) / 255);
            BYTE targetB = (BYTE)((GetBValue(g_backgroundColor) * opacity +
                                   GetBValue(desktop) * (255 - opacity) + 127) / 255);
            int coverageValue = (oldAlpha * 255 + opacity / 2) / opacity;
            if (coverageValue > 255) coverageValue = 255;
            BYTE coverage = (BYTE)coverageValue;
            pixel[0] = (BYTE)((targetB * coverage + 127) / 255);
            pixel[1] = (BYTE)((targetG * coverage + 127) / 255);
            pixel[2] = (BYTE)((targetR * coverage + 127) / 255);
            pixel[3] = coverage;
        }
    }

    BITMAPINFO bitmapInfo = {};
    bitmapInfo.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
    bitmapInfo.bmiHeader.biWidth = width;
    bitmapInfo.bmiHeader.biHeight = -height; // top-down DIB
    bitmapInfo.bmiHeader.biPlanes = 1;
    bitmapInfo.bmiHeader.biBitCount = 32;
    bitmapInfo.bmiHeader.biCompression = BI_RGB;
    void* dibPixels = NULL;
    HBITMAP dib = CreateDIBSection(NULL, &bitmapInfo, DIB_RGB_COLORS,
                                   &dibPixels, NULL, 0);
    if (dib && dibPixels) {
        const size_t rowBytes = (size_t)width * 4;
        for (int y = 0; y < height; ++y) {
            const BYTE* source = (const BYTE*)bitmapData.Scan0 + y * bitmapData.Stride;
            BYTE* destination = (BYTE*)dibPixels + y * rowBytes;
            memcpy(destination, source, rowBytes);
        }

        HDC sourceDC = CreateCompatibleDC(NULL);
        if (sourceDC) {
            HBITMAP oldBitmap = (HBITMAP)SelectObject(sourceDC, dib);
            RECT windowRect;
            GetWindowRect(hwnd, &windowRect);
            POINT destination = { windowRect.left, windowRect.top };
            POINT source = { 0, 0 };
            SIZE size = { width, height };
            BLENDFUNCTION blend = { AC_SRC_OVER, 0, 255, AC_SRC_ALPHA };
            UpdateLayeredWindow(hwnd, NULL, &destination, &size, sourceDC,
                                &source, 0, &blend, ULW_ALPHA);
            SelectObject(sourceDC, oldBitmap);
            DeleteDC(sourceDC);
        }
        DeleteObject(dib);
    }
    bitmap.UnlockBits(&bitmapData);
}

// ---------------------------------------------------------
// Window Procedure
// ---------------------------------------------------------
LRESULT CALLBACK BarWndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam) {
    switch (msg) {
        case WM_CREATE:
            ApplyBackdrop(hwnd);
            PollWifiStatus();
            PollBatteryStatus();
            PollVolumeStatus();
            RegisterBarSpace(hwnd, true);
            SetTimer(hwnd, TIMER_CLOCK_ID, 1000, NULL);
            SetTimer(hwnd, TIMER_STATUS_ID, 2500, NULL);
            SetTimer(hwnd, TIMER_BACKDROP_ID, g_cornerRefreshIntervalMs, NULL);
            return 0;

        case WM_APPLY_MOD_SETTINGS:
            ApplyBackdrop(hwnd);
            KillTimer(hwnd, TIMER_BACKDROP_ID);
            SetTimer(hwnd, TIMER_BACKDROP_ID, g_cornerRefreshIntervalMs, NULL);
            InvalidateRect(hwnd, NULL, FALSE);
            return 0;

        case APPBAR_CALLBACK_MSG:
            if (wParam == ABN_POSCHANGED) {
                UpdateAppBarPosition(hwnd);
            } else if (wParam == ABN_FULLSCREENAPP) {
                // The shell also sends this for overlays such as Task View.
                // Re-check the actual foreground window instead of trusting
                // the notification's fullscreen bit by itself.
                UpdateFullscreenVisibility(hwnd);
            }
            return 0;

        case WM_MOUSEACTIVATE:
            return MA_NOACTIVATE;

        case WM_ERASEBKGND:
            return 1;

        case WM_NCHITTEST: {
            POINT pt = { (short)LOWORD(lParam), (short)HIWORD(lParam) };
            ScreenToClient(hwnd, &pt);
            if (pt.y >= BAR_HEIGHT) {
                return HTTRANSPARENT;
            }
            return HTCLIENT;
        }

        case WM_LBUTTONUP: {
            int x = (short)LOWORD(lParam);
            int y = (short)HIWORD(lParam);
            if (y >= BAR_HEIGHT) return 0;

            if (x >= g_actLeft && x <= g_actRight) {
                // Activities overview maps most closely to Windows Task View.
                TriggerWinShortcut(VK_TAB);
            }
            return 0;
        }

        case WM_TIMER:
            if (wParam == TIMER_STATUS_ID) {
                PollWifiStatus();
                PollBatteryStatus();
                PollVolumeStatus();
                InvalidateRect(hwnd, NULL, FALSE);
            } else if (wParam == TIMER_CLOCK_ID) {
                UpdateFullscreenVisibility(hwnd);
                InvalidateRect(hwnd, NULL, FALSE);
            } else if (wParam == TIMER_BACKDROP_ID) {
                if (!g_isFullscreenHidden) {
                    if (RefreshDesktopEdgePixelsFromBar(hwnd)) {
                        InvalidateRect(hwnd, NULL, FALSE);
                    }
                }
            } else if (wParam == TIMER_ANIM_ID) {
                float target = g_bHoverActivities ? 1.0f : 0.0f;
                float step = 0.22f;
                if (fabs(g_animProgress - target) <= step) {
                    g_animProgress = target;
                    KillTimer(hwnd, TIMER_ANIM_ID);
                } else {
                    g_animProgress += (g_bHoverActivities ? step : -step);
                }
                InvalidateRect(hwnd, NULL, FALSE);
            }
            return 0;

        case WM_MOUSEMOVE: {
            int x = (short)LOWORD(lParam);
            int y = (short)HIWORD(lParam);

            bool hoverAct = (y < BAR_HEIGHT && x >= g_actLeft && x <= g_actRight);
            if (hoverAct != g_bHoverActivities) {
                g_bHoverActivities = hoverAct;
                SetTimer(hwnd, TIMER_ANIM_ID, 16, NULL);
            }

            if (!g_bTrackingMouse) {
                TRACKMOUSEEVENT tme = { sizeof(TRACKMOUSEEVENT), TME_LEAVE, hwnd, 0 };
                TrackMouseEvent(&tme);
                g_bTrackingMouse = true;
            }
            return 0;
        }

        case WM_MOUSELEAVE:
            g_bTrackingMouse = false;
            if (g_bHoverActivities) {
                g_bHoverActivities = false;
                SetTimer(hwnd, TIMER_ANIM_ID, 16, NULL);
            }
            return 0;

        case WM_PAINT: {
            PAINTSTRUCT ps;
            BeginPaint(hwnd, &ps);
            RECT rc;
            GetClientRect(hwnd, &rc);
            DrawBar(hwnd, rc.right - rc.left, rc.bottom - rc.top);
            EndPaint(hwnd, &ps);
            return 0;
        }

        case WM_DESTROY:
            KillTimer(hwnd, TIMER_CLOCK_ID);
            KillTimer(hwnd, TIMER_STATUS_ID);
            KillTimer(hwnd, TIMER_ANIM_ID);
            KillTimer(hwnd, TIMER_BACKDROP_ID);
            RegisterBarSpace(hwnd, false);
            PostQuitMessage(0);
            return 0;
    }
    return DefWindowProc(hwnd, msg, wParam, lParam);
}

// ---------------------------------------------------------
// Thread & Windhawk Lifecycle
// ---------------------------------------------------------
DWORD WINAPI BarThread(LPVOID lpParam) {
    CoInitializeEx(NULL, COINIT_APARTMENTTHREADED);

    // Ensure no ghost bars from earlier Windhawk compiles are lingering
    CleanupGhostBars();

    ULONG_PTR gdiplusToken;
    GdiplusStartupInput gdiplusStartupInput;
    GdiplusStartup(&gdiplusToken, &gdiplusStartupInput, NULL);

    WNDCLASSEXW wc = { sizeof(WNDCLASSEXW) };
    wc.lpfnWndProc = BarWndProc;
    wc.hInstance = GetModuleHandle(NULL);
    wc.hCursor = LoadCursor(NULL, IDC_ARROW);
    wc.lpszClassName = L"WindhawkGnomeTopBarV6";
    RegisterClassExW(&wc);

    int screenW = GetSystemMetrics(SM_CXSCREEN);
    g_hBarWnd = CreateWindowExW(
        WS_EX_TOPMOST | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE | WS_EX_LAYERED,
        wc.lpszClassName, L"GNOME Top Bar",
        WS_POPUP | WS_VISIBLE,
        0, 0, screenW, TOTAL_WND_HEIGHT,
        NULL, NULL, wc.hInstance, NULL
    );
    ApplyBackdrop(g_hBarWnd);
    g_windowMoveStartHook = SetWinEventHook(EVENT_SYSTEM_MOVESIZESTART,
        EVENT_SYSTEM_MOVESIZESTART, NULL, ClampWindowAboveBar, 0, 0,
        WINEVENT_OUTOFCONTEXT);
    g_windowMoveEndHook = SetWinEventHook(EVENT_SYSTEM_MOVESIZEEND,
        EVENT_SYSTEM_MOVESIZEEND, NULL, ClampWindowAboveBar, 0, 0,
        WINEVENT_OUTOFCONTEXT);
    g_windowLocationHook = SetWinEventHook(EVENT_OBJECT_LOCATIONCHANGE,
        EVENT_OBJECT_LOCATIONCHANGE, NULL, ClampWindowAboveBar, 0, 0,
        WINEVENT_OUTOFCONTEXT);

    MSG msg;
    while (GetMessage(&msg, NULL, 0, 0) > 0) {
        TranslateMessage(&msg);
        DispatchMessage(&msg);
    }

    if (g_windowMoveStartHook) UnhookWinEvent(g_windowMoveStartHook);
    if (g_windowMoveEndHook) UnhookWinEvent(g_windowMoveEndHook);
    if (g_windowLocationHook) UnhookWinEvent(g_windowLocationHook);
    g_windowMoveStartHook = g_windowMoveEndHook = g_windowLocationHook = NULL;
    g_windowBeingMoved = NULL;
    UnregisterClassW(wc.lpszClassName, wc.hInstance);
    GdiplusShutdown(gdiplusToken);
    CoUninitialize();
    return 0;
}

BOOL Wh_ModInit() {
    LoadModSettings();
    g_hThread = CreateThread(NULL, 0, BarThread, NULL, 0, &g_dwThreadId);
    return TRUE;
}

void Wh_ModSettingsChanged() {
    LoadModSettings();
    if (g_hBarWnd) PostMessageW(g_hBarWnd, WM_APPLY_MOD_SETTINGS, 0, 0);
}

void Wh_ModUninit() {
    if (g_hBarWnd) {
        PostMessage(g_hBarWnd, WM_CLOSE, 0, 0);
    }
    if (g_hThread) {
        WaitForSingleObject(g_hThread, 3000);
        CloseHandle(g_hThread);
    }
}
