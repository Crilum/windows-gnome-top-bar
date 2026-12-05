// ==WindhawkMod==
// @id              gnome-top-bar-overlay
// @name            GNOME Top Bar Overlay
// @description     GNOME-inspired multi-monitor top bar with high-DPI scaling, Quick Settings, and Notification Drawer.
// @version         10.0
// @author          Custom
// @include         explorer.exe
// @compilerOptions -lgdi32 -luser32 -lgdiplus -lwlanapi -lole32 -lshell32 -luuid -ldwmapi -ladvapi32 -loleaut32 -lbthprops -lhid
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
- accentColor: "#3584e4"
  $name: Quick Settings accent color
  #! $format: colorRgb
- monitorMode: "all"
  $name: Display monitors
  $options:
    - "all": All monitors
    - "primary": Primary monitor only
- scalePercent: 100
  $name: Interface scale (%)
  #! $min: 75
  #! $max: 150
  #! $format: slider
- tiles: [wifi, bluetooth, darkstyle, powermode, energysaver, cast, project, microphone]
  $name: Quick Settings toggle tiles
  $description: >-
    Which toggle tiles appear, and in what order (two per row). Valid entries:
    wifi, bluetooth, darkstyle, powermode, energysaver, cast, project, microphone. Remove an
    entry to hide it; reorder entries to rearrange the grid.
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
#include <audiopolicy.h>
#include <strsafe.h>
#include <math.h>
#include <commctrl.h>
#include <dwmapi.h>
#include <d2d1.h>
#include <dwrite.h>
#include <hidsdi.h>
#include <hidpi.h>
#include <directmanipulation.h>
#include <cstring>
#include <string>
#include <algorithm>
#include <vector>
#include <memory>
#include <atomic>
#include <cstdint>
#include <propsys.h>
#include <propidl.h>
#include <wbemidl.h>
#include <cwctype>
#include <bthsdpdef.h>
#include <bluetoothapis.h>
#include <tlhelp32.h>

using namespace Gdiplus;

#define BAR_HEIGHT 28
#define CORNER_RADIUS 12
#define TOTAL_WND_HEIGHT (BAR_HEIGHT + CORNER_RADIUS)

#define TIMER_CLOCK_ID 1
#define TIMER_STATUS_ID 2
#define TIMER_ANIM_ID 3
#define TIMER_BACKDROP_ID 4
#define TIMER_WORKAREA_RETRY_ID 5
#define TIMER_DM_UPDATE_ID 6
#define TIMER_WARMUP_ID 7
#define APPBAR_CALLBACK_MSG (WM_USER + 100)
#define WM_APPLY_MOD_SETTINGS (WM_APP + 20)
#define WM_AUDIO_VOLUME_CHANGED (WM_APP + 30)
#define WM_STATUS_UPDATED (WM_APP + 36)
#define WM_NOTIF_UPDATE (WM_APP + 37)
#define WM_BAR_PTP_SCROLL (WM_APP + 38)
#define WM_BAR_PTP_RESET (WM_APP + 39)
#define WM_CHECK_FULLSCREEN (WM_APP + 40)
#define WM_SPOTIFY_ART_UPDATE (WM_APP + 41)

HWND g_hBarWnd = NULL;
HWND g_hQsWnd = NULL;
HWND g_hCalWnd = NULL;
HANDLE g_hThread = NULL;
DWORD g_dwThreadId = 0;
HWINEVENTHOOK g_windowMoveEndHook = NULL;
HWINEVENTHOOK g_windowMinEndHook = NULL;
HWINEVENTHOOK g_windowShowHook = NULL;
HWINEVENTHOOK g_fgEventHook = NULL;
HWINEVENTHOOK g_locEventHook = NULL;
static volatile LONG g_fsCheckPending = 0;
CRITICAL_SECTION g_stateCs;
bool g_stateCsInit = false;
UINT g_wmTaskbarCreated = 0;
int g_workAreaRetries = 0;
bool g_showOnAllMonitors = true;
int g_uiScalePercent = 100;
float g_renderScale = 1.0f;

// ---------------------------------------------------------
// VSync-Paced Animation Engine
// ---------------------------------------------------------
// Animations used to be driven by SetTimer(16), which Windows rounds up to the
// 15.6 ms system tick (in practice ~31 ms, i.e. ~32 FPS with visible judder),
// and were stepped with GetTickCount64() (15.6 ms resolution). Instead, a tiny
// worker thread now waits on the DWM compositor clock (Windows 11) or DwmFlush
// (Windows 10) and posts one coalesced WM_ANIM_FRAME to the UI thread per
// display refresh while any animation channel is active. Motion is therefore
// locked to the monitor's real refresh rate (60/120/144/240 Hz), and frame
// deltas come from QueryPerformanceCounter. The thread sleeps on an event (zero
// CPU) whenever nothing is animating.
#define WM_ANIM_FRAME (WM_APP + 50)
#define ANIM_CH_BAR 0x01  // Activities pill hover fade on the top bars
#define ANIM_CH_QS  0x02  // Quick Settings open/close + submenus + spinners
#define ANIM_CH_CAL 0x04  // Calendar drawer open/close + DND toggle + scrolling
#define ANIM_CH_DM  0x08  // DirectManipulation touchpad gesture pumping

static volatile LONG g_animChannels = 0;
static volatile LONG g_animFramePosted = 0;
static volatile LONG g_animStop = 0;
static HANDLE g_hAnimWakeEvent = NULL;  // auto-reset: "a channel became active"
static HANDLE g_hAnimStopEvent = NULL;  // manual-reset: "shut the clock down"
static HANDLE g_hAnimThread = NULL;

static double AnimNowMs() {
    static const double s_msPerTick = [] {
        LARGE_INTEGER f;
        QueryPerformanceFrequency(&f);
        return 1000.0 / (double)(f.QuadPart ? f.QuadPart : 1);
    }();
    LARGE_INTEGER t;
    QueryPerformanceCounter(&t);
    return (double)t.QuadPart * s_msPerTick;
}

// Frame-rate independent exponential ease-out toward `target`. `tauMs` is the
// time constant (~63% of the remaining distance is covered every tauMs) and
// `minSpeedPerMs` adds a small linear floor so animations land crisply instead
// of crawling asymptotically. Returns true once the value has settled.
static bool AnimApproach(float& val, float target, float dtMs, float tauMs, float minSpeedPerMs) {
    float diff = target - val;
    float adiff = fabsf(diff);
    if (adiff <= 1e-4f) {
        val = target;
        return true;
    }
    float k = 1.0f - expf(-dtMs / std::max(1.0f, tauMs));
    float step = adiff * k + minSpeedPerMs * dtMs;
    if (step >= adiff) {
        val = target;
        return true;
    }
    val += (diff > 0.0f) ? step : -step;
    return false;
}

// Honors "Settings > Accessibility > Visual effects > Animation effects".
static bool AnimationsEnabled() {
    BOOL enabled = TRUE;
    if (!SystemParametersInfoW(SPI_GETCLIENTAREAANIMATION, 0, &enabled, 0)) return true;
    return enabled != FALSE;
}

static void AnimRequest(LONG channel) {
    LONG prev = InterlockedOr(&g_animChannels, channel);
    if (prev == 0 && g_hAnimWakeEvent) SetEvent(g_hAnimWakeEvent);
}

static void AnimRelease(LONG channel) {
    InterlockedAnd(&g_animChannels, ~channel);
}

static double AnimQueryRefreshPeriodMs() {
    DWM_TIMING_INFO ti = {};
    ti.cbSize = sizeof(ti);
    if (SUCCEEDED(DwmGetCompositionTimingInfo(NULL, &ti)) && ti.qpcRefreshPeriod > 0) {
        LARGE_INTEGER f;
        QueryPerformanceFrequency(&f);
        double ms = (double)ti.qpcRefreshPeriod * 1000.0 / (double)(f.QuadPart ? f.QuadPart : 1);
        if (ms >= 2.0 && ms <= 50.0) return ms;
    }
    return 1000.0 / 60.0;
}

typedef DWORD (WINAPI* PFN_DCompWaitForCompositorClock)(UINT, const HANDLE*, DWORD);
typedef HRESULT (WINAPI* PFN_DCompBoostCompositorClock)(BOOL);

static DWORD WINAPI AnimClockThread(LPVOID) {
    SetThreadPriority(GetCurrentThread(), THREAD_PRIORITY_ABOVE_NORMAL);

    HMODULE hDcomp = LoadLibraryExW(L"dcomp.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    PFN_DCompWaitForCompositorClock pWaitClock = hDcomp
        ? (PFN_DCompWaitForCompositorClock)GetProcAddress(hDcomp, "DCompositionWaitForCompositorClock")
        : NULL;
    PFN_DCompBoostCompositorClock pBoostClock = hDcomp
        ? (PFN_DCompBoostCompositorClock)GetProcAddress(hDcomp, "DCompositionBoostCompositorClock")
        : NULL;

#ifndef CREATE_WAITABLE_TIMER_HIGH_RESOLUTION
#define CREATE_WAITABLE_TIMER_HIGH_RESOLUTION 0x00000002
#endif
    HANDLE hTimer = CreateWaitableTimerExW(NULL, NULL, CREATE_WAITABLE_TIMER_HIGH_RESOLUTION,
                                           TIMER_ALL_ACCESS);
    if (!hTimer) hTimer = CreateWaitableTimerW(NULL, FALSE, NULL);

    bool boosted = false;
    double periodMs = 1000.0 / 60.0;
    int framesSincePeriodQuery = 1000;

    while (!InterlockedCompareExchange(&g_animStop, 0, 0)) {
        if (InterlockedCompareExchange(&g_animChannels, 0, 0) == 0) {
            if (boosted && pBoostClock) pBoostClock(FALSE);
            boosted = false;
            HANDLE idleHandles[2] = { g_hAnimStopEvent, g_hAnimWakeEvent };
            WaitForMultipleObjects(2, idleHandles, FALSE, INFINITE);
            framesSincePeriodQuery = 1000;
            continue;
        }
        if (!boosted && pBoostClock) {
            // Ask dynamic-refresh-rate panels to run at their high tier while animating.
            boosted = SUCCEEDED(pBoostClock(TRUE));
        }
        if (++framesSincePeriodQuery >= 120) {
            periodMs = AnimQueryRefreshPeriodMs();
            framesSincePeriodQuery = 0;
        }

        double t0 = AnimNowMs();
        bool waited = false;
        if (pWaitClock) {
            HANDLE h[1] = { g_hAnimStopEvent };
            DWORD r = pWaitClock(1, h, (DWORD)(periodMs * 2.0) + 1);
            if (r == WAIT_OBJECT_0) break;  // stop requested
            waited = (r == WAIT_OBJECT_0 + 1 || r == WAIT_TIMEOUT);
        }
        if (!waited) {
            waited = SUCCEEDED(DwmFlush());
        }
        // DWM returns immediately when idle/occluded or composition is off. Never spin:
        // sleep out the rest of the frame on a high-resolution waitable timer.
        double elapsed = AnimNowMs() - t0;
        if (!waited || elapsed < periodMs * 0.25) {
            double remain = std::max(1.0, periodMs - elapsed);
            if (hTimer) {
                LARGE_INTEGER due;
                due.QuadPart = -(LONGLONG)(remain * 10000.0);
                SetWaitableTimer(hTimer, &due, 0, NULL, NULL, FALSE);
                HANDLE hs[2] = { g_hAnimStopEvent, hTimer };
                if (WaitForMultipleObjects(2, hs, FALSE, INFINITE) == WAIT_OBJECT_0) break;
            } else {
                if (WaitForSingleObject(g_hAnimStopEvent, (DWORD)remain) == WAIT_OBJECT_0) break;
            }
        }
        if (InterlockedCompareExchange(&g_animStop, 0, 0)) break;

        // At most one frame message is ever queued, so a busy UI thread can never
        // accumulate a backlog of stale frames.
        HWND target = g_hBarWnd;
        if (target && InterlockedCompareExchange(&g_animFramePosted, 1, 0) == 0) {
            if (!PostMessageW(target, WM_ANIM_FRAME, 0, 0)) {
                InterlockedExchange(&g_animFramePosted, 0);
            }
        }
    }

    if (boosted && pBoostClock) pBoostClock(FALSE);
    if (hTimer) CloseHandle(hTimer);
    if (hDcomp) FreeLibrary(hDcomp);
    return 0;
}

static void StartAnimClock() {
    if (g_hAnimThread) return;
    InterlockedExchange(&g_animStop, 0);
    InterlockedExchange(&g_animFramePosted, 0);
    if (!g_hAnimWakeEvent) g_hAnimWakeEvent = CreateEventW(NULL, FALSE, FALSE, NULL);
    if (!g_hAnimStopEvent) g_hAnimStopEvent = CreateEventW(NULL, TRUE, FALSE, NULL);
    else ResetEvent(g_hAnimStopEvent);
    if (g_hAnimWakeEvent && g_hAnimStopEvent) {
        g_hAnimThread = CreateThread(NULL, 0, AnimClockThread, NULL, 0, NULL);
    }
}

static void SignalAnimClockStop() {
    InterlockedExchange(&g_animStop, 1);
    InterlockedExchange(&g_animChannels, 0);
    if (g_hAnimStopEvent) SetEvent(g_hAnimStopEvent);
}

static void StopAnimClock() {
    SignalAnimClockStop();
    if (g_hAnimThread) {
        WaitForSingleObject(g_hAnimThread, 1000);
        CloseHandle(g_hAnimThread);
        g_hAnimThread = NULL;
    }
    if (g_hAnimWakeEvent) { CloseHandle(g_hAnimWakeEvent); g_hAnimWakeEvent = NULL; }
    if (g_hAnimStopEvent) { CloseHandle(g_hAnimStopEvent); g_hAnimStopEvent = NULL; }
}

// Hit-test pill boundaries & Virtual Workspace Dots
volatile LONG g_vdCount = 1;
volatile LONG g_vdActive = 0;
static HANDLE g_hVdStopEvent = NULL;
static HANDLE g_hVdWatchThread = NULL;

// Center Clock & Calendar/Notification Drawer state
bool g_calOpen = false;
HMONITOR g_calMon = NULL;
RECT g_calMonRect = {};
int g_calBarPhysH = BAR_HEIGHT;
float g_calScale = 1.0f;
float g_calRenderScale = 1.0f;

struct NotifItem {
    UINT32 id;
    std::wstring app;
    std::wstring age;
    std::wstring title;
    std::wstring body;
};
std::vector<NotifItem> g_notifications;
bool g_dndEnabled = false;

// Spotify global media state
std::wstring g_spotifyTitle;
std::wstring g_spotifyArtist;
bool g_spotifyPlaying = false;
bool g_spotifyActive = false;
ULONGLONG g_spotifyOptimisticUntil = 0;
bool g_spotifyOptimisticPlaying = false;
Bitmap* g_pSpotifyAlbumBmp = NULL; // BarThread-only pre-rendered rounded album cover for Notification Center

// Hardware states
int g_wifiSignal = 0;
bool g_wifiConnected = false;
int g_batteryPercent = 100;
bool g_batteryCharging = false;
bool g_energySaverOn = false;
int g_volumePercent = 50;
int g_savedVolumePercent = 50;
bool g_volumeMuted = false;
bool g_hasBattery = true;
BYTE g_iconBase = 255; // 255 = white icons, darker for the light Quick Settings theme
std::wstring g_wifiSsid;

// Quick Settings popup monitor & theme state
bool g_qsOpen = false;
HMONITOR g_qsMon = NULL;
RECT g_qsMonRect = {};
int g_qsBarPhysH = BAR_HEIGHT;
float g_qsScale = 1.0f;
float g_qsRenderScale = 1.0f;

COLORREF g_accentColor = RGB(53, 132, 228);
bool g_customAccentConfigured = false;
std::vector<std::wstring> g_tileNames; // Quick Settings toggle tiles, in display order
int g_powerMode = -1;                  // -1 unsupported, 0 saver, 1 balanced, 2 performance
bool g_energyAlways = false;           // Energy Saver set to "always on battery"
ULONGLONG g_energyManualOverrideUntil = 0;

// Appearance & backdrop settings
bool g_anyBarFullscreenHidden = false;
COLORREF g_backgroundColor = RGB(0, 0, 0);
BYTE g_backgroundOpacity = 255;
int g_backdropType = 3; // Acrylic by default on supported Windows 11 builds.
bool g_clock24Hour = false;
UINT g_cornerRefreshIntervalMs = 10000;

class BarDirectManipulationHandler;
static volatile LONG g_isShuttingDown = 0;

struct MonitorBar {
    HMONITOR hMon = NULL;
    HWND hwnd = NULL;
    bool isPrimary = false;
    RECT rcMon = {};
    float scale = 1.0f;
    int physBarH = BAR_HEIGHT;
    int physCornerR = CORNER_RADIUS;
    int physTotalH = TOTAL_WND_HEIGHT;
    int lastReservedBarH = BAR_HEIGHT;

    bool appBarRegistered = false;
    bool appBarPosSet = false;
    RECT lastAppBarRect = {};
    ULONGLONG lastAbmSetPosTick = 0;
    bool isFullscreenHidden = false;

    bool bHoverActivities = false;
    bool bHoverClock = false;
    bool bHoverStatus = false;
    bool bTrackingMouse = false;
    float animProgress = 0.0f;
    ULONGLONG lastAnimTick = 0;
    int spotifyHover = 0; // 0 none, 2 prev, 3 play, 4 next

    // Logical unscaled (BAR_HEIGHT = 28) hit-test coordinates on this monitor
    int actLeft = 6, actRight = 64;
    int clockLeft = 0, clockRight = 0;
    int statusLeft = 0, statusRight = 0;
    RectF spPillRect, spPrevRect, spPlayRect, spNextRect;

    std::vector<COLORREF> desktopLeftEdge;
    std::vector<COLORREF> desktopRightEdge;
    bool desktopEdgeCaptured = false;

    HDC barDC = NULL;
    HBITMAP barDib = NULL;
    HBITMAP barOldBmp = NULL;
    void* barPixels = NULL;
    int barW = 0, barH = 0;

    IDirectManipulationViewport* dmViewport = nullptr;
    BarDirectManipulationHandler* dmHandler = nullptr;
    DWORD dmHandlerCookie = 0;

    void ReleaseDib() {
        if (barDib && barDC) {
            SelectObject(barDC, barOldBmp);
            barOldBmp = NULL;
        }
        if (barDib) {
            DeleteObject(barDib);
            barDib = NULL;
        }
        if (barDC) {
            DeleteDC(barDC);
            barDC = NULL;
        }
        barPixels = NULL;
        barW = barH = 0;
    }
};

static std::vector<std::unique_ptr<MonitorBar>> g_bars;

struct BarScrollTargetSnapshot {
    HWND hwnd;
    RECT rcBarScreen;
    float scale;
    int actLeft, actRight;
    int statusLeft, statusRight;
    bool hidden;
};
static std::vector<BarScrollTargetSnapshot> g_scrollTargetsSnap;

static MonitorBar* FindBarByHwnd(HWND hwnd) {
    if (!hwnd) return nullptr;
    MonitorBar* ud = reinterpret_cast<MonitorBar*>(GetWindowLongPtrW(hwnd, GWLP_USERDATA));
    if (ud && ud->hwnd == hwnd) return ud;
    for (auto& b : g_bars) {
        if (b && b->hwnd == hwnd) return b.get();
    }
    return nullptr;
}

static MonitorBar* FindBarByMonitor(HMONITOR hMon) {
    if (!hMon) return nullptr;
    for (auto& b : g_bars) {
        if (b && b->hMon == hMon) return b.get();
    }
    return nullptr;
}

static MonitorBar* GetPrimaryOrFirstBar() {
    for (auto& b : g_bars) {
        if (b && b->isPrimary) return b.get();
    }
    return g_bars.empty() ? nullptr : g_bars[0].get();
}

static bool IsAnyBarWindow(HWND hwnd) {
    if (!hwnd) return false;
    if (hwnd == g_hBarWnd) return true;
    for (const auto& b : g_bars) {
        if (b && b->hwnd == hwnd) return true;
    }
    return false;
}

static void InvalidateAllBars() {
    for (const auto& b : g_bars) {
        if (b && b->hwnd && !b->isFullscreenHidden) {
            InvalidateRect(b->hwnd, NULL, FALSE);
        }
    }
}

static void UpdateScrollTargetsSnapshot() {
    std::vector<BarScrollTargetSnapshot> snap;
    snap.reserve(g_bars.size());
    for (const auto& b : g_bars) {
        if (!b || !b->hwnd) continue;
        RECT rc = b->rcMon;
        rc.bottom = rc.top + b->physBarH;
        snap.push_back({
            b->hwnd, rc, b->scale,
            b->actLeft, b->actRight,
            b->statusLeft, b->statusRight,
            b->isFullscreenHidden
        });
    }
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    g_scrollTargetsSnap = std::move(snap);
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
}

static float QueryMonitorDpiScale(HMONITOR hMon) {
    typedef HRESULT (WINAPI *PFN_GetDpiForMonitor)(HMONITOR, int, UINT*, UINT*);
    static PFN_GetDpiForMonitor s_pGetDpiForMonitor = NULL;
    static bool s_resolved = false;
    if (!s_resolved) {
        HMODULE hShcore = LoadLibraryW(L"shcore.dll");
        if (hShcore) {
            s_pGetDpiForMonitor = (PFN_GetDpiForMonitor)GetProcAddress(hShcore, "GetDpiForMonitor");
        }
        s_resolved = true;
    }
    if (hMon && s_pGetDpiForMonitor) {
        UINT dpiX = 96, dpiY = 96;
        if (SUCCEEDED(s_pGetDpiForMonitor(hMon, 0 /*MDT_EFFECTIVE_DPI*/, &dpiX, &dpiY)) && dpiX >= 72) {
            return (float)dpiX / 96.0f;
        }
    }
    HDC hdc = GetDC(NULL);
    int sysDpi = hdc ? GetDeviceCaps(hdc, LOGPIXELSX) : 96;
    if (hdc) ReleaseDC(NULL, hdc);
    return (sysDpi >= 72) ? ((float)sysDpi / 96.0f) : 1.0f;
}

static void ComputeMonitorBarMetrics(HMONITOR hMon, const RECT& rcMon, float& outScale,
                                     int& outPhysBarH, int& outPhysCornerR, int& outPhysTotalH) {
    int monW = std::max<int>(320, rcMon.right - rcMon.left);
    int monH = std::max<int>(240, rcMon.bottom - rcMon.top);
    int shortDim = std::min(monW, monH);

    float dpiScale = QueryMonitorDpiScale(hMon);
    float baseScale = dpiScale;
    if (dpiScale <= 1.01f) {
        if (shortDim > 1200) {
            // Unscaled (100% DPI) high-resolution desktop displays (1440p, 4K)
            float extraDim = (float)(shortDim - 1080);
            float addedPx = extraDim * (7.0f / 1080.0f);
            baseScale = (28.0f + addedPx) / 28.0f;
        } else if (shortDim <= 800) {
            // 720p / 768p monitors at 100% DPI: compact 24px bar
            baseScale = 24.0f / 28.0f;
        }
    }

    float userMul = (float)std::max(75, std::min(150, g_uiScalePercent)) / 100.0f;
    float rawScale = std::max(0.75f, std::min(3.5f, baseScale * userMul));

    int barH = std::max(20, (int)lroundf((float)BAR_HEIGHT * rawScale));
    // Align scale to exact integer bar height so bottom edge has zero sub-pixel seam
    outPhysBarH = barH;
    outScale = (float)barH / (float)BAR_HEIGHT;
    outPhysCornerR = std::max(6, (int)lroundf((float)CORNER_RADIUS * outScale));
    outPhysTotalH = outPhysBarH + outPhysCornerR;
}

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
        L"WindhawkGnomeTopBarV6",
        L"WindhawkGnomeQuickSettings",
        L"WindhawkGnomeCalendarDrawer"
    };
    for (int i = 0; i < 8; i++) {
        HWND hOld = NULL;
        while ((hOld = FindWindowExW(NULL, hOld, oldClasses[i], NULL)) != NULL) {
            if (!IsAnyBarWindow(hOld) && hOld != g_hQsWnd && hOld != g_hCalWnd) {
                SendMessageTimeoutW(hOld, WM_CLOSE, 0, 0, SMTO_ABORTIFHUNG, 500, NULL);
            }
        }
    }
}

// ---------------------------------------------------------
// Stable Per-Monitor Work Area & AppBar Registration
// ---------------------------------------------------------
static bool g_inWorkAreaUpdate = false;
static bool g_inAppBarPosUpdate = false;

void EnforceBarWorkArea(MonitorBar* bar, bool reserve) {
    if (!bar || !bar->hMon || g_inWorkAreaUpdate) return;
    MONITORINFO mi = { sizeof(mi) };
    if (!GetMonitorInfoW(bar->hMon, &mi)) return;

    g_inWorkAreaUpdate = true;
    RECT rcWork = mi.rcWork;
    const LONG monTop = mi.rcMonitor.top;
    const LONG targetTop = monTop + bar->physBarH;

    if (reserve) {
        LONG maxPreviousTop = monTop + std::max(bar->physBarH, bar->lastReservedBarH) + 40;
        if (rcWork.top != targetTop &&
            (rcWork.top < targetTop || rcWork.top <= maxPreviousTop)) {
            rcWork.top = targetTop;
            SystemParametersInfoW(SPI_SETWORKAREA, 0, &rcWork, SPIF_SENDCHANGE);
        }
        bar->lastReservedBarH = bar->physBarH;
    } else {
        LONG maxExpected = monTop + std::max(bar->physBarH, bar->lastReservedBarH) + 40;
        if (rcWork.top > monTop && rcWork.top <= maxExpected) {
            rcWork.top = monTop;
            SystemParametersInfoW(SPI_SETWORKAREA, 0, &rcWork, SPIF_SENDCHANGE);
        }
    }
    g_inWorkAreaUpdate = false;
}

void EnforceWorkAreaAll(bool reserve) {
    for (auto& b : g_bars) {
        if (!b) continue;
        if (reserve && b->isFullscreenHidden) continue;
        EnforceBarWorkArea(b.get(), reserve);
    }
}

void UpdateAppBarPosition(MonitorBar* bar, bool force = false) {
    if (!bar || !bar->hwnd || g_inAppBarPosUpdate) return;
    if (InterlockedCompareExchange(&g_isShuttingDown, 0, 0) != 0) return;

    MONITORINFO mi = { sizeof(mi) };
    bool haveMi = (bar->hMon && GetMonitorInfoW(bar->hMon, &mi));
    if (haveMi) {
        bar->rcMon = mi.rcMonitor;
    }
    int monW = bar->rcMon.right - bar->rcMon.left;
    if (monW <= 0) return;

    RECT desiredBarRect = {
        bar->rcMon.left, bar->rcMon.top,
        bar->rcMon.right, bar->rcMon.top + bar->physBarH
    };
    RECT desiredWndRect = {
        bar->rcMon.left, bar->rcMon.top,
        bar->rcMon.right, bar->rcMon.top + bar->physTotalH
    };

    bool posNeedsSet = force || !bar->appBarPosSet || !EqualRect(&desiredBarRect, &bar->lastAppBarRect);
    bool workAreaNeedsFix = false;
    if (haveMi && !bar->isFullscreenHidden) {
        LONG targetTop = mi.rcMonitor.top + bar->physBarH;
        LONG maxPrevTop = mi.rcMonitor.top + std::max(bar->physBarH, bar->lastReservedBarH) + 40;
        if (mi.rcWork.top != targetTop && (mi.rcWork.top < targetTop || mi.rcWork.top <= maxPrevTop)) {
            workAreaNeedsFix = true;
        }
    }

    RECT curWndRect = {};
    bool wndVis = IsWindowVisible(bar->hwnd) != FALSE;
    bool wantVis = !bar->isFullscreenHidden;
    bool wndNeedsMove = force || (wndVis != wantVis) ||
                        !GetWindowRect(bar->hwnd, &curWndRect) ||
                        !EqualRect(&curWndRect, &desiredWndRect);

    // Avoid cross-monitor ABN_POSCHANGED ping-pong storms when geometry & work area are already in sync!
    if (!posNeedsSet && !workAreaNeedsFix && !wndNeedsMove) {
        return;
    }

    g_inAppBarPosUpdate = true;
    if (bar->appBarRegistered && posNeedsSet) {
        APPBARDATA abd = { sizeof(APPBARDATA) };
        abd.hWnd = bar->hwnd;
        abd.uEdge = ABE_TOP;
        abd.rc = desiredBarRect;
        SHAppBarMessage(ABM_QUERYPOS, &abd);
        abd.rc = desiredBarRect;
        SHAppBarMessage(ABM_SETPOS, &abd);
        bar->lastAppBarRect = desiredBarRect;
        bar->appBarPosSet = true;
        bar->lastAbmSetPosTick = GetTickCount64();
    }
    if (!bar->isFullscreenHidden && (posNeedsSet || workAreaNeedsFix)) {
        EnforceBarWorkArea(bar, true);
    }
    if (wndNeedsMove) {
        SetWindowPos(bar->hwnd, HWND_TOPMOST,
                     bar->rcMon.left, bar->rcMon.top,
                     monW, bar->physTotalH,
                     SWP_NOACTIVATE | (bar->isFullscreenHidden ? SWP_HIDEWINDOW : SWP_SHOWWINDOW));
    }
    g_inAppBarPosUpdate = false;
}

void RegisterBarSpace(MonitorBar* bar, bool registerBar) {
    if (!bar || !bar->hwnd) return;
    APPBARDATA abd = { sizeof(APPBARDATA) };
    abd.hWnd = bar->hwnd;

    if (registerBar) {
        bool newlyRegistered = false;
        if (!bar->appBarRegistered) {
            abd.uCallbackMessage = APPBAR_CALLBACK_MSG;
            bar->appBarRegistered = SHAppBarMessage(ABM_NEW, &abd) != 0;
            bar->appBarPosSet = false;
            newlyRegistered = true;
        }
        UpdateAppBarPosition(bar, newlyRegistered);
    } else {
        if (bar->appBarRegistered) {
            SHAppBarMessage(ABM_REMOVE, &abd);
            bar->appBarRegistered = false;
        }
        bar->appBarPosSet = false;
        bar->lastAppBarRect = {};
        EnforceBarWorkArea(bar, false);
    }
}

// ---------------------------------------------------------
// Per-Monitor Fullscreen & UWP App Auto-Hide Detection
// ---------------------------------------------------------
void CloseQuickSettings();
void CloseCalendarDrawer();
void PushWindowsOutOfBarSpace();

static void RequestFullscreenCheck() {
    if (g_hBarWnd && InterlockedCompareExchange(&g_fsCheckPending, 1, 0) == 0) {
        if (!PostMessageW(g_hBarWnd, WM_CHECK_FULLSCREEN, 0, 0)) {
            InterlockedExchange(&g_fsCheckPending, 0);
        }
    }
}

static bool IsShellHostCoreWindow(HWND hwnd) {
    DWORD pid = 0;
    GetWindowThreadProcessId(hwnd, &pid);
    if (!pid) return true;
    if (pid == GetCurrentProcessId()) return true; // explorer.exe shell islands

    HANDLE hProc = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
    if (!hProc) return false;
    wchar_t exeBuf[MAX_PATH] = {};
    DWORD cch = MAX_PATH;
    bool isShell = false;
    if (QueryFullProcessImageNameW(hProc, 0, exeBuf, &cch) && exeBuf[0]) {
        const wchar_t* base = wcsrchr(exeBuf, L'\\');
        base = base ? (base + 1) : exeBuf;
        if (_wcsicmp(base, L"SearchHost.exe") == 0 ||
            _wcsicmp(base, L"SearchApp.exe") == 0 ||
            _wcsicmp(base, L"StartMenuExperienceHost.exe") == 0 ||
            _wcsicmp(base, L"ShellExperienceHost.exe") == 0 ||
            _wcsicmp(base, L"TextInputHost.exe") == 0 ||
            _wcsicmp(base, L"LockApp.exe") == 0 ||
            _wcsicmp(base, L"Widgets.exe") == 0) {
            isShell = true;
        }
    }
    CloseHandle(hProc);
    return isShell;
}

bool IsTaskViewOpen() {
    static const wchar_t* const kTaskViewClasses[] = {
        L"MultitaskingViewFrame",
        L"TaskSwitcherWnd",
        L"TaskViewDesktopHost",
        L"TaskViewWindow"
    };
    for (const wchar_t* cls : kTaskViewClasses) {
        HWND h = FindWindowW(cls, NULL);
        if (h && IsWindowVisible(h)) return true;
    }

    HWND hFg = GetForegroundWindow();
    if (hFg) {
        wchar_t className[64] = {};
        GetClassNameW(hFg, className, ARRAYSIZE(className));
        if (wcscmp(className, L"XamlExplorerHostIslandWindow") == 0) {
            return true;
        }
        if (wcscmp(className, L"Windows.UI.Core.CoreWindow") == 0) {
            DWORD pid = 0;
            GetWindowThreadProcessId(hFg, &pid);
            if (pid == GetCurrentProcessId()) {
                wchar_t title[64] = {};
                DWORD_PTR res = 0;
                if (SendMessageTimeoutW(hFg, WM_GETTEXT, ARRAYSIZE(title), (LPARAM)title,
                                        SMTO_ABORTIFHUNG | SMTO_BLOCK, 15, &res) &&
                    _wcsicmp(title, L"Task View") == 0) {
                    return true;
                }
            }
        }
    }
    return false;
}

bool IsForegroundWindowFullscreen(HWND* outFsRoot = nullptr, HMONITOR* outFsMon = nullptr) {
    if (outFsRoot) *outFsRoot = NULL;
    if (outFsMon) *outFsMon = NULL;
    if (IsTaskViewOpen()) return false;

    HWND hFg = GetForegroundWindow();
    if (!hFg || IsAnyBarWindow(hFg) || hFg == g_hQsWnd || hFg == g_hCalWnd) return false;

    HWND hRoot = GetAncestor(hFg, GA_ROOT);
    if (!hRoot) hRoot = hFg;
    if (!IsWindowVisible(hRoot) || IsIconic(hRoot)) return false;

    DWORD cloaked = 0;
    if (SUCCEEDED(DwmGetWindowAttribute(hRoot, DWMWA_CLOAKED, &cloaked, sizeof(cloaked))) && cloaked != 0) {
        return false;
    }

    wchar_t rootClass[64] = {};
    GetClassNameW(hRoot, rootClass, ARRAYSIZE(rootClass));
    if (wcscmp(rootClass, L"Progman") == 0 ||
        wcscmp(rootClass, L"WorkerW") == 0 ||
        wcscmp(rootClass, L"Shell_TrayWnd") == 0 ||
        wcscmp(rootClass, L"Shell_SecondaryTrayWnd") == 0 ||
        wcscmp(rootClass, L"MultitaskingViewFrame") == 0 ||
        wcscmp(rootClass, L"TaskSwitcherWnd") == 0 ||
        wcscmp(rootClass, L"TaskViewDesktopHost") == 0 ||
        wcscmp(rootClass, L"TaskViewWindow") == 0 ||
        wcscmp(rootClass, L"XamlExplorerHostIslandWindow") == 0 ||
        wcscmp(rootClass, L"TopLevelWindowForOverflowXamlIsland") == 0 ||
        wcscmp(rootClass, L"NotifyIconOverflowWindow") == 0 ||
        wcscmp(rootClass, L"Windows.UI.Input.InputSite.WindowClass") == 0) {
        return false;
    }

    bool isCoreWndRoot = (wcscmp(rootClass, L"Windows.UI.Core.CoreWindow") == 0);
    if (isCoreWndRoot && IsShellHostCoreWindow(hRoot)) {
        return false;
    }

    HMONITOR hMon = MonitorFromWindow(hRoot, MONITOR_DEFAULTTONEAREST);
    MONITORINFO mi = { sizeof(mi) };
    if (!hMon || !GetMonitorInfoW(hMon, &mi)) {
        return false;
    }
    MonitorBar* barOnMon = FindBarByMonitor(hMon);
    if (!barOnMon) {
        return false;
    }

    const LONG monL = mi.rcMonitor.left;
    const LONG monT = mi.rcMonitor.top;
    const LONG monR = mi.rcMonitor.right;
    const LONG monB = mi.rcMonitor.bottom;
    const int barPhysH = barOnMon->physBarH;

    bool isUwpFrame = (wcscmp(rootClass, L"ApplicationFrameWindow") == 0);
    HWND hCore = isUwpFrame ? FindWindowExW(hRoot, NULL, L"Windows.UI.Core.CoreWindow", NULL) : NULL;
    if (hCore && IsShellHostCoreWindow(hCore)) {
        return false;
    }

    LONG_PTR style = GetWindowLongPtrW(hRoot, GWL_STYLE);
    bool hasCaption = ((style & WS_CAPTION) == WS_CAPTION);
    bool isNormalMaximized = (IsZoomed(hRoot) != FALSE) && (hasCaption || isUwpFrame);
    if (isNormalMaximized) {
        return false;
    }

    auto CoversMonitorFull = [&](const RECT& r) -> bool {
        return r.left <= monL + 1 && r.top <= monT + 1 &&
               r.right >= monR - 1 && r.bottom >= monB - 1;
    };

    HWND candidates[3] = { hFg, hRoot, hCore };
    for (int i = 0; i < 3; ++i) {
        HWND w = candidates[i];
        if (!w) continue;
        RECT rcWnd = {};
        if (GetWindowRect(w, &rcWnd) && CoversMonitorFull(rcWnd)) {
            if (outFsRoot) *outFsRoot = hRoot;
            if (outFsMon) *outFsMon = hMon;
            return true;
        }
        RECT rcFrame = {};
        if (SUCCEEDED(DwmGetWindowAttribute(w, DWMWA_EXTENDED_FRAME_BOUNDS, &rcFrame, sizeof(rcFrame))) &&
            CoversMonitorFull(rcFrame)) {
            if (outFsRoot) *outFsRoot = hRoot;
            if (outFsMon) *outFsMon = hMon;
            return true;
        }
    }

    // Detect fullscreen apps/games whose top edge was clamped to barPhysH while our AppBar/work-area was active
    RECT rcRootWnd = {}, rcRootFrame = {};
    if (GetWindowRect(hRoot, &rcRootWnd)) {
        if (FAILED(DwmGetWindowAttribute(hRoot, DWMWA_EXTENDED_FRAME_BOUNDS, &rcRootFrame, sizeof(rcRootFrame)))) {
            rcRootFrame = rcRootWnd;
        }
        bool spansHorizAndBottom = (rcRootFrame.left <= monL + 1 &&
                                    rcRootFrame.right >= monR - 1 &&
                                    rcRootFrame.bottom >= monB - 1);
        bool topClampedByBar = (rcRootFrame.top >= monT && rcRootFrame.top <= monT + barPhysH + 6);
        if (spansHorizAndBottom && topClampedByBar) {
            if (!hasCaption) {
                if (outFsRoot) *outFsRoot = hRoot;
                if (outFsMon) *outFsMon = hMon;
                return true;
            }
            if (isUwpFrame) {
                bool noResizeOverhang = (rcRootWnd.left >= monL - 1 &&
                                         rcRootWnd.right <= monR + 1 &&
                                         rcRootWnd.bottom <= monB + 1);
                bool coreFillsFrame = false;
                if (hCore) {
                    RECT rcCore = {};
                    if (GetWindowRect(hCore, &rcCore)) {
                        coreFillsFrame = (rcCore.left <= monL + 1 &&
                                          rcCore.right >= monR - 1 &&
                                          rcCore.bottom >= monB - 1 &&
                                          rcCore.top <= rcRootFrame.top + 2);
                    }
                }
                if (noResizeOverhang || coreFillsFrame) {
                    if (outFsRoot) *outFsRoot = hRoot;
                    if (outFsMon) *outFsMon = hMon;
                    return true;
                }
            }
        }
    }

    // Exclusive Direct3D / OpenGL fullscreen check
    QUERY_USER_NOTIFICATION_STATE quns = QUNS_ACCEPTS_NOTIFICATIONS;
    if (!hasCaption && SUCCEEDED(SHQueryUserNotificationState(&quns)) &&
        quns == QUNS_RUNNING_D3D_FULL_SCREEN) {
        if (outFsRoot) *outFsRoot = hRoot;
        if (outFsMon) *outFsMon = hMon;
        return true;
    }

    return false;
}

void UpdateFullscreenVisibilityAll() {
    if (IsTaskViewOpen()) {
        bool anyRestored = false;
        for (auto& b : g_bars) {
            if (!b || !b->hwnd) continue;
            if (b->isFullscreenHidden) {
                b->isFullscreenHidden = false;
                RegisterBarSpace(b.get(), true);
                anyRestored = true;
            }
            if (!IsWindowVisible(b->hwnd)) ShowWindow(b->hwnd, SW_SHOWNA);
            SetWindowPos(b->hwnd, HWND_TOPMOST, 0, 0, 0, 0,
                         SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
        }
        g_anyBarFullscreenHidden = false;
        if (anyRestored) UpdateScrollTargetsSnapshot();
        return;
    }

    HWND fsRoot = NULL;
    HMONITOR fsMon = NULL;
    bool hasFs = IsForegroundWindowFullscreen(&fsRoot, &fsMon);

    bool needPushWindows = false;
    bool stateChanged = false;
    bool anyHidden = false;

    for (auto& b : g_bars) {
        if (!b || !b->hwnd) continue;
        bool monIsFs = hasFs && (b->hMon == fsMon);
        if (monIsFs != b->isFullscreenHidden) {
            b->isFullscreenHidden = monIsFs;
            stateChanged = true;
            if (monIsFs) {
                if (g_qsOpen && g_qsMon == b->hMon) CloseQuickSettings();
                if (g_calOpen && g_calMon == b->hMon) CloseCalendarDrawer();
                RegisterBarSpace(b.get(), false);
                ShowWindow(b->hwnd, SW_HIDE);

                if (fsRoot && IsWindow(fsRoot)) {
                    MONITORINFO mi = { sizeof(mi) };
                    RECT rcW = {};
                    if (b->hMon && GetMonitorInfoW(b->hMon, &mi) && GetWindowRect(fsRoot, &rcW)) {
                        if (rcW.top > mi.rcMonitor.top && rcW.top <= mi.rcMonitor.top + b->physBarH + 6 &&
                            rcW.left <= mi.rcMonitor.left + 2 && rcW.right >= mi.rcMonitor.right - 2 &&
                            rcW.bottom >= mi.rcMonitor.bottom - 2) {
                            SetWindowPos(fsRoot, NULL,
                                         mi.rcMonitor.left, mi.rcMonitor.top,
                                         mi.rcMonitor.right - mi.rcMonitor.left,
                                         mi.rcMonitor.bottom - mi.rcMonitor.top,
                                         SWP_NOZORDER | SWP_NOACTIVATE | SWP_NOOWNERZORDER |
                                         SWP_FRAMECHANGED | SWP_ASYNCWINDOWPOS);
                        }
                    }
                }
            } else {
                RegisterBarSpace(b.get(), true);
                ShowWindow(b->hwnd, SW_SHOWNA);
                SetWindowPos(b->hwnd, HWND_TOPMOST, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
                needPushWindows = true;
            }
        }
        if (b->isFullscreenHidden) anyHidden = true;
    }

    g_anyBarFullscreenHidden = anyHidden;
    if (stateChanged) UpdateScrollTargetsSnapshot();
    if (needPushWindows) PushWindowsOutOfBarSpace();
}

static bool IsShellOrIgnoredWindow(HWND hwnd) {
    if (!hwnd || IsAnyBarWindow(hwnd) || hwnd == g_hQsWnd || hwnd == g_hCalWnd) return true;
    if (!IsWindowVisible(hwnd) || IsIconic(hwnd)) return true;
    if (GetAncestor(hwnd, GA_ROOT) != hwnd) return true;
    LONG_PTR exStyle = GetWindowLongPtrW(hwnd, GWL_EXSTYLE);
    LONG_PTR style = GetWindowLongPtrW(hwnd, GWL_STYLE);
    if ((exStyle & WS_EX_TOOLWINDOW) && !(exStyle & WS_EX_APPWINDOW)) return true;
    // Never clamp any borderless/frameless window (games, GLFW/SDL2, splash screens, popups)
    if ((style & WS_CAPTION) != WS_CAPTION) return true;

    wchar_t className[64] = {};
    GetClassNameW(hwnd, className, ARRAYSIZE(className));
    if (wcscmp(className, L"Progman") == 0 ||
        wcscmp(className, L"WorkerW") == 0 ||
        wcscmp(className, L"Shell_TrayWnd") == 0 ||
        wcscmp(className, L"Shell_SecondaryTrayWnd") == 0 ||
        wcscmp(className, L"MultitaskingViewFrame") == 0 ||
        wcscmp(className, L"TaskSwitcherWnd") == 0 ||
        wcscmp(className, L"TaskViewDesktopHost") == 0 ||
        wcscmp(className, L"Windows.UI.Core.CoreWindow") == 0 ||
        wcscmp(className, L"XamlExplorerHostIslandWindow") == 0 ||
        wcscmp(className, L"TopLevelWindowForOverflowXamlIsland") == 0 ||
        wcscmp(className, L"NotifyIconOverflowWindow") == 0) {
        return true;
    }
    return false;
}

static void ClampSingleWindowToBar(HWND hwnd) {
    if (IsShellOrIgnoredWindow(hwnd)) return;

    HMONITOR hMon = MonitorFromWindow(hwnd, MONITOR_DEFAULTTONEAREST);
    MONITORINFO mi = { sizeof(mi) };
    if (!hMon || !GetMonitorInfoW(hMon, &mi)) return;

    MonitorBar* bar = FindBarByMonitor(hMon);
    if (!bar || bar->isFullscreenHidden) return;

    RECT rcWnd = {};
    if (!GetWindowRect(hwnd, &rcWnd)) return;

    RECT rcFrame = rcWnd;
    if (FAILED(DwmGetWindowAttribute(hwnd, DWMWA_EXTENDED_FRAME_BOUNDS, &rcFrame, sizeof(rcFrame)))) {
        rcFrame = rcWnd;
    }

    const LONG barBottom = mi.rcMonitor.top + bar->physBarH;

    // Leave fullscreen or UWP fullscreen windows untouched and trigger an immediate fullscreen check
    if (!IsZoomed(hwnd) &&
        rcFrame.left <= mi.rcMonitor.left + 1 &&
        rcFrame.right >= mi.rcMonitor.right - 1 &&
        rcFrame.bottom >= mi.rcMonitor.bottom - 1 &&
        rcFrame.top <= barBottom + 6) {
        RequestFullscreenCheck();
        return;
    }

    if (IsZoomed(hwnd)) {
        if (rcFrame.top < barBottom - 2) {
            int dy = (int)(barBottom - rcFrame.top);
            int newH = (rcWnd.bottom - rcWnd.top) - dy;
            if (newH > 100) {
                SetWindowPos(hwnd, NULL, rcWnd.left, rcWnd.top + dy,
                             rcWnd.right - rcWnd.left, newH,
                             SWP_NOZORDER | SWP_NOACTIVATE | SWP_NOOWNERZORDER | SWP_ASYNCWINDOWPOS);
            }
        }
    } else {
        if (rcFrame.top < barBottom && rcFrame.bottom > mi.rcMonitor.top) {
            int dy = (int)(barBottom - rcFrame.top);
            SetWindowPos(hwnd, NULL, rcWnd.left, rcWnd.top + dy, 0, 0,
                         SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE | SWP_NOOWNERZORDER | SWP_ASYNCWINDOWPOS);
        }
    }
}

static BOOL CALLBACK ClampEnumWindowsProc(HWND hwnd, LPARAM) {
    ClampSingleWindowToBar(hwnd);
    return TRUE;
}

void PushWindowsOutOfBarSpace() {
    EnforceWorkAreaAll(true);
    EnumWindows(ClampEnumWindowsProc, 0);
}

void CALLBACK ClampWindowAboveBar(HWINEVENTHOOK, DWORD event, HWND hwnd,
                                  LONG idObject, LONG idChild,
                                  DWORD, DWORD) {
    if (!hwnd || idObject != OBJID_WINDOW || idChild != CHILDID_SELF) return;
    if (event == EVENT_SYSTEM_MOVESIZEEND ||
        event == EVENT_SYSTEM_MINIMIZEEND ||
        event == EVENT_OBJECT_SHOW) {
        RequestFullscreenCheck();
        ClampSingleWindowToBar(hwnd);
    }
}

void CALLBACK ForegroundAndLocationEventProc(HWINEVENTHOOK, DWORD event, HWND hwnd,
                                             LONG idObject, LONG idChild,
                                             DWORD, DWORD) {
    if (idObject != OBJID_WINDOW || idChild != CHILDID_SELF || !hwnd) return;
    if (IsAnyBarWindow(hwnd) || hwnd == g_hQsWnd || hwnd == g_hCalWnd) return;
    if (event == EVENT_SYSTEM_FOREGROUND) {
        RequestFullscreenCheck();
    } else if (event == EVENT_OBJECT_LOCATIONCHANGE) {
        HWND hFg = GetForegroundWindow();
        if (hFg && (hwnd == hFg || GetAncestor(hFg, GA_ROOT) == hwnd)) {
            RequestFullscreenCheck();
        }
    }
}

// Reads one horizontal run of screen pixels with a single BitBlt (one DWM surface
// readback) instead of one GetPixel() per pixel. Each GetPixel on the screen DC
// forces its own GPU readback, so sampling every corner pixel could stall the UI
// thread for tens of milliseconds and cause visible hitches. Plain SRCCOPY (no
// CAPTUREBLT) keeps the same capture semantics that GetPixel had.
static bool ReadScreenPixelRun(int x, int y, int count, std::vector<COLORREF>& out) {
    out.clear();
    if (count <= 0) return false;
    HDC screenDC = GetDC(NULL);
    if (!screenDC) return false;
    bool ok = false;
    HDC memDC = CreateCompatibleDC(screenDC);
    if (memDC) {
        BITMAPINFO bi = {};
        bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
        bi.bmiHeader.biWidth = count;
        bi.bmiHeader.biHeight = -1;
        bi.bmiHeader.biPlanes = 1;
        bi.bmiHeader.biBitCount = 32;
        bi.bmiHeader.biCompression = BI_RGB;
        void* bits = NULL;
        HBITMAP dib = CreateDIBSection(screenDC, &bi, DIB_RGB_COLORS, &bits, NULL, 0);
        if (dib && bits) {
            HGDIOBJ oldBmp = SelectObject(memDC, dib);
            if (BitBlt(memDC, 0, 0, count, 1, screenDC, x, y, SRCCOPY)) {
                GdiFlush();
                const BYTE* p = (const BYTE*)bits;
                out.resize((size_t)count);
                for (int i = 0; i < count; ++i) {
                    out[(size_t)i] = RGB(p[i * 4 + 2], p[i * 4 + 1], p[i * 4 + 0]);
                }
                ok = true;
            }
            SelectObject(memDC, oldBmp);
        }
        if (dib) DeleteObject(dib);
        DeleteDC(memDC);
    }
    ReleaseDC(NULL, screenDC);
    return ok;
}

void CaptureDesktopEdgePixels(MonitorBar* bar) {
    if (!bar || !bar->hwnd) return;
    const int rPx = std::max(1, bar->physCornerR);
    bar->desktopLeftEdge.assign(rPx, g_backgroundColor);
    bar->desktopRightEdge.assign(rPx, g_backgroundColor);
    bar->desktopEdgeCaptured = true;
    if (g_backgroundOpacity >= 250) return;

    RECT windowRect;
    if (!GetWindowRect(bar->hwnd, &windowRect)) return;
    bool wasVisible = IsWindowVisible(bar->hwnd) != FALSE;
    if (wasVisible) ShowWindow(bar->hwnd, SW_HIDE);
    DwmFlush();

    const int rowW = windowRect.right - windowRect.left;
    std::vector<COLORREF> row;
    if (rowW >= rPx &&
        ReadScreenPixelRun(windowRect.left, windowRect.top + bar->physBarH - 1, rowW, row)) {
        for (int i = 0; i < rPx; ++i) {
            bar->desktopLeftEdge[i] = row[(size_t)i];
            bar->desktopRightEdge[i] = row[(size_t)(rowW - rPx + i)];
        }
    }
    bar->desktopEdgeCaptured = true;
    if (wasVisible && !bar->isFullscreenHidden) ShowWindow(bar->hwnd, SW_SHOWNA);
}

bool RefreshDesktopEdgePixelsFromBar(MonitorBar* bar) {
    if (!bar || !bar->hwnd || !bar->desktopEdgeCaptured || g_backgroundOpacity >= 250) return false;
    const int rPx = std::max(1, bar->physCornerR);
    if ((int)bar->desktopLeftEdge.size() != rPx || (int)bar->desktopRightEdge.size() != rPx) {
        CaptureDesktopEdgePixels(bar);
        return true;
    }

    RECT windowRect;
    if (!GetWindowRect(bar->hwnd, &windowRect)) return false;
    const int rowW = windowRect.right - windowRect.left;
    std::vector<COLORREF> row;
    if (rowW < rPx ||
        !ReadScreenPixelRun(windowRect.left, windowRect.top + bar->physBarH - 1, rowW, row)) {
        return false;
    }

    bool changed = false;
    const int alpha = g_backgroundOpacity;
    const int inverseAlpha = 255 - alpha;
    for (int i = 0; i < rPx; ++i) {
        COLORREF shownLeft = row[(size_t)i];
        COLORREF shownRight = row[(size_t)(rowW - rPx + i)];

        COLORREF* samples[2] = { &bar->desktopLeftEdge[i], &bar->desktopRightEdge[i] };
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
    return changed;
}

// ---------------------------------------------------------
// Hardware Polling: Wi-Fi, Battery, & Volume
// ---------------------------------------------------------
extern int g_wifiRadio;

void PollWifiStatus() {
    HANDLE hClient = NULL;
    DWORD dwCurVersion = 0;
    bool connected = false;
    int signal = 0;
    std::wstring ssid;
    int radioState = -1;

    if (WlanOpenHandle(2, NULL, &dwCurVersion, &hClient) == ERROR_SUCCESS) {
        PWLAN_INTERFACE_INFO_LIST pIfList = NULL;
        if (WlanEnumInterfaces(hClient, NULL, &pIfList) == ERROR_SUCCESS && pIfList) {
            if (pIfList->dwNumberOfItems > 0) {
                radioState = 0;
                for (DWORD i = 0; i < pIfList->dwNumberOfItems; i++) {
                    PWLAN_RADIO_STATE pRadio = NULL;
                    DWORD radioSize = sizeof(WLAN_RADIO_STATE);
                    if (WlanQueryInterface(hClient, &pIfList->InterfaceInfo[i].InterfaceGuid,
                        wlan_intf_opcode_radio_state, NULL, &radioSize,
                        (PVOID*)&pRadio, NULL) == ERROR_SUCCESS && pRadio) {
                        for (DWORD p = 0; p < pRadio->dwNumberOfPhys; ++p) {
                            if (pRadio->PhyRadioState[p].dot11SoftwareRadioState == dot11_radio_state_on &&
                                pRadio->PhyRadioState[p].dot11HardwareRadioState != dot11_radio_state_off) {
                                radioState = 1;
                                break;
                            }
                        }
                        WlanFreeMemory(pRadio);
                    }
                    if (pIfList->InterfaceInfo[i].isState == wlan_interface_state_connected) {
                        radioState = 1;
                        PWLAN_CONNECTION_ATTRIBUTES pConnInfo = NULL;
                        DWORD connectInfoSize = sizeof(WLAN_CONNECTION_ATTRIBUTES);
                        if (WlanQueryInterface(hClient, &pIfList->InterfaceInfo[i].InterfaceGuid,
                            wlan_intf_opcode_current_connection, NULL, &connectInfoSize,
                            (PVOID*)&pConnInfo, NULL) == ERROR_SUCCESS && pConnInfo) {
                            connected = true;
                            signal = pConnInfo->wlanAssociationAttributes.wlanSignalQuality;
                            const DOT11_SSID& rawSsid = pConnInfo->wlanAssociationAttributes.dot11Ssid;
                            wchar_t wbuf[64] = {};
                            MultiByteToWideChar(CP_UTF8, 0, (LPCCH)rawSsid.ucSSID,
                                (int)rawSsid.uSSIDLength, wbuf, 63);
                            ssid = wbuf;
                            WlanFreeMemory(pConnInfo);
                            break;
                        }
                    }
                }
            }
            WlanFreeMemory(pIfList);
        }
        WlanCloseHandle(hClient, NULL);
    }

    g_wifiConnected = connected;
    g_wifiSignal = signal;
    if (radioState >= -1) g_wifiRadio = radioState;
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    g_wifiSsid = ssid;
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
}

void PollBatteryStatus() {
    SYSTEM_POWER_STATUS sps;
    if (GetSystemPowerStatus(&sps)) {
        // Many laptop firmware/ACPI implementations don't reliably set the
        // BatteryFlag charging bit. Use the adapter status so the green state
        // follows the charger being connected, including when charging pauses
        // temporarily at a high battery percentage.
        g_hasBattery = (sps.BatteryFlag != 128 && sps.BatteryLifePercent != 255);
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

class AudioEndpointVolumeCallback : public IAudioEndpointVolumeCallback {
    LONG m_refCount;
public:
    AudioEndpointVolumeCallback() : m_refCount(1) {}

    STDMETHODIMP QueryInterface(REFIID riid, void** ppv) override {
        if (!ppv) return E_POINTER;
        if (riid == __uuidof(IUnknown) || riid == __uuidof(IAudioEndpointVolumeCallback)) {
            *ppv = static_cast<IAudioEndpointVolumeCallback*>(this);
            AddRef();
            return S_OK;
        }
        *ppv = NULL;
        return E_NOINTERFACE;
    }

    STDMETHODIMP_(ULONG) AddRef() override {
        return InterlockedIncrement(&m_refCount);
    }

    STDMETHODIMP_(ULONG) Release() override {
        ULONG ul = InterlockedDecrement(&m_refCount);
        if (ul == 0) delete this;
        return ul;
    }

    STDMETHODIMP OnNotify(PAUDIO_VOLUME_NOTIFICATION_DATA pNotify) override {
        if (pNotify) {
            int vol = (int)(pNotify->fMasterVolume * 100.0f + 0.5f);
            WPARAM wp = (WPARAM)vol;
            LPARAM lp = (LPARAM)(pNotify->bMuted ? 1 : 0);
            if (g_hBarWnd) PostMessageW(g_hBarWnd, WM_AUDIO_VOLUME_CHANGED, wp, lp);
            if (g_hQsWnd) PostMessageW(g_hQsWnd, WM_AUDIO_VOLUME_CHANGED, wp, lp);
        }
        return S_OK;
    }
};

static IAudioEndpointVolume* g_pRegisteredAudioEndpointVolume = NULL;
static AudioEndpointVolumeCallback* g_pAudioCallback = NULL;

static void UnregisterAudioEndpointCallback() {
    if (g_pRegisteredAudioEndpointVolume && g_pAudioCallback) {
        g_pRegisteredAudioEndpointVolume->UnregisterControlChangeNotify(g_pAudioCallback);
        g_pAudioCallback->Release();
        g_pAudioCallback = NULL;
    }
    if (g_pRegisteredAudioEndpointVolume) {
        g_pRegisteredAudioEndpointVolume->Release();
        g_pRegisteredAudioEndpointVolume = NULL;
    }
}

static void RegisterAudioEndpointCallback() {
    UnregisterAudioEndpointCallback();
    IMMDeviceEnumerator* pEnumerator = NULL;
    IMMDevice* pDevice = NULL;
    HRESULT hr = CoCreateInstance(
        __uuidof(MMDeviceEnumerator), NULL, CLSCTX_INPROC_SERVER,
        __uuidof(IMMDeviceEnumerator), (void**)&pEnumerator
    );
    if (SUCCEEDED(hr) && pEnumerator) {
        hr = pEnumerator->GetDefaultAudioEndpoint(eRender, eConsole, &pDevice);
        if (SUCCEEDED(hr) && pDevice) {
            hr = pDevice->Activate(__uuidof(IAudioEndpointVolume), CLSCTX_INPROC_SERVER, NULL,
                                   (void**)&g_pRegisteredAudioEndpointVolume);
            if (SUCCEEDED(hr) && g_pRegisteredAudioEndpointVolume) {
                g_pAudioCallback = new AudioEndpointVolumeCallback();
                g_pRegisteredAudioEndpointVolume->RegisterControlChangeNotify(g_pAudioCallback);
            }
            pDevice->Release();
        }
        pEnumerator->Release();
    }
}

void PollVolumeStatus() {
    if (g_pRegisteredAudioEndpointVolume) {
        float level = 0.0f;
        BOOL muted = FALSE;
        if (SUCCEEDED(g_pRegisteredAudioEndpointVolume->GetMasterVolumeLevelScalar(&level)) &&
            SUCCEEDED(g_pRegisteredAudioEndpointVolume->GetMute(&muted))) {
            g_volumePercent = (int)(level * 100.0f + 0.5f);
            g_volumeMuted = (muted != FALSE);
            return;
        }
    }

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

// ---------------------------------------------------------
// Windows Virtual Desktops (GNOME Dynamic Workspace Dots)
// ---------------------------------------------------------
static volatile LONGLONG g_vdOptimisticUntil = 0;

static bool PollVirtualDesktops() {
    int newCount = 1;
    int newActive = 0;

    HKEY hKey = NULL;
    if (RegOpenKeyExW(HKEY_CURRENT_USER,
            L"Software\\Microsoft\\Windows\\CurrentVersion\\Explorer\\VirtualDesktops",
            0, KEY_READ, &hKey) == ERROR_SUCCESS) {
        BYTE idsBuf[16 * 32] = {};
        DWORD idsSz = sizeof(idsBuf), type = 0;
        if (RegQueryValueExW(hKey, L"VirtualDesktopIDs", NULL, &type, idsBuf, &idsSz) == ERROR_SUCCESS &&
            type == REG_BINARY && idsSz >= 16) {
            newCount = (int)(idsSz / 16);
            if (newCount > 12) newCount = 12;

            GUID curGuid = {};
            DWORD curSz = sizeof(curGuid);
            bool haveCur = (RegQueryValueExW(hKey, L"CurrentVirtualDesktop", NULL, &type,
                                             (LPBYTE)&curGuid, &curSz) == ERROR_SUCCESS &&
                            type == REG_BINARY && curSz == sizeof(GUID));

            if (!haveCur) {
                DWORD sessId = 0;
                if (ProcessIdToSessionId(GetCurrentProcessId(), &sessId)) {
                    wchar_t sessPath[160];
                    StringCchPrintfW(sessPath, ARRAYSIZE(sessPath),
                        L"Software\\Microsoft\\Windows\\CurrentVersion\\Explorer\\SessionInfo\\%lu\\VirtualDesktops",
                        (unsigned long)sessId);
                    HKEY hSess = NULL;
                    if (RegOpenKeyExW(HKEY_CURRENT_USER, sessPath, 0, KEY_READ, &hSess) == ERROR_SUCCESS) {
                        curSz = sizeof(curGuid);
                        haveCur = (RegQueryValueExW(hSess, L"CurrentVirtualDesktop", NULL, &type,
                                                    (LPBYTE)&curGuid, &curSz) == ERROR_SUCCESS &&
                                   type == REG_BINARY && curSz == sizeof(GUID));
                        RegCloseKey(hSess);
                    }
                }
            }

            if (haveCur) {
                const GUID* guids = (const GUID*)idsBuf;
                for (int i = 0; i < newCount; ++i) {
                    if (IsEqualGUID(guids[i], curGuid)) {
                        newActive = i;
                        break;
                    }
                }
            }
        }
        RegCloseKey(hKey);
    }

    LONG prevCount = InterlockedExchange(&g_vdCount, newCount);
    LONGLONG optUntil = InterlockedCompareExchange64(&g_vdOptimisticUntil, 0, 0);
    LONGLONG now = (LONGLONG)GetTickCount64();
    if (now < optUntil) {
        LONG curOpt = g_vdActive;
        if (curOpt >= newCount) {
            curOpt = newCount - 1;
            InterlockedExchange(&g_vdActive, curOpt);
        }
        if (newActive == curOpt) {
            // Explorer finished animating and committed our target desktop
            InterlockedExchange64(&g_vdOptimisticUntil, 0);
        }
        return (prevCount != newCount);
    }
    LONG prevActive = InterlockedExchange(&g_vdActive, newActive);
    return (prevCount != newCount || prevActive != newActive);
}

static void SendWinCtrlKey(WORD keyVk, DWORD extraFlags, int repeatCount = 1) {
    if (repeatCount < 1) return;
    std::vector<INPUT> ins;
    auto push = [&](WORD vk, DWORD flags) {
        INPUT in = {};
        in.type = INPUT_KEYBOARD;
        in.ki.wVk = vk;
        in.ki.wScan = (WORD)MapVirtualKeyW(vk, MAPVK_VK_TO_VSC);
        in.ki.dwFlags = flags;
        ins.push_back(in);
    };
    push(VK_LWIN, 0);
    push(VK_LCONTROL, 0);
    for (int i = 0; i < repeatCount; ++i) {
        push(keyVk, extraFlags);
        push(keyVk, extraFlags | KEYEVENTF_KEYUP);
    }
    push(VK_LCONTROL, KEYEVENTF_KEYUP);
    push(VK_LWIN, KEYEVENTF_KEYUP);
    SendInput((UINT)ins.size(), ins.data(), sizeof(INPUT));
}

static void CreateNewVirtualDesktop() {
    SendWinCtrlKey('D', 0, 1);
}

static void SwitchToVirtualDesktop(int targetIdx) {
    LONGLONG now = (LONGLONG)GetTickCount64();
    if (now >= InterlockedCompareExchange64(&g_vdOptimisticUntil, 0, 0)) {
        PollVirtualDesktops();
    }
    int count = (int)g_vdCount;
    int cur = (int)g_vdActive;
    if (targetIdx < 0 || targetIdx >= count) return;
    if (targetIdx == cur) {
        TriggerWinShortcut(VK_TAB);
        return;
    }

    int diff = targetIdx - cur;
    WORD arrowVk = (diff > 0) ? VK_RIGHT : VK_LEFT;
    int steps = (diff > 0) ? diff : -diff;
    if (steps > 12) steps = 12;

    SendWinCtrlKey(arrowVk, KEYEVENTF_EXTENDEDKEY, steps);

    InterlockedExchange(&g_vdActive, targetIdx);
    InterlockedExchange64(&g_vdOptimisticUntil, (LONGLONG)GetTickCount64() + 750);
    InvalidateAllBars();
}

static void StepVirtualDesktop(int dir) {
    LONGLONG now = (LONGLONG)GetTickCount64();
    if (now >= InterlockedCompareExchange64(&g_vdOptimisticUntil, 0, 0)) {
        PollVirtualDesktops();
    }
    int count = (int)g_vdCount;
    int cur = (int)g_vdActive;
    if (count <= 1) {
        if (dir > 0 && now >= InterlockedCompareExchange64(&g_vdOptimisticUntil, 0, 0)) {
            InterlockedExchange64(&g_vdOptimisticUntil, now + 500);
            CreateNewVirtualDesktop();
        }
        return;
    }
    int next = cur + (dir > 0 ? 1 : -1);
    if (next < 0) next = 0;
    if (next >= count) next = count - 1;
    if (next == cur) return;

    SendWinCtrlKey(dir > 0 ? VK_RIGHT : VK_LEFT, KEYEVENTF_EXTENDEDKEY, 1);
    InterlockedExchange(&g_vdActive, next);
    InterlockedExchange64(&g_vdOptimisticUntil, (LONGLONG)GetTickCount64() + 750);
    InvalidateAllBars();
}

static DWORD WINAPI VirtualDesktopWatchThread(LPVOID) {
    PollVirtualDesktops();
    if (g_hBarWnd) PostMessageW(g_hBarWnd, WM_STATUS_UPDATED, 0, 0);

    HKEY hKey = NULL;
    if (RegOpenKeyExW(HKEY_CURRENT_USER,
            L"Software\\Microsoft\\Windows\\CurrentVersion\\Explorer\\VirtualDesktops",
            0, KEY_NOTIFY | KEY_READ, &hKey) != ERROR_SUCCESS) {
        return 0;
    }

    HANDLE hRegEvt = CreateEventW(NULL, TRUE, FALSE, NULL);
    if (!hRegEvt) {
        RegCloseKey(hKey);
        return 0;
    }

    while (WaitForSingleObject(g_hVdStopEvent, 0) != WAIT_OBJECT_0) {
        ResetEvent(hRegEvt);
        if (RegNotifyChangeKeyValue(hKey, TRUE, REG_NOTIFY_CHANGE_LAST_SET, hRegEvt, TRUE) != ERROR_SUCCESS) {
            break;
        }
        HANDLE waits[2] = { g_hVdStopEvent, hRegEvt };
        DWORD wr = WaitForMultipleObjects(2, waits, FALSE, INFINITE);
        if (wr == WAIT_OBJECT_0) break;
        if (PollVirtualDesktops() && g_hBarWnd) {
            PostMessageW(g_hBarWnd, WM_STATUS_UPDATED, 0, 0);
        }
    }

    CloseHandle(hRegEvt);
    RegCloseKey(hKey);
    return 0;
}

COLORREF ParseRgbSetting(PCWSTR value, COLORREF fallback) {
    if (!value || value[0] != L'#' || wcslen(value) != 7) return fallback;
    wchar_t* end = NULL;
    unsigned long rgb = wcstoul(value + 1, &end, 16);
    if (!end || *end) return fallback;
    return RGB((rgb >> 16) & 0xFF, (rgb >> 8) & 0xFF, rgb & 0xFF);
}

static COLORREF GetWindowsAccentColor() {
    HKEY hKey = NULL;
    if (RegOpenKeyExW(HKEY_CURRENT_USER,
            L"Software\\Microsoft\\Windows\\CurrentVersion\\Explorer\\Accent", 0,
            KEY_QUERY_VALUE, &hKey) == ERROR_SUCCESS) {
        BYTE palette[32] = {0};
        DWORD sz = sizeof(palette), type = 0;
        if (RegQueryValueExW(hKey, L"AccentPalette", NULL, &type, palette, &sz) == ERROR_SUCCESS && sz >= 16) {
            // Index 3 (bytes 12, 13, 14) is the primary Windows accent color
            BYTE r = palette[12], g = palette[13], b = palette[14];
            RegCloseKey(hKey);
            return RGB(r, g, b);
        }
        RegCloseKey(hKey);
    }
    return RGB(53, 132, 228);
}

void LoadModSettings() {
    PCWSTR color = Wh_GetStringSetting(L"backgroundColor");
    g_backgroundColor = ParseRgbSetting(color, RGB(0, 0, 0));
    Wh_FreeStringSetting(color);
    PCWSTR accent = Wh_GetStringSetting(L"accentColor");
    if (accent && *accent && wcscmp(accent, L"#3584e4") != 0 && wcscmp(accent, L"#3584E4") != 0) {
        g_accentColor = ParseRgbSetting(accent, RGB(53, 132, 228));
        g_customAccentConfigured = true;
    } else {
        g_accentColor = GetWindowsAccentColor();
        g_customAccentConfigured = false;
    }
    Wh_FreeStringSetting(accent);
    PCWSTR monitorMode = Wh_GetStringSetting(L"monitorMode");
    g_showOnAllMonitors = !(monitorMode && wcscmp(monitorMode, L"primary") == 0);
    Wh_FreeStringSetting(monitorMode);
    int scalePct = Wh_GetIntSetting(L"scalePercent");
    if (scalePct < 75 || scalePct > 150) scalePct = 100;
    g_uiScalePercent = scalePct;
    std::vector<std::wstring> parsedTiles;
    for (int i = 0; i < 16; ++i) {
        PCWSTR t = Wh_GetStringSetting(L"tiles[%d]", i);
        bool empty = !t || !*t;
        if (!empty) {
            std::wstring name = t;
            for (auto& ch : name) ch = (wchar_t)towlower(ch);
            parsedTiles.push_back(name);
        }
        if (t) Wh_FreeStringSetting(t);
        if (empty) break;
    }
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    g_tileNames = std::move(parsedTiles);
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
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
    SolidBrush dimWedgeBrush(Color(85, g_iconBase, g_iconBase, g_iconBase));
    SolidBrush whiteWedgeBrush(Color(255, g_iconBase, g_iconBase, g_iconBase));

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
    SolidBrush whiteBrush(Color(255, g_iconBase, g_iconBase, g_iconBase));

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
        Pen mutePen(Color(255, g_iconBase, g_iconBase, g_iconBase), 1.6f);
        g.DrawLine(&mutePen, x + 9.5f,  cy - 3.0f, x + 14.0f, cy + 3.0f);
        g.DrawLine(&mutePen, x + 14.0f, cy - 3.0f, x + 9.5f,  cy + 3.0f);
        return;
    }

    int waves = (volume >= 66) ? 3 : ((volume >= 33) ? 2 : 1);
    for (int i = 1; i <= 3; i++) {
        Pen wavePen((i <= waves) ? Color(255, g_iconBase, g_iconBase, g_iconBase) : Color(70, g_iconBase, g_iconBase, g_iconBase), 1.5f);
        wavePen.SetStartCap(LineCapRound);
        wavePen.SetEndCap(LineCapRound);
        REAL r = 2.6f + (i * 2.8f);
        g.DrawArc(&wavePen, x + 5.0f - r, cy - r, r * 2.0f, r * 2.0f, -40.0f, 80.0f);
    }
}

// 3. Larger GNOME Vertical Rounded Battery Icon
void DrawGnomeVerticalBattery(Graphics& g, REAL x, REAL cy, int percent, bool charging) {
    SolidBrush whiteBrush(Color(255, g_iconBase, g_iconBase, g_iconBase));
    SolidBrush dimBodyBrush(Color(85, g_iconBase, g_iconBase, g_iconBase));
    Pen outlinePen(Color(230, g_iconBase, g_iconBase, g_iconBase), 1.3f);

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
    else fillCol = Color(255, g_iconBase, g_iconBase, g_iconBase);
    SolidBrush fillBrush(fillCol);
    g.FillRectangle(&fillBrush, batX + 1.5f, fillY, bodyW - 3.0f, fillH);
}

static const FontFamily* QsIconFont() {
    static FontFamily* iconFam = NULL;
    if (!iconFam) {
        const wchar_t* c[] = { L"Segoe Fluent Icons", L"Segoe MDL2 Assets" };
        for (const wchar_t* n : c) {
            FontFamily* f = new FontFamily(n);
            if (f->IsAvailable()) { iconFam = f; break; }
            delete f;
        }
        if (!iconFam) iconFam = new FontFamily(L"Segoe MDL2 Assets");
    }
    return iconFam;
}

void DrawSpotifySvgLogo(Graphics& g, REAL x, REAL y, REAL size) {
    SolidBrush greenBrush(Color(255, 30, 215, 96));
    g.FillEllipse(&greenBrush, x, y, size, size);

    static GraphicsPath* s_baseWaves = NULL;
    if (!s_baseWaves) {
        s_baseWaves = new GraphicsPath();
        PointF cur(406.6f, 231.1f);
        PointF start1 = cur;
        PointF lastControl = cur;
        s_baseWaves->StartFigure();

        auto addRelC = [&](float dx1, float dy1, float dx2, float dy2, float dx, float dy) {
            PointF p1(cur.X + dx1, cur.Y + dy1);
            PointF p2(cur.X + dx2, cur.Y + dy2);
            PointF end(cur.X + dx, cur.Y + dy);
            s_baseWaves->AddBezier(cur, p1, p2, end);
            lastControl = p2;
            cur = end;
        };

        auto addRelS = [&](float dx2, float dy2, float dx, float dy) {
            PointF p1(2.0f * cur.X - lastControl.X, 2.0f * cur.Y - lastControl.Y);
            PointF p2(cur.X + dx2, cur.Y + dy2);
            PointF end(cur.X + dx, cur.Y + dy);
            s_baseWaves->AddBezier(cur, p1, p2, end);
            lastControl = p2;
            cur = end;
        };

        // Wave 1
        addRelC(-5.2f, 0.0f, -8.4f, -1.3f, -12.9f, -3.9f);
        addRelC(-71.2f, -42.5f, -198.5f, -52.7f, -280.9f, -29.7f);
        addRelC(-3.6f, 1.0f, -8.1f, 2.6f, -12.9f, 2.6f);
        addRelC(-13.2f, 0.0f, -23.3f, -10.3f, -23.3f, -23.6f);
        addRelC(0.0f, -13.6f, 8.4f, -21.3f, 17.4f, -23.9f);
        addRelC(35.2f, -10.3f, 74.6f, -15.2f, 117.5f, -15.2f);
        addRelC(73.0f, 0.0f, 149.5f, 15.2f, 205.4f, 47.8f);
        addRelC(7.8f, 4.5f, 12.9f, 10.7f, 12.9f, 22.6f);
        addRelC(0.0f, 13.6f, -11.0f, 23.3f, -23.2f, 23.3f);
        s_baseWaves->CloseFigure();

        // Wave 2
        cur = PointF(start1.X - 31.0f, start1.Y + 76.2f);
        PointF start2 = cur;
        lastControl = cur;
        s_baseWaves->StartFigure();
        addRelC(-5.2f, 0.0f, -8.7f, -2.3f, -12.3f, -4.2f);
        addRelC(-62.5f, -37.0f, -155.7f, -51.9f, -238.6f, -29.4f);
        addRelC(-4.8f, 1.3f, -7.4f, 2.6f, -11.9f, 2.6f);
        addRelC(-10.7f, 0.0f, -19.4f, -8.7f, -19.4f, -19.4f);
        addRelS(5.2f, -17.8f, 15.5f, -20.7f);
        addRelC(27.8f, -7.8f, 56.2f, -13.6f, 97.8f, -13.6f);
        addRelC(64.9f, 0.0f, 127.6f, 16.1f, 177.0f, 45.5f);
        addRelC(8.1f, 4.8f, 11.3f, 11.0f, 11.3f, 19.7f);
        addRelC(-0.1f, 10.8f, -8.5f, 19.5f, -19.4f, 19.5f);
        s_baseWaves->CloseFigure();

        // Wave 3
        cur = PointF(start2.X - 26.9f, start2.Y + 65.6f);
        lastControl = cur;
        s_baseWaves->StartFigure();
        addRelC(-4.2f, 0.0f, -6.8f, -1.3f, -10.7f, -3.6f);
        addRelC(-62.4f, -37.6f, -135.0f, -39.2f, -206.7f, -24.5f);
        addRelC(-3.9f, 1.0f, -9.0f, 2.6f, -11.9f, 2.6f);
        addRelC(-9.7f, 0.0f, -15.8f, -7.7f, -15.8f, -15.8f);
        addRelC(0.0f, -10.3f, 6.1f, -15.2f, 13.6f, -16.8f);
        addRelC(81.9f, -18.1f, 165.6f, -16.5f, 237.0f, 26.2f);
        addRelC(6.1f, 3.9f, 9.7f, 7.4f, 9.7f, 16.5f);
        addRelS(-7.1f, 15.4f, -15.2f, 15.4f);
        s_baseWaves->CloseFigure();
    }

    GraphicsPath* waves = s_baseWaves->Clone();
    if (waves) {
        Matrix mat;
        mat.Translate(x, y);
        mat.Scale(size / 496.0f, size / 496.0f);
        mat.Translate(0.0f, -8.0f);
        waves->Transform(&mat);

        SolidBrush blackBrush(Color(255, 0, 0, 0));
        g.FillPath(&blackBrush, waves);
        delete waves;
    }
}

// ---------------------------------------------------------
// Hardware/SIMD Direct2D + DirectWrite Typography Engine
// ---------------------------------------------------------
struct CachedDWriteFormat {
    int physPx100;
    bool bold;
    bool displayOptical;
    bool isIcon;
    DWRITE_TEXT_ALIGNMENT align;
    bool ellipsis;
    IDWriteTextFormat* format;
};

struct DWriteQueuedText {
    std::wstring text;
    D2D1_RECT_F physRect;
    D2D1_RECT_F physClip;
    bool hasClip;
    int physPx100;
    bool bold;
    bool displayOptical;
    DWRITE_TEXT_ALIGNMENT align;
    bool ellipsis;
    D2D1_COLOR_F color;
};

static ID2D1Factory* g_d2dFactory = NULL;
static IDWriteFactory* g_dwFactory = NULL;
static ID2D1DCRenderTarget* g_d2dDCRT = NULL;
static ID2D1SolidColorBrush* g_d2dBrush = NULL;
static bool g_dwriteInitAttempted = false;
static std::wstring g_dwTextFamily = L"Segoe UI";
static std::wstring g_dwDisplayFamily = L"Segoe UI";
static std::wstring g_dwIconFamily = L"Segoe MDL2 Assets";
static std::vector<CachedDWriteFormat> g_dwFormatCache;
static std::vector<DWriteQueuedText> g_dwriteQueue;
static std::vector<D2D1_RECT_F> g_dwriteClipStack;

static bool EnsureDWriteRenderTarget() {
    if (g_d2dDCRT && g_d2dBrush) return true;
    if (!g_d2dFactory) return false;
    if (g_d2dBrush) { g_d2dBrush->Release(); g_d2dBrush = NULL; }
    if (g_d2dDCRT) { g_d2dDCRT->Release(); g_d2dDCRT = NULL; }

    D2D1_RENDER_TARGET_PROPERTIES props = D2D1::RenderTargetProperties(
        D2D1_RENDER_TARGET_TYPE_DEFAULT,
        D2D1::PixelFormat(DXGI_FORMAT_B8G8R8A8_UNORM, D2D1_ALPHA_MODE_PREMULTIPLIED),
        96.0f, 96.0f,
        D2D1_RENDER_TARGET_USAGE_NONE,
        D2D1_FEATURE_LEVEL_DEFAULT
    );
    if (FAILED(g_d2dFactory->CreateDCRenderTarget(&props, &g_d2dDCRT)) || !g_d2dDCRT) {
        return false;
    }
    g_d2dDCRT->SetTextAntialiasMode(D2D1_TEXT_ANTIALIAS_MODE_GRAYSCALE);
    if (FAILED(g_d2dDCRT->CreateSolidColorBrush(D2D1::ColorF(1.0f, 1.0f, 1.0f, 1.0f), &g_d2dBrush)) || !g_d2dBrush) {
        g_d2dDCRT->Release();
        g_d2dDCRT = NULL;
        return false;
    }
    return true;
}

static bool EnsureDWriteEngine() {
    if (g_d2dFactory && g_dwFactory) {
        return EnsureDWriteRenderTarget();
    }
    if (g_dwriteInitAttempted) return false;
    g_dwriteInitAttempted = true;

    typedef HRESULT (WINAPI *PFN_D2D1CreateFactory)(
        D2D1_FACTORY_TYPE, REFIID, const D2D1_FACTORY_OPTIONS*, void**);
    typedef HRESULT (WINAPI *PFN_DWriteCreateFactory)(
        DWRITE_FACTORY_TYPE, REFIID, IUnknown**);

    HMODULE hD2D = LoadLibraryW(L"d2d1.dll");
    HMODULE hDW  = LoadLibraryW(L"dwrite.dll");
    if (!hD2D || !hDW) return false;

    auto pD2D1CreateFactory = (PFN_D2D1CreateFactory)GetProcAddress(hD2D, "D2D1CreateFactory");
    auto pDWriteCreateFactory = (PFN_DWriteCreateFactory)GetProcAddress(hDW, "DWriteCreateFactory");
    if (!pD2D1CreateFactory || !pDWriteCreateFactory) return false;

    if (FAILED(pD2D1CreateFactory(D2D1_FACTORY_TYPE_SINGLE_THREADED,
                                  __uuidof(ID2D1Factory), NULL, (void**)&g_d2dFactory)) || !g_d2dFactory) {
        return false;
    }
    if (FAILED(pDWriteCreateFactory(DWRITE_FACTORY_TYPE_SHARED,
                                    __uuidof(IDWriteFactory), (IUnknown**)&g_dwFactory)) || !g_dwFactory) {
        g_d2dFactory->Release();
        g_d2dFactory = NULL;
        return false;
    }

    IDWriteFontCollection* coll = NULL;
    if (SUCCEEDED(g_dwFactory->GetSystemFontCollection(&coll, FALSE)) && coll) {
        auto HasFam = [&](const wchar_t* name) -> bool {
            UINT32 idx = 0;
            BOOL ex = FALSE;
            return SUCCEEDED(coll->FindFamilyName(name, &idx, &ex)) && ex;
        };
        if (HasFam(L"Segoe UI Variable Text")) {
            g_dwTextFamily = L"Segoe UI Variable Text";
        } else {
            g_dwTextFamily = L"Segoe UI";
        }
        if (HasFam(L"Segoe UI Variable Display")) {
            g_dwDisplayFamily = L"Segoe UI Variable Display";
        } else {
            g_dwDisplayFamily = g_dwTextFamily;
        }
        if (HasFam(L"Segoe Fluent Icons")) {
            g_dwIconFamily = L"Segoe Fluent Icons";
        } else {
            g_dwIconFamily = L"Segoe MDL2 Assets";
        }
        coll->Release();
    }

    return EnsureDWriteRenderTarget();
}

static void ShutdownDWriteEngine() {
    g_dwriteQueue.clear();
    g_dwriteClipStack.clear();
    for (auto& cf : g_dwFormatCache) {
        if (cf.format) cf.format->Release();
    }
    g_dwFormatCache.clear();
    if (g_d2dBrush) { g_d2dBrush->Release(); g_d2dBrush = NULL; }
    if (g_d2dDCRT) { g_d2dDCRT->Release(); g_d2dDCRT = NULL; }
    if (g_dwFactory) { g_dwFactory->Release(); g_dwFactory = NULL; }
    if (g_d2dFactory) { g_d2dFactory->Release(); g_d2dFactory = NULL; }
    g_dwriteInitAttempted = false;
}

static IDWriteTextFormat* GetDWriteTextFormat(int physPx100, bool bold, bool displayOptical,
                                              bool isIcon, DWRITE_TEXT_ALIGNMENT align, bool ellipsis) {
    if (!EnsureDWriteEngine()) return NULL;
    for (const auto& cf : g_dwFormatCache) {
        if (cf.physPx100 == physPx100 && cf.bold == bold && cf.displayOptical == displayOptical &&
            cf.isIcon == isIcon && cf.align == align && cf.ellipsis == ellipsis) {
            return cf.format;
        }
    }
    if (g_dwFormatCache.size() > 160) {
        for (auto& cf : g_dwFormatCache) {
            if (cf.format) cf.format->Release();
        }
        g_dwFormatCache.clear();
    }

    const wchar_t* fam = isIcon ? g_dwIconFamily.c_str()
                       : (displayOptical ? g_dwDisplayFamily.c_str() : g_dwTextFamily.c_str());
    DWRITE_FONT_WEIGHT weight = (!isIcon && bold) ? DWRITE_FONT_WEIGHT_SEMI_BOLD : DWRITE_FONT_WEIGHT_NORMAL;
    float fontSize = std::max(6.0f, (float)physPx100 / 100.0f);

    IDWriteTextFormat* tf = NULL;
    if (FAILED(g_dwFactory->CreateTextFormat(fam, NULL, weight, DWRITE_FONT_STYLE_NORMAL,
                                             DWRITE_FONT_STRETCH_NORMAL, fontSize, L"", &tf)) || !tf) {
        return NULL;
    }
    tf->SetWordWrapping(DWRITE_WORD_WRAPPING_NO_WRAP);
    tf->SetParagraphAlignment(isIcon ? DWRITE_PARAGRAPH_ALIGNMENT_NEAR : DWRITE_PARAGRAPH_ALIGNMENT_CENTER);
    tf->SetTextAlignment(align);

    if (ellipsis && !isIcon) {
        IDWriteInlineObject* ellipsisSign = NULL;
        if (SUCCEEDED(g_dwFactory->CreateEllipsisTrimmingSign(tf, &ellipsisSign)) && ellipsisSign) {
            DWRITE_TRIMMING trim = { DWRITE_TRIMMING_GRANULARITY_CHARACTER, 0, 0 };
            tf->SetTrimming(&trim, ellipsisSign);
            ellipsisSign->Release();
        }
    }

    g_dwFormatCache.push_back({ physPx100, bold, displayOptical, isIcon, align, ellipsis, tf });
    return tf;
}

static REAL MeasureDWriteTextWidth(const wchar_t* s, float logicalPx, bool bold, float scale) {
    if (!s || !*s) return 0.0f;
    float sc = std::max(0.60f, scale);
    int physPx100 = (int)lroundf(logicalPx * sc * 100.0f);
    IDWriteTextFormat* tf = GetDWriteTextFormat(physPx100, bold, logicalPx >= 18.0f,
                                                false, DWRITE_TEXT_ALIGNMENT_LEADING, false);
    if (!tf || !g_dwFactory) return 0.0f;

    IDWriteTextLayout* layout = NULL;
    HRESULT hr = g_dwFactory->CreateTextLayout(s, (UINT32)wcslen(s), tf, 16384.0f, 256.0f, &layout);
    if (FAILED(hr) || !layout) return 0.0f;

    DWRITE_TEXT_METRICS m = {};
    hr = layout->GetMetrics(&m);
    layout->Release();
    if (FAILED(hr)) return 0.0f;
    return (REAL)(m.widthIncludingTrailingWhitespace / sc);
}

static void PushDWriteClip(RectF logicalBox, float scale) {
    float sc = std::max(0.60f, scale);
    D2D1_RECT_F rc = D2D1::RectF(
        floorf(logicalBox.X * sc),
        floorf(logicalBox.Y * sc),
        ceilf((logicalBox.X + logicalBox.Width) * sc),
        ceilf((logicalBox.Y + logicalBox.Height) * sc)
    );
    if (!g_dwriteClipStack.empty()) {
        const D2D1_RECT_F& prev = g_dwriteClipStack.back();
        rc.left   = std::max(rc.left, prev.left);
        rc.top    = std::max(rc.top, prev.top);
        rc.right  = std::min(rc.right, prev.right);
        rc.bottom = std::min(rc.bottom, prev.bottom);
    }
    g_dwriteClipStack.push_back(rc);
}

static void PopDWriteClip() {
    if (!g_dwriteClipStack.empty()) {
        g_dwriteClipStack.pop_back();
    }
}

static bool QueueDWriteText(const wchar_t* s, RectF r, REAL logicalPx, bool bold, Color c,
                            StringAlignment al, float scale, bool ellipsis = true) {
    if (!s || !*s) return true;
    if (!EnsureDWriteEngine()) return false;

    float sc = std::max(0.60f, scale);
    D2D1_RECT_F physRect = D2D1::RectF(
        floorf(r.X * sc + 0.5f),
        floorf(r.Y * sc + 0.5f),
        floorf((r.X + r.Width) * sc + 0.5f),
        floorf((r.Y + r.Height) * sc + 0.5f)
    );
    if (physRect.right <= physRect.left || physRect.bottom <= physRect.top) return true;

    DWRITE_TEXT_ALIGNMENT dwAlign = DWRITE_TEXT_ALIGNMENT_LEADING;
    if (al == StringAlignmentCenter) dwAlign = DWRITE_TEXT_ALIGNMENT_CENTER;
    else if (al == StringAlignmentFar) dwAlign = DWRITE_TEXT_ALIGNMENT_TRAILING;

    DWriteQueuedText cmd;
    cmd.text = s;
    cmd.physRect = physRect;
    cmd.hasClip = !g_dwriteClipStack.empty();
    cmd.physClip = cmd.hasClip ? g_dwriteClipStack.back() : D2D1::RectF(0, 0, 0, 0);
    if (cmd.hasClip && (cmd.physClip.right <= cmd.physClip.left || cmd.physClip.bottom <= cmd.physClip.top)) {
        return true;
    }
    cmd.physPx100 = (int)lroundf(logicalPx * sc * 100.0f);
    cmd.bold = bold;
    cmd.displayOptical = (logicalPx >= 18.0f);
    cmd.align = dwAlign;
    cmd.ellipsis = ellipsis;
    cmd.color = D2D1::ColorF(c.GetR() / 255.0f, c.GetG() / 255.0f, c.GetB() / 255.0f, c.GetA() / 255.0f);
    g_dwriteQueue.push_back(std::move(cmd));
    return true;
}

static void FlushDWriteTextQueue(HDC hdc, int physW, int physH) {
    if (g_dwriteQueue.empty()) {
        g_dwriteClipStack.clear();
        return;
    }
    if (!hdc || physW <= 0 || physH <= 0 || !EnsureDWriteEngine()) {
        g_dwriteQueue.clear();
        g_dwriteClipStack.clear();
        return;
    }

    GdiFlush();
    RECT rcBind = { 0, 0, physW, physH };
    if (FAILED(g_d2dDCRT->BindDC(hdc, &rcBind))) {
        g_dwriteQueue.clear();
        g_dwriteClipStack.clear();
        return;
    }

    g_d2dDCRT->BeginDraw();
    g_d2dDCRT->SetTransform(D2D1::Matrix3x2F::Identity());
    g_d2dDCRT->SetTextAntialiasMode(D2D1_TEXT_ANTIALIAS_MODE_GRAYSCALE);

    const D2D1_DRAW_TEXT_OPTIONS textOpts =
        (D2D1_DRAW_TEXT_OPTIONS)(D2D1_DRAW_TEXT_OPTIONS_CLIP | 0x00000004 /*ENABLE_COLOR_FONT*/);

    for (const auto& cmd : g_dwriteQueue) {
        IDWriteTextFormat* tf = GetDWriteTextFormat(
            cmd.physPx100, cmd.bold, cmd.displayOptical, false, cmd.align, cmd.ellipsis);
        if (!tf) continue;
        if (cmd.hasClip) {
            g_d2dDCRT->PushAxisAlignedClip(cmd.physClip, D2D1_ANTIALIAS_MODE_ALIASED);
        }
        g_d2dBrush->SetColor(cmd.color);
        g_d2dDCRT->DrawText(cmd.text.c_str(), (UINT32)cmd.text.size(), tf,
                            cmd.physRect, g_d2dBrush, textOpts, DWRITE_MEASURING_MODE_NATURAL);
        if (cmd.hasClip) {
            g_d2dDCRT->PopAxisAlignedClip();
        }
    }

    HRESULT hr = g_d2dDCRT->EndDraw();
    if (hr == D2DERR_RECREATE_TARGET) {
        if (g_d2dBrush) { g_d2dBrush->Release(); g_d2dBrush = NULL; }
        if (g_d2dDCRT) { g_d2dDCRT->Release(); g_d2dDCRT = NULL; }
    }
    g_dwriteQueue.clear();
    g_dwriteClipStack.clear();
}

static void DrawCrispBitmap1To1(Graphics* g, Bitmap* bmp, REAL logCenterX, REAL logCenterY, float scale) {
    if (!g || !bmp) return;
    float sc = std::max(0.60f, scale);
    int w = (int)bmp->GetWidth();
    int h = (int)bmp->GetHeight();
    int physX = (int)floorf(logCenterX * sc - w * 0.5f + 0.5f);
    int physY = (int)floorf(logCenterY * sc - h * 0.5f + 0.5f);
    GraphicsState st = g->Save();
    g->ResetTransform();
    g->SetPixelOffsetMode(PixelOffsetModeNone);
    g->SetInterpolationMode(InterpolationModeNearestNeighbor);
    g->DrawImage(bmp, physX, physY, w, h);
    g->Restore(st);
}

static Font* GetBarFont() {
    static Font* s_barFont = NULL;
    if (!s_barFont) {
        FontFamily* pTextFamily = new FontFamily(L"Segoe UI Semibold");
        int textStyle = FontStyleRegular;
        if (!pTextFamily->IsAvailable()) {
            delete pTextFamily;
            pTextFamily = new FontFamily(L"Segoe UI");
            textStyle = FontStyleBold;
        }
        s_barFont = new Font(pTextFamily, 13.0f, textStyle, UnitPixel);
    }
    return s_barFont;
}

// ---------------------------------------------------------
// Main Per-Monitor Render Routine (Resolution & High-DPI Scaled)
// ---------------------------------------------------------
void DrawBar(MonitorBar* bar) {
    if (!bar || !bar->hwnd) return;
    int width = bar->rcMon.right - bar->rcMon.left;
    int height = bar->physTotalH;
    if (width <= 0 || height <= 0) return;

    const int physBarH = bar->physBarH;
    const int physCornerR = bar->physCornerR;
    const float scale = (bar->scale > 0.1f) ? bar->scale : 1.0f;
    const REAL logicalW = (REAL)width / scale;

    if (!bar->desktopEdgeCaptured ||
        (int)bar->desktopLeftEdge.size() != physCornerR ||
        (int)bar->desktopRightEdge.size() != physCornerR) {
        CaptureDesktopEdgePixels(bar);
    }

    if (!bar->barDC) bar->barDC = CreateCompatibleDC(NULL);
    if (!bar->barDC) return;

    if (bar->barW != width || bar->barH != height || !bar->barDib) {
        if (bar->barDib) {
            SelectObject(bar->barDC, bar->barOldBmp);
            DeleteObject(bar->barDib);
            bar->barDib = NULL;
            bar->barPixels = NULL;
        }
        BITMAPINFO bitmapInfo = {};
        bitmapInfo.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
        bitmapInfo.bmiHeader.biWidth = width;
        bitmapInfo.bmiHeader.biHeight = -height; // top-down DIB
        bitmapInfo.bmiHeader.biPlanes = 1;
        bitmapInfo.bmiHeader.biBitCount = 32;
        bitmapInfo.bmiHeader.biCompression = BI_RGB;
        bar->barDib = CreateDIBSection(NULL, &bitmapInfo, DIB_RGB_COLORS, &bar->barPixels, NULL, 0);
        if (!bar->barDib || !bar->barPixels) return;
        bar->barOldBmp = (HBITMAP)SelectObject(bar->barDC, bar->barDib);
        bar->barW = width;
        bar->barH = height;
    }

    memset(bar->barPixels, 0, (size_t)width * height * 4);
    g_dwriteQueue.clear();
    g_dwriteClipStack.clear();

    {
        Bitmap bitmap(width, height, width * 4, PixelFormat32bppPARGB, (BYTE*)bar->barPixels);
        bitmap.SetResolution(96.0f, 96.0f);
        Graphics g(&bitmap);
        g.SetSmoothingMode(SmoothingModeAntiAlias);
        g.SetPixelOffsetMode(PixelOffsetModeHighQuality);
        g.SetCompositingQuality(CompositingQualityHighSpeed);
        g.SetInterpolationMode(InterpolationModeBilinear);
        g.SetTextRenderingHint(TextRenderingHintAntiAliasGridFit);

        SolidBrush bgBrush(Color(g_backgroundOpacity,
            GetRValue(g_backgroundColor), GetGValue(g_backgroundColor), GetBValue(g_backgroundColor)));
        // Draw the bar and its lower corners in exact physical pixel coordinates so
        // the bar's bottom edge sits cleanly on row y = physBarH with zero sub-pixel seam.
        if (height > physBarH && width > 2 * physCornerR) {
            REAL r = (REAL)physCornerR;
            REAL bottom = (REAL)height;
            const REAL k = r * 0.55228475f;
            GraphicsPath barShape;
            barShape.StartFigure();
            barShape.AddLine(PointF(0.0f, 0.0f), PointF((REAL)width, 0.0f));
            barShape.AddLine(PointF((REAL)width, 0.0f),
                             PointF((REAL)width, bottom));
            barShape.AddBezier(PointF((REAL)width, bottom),
                               PointF((REAL)width, bottom - k),
                               PointF((REAL)width - r + k, (REAL)physBarH),
                               PointF((REAL)width - r, (REAL)physBarH));
            barShape.AddLine(PointF((REAL)width - r, (REAL)physBarH),
                             PointF(r, (REAL)physBarH));
            barShape.AddBezier(PointF(r, (REAL)physBarH),
                               PointF(r - k, (REAL)physBarH),
                               PointF(0.0f, bottom - k),
                               PointF(0.0f, bottom));
            barShape.AddLine(PointF(0.0f, bottom), PointF(0.0f, 0.0f));
            barShape.CloseFigure();
            g.FillPath(&bgBrush, &barShape);
        } else {
            g.FillRectangle(&bgBrush, 0, 0, width, physBarH);
        }

        // Scale all logical 28px bar content into native physical monitor pixels!
        g.ScaleTransform(scale, scale);

        SolidBrush whiteBrush(Color(255, 255, 255, 255));
        Font* pBarFont = GetBarFont();

        // ---------------------------------------------------------
        // 2. Left: GNOME Dynamic Workspace Dots (Windows Virtual Desktops)
        // ---------------------------------------------------------
        int vdCount = (int)g_vdCount;
        if (vdCount < 1) vdCount = 1;
        if (vdCount > 12) vdCount = 12;
        int vdActive = (int)g_vdActive;
        if (vdActive < 0) vdActive = 0;
        if (vdActive >= vdCount) vdActive = vdCount - 1;

        int displayCount = (vdCount >= 2) ? vdCount : 2;
        const REAL wsPadX = 10.0f;
        const REAL wsGap = 8.0f;
        struct WsSlot { REAL x; REAL w; bool active; bool isNew; };
        std::vector<WsSlot> wsSlots;
        wsSlots.reserve(displayCount);

        REAL curWsX = 6.0f + wsPadX;
        for (int i = 0; i < displayCount; ++i) {
            bool isAct = (vdCount >= 2) ? (i == vdActive) : (i == 0);
            bool isNew = (vdCount == 1 && i == 1);
            REAL w = isAct ? 24.0f : 6.5f; // Constant width so Spotify media pill never shifts on hover!
            wsSlots.push_back({ curWsX, w, isAct, isNew });
            curWsX += w + (i + 1 < displayCount ? wsGap : 0.0f);
        }
        REAL actPillW = (curWsX + wsPadX) - 6.0f;
        bar->actLeft = 6;
        bar->actRight = (int)ceilf(6.0f + actPillW);

        if (bar->animProgress > 0.01f) {
            BYTE alpha = (BYTE)(bar->animProgress * 255.0f);
            SolidBrush animHoverBrush(Color(alpha, 48, 48, 48));
            GraphicsPath actHoverPath;
            AddRoundedRect(actHoverPath, 6.0f, 3.0f, actPillW, 22.0f, 11.0f);
            g.FillPath(&animHoverBrush, &actHoverPath);
        }

        for (int i = 0; i < displayCount; ++i) {
            const WsSlot& s = wsSlots[i];
            if (s.active) {
                GraphicsPath activePill;
                AddRoundedRect(activePill, s.x, 10.5f, s.w, 7.0f, 3.5f);
                g.FillPath(&whiteBrush, &activePill);
            } else {
                BYTE dotGray = (BYTE)(135 + (int)(55.0f * bar->animProgress));
                SolidBrush dotBrush(Color(255, dotGray, dotGray, dotGray));
                const REAL dotSize = 6.0f;
                REAL dotCx = s.x + s.w * 0.5f;
                g.FillEllipse(&dotBrush, dotCx - dotSize * 0.5f, 14.0f - dotSize * 0.5f, dotSize, dotSize);
            }
        }

        // ---------------------------------------------------------
        // 3. Center: Sleek GNOME Date & Time Pill
        // ---------------------------------------------------------
        SYSTEMTIME st;
        GetLocalTime(&st);
        wchar_t dateBuf[32], timeBuf[32], fullClock[64];
        GetDateFormatEx(LOCALE_NAME_USER_DEFAULT, 0, &st, L"MMM d", dateBuf, 32, NULL);
        const wchar_t* timePattern = g_clock24Hour ? L"HH':'mm" : L"hh':'mm tt";
        GetTimeFormatEx(LOCALE_NAME_USER_DEFAULT, TIME_NOSECONDS, &st,
                        timePattern, timeBuf, 32);
        StringCchPrintfW(fullClock, 64, L"%s   %s", dateBuf, timeBuf);

        bool hasUnreadNotifs = false;
        if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
        hasUnreadNotifs = !g_notifications.empty() && !g_dndEnabled;
        if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);

        REAL clockTextW = MeasureDWriteTextWidth(fullClock, 13.0f, true, scale);
        if (clockTextW <= 0.1f) {
            RectF clockBounds;
            g.MeasureString(fullClock, -1, pBarFont, PointF(0, 0), &clockBounds);
            clockTextW = clockBounds.Width;
        }
        REAL extraNotifW = hasUnreadNotifs ? 11.0f : 0.0f;
        REAL clockPillW = clockTextW + 22.0f + extraNotifW;
        REAL clockPillX = (logicalW / 2.0f) - (clockPillW / 2.0f);
        bar->clockLeft = (int)clockPillX;
        bar->clockRight = (int)ceilf(clockPillX + clockPillW);

        bool calActiveHere = (g_calOpen && g_calMon == bar->hMon);
        if (calActiveHere || bar->bHoverClock) {
            SolidBrush clockPillBrush(calActiveHere ? Color(255, 64, 64, 64) : Color(255, 48, 48, 48));
            GraphicsPath clockPath;
            AddRoundedRect(clockPath, clockPillX, 3.0f, clockPillW, 22.0f, 11.0f);
            g.FillPath(&clockPillBrush, &clockPath);
        }

        RectF clockRect(-extraNotifW * 0.5f, 0.0f, logicalW, (REAL)BAR_HEIGHT);
        if (!QueueDWriteText(fullClock, clockRect, 13.0f, true, Color(255, 255, 255, 255),
                             StringAlignmentCenter, scale, false)) {
            StringFormat centerFormat;
            centerFormat.SetAlignment(StringAlignmentCenter);
            centerFormat.SetLineAlignment(StringAlignmentCenter);
            g.DrawString(fullClock, -1, pBarFont, clockRect, &centerFormat, &whiteBrush);
        }

        if (hasUnreadNotifs) {
            SolidBrush notifDotBrush(Color(255, GetRValue(g_accentColor),
                                           GetGValue(g_accentColor), GetBValue(g_accentColor)));
            REAL dotCx = (logicalW / 2.0f) + (clockTextW * 0.5f) - (extraNotifW * 0.5f) + 6.5f;
            g.FillEllipse(&notifDotBrush, dotCx - 3.0f, 14.0f - 3.0f, 6.0f, 6.0f);
        }

        // ---------------------------------------------------------
        // 3B. Left: Spotify Media Pill (transparent background, button hover only)
        // ---------------------------------------------------------
        bar->spPillRect = RectF(0, 0, 0, 0);
        bar->spPrevRect = RectF(0, 0, 0, 0);
        bar->spPlayRect = RectF(0, 0, 0, 0);
        bar->spNextRect = RectF(0, 0, 0, 0);

        if (g_spotifyActive && !g_spotifyTitle.empty()) {
            REAL spX = (REAL)bar->actRight + 8.0f;
            REAL spH = 22.0f;
            REAL spY = 3.0f;

            std::wstring dispText = g_spotifyTitle;
            if (!g_spotifyArtist.empty()) {
                dispText += L"  \x2022  ";
                dispText += g_spotifyArtist;
            }

            REAL rawTextW = MeasureDWriteTextWidth(dispText.c_str(), 13.0f, true, scale);
            if (rawTextW <= 0.1f) {
                RectF textBounds;
                g.MeasureString(dispText.c_str(), -1, pBarFont, PointF(0, 0), &textBounds);
                rawTextW = textBounds.Width;
            }

            REAL controlsW = 68.0f;
            REAL maxRight = clockPillX - 16.0f;
            REAL availableSpace = (maxRight - spX) - (29.0f + 8.0f + controlsW + 6.0f);
            if (availableSpace >= 36.0f) {
                REAL maxTextW = std::min<REAL>(500.0f, availableSpace);
                bool needEllipsis = (rawTextW > maxTextW + 0.5f);
                REAL textW = std::min<REAL>(rawTextW, maxTextW);
                REAL spW = 29.0f + ceilf(textW) + 8.0f + controlsW + 6.0f;

                bar->spPillRect = RectF(spX, spY, spW, spH);

                // Spotify Logo (authentic SVG vector path from Spotify_icon.svg)
                REAL logoX = spX + 6.0f;
                REAL logoD = 16.0f;
                REAL logoY = spY + (spH - logoD) / 2.0f;
                DrawSpotifySvgLogo(g, logoX, logoY, logoD);

                // Track title with exact clock baseline alignment
                REAL textX = logoX + logoD + 7.0f;
                RectF textRect(textX, 0.0f, needEllipsis ? ceilf(textW) : (ceilf(textW) + 4.0f), (REAL)BAR_HEIGHT);
                if (!QueueDWriteText(dispText.c_str(), textRect, 13.0f, true, Color(255, 255, 255, 255),
                                     StringAlignmentNear, scale, needEllipsis)) {
                    StringFormat textFmt;
                    textFmt.SetAlignment(StringAlignmentNear);
                    textFmt.SetLineAlignment(StringAlignmentCenter);
                    textFmt.SetTrimming(StringTrimmingEllipsisCharacter);
                    textFmt.SetFormatFlags(StringFormatFlagsNoWrap);
                    g.DrawString(dispText.c_str(), -1, pBarFont, textRect, &textFmt, &whiteBrush);
                }

                // Transport buttons: 20x20 circular targets, solid-filled vector icons
                REAL btnD = 20.0f;
                REAL btnY = spY + (spH - btnD) / 2.0f;
                REAL cy = 14.0f;
                REAL curBtnX = textX + ceilf(textW) + 8.0f;
                SolidBrush hovBrush(Color(255, 68, 68, 68));

                // Prev
                REAL cx1 = curBtnX + btnD / 2.0f;
                bar->spPrevRect = RectF(curBtnX, btnY, btnD, btnD);
                if (bar->spotifyHover == 2) {
                    g.FillEllipse(&hovBrush, cx1 - 10.0f, cy - 10.0f, 20.0f, 20.0f);
                }
                g.FillRectangle(&whiteBrush, cx1 - 4.5f, cy - 4.5f, 2.0f, 9.0f);
                PointF pPrev[3] = {
                    PointF(cx1 + 4.5f, cy - 4.5f),
                    PointF(cx1 + 4.5f, cy + 4.5f),
                    PointF(cx1 - 2.5f, cy)
                };
                g.FillPolygon(&whiteBrush, pPrev, 3);
                curBtnX += btnD + 4.0f;

                // Play/Pause
                REAL cx2 = curBtnX + btnD / 2.0f;
                bar->spPlayRect = RectF(curBtnX, btnY, btnD, btnD);
                if (bar->spotifyHover == 3) {
                    g.FillEllipse(&hovBrush, cx2 - 10.0f, cy - 10.0f, 20.0f, 20.0f);
                }
                if (g_spotifyPlaying) {
                    g.FillRectangle(&whiteBrush, cx2 - 3.5f, cy - 4.5f, 2.5f, 9.0f);
                    g.FillRectangle(&whiteBrush, cx2 + 1.0f, cy - 4.5f, 2.5f, 9.0f);
                } else {
                    PointF pPlay[3] = {
                        PointF(cx2 - 3.0f, cy - 5.0f),
                        PointF(cx2 - 3.0f, cy + 5.0f),
                        PointF(cx2 + 5.0f, cy)
                    };
                    g.FillPolygon(&whiteBrush, pPlay, 3);
                }
                curBtnX += btnD + 4.0f;

                // Next
                REAL cx3 = curBtnX + btnD / 2.0f;
                bar->spNextRect = RectF(curBtnX, btnY, btnD, btnD);
                if (bar->spotifyHover == 4) {
                    g.FillEllipse(&hovBrush, cx3 - 10.0f, cy - 10.0f, 20.0f, 20.0f);
                }
                PointF pNext[3] = {
                    PointF(cx3 - 4.5f, cy - 4.5f),
                    PointF(cx3 - 4.5f, cy + 4.5f),
                    PointF(cx3 + 2.5f, cy)
                };
                g.FillPolygon(&whiteBrush, pNext, 3);
                g.FillRectangle(&whiteBrush, cx3 + 2.5f, cy - 4.5f, 2.0f, 9.0f);
            }
        }

        // ---------------------------------------------------------
        // 4. Right: Larger, Spaced-Out GNOME Symbolic Icons
        // ---------------------------------------------------------
        REAL extraChargeW = g_batteryCharging ? 8.5f : 0.0f;
        REAL statusPillW = 92.0f + extraChargeW;
        REAL statusPillX = logicalW - statusPillW - 6.0f;
        REAL cy = BAR_HEIGHT / 2.0f;

        bar->statusLeft = (int)statusPillX;
        bar->statusRight = (int)(statusPillX + statusPillW - 4.0f);
        bool qsActiveHere = (g_qsOpen && g_qsMon == bar->hMon);
        if (qsActiveHere || bar->bHoverStatus) {
            SolidBrush statusPillBrush(qsActiveHere ? Color(255, 64, 64, 64) : Color(255, 48, 48, 48));
            GraphicsPath statusPath;
            AddRoundedRect(statusPath, statusPillX, 3.0f, statusPillW - 4.0f, 22.0f, 11.0f);
            g.FillPath(&statusPillBrush, &statusPath);
        }

        // A) Larger Solid Filled Wedge Wi-Fi Icon (4 Levels)
        DrawGnomeFilledWifi(g, statusPillX + 19.0f, cy + 6.5f, g_wifiConnected, g_wifiSignal);

        // B) Larger GNOME Speaker + Soundwaves Icon
        DrawGnomeSpeaker(g, statusPillX + 39.0f, cy, g_volumeMuted, g_volumePercent);

        // C) Larger GNOME Vertical Rounded Battery Icon
        DrawGnomeVerticalBattery(g, statusPillX + 68.0f, cy, g_batteryPercent, g_batteryCharging);
    }

    GdiFlush();

    // Match the corner extensions to the bar's appearance over this monitor's desktop
    // only when the user configured semi-transparency (< 100% opacity).
    if (g_backgroundOpacity < 250) {
        const int opacity = g_backgroundOpacity;
        const int stride = width * 4;
        for (int y = physBarH; y < height; ++y) {
            BYTE* row = (BYTE*)bar->barPixels + y * stride;
            for (int side = 0; side < 2; ++side) {
                int xStart = (side == 0) ? 0 : (width - physCornerR);
                if (xStart < 0) continue;
                for (int i = 0; i < physCornerR && (xStart + i) < width; ++i) {
                    int x = xStart + i;
                    BYTE* pixel = row + x * 4; // premultiplied BGRA
                    BYTE oldAlpha = pixel[3];
                    if (!oldAlpha) continue;
                    COLORREF desktop = (side == 0)
                        ? (i < (int)bar->desktopLeftEdge.size() ? bar->desktopLeftEdge[i] : g_backgroundColor)
                        : (i < (int)bar->desktopRightEdge.size() ? bar->desktopRightEdge[i] : g_backgroundColor);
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
        }
    }

    FlushDWriteTextQueue(bar->barDC, width, height);

    POINT destination = { bar->rcMon.left, bar->rcMon.top };
    POINT source = { 0, 0 };
    SIZE size = { width, height };
    BLENDFUNCTION blend = { AC_SRC_OVER, 0, 255, AC_SRC_ALPHA };
    UpdateLayeredWindow(bar->hwnd, NULL, &destination, &size, bar->barDC,
                        &source, 0, &blend, ULW_ALPHA);
}

// ---------------------------------------------------------
// Quick Settings popup (GNOME-style system menu)
// ---------------------------------------------------------
#define QS_W 360
#define QS_PAD 16
#define QS_GAP 12
#define QS_HANDLE 16.0f
#define TIMER_QS_ID 10
#define TIMER_QS_ANIM_ID 11
#define WM_QS_CLOSE (WM_APP + 21)
#define WM_QS_PSRESULT (WM_APP + 22)
#define WM_QS_BT_DONE (WM_APP + 23)
#define WM_QS_WIFI_DONE (WM_APP + 24)
#define WM_SPOTIFY_UPDATE (WM_APP + 35)

enum QsId {
    QS_NONE = 0, QS_TRAY, QS_SHOT, QS_SETTINGS, QS_LOCK, QS_POWER,
    QS_VOL_ICON, QS_VOL_SLIDER, QS_VOL_ARROW, QS_BRI_SLIDER,
    QS_WIFI, QS_WIFI_ARROW, QS_BT, QS_BT_ARROW, QS_DARK, QS_MIC, QS_PMODE, QS_ENERGY,
    QS_CAST, QS_PROJECT, QS_PROJECT_ARROW,
    QS_PWR_SLEEP, QS_PWR_RESTART, QS_PWR_SHUTDOWN, QS_PWR_LOCK, QS_PWR_LOGOUT,
    QS_SUB_SETTINGS,
    QS_WIFI_PWD_INPUT, QS_WIFI_PWD_TOGGLE_SHOW, QS_WIFI_PWD_CONNECT,
    QS_AUDIO_BASE = 100, QS_NET_BASE = 200, QS_BTDEV_BASE = 300, QS_PM_BASE = 400, QS_PROJ_BASE = 500, QS_TRAY_BASE = 600,
    QS_APP_VOL_BASE = 700, QS_APP_MUTE_BASE = 800
};

struct WifiNet {
    std::wstring ssid, profile, ssidHex;
    int quality;
    bool secured, connected, saved;
    DWORD authAlgo;
    DWORD cipherAlgo;
};
struct BtDev { std::wstring name, instanceId; BTH_ADDR address; bool connected; };
struct AudioDev { std::wstring id, name; bool isDefault; };
struct AppAudioSession {
    std::wstring key;
    std::wstring exePath;
    std::wstring name;
    std::vector<DWORD> pids;
    int volume;
    bool muted;
    bool active;
    HICON hIcon;
};
struct QsHit { RectF r; int id; };

int g_qsSub = 0;             // 0 none, 1 Wi-Fi, 2 Bluetooth, 3 audio output, 4 Power mode, 5 Project, 6 Power options, 7 Hidden Icons
int g_qsPrevSub = 0;
float g_qsSubAnim = 0.0f;    // 0.0f (closed) to 1.0f (fully open)
float g_qsOpenAnim = 1.0f;   // 0.0f (closed) to 1.0f (fully open slide/fade)
float g_arrowAnim[8] = { 0.0f }; // rotation progress per submenu (0.0 = closed, 1.0 = open)
int g_qsHover = 0, g_qsDown = 0, g_qsDrag = 0;
bool g_qsTracking = false;
int g_qsTick = 0;
std::vector<QsHit> g_qsHits;
std::vector<WifiNet> g_wifiNets;
std::vector<BtDev> g_btDevs;
std::vector<AudioDev> g_audioDevs;
std::vector<AppAudioSession> g_appAudioSessions;
GUID g_wlanGuid = {};
bool g_wlanHaveIf = false;
int g_wifiRadio = -2;        // -2 unknown, -1 absent, 0 off, 1 on
int g_btRadio = -2;
int g_brightness = -1;       // -1 unavailable
bool g_briBusy = false, g_briDirty = false;
bool g_darkStyle = false;
int g_micMuted = -1;         // -1 no microphone
volatile LONG g_workers = 0;
static volatile LONG g_statusStop = 0;

std::wstring g_connectingBtName;
ULONGLONG g_connectingBtStart = 0;

std::wstring g_connectingWifiSsid;
std::wstring g_wifiPwdSsid;
std::wstring g_wifiPwdInput;
bool g_wifiPwdShow = false;
bool g_wifiPwdFocused = false;

static std::wstring GetConnectingBtName() {
    std::wstring res;
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    res = g_connectingBtName;
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
    return res;
}

static void SetConnectingBtName(const std::wstring& name) {
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    g_connectingBtName = name;
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
}

static void ClearConnectingBtNameIf(const std::wstring& expected) {
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    if (g_connectingBtName == expected) g_connectingBtName.clear();
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
}

static std::wstring GetConnectingWifiSsid() {
    std::wstring res;
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    res = g_connectingWifiSsid;
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
    return res;
}

static void SetConnectingWifiSsid(const std::wstring& ssid) {
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    g_connectingWifiSsid = ssid;
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
}

static void ClearConnectingWifiSsidIf(const std::wstring& expected) {
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    if (g_connectingWifiSsid == expected) g_connectingWifiSsid.clear();
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
}

// ---- PowerShell helper (used for radios, brightness, Bluetooth devices) ----
static std::string QsBase64(const BYTE* d, size_t n) {
    static const char* t = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    std::string out;
    for (size_t i = 0; i < n; i += 3) {
        unsigned v = d[i] << 16;
        if (i + 1 < n) v |= d[i + 1] << 8;
        if (i + 2 < n) v |= d[i + 2];
        out += t[(v >> 18) & 63];
        out += t[(v >> 12) & 63];
        out += (i + 1 < n) ? t[(v >> 6) & 63] : '=';
        out += (i + 2 < n) ? t[v & 63] : '=';
    }
    return out;
}

static std::vector<BYTE> QsBase64Decode(const char* src, size_t len) {
    std::vector<BYTE> out;
    if (!src || len == 0) return out;
    out.reserve((len * 3) / 4);
    unsigned val = 0;
    int bits = -8;
    for (size_t i = 0; i < len; ++i) {
        unsigned char c = (unsigned char)src[i];
        int d = -1;
        if (c >= 'A' && c <= 'Z') d = c - 'A';
        else if (c >= 'a' && c <= 'z') d = c - 'a' + 26;
        else if (c >= '0' && c <= '9') d = c - '0' + 52;
        else if (c == '+') d = 62;
        else if (c == '/') d = 63;
        else if (c == '=') break;
        else continue;
        val = (val << 6) | (unsigned)d;
        bits += 6;
        if (bits >= 0) {
            out.push_back((BYTE)((val >> bits) & 0xFF));
            bits -= 8;
        }
    }
    return out;
}

static std::wstring RunPowerShell(const std::wstring& script, DWORD timeoutMs = 25000) {
    if (InterlockedCompareExchange(&g_statusStop, 0, 0)) return L"";
    std::wstring full = L"[Console]::OutputEncoding=[System.Text.Encoding]::UTF8;" + script;
    std::string b64 = QsBase64((const BYTE*)full.c_str(), full.size() * 2);
    std::wstring cmd = L"powershell.exe -NoProfile -NonInteractive -ExecutionPolicy Bypass -EncodedCommand ";
    cmd.append(b64.begin(), b64.end());

    SECURITY_ATTRIBUTES sa = { sizeof(sa), NULL, TRUE };
    HANDLE rd = NULL, wr = NULL;
    if (!CreatePipe(&rd, &wr, &sa, 0)) return L"";
    SetHandleInformation(rd, HANDLE_FLAG_INHERIT, 0);
    HANDLE nul = CreateFileW(L"NUL", GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE,
                             &sa, OPEN_EXISTING, 0, NULL);

    STARTUPINFOW si = { sizeof(si) };
    si.dwFlags = STARTF_USESTDHANDLES | STARTF_USESHOWWINDOW;
    si.wShowWindow = SW_HIDE;
    si.hStdOutput = wr;
    si.hStdError = wr;
    si.hStdInput = nul;
    PROCESS_INFORMATION pi = {};
    std::string raw;
    BOOL ok = CreateProcessW(NULL, &cmd[0], NULL, NULL, TRUE, CREATE_NO_WINDOW,
                             NULL, NULL, &si, &pi);
    CloseHandle(wr);
    if (nul && nul != INVALID_HANDLE_VALUE) CloseHandle(nul);
    if (ok) {
        DWORD start = GetTickCount();
        for (;;) {
            DWORD avail = 0;
            while (PeekNamedPipe(rd, NULL, 0, NULL, &avail, NULL) && avail) {
                char buf[4096];
                DWORD got = 0;
                if (!ReadFile(rd, buf, sizeof(buf), &got, NULL) || !got) break;
                raw.append(buf, got);
            }
            if (WaitForSingleObject(pi.hProcess, 50) == WAIT_OBJECT_0) {
                DWORD a2 = 0;
                while (PeekNamedPipe(rd, NULL, 0, NULL, &a2, NULL) && a2) {
                    char buf[4096];
                    DWORD got = 0;
                    if (!ReadFile(rd, buf, sizeof(buf), &got, NULL) || !got) break;
                    raw.append(buf, got);
                }
                break;
            }
            if (InterlockedCompareExchange(&g_statusStop, 0, 0) ||
                (GetTickCount() - start > timeoutMs)) {
                TerminateProcess(pi.hProcess, 1);
                break;
            }
        }
        CloseHandle(pi.hProcess);
        CloseHandle(pi.hThread);
    }
    CloseHandle(rd);

    if (raw.size() >= 3 && (BYTE)raw[0] == 0xEF && (BYTE)raw[1] == 0xBB && (BYTE)raw[2] == 0xBF)
        raw.erase(0, 3);
    if (raw.empty()) return L"";
    int wl = MultiByteToWideChar(CP_UTF8, 0, raw.c_str(), (int)raw.size(), NULL, 0);
    std::wstring out(wl, L'\0');
    MultiByteToWideChar(CP_UTF8, 0, raw.c_str(), (int)raw.size(), &out[0], wl);
    out.erase(std::remove(out.begin(), out.end(), L'\r'), out.end());
    return out;
}

static bool WmiBrightness(int setValue, int* out);

// wmiValue: -2 = plain PowerShell job; -1 = read brightness; >= 0 = set brightness.
// Brightness jobs go through WMI directly and only fall back to PowerShell on failure.
struct PsJob { int kind; std::wstring script; int wmiValue; };

static DWORD WINAPI PsThread(LPVOID p) {
    PsJob* job = (PsJob*)p;
    std::wstring* out = NULL;
    if (job->wmiValue > -2) {
        int val = -1;
        if (WmiBrightness(job->wmiValue, &val)) {
            out = new std::wstring(job->wmiValue < 0 && val >= 0 ? L"B|" + std::to_wstring(val) : L"");
        } else if (job->script.empty()) {
            out = new std::wstring(L"");
        }
    }
    if (!out) out = new std::wstring(job->script.empty() ? L"" : RunPowerShell(job->script));
    if (!g_hQsWnd || !PostMessageW(g_hQsWnd, WM_QS_PSRESULT, (WPARAM)job->kind, (LPARAM)out)) {
        delete out;
    }
    delete job;
    InterlockedDecrement(&g_workers);
    return 0;
}

static bool StartPs(int kind, const std::wstring& script, int wmiValue = -2) {
    PsJob* job = new PsJob{ kind, script, wmiValue };
    InterlockedIncrement(&g_workers);
    HANDLE h = CreateThread(NULL, 0, PsThread, job, 0, NULL);
    if (!h) {
        InterlockedDecrement(&g_workers);
        delete job;
        return false;
    }
    CloseHandle(h);
    return true;
}

static const wchar_t* kRadioPrelude = LR"PS(
$ErrorActionPreference='SilentlyContinue'
Add-Type -AssemblyName System.Runtime.WindowsRuntime
$at=([System.WindowsRuntimeSystemExtensions].GetMethods()|?{$_.Name -eq 'AsTask' -and $_.GetParameters().Count -eq 1 -and $_.GetParameters()[0].ParameterType.Name -eq 'IAsyncOperation`1'})[0]
function Aw($o,$r){$m=$at.MakeGenericMethod($r);$n=$m.Invoke($null,@($o));[void]$n.Wait(-1);$n.Result}
[void][Windows.Devices.Radios.Radio,Windows.System.Devices,ContentType=WindowsRuntime]
[void][Windows.Devices.Radios.RadioAccessStatus,Windows.System.Devices,ContentType=WindowsRuntime]
[void](Aw ([Windows.Devices.Radios.Radio]::RequestAccessAsync()) ([Windows.Devices.Radios.RadioAccessStatus]))
function GetR{Aw ([Windows.Devices.Radios.Radio]::GetRadiosAsync()) ([System.Collections.Generic.IReadOnlyList[Windows.Devices.Radios.Radio]])}
)PS";

static std::wstring RadioScript(const wchar_t* kind, bool on) {
    std::wstring s = kRadioPrelude;
    if (kind && *kind) {
        s += L"\nforeach($r in (GetR)){ if($r.Kind -eq '";
        s += kind;
        s += L"'){ [void](Aw ($r.SetStateAsync('";
        s += on ? L"On" : L"Off";
        s += L"')) ([Windows.Devices.Radios.RadioAccessStatus])) } }";
    }
    s += L"\n'OK'\nforeach($r in (GetR)){ 'R|'+$r.Kind+'|'+$r.State }\n";
    return s;
}

static const wchar_t* kBrightnessGetScript = LR"PS(
$ErrorActionPreference='SilentlyContinue'
$b=(Get-CimInstance -Namespace root/WMI -ClassName WmiMonitorBrightness | Select-Object -First 1).CurrentBrightness
if($b -ne $null){ 'B|'+$b }
)PS";

static const wchar_t* kBtDevicesScript = LR"PS(
$ErrorActionPreference='SilentlyContinue'
Get-PnpDevice -Class Bluetooth | Where-Object { $_.FriendlyName -and ($_.InstanceId -like 'BTHENUM\DEV_*' -or $_.InstanceId -like 'BTHLE\DEV_*') } | ForEach-Object {
  $c=(Get-PnpDeviceProperty -InstanceId $_.InstanceId -KeyName '{83DA6326-97A6-4088-9453-A1923F573B29} 15').Data
  'D|'+$_.FriendlyName+'|'+$c+'|'+$_.InstanceId
}
)PS";

static const GUID kAudioSinkGuid = { 0x0000110B, 0x0000, 0x1000, { 0x80, 0x00, 0x00, 0x80, 0x5F, 0x9B, 0x34, 0xFB } };
static const GUID kHandsfreeGuid = { 0x0000111E, 0x0000, 0x1000, { 0x80, 0x00, 0x00, 0x80, 0x5F, 0x9B, 0x34, 0xFB } };

typedef DWORD (WINAPI *PFN_BluetoothDisconnectDevice)(HANDLE, const BLUETOOTH_ADDRESS*);
typedef DWORD (WINAPI *PFN_BluetoothSetServiceState)(HANDLE, const BLUETOOTH_DEVICE_INFO*, const GUID*, DWORD);
typedef HBLUETOOTH_DEVICE_FIND (WINAPI *PFN_BluetoothFindFirstDevice)(const BLUETOOTH_DEVICE_SEARCH_PARAMS*, BLUETOOTH_DEVICE_INFO*);
typedef BOOL (WINAPI *PFN_BluetoothFindNextDevice)(HBLUETOOTH_DEVICE_FIND, BLUETOOTH_DEVICE_INFO*);
typedef BOOL (WINAPI *PFN_BluetoothFindDeviceClose)(HBLUETOOTH_DEVICE_FIND);
typedef HBLUETOOTH_RADIO_FIND (WINAPI *PFN_BluetoothFindFirstRadio)(const BLUETOOTH_FIND_RADIO_PARAMS*, HANDLE*);
typedef BOOL (WINAPI *PFN_BluetoothFindRadioClose)(HBLUETOOTH_RADIO_FIND);

static HMODULE GetBthProps() {
    static HMODULE hDll = LoadLibraryW(L"bthprops.cpl");
    return hDll;
}

static HANDLE GetDefaultBluetoothRadioHandle(HBLUETOOTH_RADIO_FIND* phFind) {
    HMODULE hDll = GetBthProps();
    if (!hDll) return NULL;
    static PFN_BluetoothFindFirstRadio pFirst = (PFN_BluetoothFindFirstRadio)GetProcAddress(hDll, "BluetoothFindFirstRadio");
    if (!pFirst) return NULL;
    BLUETOOTH_FIND_RADIO_PARAMS p = { sizeof(p) };
    HANDLE hRadio = NULL;
    HBLUETOOTH_RADIO_FIND hFind = pFirst(&p, &hRadio);
    if (phFind) {
        *phFind = hFind;
    } else if (hFind) {
        static PFN_BluetoothFindRadioClose pClose = (PFN_BluetoothFindRadioClose)GetProcAddress(hDll, "BluetoothFindRadioClose");
        if (pClose) pClose(hFind);
    }
    return hRadio;
}

static BTH_ADDR ParseMacFromDevId(const std::wstring& id) {
    size_t pos = id.find(L"DEV_");
    if (pos != std::wstring::npos && pos + 4 + 12 <= id.size()) {
        std::wstring hexStr = id.substr(pos + 4, 12);
        return (BTH_ADDR)_wcstoui64(hexStr.c_str(), NULL, 16);
    }
    return 0;
}

static int GetBluetoothRadioFast() {
    HBLUETOOTH_RADIO_FIND hFind = NULL;
    HANDLE hRadio = GetDefaultBluetoothRadioHandle(&hFind);
    if (hRadio) {
        CloseHandle(hRadio);
        HMODULE hDll = GetBthProps();
        static PFN_BluetoothFindRadioClose pClose = hDll ? (PFN_BluetoothFindRadioClose)GetProcAddress(hDll, "BluetoothFindRadioClose") : NULL;
        if (hFind && pClose) pClose(hFind);
        return 1;
    }
    DWORD err = GetLastError();
    if (err == ERROR_NO_MORE_ITEMS) return 0;
    return -2;
}

static void RefreshBluetoothDevicesNative() {
    HMODULE hDll = GetBthProps();
    if (!hDll) return;
    static PFN_BluetoothFindFirstDevice pFirst = (PFN_BluetoothFindFirstDevice)GetProcAddress(hDll, "BluetoothFindFirstDevice");
    static PFN_BluetoothFindNextDevice pNext = (PFN_BluetoothFindNextDevice)GetProcAddress(hDll, "BluetoothFindNextDevice");
    static PFN_BluetoothFindDeviceClose pClose = (PFN_BluetoothFindDeviceClose)GetProcAddress(hDll, "BluetoothFindDeviceClose");
    static PFN_BluetoothFindRadioClose pCloseRadio = (PFN_BluetoothFindRadioClose)GetProcAddress(hDll, "BluetoothFindRadioClose");
    if (!pFirst || !pNext || !pClose) return;

    HBLUETOOTH_RADIO_FIND hFindRadio = NULL;
    HANDLE hRadio = GetDefaultBluetoothRadioHandle(&hFindRadio);
    if (!hRadio) return;

    BLUETOOTH_DEVICE_SEARCH_PARAMS sp = { sizeof(sp) };
    sp.fReturnAuthenticated = TRUE;
    sp.fReturnRemembered = TRUE;
    sp.fReturnConnected = TRUE;
    sp.fReturnUnknown = TRUE;
    sp.hRadio = hRadio;

    BLUETOOTH_DEVICE_INFO di = { sizeof(di) };
    HBLUETOOTH_DEVICE_FIND hFind = pFirst(&sp, &di);
    std::vector<BtDev> devs;
    if (hFind) {
        do {
            if (di.szName[0]) {
                devs.push_back({ di.szName, L"", di.Address.ullLong, (bool)di.fConnected });
            }
        } while (pNext(hFind, &di));
        pClose(hFind);
    }
    CloseHandle(hRadio);
    if (hFindRadio && pCloseRadio) pCloseRadio(hFindRadio);

    if (!devs.empty()) {
        if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
        for (const auto& nd : devs) {
            bool found = false;
            for (auto& ed : g_btDevs) {
                if ((nd.address != 0 && ed.address == nd.address) || ed.name == nd.name) {
                    ed.connected = nd.connected;
                    if (ed.address == 0) ed.address = nd.address;
                    found = true;
                    break;
                }
            }
            if (!found) {
                g_btDevs.push_back(nd);
            }
        }
        if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
    }
}

#ifndef IOCTL_BTH_DISCONNECT_DEVICE
#define IOCTL_BTH_DISCONNECT_DEVICE 0x41000C
#endif

static bool DisconnectBluetoothDeviceNative(const BtDev& targetDev) {
    HMODULE hDll = GetBthProps();
    if (!hDll) return false;
    static PFN_BluetoothDisconnectDevice pDisc = (PFN_BluetoothDisconnectDevice)GetProcAddress(hDll, "BluetoothDisconnectDevice");
    static PFN_BluetoothFindFirstDevice pFirst = (PFN_BluetoothFindFirstDevice)GetProcAddress(hDll, "BluetoothFindFirstDevice");
    static PFN_BluetoothFindNextDevice pNext = (PFN_BluetoothFindNextDevice)GetProcAddress(hDll, "BluetoothFindNextDevice");
    static PFN_BluetoothFindDeviceClose pClose = (PFN_BluetoothFindDeviceClose)GetProcAddress(hDll, "BluetoothFindDeviceClose");
    static PFN_BluetoothFindRadioClose pCloseRadio = (PFN_BluetoothFindRadioClose)GetProcAddress(hDll, "BluetoothFindRadioClose");

    HBLUETOOTH_RADIO_FIND hFindRadio = NULL;
    HANDLE hRadio = GetDefaultBluetoothRadioHandle(&hFindRadio);
    if (!hRadio) return false;

    bool ok = false;
    BTH_ADDR targetAddr = targetDev.address;
    if (targetAddr == 0 && !targetDev.instanceId.empty()) {
        targetAddr = ParseMacFromDevId(targetDev.instanceId);
    }

    if (targetAddr == 0 && pFirst && pNext && pClose) {
        BLUETOOTH_DEVICE_SEARCH_PARAMS sp = { sizeof(sp) };
        sp.fReturnAuthenticated = TRUE;
        sp.fReturnRemembered = TRUE;
        sp.fReturnConnected = TRUE;
        sp.fReturnUnknown = TRUE;
        sp.hRadio = hRadio;

        BLUETOOTH_DEVICE_INFO di = { sizeof(di) };
        HBLUETOOTH_DEVICE_FIND hFind = pFirst(&sp, &di);
        if (hFind) {
            do {
                if (wcscmp(di.szName, targetDev.name.c_str()) == 0) {
                    targetAddr = di.Address.ullLong;
                    break;
                }
            } while (pNext(hFind, &di));
            pClose(hFind);
        }
    }

    if (targetAddr != 0) {
        BLUETOOTH_ADDRESS addr;
        addr.ullLong = targetAddr;
        if (pDisc && pDisc(hRadio, &addr) == ERROR_SUCCESS) {
            ok = true;
        }
        DWORD bytesRet = 0;
        BTH_ADDR rawAddr = targetAddr;
        if (DeviceIoControl(hRadio, IOCTL_BTH_DISCONNECT_DEVICE, &rawAddr, sizeof(rawAddr), NULL, 0, &bytesRet, NULL)) {
            ok = true;
        }
    }

    CloseHandle(hRadio);
    if (hFindRadio && pCloseRadio) pCloseRadio(hFindRadio);
    return ok;
}

static bool ConnectBluetoothDeviceNative(const BtDev& targetDev) {
    HMODULE hDll = GetBthProps();
    if (!hDll) return false;
    static PFN_BluetoothSetServiceState pSet = (PFN_BluetoothSetServiceState)GetProcAddress(hDll, "BluetoothSetServiceState");
    static PFN_BluetoothFindFirstDevice pFirst = (PFN_BluetoothFindFirstDevice)GetProcAddress(hDll, "BluetoothFindFirstDevice");
    static PFN_BluetoothFindNextDevice pNext = (PFN_BluetoothFindNextDevice)GetProcAddress(hDll, "BluetoothFindNextDevice");
    static PFN_BluetoothFindDeviceClose pClose = (PFN_BluetoothFindDeviceClose)GetProcAddress(hDll, "BluetoothFindDeviceClose");
    static PFN_BluetoothFindRadioClose pCloseRadio = (PFN_BluetoothFindRadioClose)GetProcAddress(hDll, "BluetoothFindRadioClose");
    if (!pSet || !pFirst || !pNext || !pClose) return false;

    HBLUETOOTH_RADIO_FIND hFindRadio = NULL;
    HANDLE hRadio = GetDefaultBluetoothRadioHandle(&hFindRadio);
    if (!hRadio) return false;

    BLUETOOTH_DEVICE_SEARCH_PARAMS sp = { sizeof(sp) };
    sp.fReturnAuthenticated = TRUE;
    sp.fReturnRemembered = TRUE;
    sp.fReturnConnected = TRUE;
    sp.fReturnUnknown = TRUE;
    sp.hRadio = hRadio;

    BTH_ADDR targetAddr = targetDev.address;
    if (targetAddr == 0 && !targetDev.instanceId.empty()) {
        targetAddr = ParseMacFromDevId(targetDev.instanceId);
    }

    BLUETOOTH_DEVICE_INFO di = { sizeof(di) };
    HBLUETOOTH_DEVICE_FIND hFind = pFirst(&sp, &di);
    bool ok = false;
    if (hFind) {
        do {
            bool match = (targetAddr != 0 && di.Address.ullLong == targetAddr) ||
                         (wcscmp(di.szName, targetDev.name.c_str()) == 0);
            if (match) {
                // Ensure audio sink and handsfree services are enabled without disabling them
                DWORD err1 = pSet(hRadio, &di, &kAudioSinkGuid, 1);
                DWORD err2 = pSet(hRadio, &di, &kHandsfreeGuid, 1);
                ok = (err1 == ERROR_SUCCESS || err2 == ERROR_SUCCESS);
                break;
            }
        } while (pNext(hFind, &di));
        pClose(hFind);
    }

    CloseHandle(hRadio);
    if (hFindRadio && pCloseRadio) pCloseRadio(hFindRadio);
    return ok;
}

static void ToggleBluetoothDeviceConnection(const BtDev& targetDev) {
    if (targetDev.connected) {
        DisconnectBluetoothDeviceNative(targetDev);
    } else {
        ConnectBluetoothDeviceNative(targetDev);
    }
}

static const wchar_t* kBtConnectPrelude = LR"PS(
$ErrorActionPreference='SilentlyContinue'
Add-Type -AssemblyName System.Runtime.WindowsRuntime
$at=([System.WindowsRuntimeSystemExtensions].GetMethods()|?{$_.Name -eq 'AsTask' -and $_.GetParameters().Count -eq 1 -and $_.GetParameters()[0].ParameterType.Name -eq 'IAsyncOperation`1'})[0]
function Aw($o,$t){$m=$at.MakeGenericMethod($t);$n=$m.Invoke($null,@($o));[void]$n.Wait(-1);$n.Result}
[void][Windows.Devices.Bluetooth.BluetoothDevice,Windows.Devices.Bluetooth,ContentType=WindowsRuntime]
[void][Windows.Devices.Bluetooth.BluetoothLEDevice,Windows.Devices.Bluetooth,ContentType=WindowsRuntime]
[void][Windows.Devices.Enumeration.DeviceInformation,Windows.Devices.Enumeration,ContentType=WindowsRuntime]
)PS";

static std::wstring BtConnectScript(const std::wstring& targetName, bool isLe) {
    std::wstring s = kBtConnectPrelude;
    if (isLe) {
        s += L"$selLE=[Windows.Devices.Bluetooth.BluetoothLEDevice]::GetDeviceSelectorFromPairingState($true)\n";
        s += L"$devsLE=Aw ([Windows.Devices.Enumeration.DeviceInformation]::FindAllAsync($selLE)) ([Windows.Devices.Enumeration.DeviceInformationCollection])\n";
        s += L"$mLE=$devsLE|?{$_.Name -like '*" + targetName + L"*' -or $_.Id -like '*" + targetName + L"*'}|Select-Object -First 1\n";
        s += L"if ($mLE) {\n";
        s += L"  $le=Aw ([Windows.Devices.Bluetooth.BluetoothLEDevice]::FromIdAsync($mLE.Id)) ([Windows.Devices.Bluetooth.BluetoothLEDevice])\n";
        s += L"  if ($le) {\n";
        s += L"    try { [void](Aw ($le.GetGattServicesAsync([Windows.Devices.Bluetooth.BluetoothCacheMode]::Uncached)) ([Windows.Devices.Bluetooth.GenericAttributeProfile.GattDeviceServicesResult])) } catch {}\n";
        s += L"    $le.Dispose()\n";
        s += L"  }\n";
        s += L"}\n";
    } else {
        s += L"$sel=[Windows.Devices.Bluetooth.BluetoothDevice]::GetDeviceSelectorFromPairingState($true)\n";
        s += L"$devs=Aw ([Windows.Devices.Enumeration.DeviceInformation]::FindAllAsync($sel)) ([Windows.Devices.Enumeration.DeviceInformationCollection])\n";
        s += L"$m=$devs|?{$_.Name -like '*" + targetName + L"*' -or $_.Id -like '*" + targetName + L"*'}|Select-Object -First 1\n";
        s += L"if ($m) {\n";
        s += L"  try { [void](Aw ($m.Pairing.PairAsync()) ([Windows.Devices.Enumeration.DevicePairingResult])) } catch {}\n";
        s += L"  $d=Aw ([Windows.Devices.Bluetooth.BluetoothDevice]::FromIdAsync($m.Id)) ([Windows.Devices.Bluetooth.BluetoothDevice])\n";
        s += L"  if ($d) {\n";
        s += L"    try { [void](Aw ($d.GetRfcommServicesAsync([Windows.Devices.Bluetooth.BluetoothCacheMode]::Uncached)) ([Windows.Devices.Bluetooth.Rfcomm.RfcommDeviceServicesResult])) } catch {}\n";
        s += L"    $d.Dispose()\n";
        s += L"  }\n";
        s += L"}\n";
    }
    return s;
}

static DWORD WINAPI BtConnectWorkerThread(LPVOID p) {
    BtDev devCopy = *(BtDev*)p;
    delete (BtDev*)p;

    // 1. Immediately trigger native connection
    if (!InterlockedCompareExchange(&g_statusStop, 0, 0)) {
        ConnectBluetoothDeviceNative(devCopy);
    }

    // 2. Fast-poll for connection confirmation: check every 100ms for up to 800ms
    bool connected = false;
    for (int k = 0; k < 8 && !InterlockedCompareExchange(&g_statusStop, 0, 0); ++k) {
        Sleep(100);
        if (InterlockedCompareExchange(&g_statusStop, 0, 0)) break;
        RefreshBluetoothDevicesNative();
        if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
        for (auto& d : g_btDevs) {
            bool match = (devCopy.address != 0 && d.address == devCopy.address) ||
                         (!devCopy.instanceId.empty() && d.instanceId == devCopy.instanceId) ||
                         (d.name == devCopy.name);
            if (match && d.connected) {
                connected = true;
                break;
            }
        }
        if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
        if (connected) break;
    }

    // 3. Only fall back to PowerShell if native connection didn't connect within 800ms (e.g. BLE mouse / peripheral)
    if (!connected && !InterlockedCompareExchange(&g_statusStop, 0, 0)) {
        bool isLe = (!devCopy.instanceId.empty() && devCopy.instanceId.find(L"BTHLE") != std::wstring::npos);
        RunPowerShell(BtConnectScript(devCopy.name, isLe), 4000);

        for (int k = 0; k < 12 && !InterlockedCompareExchange(&g_statusStop, 0, 0); ++k) {
            Sleep(150);
            if (InterlockedCompareExchange(&g_statusStop, 0, 0)) break;
            RefreshBluetoothDevicesNative();
            if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
            for (auto& d : g_btDevs) {
                bool match = (devCopy.address != 0 && d.address == devCopy.address) ||
                             (!devCopy.instanceId.empty() && d.instanceId == devCopy.instanceId) ||
                             (d.name == devCopy.name);
                if (match && d.connected) {
                    connected = true;
                    break;
                }
            }
            if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
            if (connected) break;
        }
    }

    ClearConnectingBtNameIf(devCopy.name);
    if (!InterlockedCompareExchange(&g_statusStop, 0, 0) && g_hQsWnd) {
        PostMessageW(g_hQsWnd, WM_QS_BT_DONE, 0, 0);
    }
    InterlockedDecrement(&g_workers);
    return 0;
}

static DWORD WINAPI BtDisconnectWorkerThread(LPVOID p) {
    BtDev devCopy = *(BtDev*)p;
    delete (BtDev*)p;

    if (!InterlockedCompareExchange(&g_statusStop, 0, 0)) {
        DisconnectBluetoothDeviceNative(devCopy);
    }

    for (int k = 0; k < 15 && !InterlockedCompareExchange(&g_statusStop, 0, 0); ++k) {
        Sleep(100);
        if (InterlockedCompareExchange(&g_statusStop, 0, 0)) break;
        RefreshBluetoothDevicesNative();
        bool stillConnected = false;
        if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
        for (auto& d : g_btDevs) {
            bool match = (devCopy.address != 0 && d.address == devCopy.address) ||
                         (!devCopy.instanceId.empty() && d.instanceId == devCopy.instanceId) ||
                         (d.name == devCopy.name);
            if (match && d.connected) {
                stillConnected = true;
                break;
            }
        }
        if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
        if (!stillConnected) break;
    }
    ClearConnectingBtNameIf(devCopy.name);
    if (!InterlockedCompareExchange(&g_statusStop, 0, 0) && g_hQsWnd) {
        PostMessageW(g_hQsWnd, WM_QS_BT_DONE, 0, 0);
    }
    InterlockedDecrement(&g_workers);
    return 0;
}

struct SpotifyUpdateData {
    std::wstring status;
    std::wstring title;
    std::wstring artist;
};

static HANDLE g_hSpotifyProcess = NULL;
static HANDLE g_hSpotifyThread = NULL;
static HANDLE g_hHelperCmdWrite = NULL;

struct DismissedNotifTombstone {
    UINT32 id;
    ULONGLONG expireTick;
};
static std::vector<DismissedNotifTombstone> g_dismissedNotifs;
static ULONGLONG g_clearAllExpireTick = 0;

static void CalRedraw();

static void StopSpotifyMonitor() {
    HANDLE hProc = NULL;
    HANDLE hCmd = NULL;
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    hCmd = g_hHelperCmdWrite;
    g_hHelperCmdWrite = NULL;
    hProc = g_hSpotifyProcess;
    g_hSpotifyProcess = NULL;
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
    if (hCmd) {
        CloseHandle(hCmd);
    }
    if (hProc) {
        TerminateProcess(hProc, 0);
        CloseHandle(hProc);
    }
}

static bool SendHelperCommand(const std::string& cmd) {
    HANDLE hDup = NULL;
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    if (g_hHelperCmdWrite) {
        DuplicateHandle(GetCurrentProcess(), g_hHelperCmdWrite,
                        GetCurrentProcess(), &hDup, 0, FALSE, DUPLICATE_SAME_ACCESS);
    }
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
    if (!hDup) return false;

    std::string line = cmd + "\n";
    DWORD written = 0;
    BOOL ok = WriteFile(hDup, line.data(), (DWORD)line.size(), &written, NULL);
    CloseHandle(hDup);
    return ok && written == (DWORD)line.size();
}

struct BestSpotifyWndCtx {
    HWND bestHwnd = NULL;
    int bestScore = -1;
};

static BOOL CALLBACK FindBestSpotifyWndEnumProc(HWND hwnd, LPARAM lParam) {
    if (GetWindow(hwnd, GW_OWNER) != NULL) return TRUE;
    DWORD pid = 0;
    GetWindowThreadProcessId(hwnd, &pid);
    if (!pid) return TRUE;

    HANDLE hProc = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
    if (!hProc) return TRUE;
    wchar_t exePath[MAX_PATH] = {};
    DWORD cch = MAX_PATH;
    bool isSpotify = false;
    if (QueryFullProcessImageNameW(hProc, 0, exePath, &cch) && exePath[0]) {
        const wchar_t* base = wcsrchr(exePath, L'\\');
        base = base ? (base + 1) : exePath;
        if (_wcsicmp(base, L"Spotify.exe") == 0) {
            isSpotify = true;
        }
    }
    CloseHandle(hProc);
    if (!isSpotify) return TRUE;

    wchar_t cls[64] = {};
    GetClassNameW(hwnd, cls, ARRAYSIZE(cls));
    LONG_PTR style = GetWindowLongPtrW(hwnd, GWL_STYLE);
    int score = 0;
    if (wcsncmp(cls, L"Chrome_WidgetWin_", 17) == 0) score += 100;
    if (style & WS_SYSMENU) score += 50;
    if (GetWindowTextLengthW(hwnd) > 0) score += 25;
    if (IsWindowVisible(hwnd)) score += 15;
    RECT rc = {};
    if (GetWindowRect(hwnd, &rc) && (rc.right - rc.left) > 100 && (rc.bottom - rc.top) > 100) {
        score += 10;
    }

    auto* ctx = reinterpret_cast<BestSpotifyWndCtx*>(lParam);
    if (score > ctx->bestScore) {
        ctx->bestScore = score;
        ctx->bestHwnd = hwnd;
    }
    return TRUE;
}

static void SendSpotifyWindowAppCommand(int action) {
    // action: 0 = play/pause, >0 = next, <0 = prev
    const WORD appCmd = (action == 0) ? 14 /*APPCOMMAND_MEDIA_PLAY_PAUSE*/
                      : (action > 0)  ? 11 /*APPCOMMAND_MEDIA_NEXTTRACK*/
                                      : 12 /*APPCOMMAND_MEDIA_PREVIOUSTRACK*/;
    BestSpotifyWndCtx ctx;
    EnumWindows(FindBestSpotifyWndEnumProc, reinterpret_cast<LPARAM>(&ctx));
    if (ctx.bestHwnd) {
        SendNotifyMessageW(ctx.bestHwnd, 0x0319 /*WM_APPCOMMAND*/,
                           (WPARAM)ctx.bestHwnd, MAKELPARAM(0, appCmd));
        return;
    }
    const BYTE vk = (action == 0) ? VK_MEDIA_PLAY_PAUSE
                  : (action > 0)  ? VK_MEDIA_NEXT_TRACK
                                  : VK_MEDIA_PREV_TRACK;
    keybd_event(vk, 0, 0, 0);
    keybd_event(vk, 0, KEYEVENTF_KEYUP, 0);
}

static void ControlSpotifyMedia(int action) {
    if (action == 0) {
        if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
        g_spotifyPlaying = !g_spotifyPlaying;
        g_spotifyOptimisticPlaying = g_spotifyPlaying;
        g_spotifyOptimisticUntil = GetTickCount64() + 1500;
        if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
        InvalidateAllBars();
        for (auto& b : g_bars) {
            if (b && b->hwnd && IsWindowVisible(b->hwnd)) {
                DrawBar(b.get());
            }
        }
        if (g_calOpen) CalRedraw();
    }
    const char* cmd = (action == 0) ? "MEDIA|TOGGLE"
                    : (action > 0)  ? "MEDIA|NEXT"
                                    : "MEDIA|PREV";
    if (!SendHelperCommand(cmd)) {
        SendSpotifyWindowAppCommand(action);
    }
}

static void FilterIncomingNotifications(std::vector<NotifItem>& batch) {
    ULONGLONG now = GetTickCount64();
    g_dismissedNotifs.erase(
        std::remove_if(g_dismissedNotifs.begin(), g_dismissedNotifs.end(),
                       [now](const DismissedNotifTombstone& t) { return now >= t.expireTick; }),
        g_dismissedNotifs.end());

    if (now < g_clearAllExpireTick) {
        for (const auto& item : batch) {
            g_dismissedNotifs.push_back({ item.id, now + 25000ULL });
        }
        batch.clear();
        return;
    }

    if (!g_dismissedNotifs.empty()) {
        batch.erase(
            std::remove_if(batch.begin(), batch.end(),
                           [](const NotifItem& item) {
                               for (const auto& t : g_dismissedNotifs) {
                                   if (t.id == item.id) return true;
                               }
                               return false;
                           }),
            batch.end());
    }
}

static const GUID CLSID_QuietHoursSettings = 
    { 0xF53321FA, 0x34F8, 0x4B7F, { 0xB9, 0xA3, 0x36, 0x18, 0x77, 0xCB, 0x94, 0xCF } };

static const GUID IID_IQuietHoursSettings = 
    { 0x6BFF4732, 0x81EC, 0x4FFB, { 0xAE, 0x67, 0xB6, 0xC1, 0xBC, 0x29, 0x63, 0x1F } };

struct IQuietHoursSettings : public IUnknown {
    virtual HRESULT STDMETHODCALLTYPE get_UserSelectedProfile(LPWSTR* profileId) = 0;
    virtual HRESULT STDMETHODCALLTYPE put_UserSelectedProfile(LPCWSTR profileId) = 0;
};

typedef struct _WNF_STATE_NAME {
    ULONG Data[2];
} WNF_STATE_NAME;

typedef NTSTATUS (NTAPI *pfnNtQueryWnfStateData)(
    const WNF_STATE_NAME* StateName,
    const GUID* TypeId,
    const VOID* ExplicitScope,
    ULONG* ChangeStamp,
    PVOID Buffer,
    ULONG* BufferSize
);

typedef NTSTATUS (NTAPI *pfnNtUpdateWnfStateData)(
    const WNF_STATE_NAME* StateName,
    const VOID* Buffer,
    ULONG Length,
    const GUID* TypeId,
    const VOID* ExplicitScope,
    ULONG MatchingChangeStamp,
    ULONG CheckStamp
);

static void PollDndState() {
    bool dnd = false;
    bool queried = false;

    // 1. Fast, lock-free query via Windows Notification Facility (WNF)
    static pfnNtQueryWnfStateData s_pfnQueryWnf = NULL;
    static bool s_wnfResolved = false;
    if (!s_wnfResolved) {
        HMODULE hNt = GetModuleHandleW(L"ntdll.dll");
        if (hNt) s_pfnQueryWnf = (pfnNtQueryWnfStateData)GetProcAddress(hNt, "NtQueryWnfStateData");
        s_wnfResolved = true;
    }
    if (s_pfnQueryWnf) {
        WNF_STATE_NAME qhState = { 0xA3BF1C75, 0x0D83063E }; // WNF_SHEL_QUIETHOURS_ACTIVE_PROFILE_CHANGED
        DWORD buf = 0;
        ULONG sz = sizeof(buf);
        ULONG stamp = 0;
        NTSTATUS st = s_pfnQueryWnf(&qhState, NULL, NULL, &stamp, &buf, &sz);
        if (st == 0) { // STATUS_SUCCESS
            // 0 = Off / Unrestricted, 1 = Priority Only, 2 = Alarms Only
            dnd = (buf != 0);
            queried = true;
        }
    }

    // 2. Fallback to Shell COM interface IQuietHoursSettings
    if (!queried) {
        IQuietHoursSettings* qh = NULL;
        HRESULT hr = CoCreateInstance(CLSID_QuietHoursSettings, NULL,
                                      CLSCTX_LOCAL_SERVER | CLSCTX_INPROC_SERVER,
                                      IID_IQuietHoursSettings, (void**)&qh);
        if (SUCCEEDED(hr) && qh) {
            LPWSTR curProf = NULL;
            if (SUCCEEDED(qh->get_UserSelectedProfile(&curProf)) && curProf) {
                dnd = (_wcsicmp(curProf, L"Microsoft.QuietHoursProfile.Unrestricted") != 0);
                CoTaskMemFree(curProf);
                queried = true;
            }
            qh->Release();
        }
    }

    // 3. Fallback to registry if COM and WNF both failed
    if (!queried) {
        DWORD val = 1, sz = sizeof(val);
        LSTATUS st = RegGetValueW(HKEY_CURRENT_USER,
            L"Software\\Microsoft\\Windows\\CurrentVersion\\Notifications\\Settings",
            L"NOC_GLOBAL_SETTING_TOASTS_ENABLED", RRF_RT_REG_DWORD, NULL, &val, &sz);
        dnd = (st == ERROR_SUCCESS && val == 0);
    }

    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    g_dndEnabled = dnd;
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
}

static void ToggleDndState() {
    PollDndState();
    bool newDnd = false;
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    g_dndEnabled = !g_dndEnabled;
    newDnd = g_dndEnabled;
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);

    // 1. Update native Windows 10/11 Focus Assist / DND via IQuietHoursSettings
    IQuietHoursSettings* qh = NULL;
    HRESULT hr = CoCreateInstance(CLSID_QuietHoursSettings, NULL,
                                  CLSCTX_LOCAL_SERVER | CLSCTX_INPROC_SERVER,
                                  IID_IQuietHoursSettings, (void**)&qh);
    if (SUCCEEDED(hr) && qh) {
        LPCWSTR targetProf = newDnd ? L"Microsoft.QuietHoursProfile.AlarmsOnly"
                                    : L"Microsoft.QuietHoursProfile.Unrestricted";
        qh->put_UserSelectedProfile(targetProf);
        qh->Release();
    }

    // 2. Also publish state to WNF for immediate shell sync
    static pfnNtUpdateWnfStateData s_pfnUpdateWnf = NULL;
    static bool s_wnfUpResolved = false;
    if (!s_wnfUpResolved) {
        HMODULE hNt = GetModuleHandleW(L"ntdll.dll");
        if (hNt) s_pfnUpdateWnf = (pfnNtUpdateWnfStateData)GetProcAddress(hNt, "NtUpdateWnfStateData");
        s_wnfUpResolved = true;
    }
    if (s_pfnUpdateWnf) {
        WNF_STATE_NAME qhState = { 0xA3BF1C75, 0x0D83063E };
        DWORD val = newDnd ? 2 : 0; // 2 = Alarms Only, 0 = Unrestricted
        s_pfnUpdateWnf(&qhState, &val, sizeof(val), NULL, NULL, 0, 0);
    }

    // 3. Broadcast setting change notification
    SendNotifyMessageW(HWND_BROADCAST, WM_SETTINGCHANGE, 0, (LPARAM)L"QuietHours");

    // 4. Update legacy toast key as compatibility fallback
    DWORD toastsEnabled = newDnd ? 0 : 1;
    RegSetKeyValueW(HKEY_CURRENT_USER,
        L"Software\\Microsoft\\Windows\\CurrentVersion\\Notifications\\Settings",
        L"NOC_GLOBAL_SETTING_TOASTS_ENABLED", REG_DWORD, &toastsEnabled, sizeof(toastsEnabled));

    InvalidateAllBars();
    if (g_calOpen) CalRedraw();
}

static void DismissNotificationById(UINT32 id) {
    ULONGLONG now = GetTickCount64();
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    g_dismissedNotifs.push_back({ id, now + 30000ULL });
    for (auto it = g_notifications.begin(); it != g_notifications.end(); ++it) {
        if (it->id == id) {
            g_notifications.erase(it);
            break;
        }
    }
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
    InvalidateAllBars();
    if (g_calOpen) CalRedraw();

    if (!SendHelperCommand("NOTIF_DISMISS|" + std::to_string(id))) {
        std::wstring script =
            L"$ErrorActionPreference='SilentlyContinue'\n"
            L"Add-Type -AssemblyName System.Runtime.WindowsRuntime\n"
            L"$at=([System.WindowsRuntimeSystemExtensions].GetMethods()|?{$_.Name -eq 'AsTask' -and $_.GetParameters().Count -eq 1 -and $_.GetParameters()[0].ParameterType.Name -eq 'IAsyncOperation`1'})[0]\n"
            L"function Aw($o,$t){$m=$at.MakeGenericMethod($t);$n=$m.Invoke($null,@($o));[void]$n.Wait(-1);$n.Result}\n"
            L"[void][Windows.UI.Notifications.Management.UserNotificationListener,Windows.UI.Notifications,ContentType=WindowsRuntime]\n"
            L"$nl=[Windows.UI.Notifications.Management.UserNotificationListener]::Current\n"
            L"if($nl){[void](Aw ($nl.RequestAccessAsync()) ([Windows.UI.Notifications.Management.UserNotificationListenerAccessStatus]));$nl.RemoveNotification([uint32]" +
            std::to_wstring(id) + L")}\n";
        StartPs(10, script);
    }
}

static void ClearAllNotifications() {
    ULONGLONG now = GetTickCount64();
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    for (const auto& n : g_notifications) {
        g_dismissedNotifs.push_back({ n.id, now + 30000ULL });
    }
    g_clearAllExpireTick = now + 2500ULL;
    g_notifications.clear();
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
    InvalidateAllBars();
    if (g_calOpen) CalRedraw();

    if (!SendHelperCommand("NOTIF_CLEAR_ALL")) {
        std::wstring script =
            L"$ErrorActionPreference='SilentlyContinue'\n"
            L"Add-Type -AssemblyName System.Runtime.WindowsRuntime\n"
            L"$at=([System.WindowsRuntimeSystemExtensions].GetMethods()|?{$_.Name -eq 'AsTask' -and $_.GetParameters().Count -eq 1 -and $_.GetParameters()[0].ParameterType.Name -eq 'IAsyncOperation`1'})[0]\n"
            L"function Aw($o,$t){$m=$at.MakeGenericMethod($t);$n=$m.Invoke($null,@($o));[void]$n.Wait(-1);$n.Result}\n"
            L"[void][Windows.UI.Notifications.Management.UserNotificationListener,Windows.UI.Notifications,ContentType=WindowsRuntime]\n"
            L"[void][Windows.UI.Notifications.NotificationKinds,Windows.UI.Notifications,ContentType=WindowsRuntime]\n"
            L"$nl=[Windows.UI.Notifications.Management.UserNotificationListener]::Current\n"
            L"if($nl){\n"
            L"  [void](Aw ($nl.RequestAccessAsync()) ([Windows.UI.Notifications.Management.UserNotificationListenerAccessStatus]))\n"
            L"  try{$nl.ClearNotifications()}catch{}\n"
            L"  $list=Aw ($nl.GetNotificationsAsync([Windows.UI.Notifications.NotificationKinds]::Toast)) ([System.Collections.Generic.IReadOnlyList[Windows.UI.Notifications.UserNotification]])\n"
            L"  if($list){foreach($u in $list){try{$nl.RemoveNotification($u.Id)}catch{}}}\n"
            L"}\n";
        StartPs(10, script);
    }
}

static DWORD WINAPI SpotifyMonitorThread(LPVOID) {
    static const wchar_t* script = LR"PS(
$ProgressPreference='SilentlyContinue'
$ErrorActionPreference='SilentlyContinue'
Add-Type -AssemblyName System.Runtime.WindowsRuntime
$at=([System.WindowsRuntimeSystemExtensions].GetMethods()|?{$_.Name -eq 'AsTask' -and $_.GetParameters().Count -eq 1 -and $_.GetParameters()[0].ParameterType.Name -eq 'IAsyncOperation`1'})[0]
function Aw($o,$t){$m=$at.MakeGenericMethod($t);$n=$m.Invoke($null,@($o));[void]$n.Wait(-1);$n.Result}
[void][Windows.Media.Control.GlobalSystemMediaTransportControlsSessionManager,Windows.Media.Control,ContentType=WindowsRuntime]
[void][Windows.Storage.Streams.IRandomAccessStreamWithContentType,Windows.Storage.Streams,ContentType=WindowsRuntime]
[void][Windows.Storage.Streams.IInputStream,Windows.Storage.Streams,ContentType=WindowsRuntime]
[void][Windows.UI.Notifications.Management.UserNotificationListener,Windows.UI.Notifications,ContentType=WindowsRuntime]
[void][Windows.UI.Notifications.NotificationKinds,Windows.UI.Notifications,ContentType=WindowsRuntime]
[void][Windows.UI.Notifications.KnownNotificationBindings,Windows.UI.Notifications,ContentType=WindowsRuntime]
$asRead=([System.IO.WindowsRuntimeStreamExtensions].GetMethods()|?{$_.Name -eq 'AsStreamForRead' -and $_.GetParameters().Count -eq 1 -and $_.GetParameters()[0].ParameterType.Name -eq 'IInputStream'})[0]
$mgr=Aw ([Windows.Media.Control.GlobalSystemMediaTransportControlsSessionManager]::RequestAsync()) ([Windows.Media.Control.GlobalSystemMediaTransportControlsSessionManager])
$nl=[Windows.UI.Notifications.Management.UserNotificationListener]::Current
$nlAllowed=$false
if ($nl) {
    $acc=Aw ($nl.RequestAccessAsync()) ([Windows.UI.Notifications.Management.UserNotificationListenerAccessStatus])
    $nlAllowed=($acc -eq 'Allowed')
}
function CleanStr($s) {
    if (-not $s) { return '' }
    return ($s -replace '[\r\n]+',' ' -replace '\|','/').Trim()
}
function Get-SpotifySession($m) {
    if (-not $m) { return $null }
    $best=$null
    $bestScore=-1
    try {
        $sessions=$m.GetSessions()
        if ($sessions) {
            foreach ($s in $sessions) {
                if ($s.SourceAppUserModelId -like '*Spotify*') {
                    $sc=1
                    try {
                        $inf=$s.GetPlaybackInfo()
                        if ($inf) {
                            $st=$inf.PlaybackStatus.ToString()
                            if ($st -eq 'Playing') { $sc=30 }
                            elseif ($st -eq 'Paused') { $sc=20 }
                            elseif ($st -ne 'Closed') { $sc=10 }
                            if ($inf.Controls -and ($inf.Controls.IsPlayEnabled -or $inf.Controls.IsPauseEnabled)) {
                                $sc += 5
                            }
                        }
                    } catch {}
                    if ($sc -ge $bestScore) {
                        $bestScore=$sc
                        $best=$s
                    }
                }
            }
        }
    } catch {}
    return $best
}

if (-not $stdinReader) {
    $stdinReader=New-Object System.IO.StreamReader([Console]::OpenStandardInput(), [System.Text.Encoding]::UTF8)
}
$readTask=$stdinReader.ReadLineAsync()

$last=''
$lastArtKey=''
$lastArtLoaded=$false
$lastNotifSig='__init__'
$tick=0
$forceNotifPoll=$false
while ($true) {
    $line='SPOTIFY|Closed||'
    $curProps=$null
    $curActive=$false
    $curKey=''
    if (-not $mgr -or (($tick % 20) -eq 0 -and -not (Get-SpotifySession $mgr))) {
        try {
            $mgr=Aw ([Windows.Media.Control.GlobalSystemMediaTransportControlsSessionManager]::RequestAsync()) ([Windows.Media.Control.GlobalSystemMediaTransportControlsSessionManager])
        } catch {}
    }
    if ($mgr) {
        $sp=Get-SpotifySession $mgr
        if ($sp) {
            $props=Aw ($sp.TryGetMediaPropertiesAsync()) ([Windows.Media.Control.GlobalSystemMediaTransportControlsSessionMediaProperties])
            $info=$sp.GetPlaybackInfo()
            $st=if($info){$info.PlaybackStatus.ToString()}else{'Closed'}
            $tt=if($props -and $props.Title){CleanStr $props.Title}else{''}
            $ar=if($props -and $props.Artist){CleanStr $props.Artist}else{''}
            $line="SPOTIFY|$st|$tt|$ar"
            if (($st -eq 'Playing' -or $st -eq 'Paused') -and $tt -ne '') {
                $curProps=$props
                $curActive=$true
                $curKey="$tt|$ar"
            }
        }
    }
    if ($line -ne $last) {
        $last=$line
        [Console]::Out.WriteLine($line)
        [Console]::Out.Flush()
    }

    if (-not $curActive) {
        if ($lastArtKey -ne '' -or $lastArtLoaded) {
            $lastArtKey=''
            $lastArtLoaded=$false
            [Console]::Out.WriteLine('SPOTIFY_ART|')
            [Console]::Out.Flush()
        }
    } elseif (($curKey -ne $lastArtKey) -or (-not $lastArtLoaded -and $curProps -and $curProps.Thumbnail)) {
        $keyChanged=($curKey -ne $lastArtKey)
        $lastArtKey=$curKey
        if ($keyChanged) { $lastArtLoaded=$false }
        $b64Art=''
        try {
            if ($curProps -and $curProps.Thumbnail -and $asRead) {
                $ras=Aw ($curProps.Thumbnail.OpenReadAsync()) ([Windows.Storage.Streams.IRandomAccessStreamWithContentType])
                if ($ras) {
                    $ns=$asRead.Invoke($null,@($ras))
                    if ($ns) {
                        $ms=New-Object System.IO.MemoryStream
                        $ns.CopyTo($ms)
                        if ($ms.Length -gt 0 -and $ms.Length -le 4194304) {
                            $b64Art=[Convert]::ToBase64String($ms.ToArray())
                        }
                        $ms.Dispose()
                        $ns.Dispose()
                    }
                }
            }
        } catch {}
        if ($b64Art -ne '') {
            $lastArtLoaded=$true
            [Console]::Out.WriteLine('SPOTIFY_ART|' + $b64Art)
            [Console]::Out.Flush()
        } elseif ($keyChanged) {
            [Console]::Out.WriteLine('SPOTIFY_ART|')
            [Console]::Out.Flush()
        }
    }

    if (-not $nlAllowed -and $nl -and (($tick % 20) -eq 0)) {
        try {
            $acc=Aw ($nl.RequestAccessAsync()) ([Windows.UI.Notifications.Management.UserNotificationListenerAccessStatus])
            $nlAllowed=($acc -eq 'Allowed')
        } catch {}
    }

    if ($nlAllowed -and ($forceNotifPoll -or (($tick % 2) -eq 0))) {
        $forceNotifPoll=$false
        $pollSuccess=$false
        $list=$null
        try {
            $list=Aw ($nl.GetNotificationsAsync([Windows.UI.Notifications.NotificationKinds]::Toast)) ([System.Collections.Generic.IReadOnlyList[Windows.UI.Notifications.UserNotification]])
            $pollSuccess=($list -ne $null)
        } catch {
            $pollSuccess=$false
        }
        if ($pollSuccess) {
            $sig=''
            $outLines=@()
            if ($list.Count -gt 0) {
                $now=[DateTimeOffset]::Now
                $startIdx=[Math]::Max(0, $list.Count - 15)
                for ($i = $list.Count - 1; $i -ge $startIdx; $i--) {
                    try {
                        $u=$list[$i]
                        if (-not $u) { continue }
                        $id=$u.Id
                        $app=''
                        try { $app=CleanStr $u.AppInfo.DisplayInfo.DisplayName } catch {}
                        if (-not $app) { $app='System' }
                        $mins=0
                        try { $mins=[int][Math]::Floor(($now - $u.CreationTime).TotalMinutes) } catch {}
                        $age=if($mins -lt 1){'Just now'}elseif($mins -lt 60){"${mins}m ago"}elseif($mins -lt 1440){"$([int][Math]::Floor($mins/60))h ago"}else{"$([int][Math]::Floor($mins/1440))d ago"}
                        $t1=''; $t2=''
                        try {
                            $b=$u.Notification.Visual.GetBinding([Windows.UI.Notifications.KnownNotificationBindings]::ToastGeneric)
                            if ($b) {
                                $els=$b.GetTextElements()
                                if ($els.Count -gt 0) { $t1=CleanStr $els[0].Text }
                                if ($els.Count -gt 1) {
                                    $parts=@()
                                    for ($k=1; $k -lt $els.Count; $k++) {
                                        $pt=CleanStr $els[$k].Text
                                        if ($pt) { $parts+=$pt }
                                    }
                                    $t2=($parts -join ' ')
                                }
                            }
                        } catch {}
                        if (-not $t1 -and -not $t2) {
                            $t1 = $app
                        }
                        $sig+="$id,"
                        $outLines+="NOTIF|$id|$app|$age|$t1|$t2"
                    } catch {}
                }
            }
            if (($sig -ne $lastNotifSig) -or (($tick % 50) -eq 0 -and $sig -ne '')) {
                $lastNotifSig=$sig
                [Console]::Out.WriteLine('NOTIF_BEGIN')
                foreach ($ol in $outLines) { [Console]::Out.WriteLine($ol) }
                [Console]::Out.WriteLine('NOTIF_END')
                [Console]::Out.Flush()
            }
        }
    }
    $tick++

    $wakeEarly=$false
    for ($sl = 0; $sl -lt 8; $sl++) {
        while ($readTask -and $readTask.IsCompleted) {
            $cmdLine=$null
            try { $cmdLine=$readTask.Result } catch {}
            if ($null -eq $cmdLine) { exit 0 }
            $readTask=$stdinReader.ReadLineAsync()
            $cmdLine=$cmdLine.Trim()
            if ($cmdLine -eq '') { continue }

            if ($cmdLine.StartsWith('MEDIA|')) {
                $act=$cmdLine.Substring(6)
                $ok=$false
                try {
                    if (-not $mgr) {
                        $mgr=Aw ([Windows.Media.Control.GlobalSystemMediaTransportControlsSessionManager]::RequestAsync()) ([Windows.Media.Control.GlobalSystemMediaTransportControlsSessionManager])
                    }
                    $spCmd=Get-SpotifySession $mgr
                    if (-not $spCmd -and $mgr) {
                        $mgr=Aw ([Windows.Media.Control.GlobalSystemMediaTransportControlsSessionManager]::RequestAsync()) ([Windows.Media.Control.GlobalSystemMediaTransportControlsSessionManager])
                        $spCmd=Get-SpotifySession $mgr
                    }
                    if ($spCmd) {
                        if ($act -eq 'TOGGLE') {
                            $infCmd=$spCmd.GetPlaybackInfo()
                            $stCmd=if($infCmd){$infCmd.PlaybackStatus.ToString()}else{''}
                            if ($stCmd -eq 'Playing') {
                                $ok=Aw ($spCmd.TryPauseAsync()) ([bool])
                                if (-not $ok) { $ok=Aw ($spCmd.TryTogglePlayPauseAsync()) ([bool]) }
                            } else {
                                $ok=Aw ($spCmd.TryPlayAsync()) ([bool])
                                if (-not $ok) { $ok=Aw ($spCmd.TryTogglePlayPauseAsync()) ([bool]) }
                            }
                        } elseif ($act -eq 'NEXT') {
                            $ok=Aw ($spCmd.TrySkipNextAsync()) ([bool])
                        } elseif ($act -eq 'PREV') {
                            $ok=Aw ($spCmd.TrySkipPreviousAsync()) ([bool])
                        }
                    }
                } catch {}
                if (-not $ok) {
                    [Console]::Out.WriteLine('SPOTIFY_FALLBACK|' + $act)
                    [Console]::Out.Flush()
                }
                if ($act -ne 'TOGGLE') {
                    $last=''
                }
                $wakeEarly=$true
            } elseif ($cmdLine.StartsWith('NOTIF_DISMISS|')) {
                $idStr=$cmdLine.Substring(14)
                try {
                    if (-not $nlAllowed -and $nl) {
                        $acc=Aw ($nl.RequestAccessAsync()) ([Windows.UI.Notifications.Management.UserNotificationListenerAccessStatus])
                        $nlAllowed=($acc -eq 'Allowed')
                    }
                    if ($nlAllowed) {
                        $nl.RemoveNotification([uint32]$idStr)
                    }
                } catch {}
                $forceNotifPoll=$true
                $wakeEarly=$true
            } elseif ($cmdLine -eq 'NOTIF_CLEAR_ALL') {
                try {
                    if (-not $nlAllowed -and $nl) {
                        $acc=Aw ($nl.RequestAccessAsync()) ([Windows.UI.Notifications.Management.UserNotificationListenerAccessStatus])
                        $nlAllowed=($acc -eq 'Allowed')
                    }
                    if ($nlAllowed) {
                        try { $nl.ClearNotifications() } catch {}
                        $remList=Aw ($nl.GetNotificationsAsync([Windows.UI.Notifications.NotificationKinds]::Toast)) ([System.Collections.Generic.IReadOnlyList[Windows.UI.Notifications.UserNotification]])
                        if ($remList) {
                            foreach ($ru in $remList) {
                                try { $nl.RemoveNotification($ru.Id) } catch {}
                            }
                        }
                    }
                } catch {}
                $lastNotifSig=''
                [Console]::Out.WriteLine('NOTIF_BEGIN')
                [Console]::Out.WriteLine('NOTIF_END')
                [Console]::Out.Flush()
                $wakeEarly=$true
            }
        }
        if ($wakeEarly) { break }
        Start-Sleep -Milliseconds 75
    }
}
)PS";

    std::wstring full = L"[Console]::InputEncoding=[System.Text.Encoding]::UTF8;[Console]::OutputEncoding=[System.Text.Encoding]::UTF8;\n" + std::wstring(script);
    int utf8Len = WideCharToMultiByte(CP_UTF8, 0, full.c_str(), (int)full.size(), NULL, 0, NULL, NULL);
    std::string utf8Script(std::max(0, utf8Len), '\0');
    if (utf8Len > 0) {
        WideCharToMultiByte(CP_UTF8, 0, full.c_str(), (int)full.size(), &utf8Script[0], utf8Len, NULL, NULL);
    }
    std::string initPayload = QsBase64((const BYTE*)utf8Script.data(), utf8Script.size()) + "\n";

    // Short ~235-char command line avoids Win32's 32,767-character CreateProcessW limit
    // while sharing the exact same $stdinReader stream for subsequent instant IPC commands.
    const std::wstring cmdTemplate =
        L"powershell.exe -NoProfile -NonInteractive -ExecutionPolicy Bypass -Command "
        L"\"$stdinReader=New-Object System.IO.StreamReader([Console]::OpenStandardInput(),[System.Text.Encoding]::UTF8);"
        L"$b=$stdinReader.ReadLine();if($b){iex([System.Text.Encoding]::UTF8.GetString([Convert]::FromBase64String($b)))}\"";

    auto WaitRetry = []() {
        for (int i = 0; i < 30 && !InterlockedCompareExchange(&g_statusStop, 0, 0); ++i) {
            Sleep(50);
        }
    };

    auto ToW = [](const std::string& s) -> std::wstring {
        if (s.empty()) return L"";
        int len = MultiByteToWideChar(CP_UTF8, 0, s.c_str(), (int)s.size(), NULL, 0);
        std::wstring ws(len, 0);
        MultiByteToWideChar(CP_UTF8, 0, s.c_str(), (int)s.size(), &ws[0], len);
        return ws;
    };

    while (!InterlockedCompareExchange(&g_statusStop, 0, 0)) {
        SECURITY_ATTRIBUTES sa = { sizeof(sa), NULL, TRUE };
        HANDLE rd = NULL, wr = NULL;
        if (!CreatePipe(&rd, &wr, &sa, 0)) {
            WaitRetry();
            continue;
        }
        SetHandleInformation(rd, HANDLE_FLAG_INHERIT, 0);

        HANDLE cmdRd = NULL, cmdWr = NULL;
        if (!CreatePipe(&cmdRd, &cmdWr, &sa, 0)) {
            CloseHandle(rd);
            CloseHandle(wr);
            WaitRetry();
            continue;
        }
        SetHandleInformation(cmdWr, HANDLE_FLAG_INHERIT, 0);

        STARTUPINFOW si = { sizeof(si) };
        si.dwFlags = STARTF_USESTDHANDLES | STARTF_USESHOWWINDOW;
        si.wShowWindow = SW_HIDE;
        si.hStdOutput = wr;
        si.hStdError = wr;
        si.hStdInput = cmdRd;

        std::wstring cmd = cmdTemplate;
        PROCESS_INFORMATION pi = {};
        if (!CreateProcessW(NULL, &cmd[0], NULL, NULL, TRUE, CREATE_NO_WINDOW, NULL, NULL, &si, &pi)) {
            CloseHandle(rd);
            CloseHandle(wr);
            CloseHandle(cmdRd);
            CloseHandle(cmdWr);
            WaitRetry();
            continue;
        }
        CloseHandle(wr);
        CloseHandle(cmdRd);
        CloseHandle(pi.hThread);

        if (InterlockedCompareExchange(&g_statusStop, 0, 0)) {
            CloseHandle(cmdWr);
            TerminateProcess(pi.hProcess, 0);
            CloseHandle(pi.hProcess);
            CloseHandle(rd);
            break;
        }

        // Send initial script payload over stdin (looping WriteFile for arbitrarily large payloads)
        bool bootOk = true;
        size_t sentTotal = 0;
        while (sentTotal < initPayload.size()) {
            DWORD chunkWr = 0;
            DWORD toSend = (DWORD)std::min<size_t>(16384, initPayload.size() - sentTotal);
            if (!WriteFile(cmdWr, initPayload.data() + sentTotal, toSend, &chunkWr, NULL) || chunkWr == 0) {
                bootOk = false;
                break;
            }
            sentTotal += chunkWr;
        }
        if (!bootOk) {
            CloseHandle(cmdWr);
            TerminateProcess(pi.hProcess, 0);
            CloseHandle(pi.hProcess);
            CloseHandle(rd);
            WaitRetry();
            continue;
        }

        if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
        g_hSpotifyProcess = pi.hProcess;
        g_hHelperCmdWrite = cmdWr;
        if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);

        std::string lineBuf;
        std::vector<NotifItem> pendingNotifs;
        bool inNotifBatch = false;
        char chunk[4096];
        DWORD readBytes = 0;
        while (ReadFile(rd, chunk, sizeof(chunk), &readBytes, NULL) && readBytes > 0) {
            if (InterlockedCompareExchange(&g_statusStop, 0, 0)) break;
            if (lineBuf.size() > 8 * 1024 * 1024) lineBuf.clear();
            lineBuf.append(chunk, readBytes);
            size_t pos;
            while ((pos = lineBuf.find('\n')) != std::string::npos) {
                std::string line = lineBuf.substr(0, pos);
                lineBuf.erase(0, pos + 1);
                if (!line.empty() && line.back() == '\r') line.pop_back();
                if (line == "NOTIF_BEGIN") {
                    pendingNotifs.clear();
                    inNotifBatch = true;
                } else if (line == "NOTIF_END") {
                    if (inNotifBatch) {
                        inNotifBatch = false;
                        auto* pBatch = new std::vector<NotifItem>(std::move(pendingNotifs));
                        HWND hBar = g_hBarWnd;
                        if (!hBar || !PostMessageW(hBar, WM_NOTIF_UPDATE, 0, (LPARAM)pBatch)) {
                            delete pBatch;
                        }
                    }
                } else if (inNotifBatch && line.rfind("NOTIF|", 0) == 0) {
                    size_t p1 = 6;
                    size_t p2 = line.find('|', p1);
                    size_t p3 = (p2 != std::string::npos) ? line.find('|', p2 + 1) : std::string::npos;
                    size_t p4 = (p3 != std::string::npos) ? line.find('|', p3 + 1) : std::string::npos;
                    size_t p5 = (p4 != std::string::npos) ? line.find('|', p4 + 1) : std::string::npos;
                    if (p5 != std::string::npos) {
                        UINT32 nid = (UINT32)strtoul(line.substr(p1, p2 - p1).c_str(), NULL, 10);
                        std::wstring appW = ToW(line.substr(p2 + 1, p3 - p2 - 1));
                        std::wstring ageW = ToW(line.substr(p3 + 1, p4 - p3 - 1));
                        std::wstring titleW = ToW(line.substr(p4 + 1, p5 - p4 - 1));
                        std::wstring bodyW = ToW(line.substr(p5 + 1));
                        pendingNotifs.push_back({ nid, appW, ageW, titleW, bodyW });
                    }
                } else if (line.rfind("SPOTIFY|", 0) == 0) {
                    size_t p1 = 8;
                    size_t p2 = line.find('|', p1);
                    if (p2 != std::string::npos) {
                        std::string stA = line.substr(p1, p2 - p1);
                        size_t p3 = line.find('|', p2 + 1);
                        if (p3 != std::string::npos) {
                            std::string ttA = line.substr(p2 + 1, p3 - p2 - 1);
                            std::string arA = line.substr(p3 + 1);
                            SpotifyUpdateData* pData = new SpotifyUpdateData{ ToW(stA), ToW(ttA), ToW(arA) };
                            HWND hBar = g_hBarWnd;
                            if (!hBar || !PostMessageW(hBar, WM_SPOTIFY_UPDATE, 0, (LPARAM)pData)) {
                                delete pData;
                            }
                        }
                    }
                } else if (line.rfind("SPOTIFY_FALLBACK|", 0) == 0) {
                    std::string act = line.substr(17);
                    if (act == "TOGGLE") SendSpotifyWindowAppCommand(0);
                    else if (act == "NEXT") SendSpotifyWindowAppCommand(1);
                    else if (act == "PREV") SendSpotifyWindowAppCommand(-1);
                } else if (line.rfind("SPOTIFY_ART|", 0) == 0) {
                    const char* b64Ptr = line.c_str() + 12;
                    size_t b64Len = line.size() - 12;
                    auto* pArt = new std::vector<BYTE>(QsBase64Decode(b64Ptr, b64Len));
                    HWND hBar = g_hBarWnd;
                    if (!hBar || !PostMessageW(hBar, WM_SPOTIFY_ART_UPDATE, 0, (LPARAM)pArt)) {
                        delete pArt;
                    }
                }
            }
        }

        CloseHandle(rd);
        StopSpotifyMonitor();
        if (InterlockedCompareExchange(&g_statusStop, 0, 0)) break;
        WaitRetry();
    }
    return 0;
}

static void QsRequestBrightness() {
    if (g_briBusy) { g_briDirty = true; return; }
    g_briBusy = true;
    g_briDirty = false;
    if (!StartPs(4, L"", g_brightness)) g_briBusy = false;
}

static std::vector<std::wstring> QsSplitLines(const std::wstring& t) {
    std::vector<std::wstring> v;
    size_t p = 0;
    while (p <= t.size()) {
        size_t e = t.find(L'\n', p);
        if (e == std::wstring::npos) e = t.size();
        if (e > p) v.push_back(t.substr(p, e - p));
        p = e + 1;
    }
    return v;
}

static void QsHandlePs(int kind, const std::wstring& text) {
    std::vector<std::wstring> lines = QsSplitLines(text);
    if (kind == 1) {
        bool ok = false, anyRadio = false;
        int wifi = -1, bt = -1;
        for (auto& l : lines) {
            if (l == L"OK") { ok = true; continue; }
            if (l.compare(0, 2, L"R|") != 0) continue;
            size_t p2 = l.find(L'|', 2);
            if (p2 == std::wstring::npos) continue;
            std::wstring k = l.substr(2, p2 - 2), st = l.substr(p2 + 1);
            anyRadio = true;
            int v = (st == L"On") ? 1 : 0;
            if (k == L"WiFi") wifi = v;
            else if (k == L"Bluetooth") bt = v;
        }
        if (ok && anyRadio) { g_wifiRadio = wifi; g_btRadio = bt; }
    } else if (kind == 2) {
        int val = -1;
        for (auto& l : lines) {
            if (l.compare(0, 2, L"B|") == 0) val = _wtoi(l.c_str() + 2);
        }
        if (!g_qsDrag && !g_briBusy) g_brightness = val;
    } else if (kind == 3) {
        std::vector<BtDev> devs;
        for (auto& l : lines) {
            if (l.compare(0, 2, L"D|") != 0) continue;
            // Format: D|<Name>|<Connected>|<InstanceId>
            size_t p1 = 2;
            size_t p2 = l.find(L'|', p1);
            if (p2 == std::wstring::npos) continue;
            size_t p3 = l.find(L'|', p2 + 1);
            if (p3 == std::wstring::npos) continue;
            std::wstring name = l.substr(p1, p2 - p1);
            bool conn = l.substr(p2 + 1, p3 - (p2 + 1)) == L"True";
            std::wstring instId = l.substr(p3 + 1);
            BTH_ADDR addr = ParseMacFromDevId(instId);
            bool found = false;
            for (auto& d : devs) {
                if (d.name == name || (addr != 0 && d.address == addr)) {
                    d.connected = d.connected || conn;
                    if (d.instanceId.empty()) d.instanceId = instId;
                    if (d.address == 0) d.address = addr;
                    found = true;
                }
            }
            if (!found) devs.push_back({ name, instId, addr, conn });
        }
        if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
        g_btDevs = devs;
        if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
    } else if (kind == 4) {
        g_briBusy = false;
        if (g_briDirty) QsRequestBrightness();
    } else if (kind == 5) {
        StartPs(3, kBtDevicesScript);
    }
}

// ---- Audio helpers ----
static IAudioEndpointVolume* QsGetEndpointVolume(EDataFlow flow) {
    IMMDeviceEnumerator* en = NULL;
    IMMDevice* dev = NULL;
    IAudioEndpointVolume* vol = NULL;
    if (SUCCEEDED(CoCreateInstance(__uuidof(MMDeviceEnumerator), NULL, CLSCTX_INPROC_SERVER,
                                   __uuidof(IMMDeviceEnumerator), (void**)&en)) && en) {
        if (SUCCEEDED(en->GetDefaultAudioEndpoint(flow, eConsole, &dev)) && dev) {
            dev->Activate(__uuidof(IAudioEndpointVolume), CLSCTX_INPROC_SERVER, NULL, (void**)&vol);
            dev->Release();
        }
        en->Release();
    }
    return vol;
}

static void SetVolumePercent(int pct) {
    if (pct < 0) pct = 0;
    if (pct > 100) pct = 100;
    if (pct == g_volumePercent && (pct == 0 || !g_volumeMuted)) return;

    if (g_pRegisteredAudioEndpointVolume) {
        g_pRegisteredAudioEndpointVolume->SetMasterVolumeLevelScalar((float)pct / 100.0f, NULL);
        if (pct > 0 && g_volumeMuted) g_pRegisteredAudioEndpointVolume->SetMute(FALSE, NULL);
        g_volumePercent = pct;
        if (pct > 0) g_volumeMuted = false;
        return;
    }

    IAudioEndpointVolume* vol = QsGetEndpointVolume(eRender);
    if (!vol) return;
    vol->SetMasterVolumeLevelScalar((float)pct / 100.0f, NULL);
    if (pct > 0) vol->SetMute(FALSE, NULL);
    vol->Release();
    g_volumePercent = pct;
    if (pct > 0) g_volumeMuted = false;
}

static void ToggleMuteOutput() {
    if (g_pRegisteredAudioEndpointVolume) {
        BOOL m = FALSE;
        g_pRegisteredAudioEndpointVolume->GetMute(&m);
        g_pRegisteredAudioEndpointVolume->SetMute(!m, NULL);
        g_volumeMuted = !m;
        return;
    }
    IAudioEndpointVolume* vol = QsGetEndpointVolume(eRender);
    if (!vol) return;
    BOOL m = FALSE;
    vol->GetMute(&m);
    vol->SetMute(!m, NULL);
    vol->Release();
    g_volumeMuted = !m;
}

static void PollMicStatus() {
    IAudioEndpointVolume* vol = QsGetEndpointVolume(eCapture);
    if (!vol) { g_micMuted = -1; return; }
    BOOL m = FALSE;
    g_micMuted = SUCCEEDED(vol->GetMute(&m)) ? (m ? 1 : 0) : -1;
    vol->Release();
}

static void ToggleMic() {
    IAudioEndpointVolume* vol = QsGetEndpointVolume(eCapture);
    if (!vol) return;
    BOOL m = FALSE;
    vol->GetMute(&m);
    vol->SetMute(!m, NULL);
    vol->Release();
    g_micMuted = !m ? 1 : 0;
}

static const PROPERTYKEY kQsFriendlyNameKey =
    { { 0xa45c254e, 0xdf1c, 0x4efd, { 0x80, 0x20, 0x67, 0xd1, 0x46, 0xa8, 0x50, 0xe0 } }, 14 };

static void RefreshAudioDevices() {
    std::vector<AudioDev> devs;
    IMMDeviceEnumerator* en = NULL;
    if (FAILED(CoCreateInstance(__uuidof(MMDeviceEnumerator), NULL, CLSCTX_INPROC_SERVER,
                                __uuidof(IMMDeviceEnumerator), (void**)&en)) || !en) return;
    std::wstring defId;
    IMMDevice* def = NULL;
    if (SUCCEEDED(en->GetDefaultAudioEndpoint(eRender, eConsole, &def)) && def) {
        LPWSTR id = NULL;
        if (SUCCEEDED(def->GetId(&id)) && id) { defId = id; CoTaskMemFree(id); }
        def->Release();
    }
    IMMDeviceCollection* col = NULL;
    if (SUCCEEDED(en->EnumAudioEndpoints(eRender, DEVICE_STATE_ACTIVE, &col)) && col) {
        UINT n = 0;
        col->GetCount(&n);
        for (UINT i = 0; i < n; ++i) {
            IMMDevice* d = NULL;
            if (FAILED(col->Item(i, &d)) || !d) continue;
            AudioDev ad;
            LPWSTR id = NULL;
            if (SUCCEEDED(d->GetId(&id)) && id) { ad.id = id; CoTaskMemFree(id); }
            IPropertyStore* ps = NULL;
            if (SUCCEEDED(d->OpenPropertyStore(STGM_READ, &ps)) && ps) {
                PROPVARIANT pv;
                PropVariantInit(&pv);
                if (SUCCEEDED(ps->GetValue(kQsFriendlyNameKey, &pv)) && pv.vt == VT_LPWSTR && pv.pwszVal)
                    ad.name = pv.pwszVal;
                PropVariantClear(&pv);
                ps->Release();
            }
            ad.isDefault = (ad.id == defId);
            if (!ad.id.empty()) devs.push_back(ad);
            d->Release();
        }
        col->Release();
    }
    en->Release();
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    g_audioDevs = devs;
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
}

// ---- Per-Application Audio Session Mixer (IAudioSessionManager2) ----
struct CachedAppMeta {
    std::wstring key;
    std::wstring friendlyName;
    HICON hIcon;
};
static std::vector<CachedAppMeta> g_cachedAppMeta;

static void CleanupAppSessionIcons() {
    for (auto& m : g_cachedAppMeta) {
        if (m.hIcon) DestroyIcon(m.hIcon);
    }
    g_cachedAppMeta.clear();
}

static std::wstring QueryExeFileDescription(const std::wstring& exePath) {
    static HMODULE hVer = LoadLibraryW(L"version.dll");
    if (!hVer) return L"";
    typedef DWORD (WINAPI *PFN_GetVerSize)(LPCWSTR, LPDWORD);
    typedef BOOL  (WINAPI *PFN_GetVerInfo)(LPCWSTR, DWORD, DWORD, LPVOID);
    typedef BOOL  (WINAPI *PFN_VerQuery)(LPCVOID, LPCWSTR, LPVOID*, PUINT);
    static PFN_GetVerSize pGetSize = (PFN_GetVerSize)GetProcAddress(hVer, "GetFileVersionInfoSizeW");
    static PFN_GetVerInfo pGetInfo = (PFN_GetVerInfo)GetProcAddress(hVer, "GetFileVersionInfoW");
    static PFN_VerQuery   pQuery   = (PFN_VerQuery)GetProcAddress(hVer, "VerQueryValueW");
    if (!pGetSize || !pGetInfo || !pQuery) return L"";

    DWORD dummy = 0;
    DWORD sz = pGetSize(exePath.c_str(), &dummy);
    if (sz == 0 || sz > 262144) return L"";
    std::vector<BYTE> buf(sz);
    if (!pGetInfo(exePath.c_str(), 0, sz, buf.data())) return L"";

    struct LANGANDCODEPAGE { WORD wLanguage; WORD wCodePage; } *lpTranslate = NULL;
    UINT cbTranslate = 0;
    if (pQuery(buf.data(), L"\\VarFileInfo\\Translation", (LPVOID*)&lpTranslate, &cbTranslate) &&
        lpTranslate && cbTranslate >= sizeof(LANGANDCODEPAGE)) {
        wchar_t subBlock[64];
        StringCchPrintfW(subBlock, ARRAYSIZE(subBlock),
                         L"\\StringFileInfo\\%04x%04x\\FileDescription",
                         lpTranslate[0].wLanguage, lpTranslate[0].wCodePage);
        LPWSTR desc = NULL;
        UINT descLen = 0;
        if (pQuery(buf.data(), subBlock, (LPVOID*)&desc, &descLen) && desc && *desc) {
            return std::wstring(desc);
        }
    }
    return L"";
}

static void LookupAppMeta(const std::wstring& lowerKey, const std::wstring& exePath,
                          std::wstring& outName, HICON& outIcon) {
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    for (const auto& m : g_cachedAppMeta) {
        if (m.key == lowerKey) {
            outName = m.friendlyName;
            outIcon = m.hIcon;
            if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
            return;
        }
    }
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);

    std::wstring name = QueryExeFileDescription(exePath);
    if (name.empty()) {
        size_t sl = exePath.find_last_of(L"\\/");
        name = (sl != std::wstring::npos) ? exePath.substr(sl + 1) : exePath;
        if (name.size() > 4 && _wcsicmp(name.c_str() + name.size() - 4, L".exe") == 0) {
            name.resize(name.size() - 4);
        }
        if (!name.empty()) name[0] = (wchar_t)towupper(name[0]);
    }

    HICON hIcon = NULL;
    SHFILEINFOW sfi = {};
    if (SHGetFileInfoW(exePath.c_str(), 0, &sfi, sizeof(sfi), SHGFI_ICON | SHGFI_SMALLICON) && sfi.hIcon) {
        hIcon = sfi.hIcon;
    }

    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    g_cachedAppMeta.push_back({ lowerKey, name, hIcon });
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
    outName = name;
    outIcon = hIcon;
}

static void EnumEndpointAppSessions(IMMDevice* dev, std::vector<AppAudioSession>& sessions) {
    if (!dev) return;
    IAudioSessionManager2* mgr = NULL;
    if (FAILED(dev->Activate(__uuidof(IAudioSessionManager2), CLSCTX_ALL, NULL, (void**)&mgr)) || !mgr) return;

    IAudioSessionEnumerator* enumerator = NULL;
    if (SUCCEEDED(mgr->GetSessionEnumerator(&enumerator)) && enumerator) {
        int count = 0;
        enumerator->GetCount(&count);
        for (int i = 0; i < count; ++i) {
            IAudioSessionControl* ctl = NULL;
            if (FAILED(enumerator->GetSession(i, &ctl)) || !ctl) continue;

            AudioSessionState state = AudioSessionStateInactive;
            ctl->GetState(&state);
            if (state != AudioSessionStateExpired) {
                IAudioSessionControl2* ctl2 = NULL;
                ISimpleAudioVolume* sav = NULL;
                if (SUCCEEDED(ctl->QueryInterface(__uuidof(IAudioSessionControl2), (void**)&ctl2)) && ctl2) {
                    if (ctl2->IsSystemSoundsSession() != S_OK) {
                        DWORD pid = 0;
                        ctl2->GetProcessId(&pid);
                        if (pid != 0 && SUCCEEDED(ctl->QueryInterface(__uuidof(ISimpleAudioVolume), (void**)&sav)) && sav) {
                            wchar_t exeBuf[MAX_PATH] = {};
                            HANDLE hProc = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
                            if (hProc) {
                                DWORD cch = MAX_PATH;
                                QueryFullProcessImageNameW(hProc, 0, exeBuf, &cch);
                                CloseHandle(hProc);
                            }
                            if (exeBuf[0]) {
                                std::wstring exePath = exeBuf;
                                std::wstring lowerKey = exePath;
                                for (auto& ch : lowerKey) ch = (wchar_t)towlower(ch);

                                float vol = 1.0f;
                                BOOL mute = FALSE;
                                sav->GetMasterVolume(&vol);
                                sav->GetMute(&mute);
                                int volPct = (int)(vol * 100.0f + 0.5f);
                                if (volPct < 0) volPct = 0;
                                if (volPct > 100) volPct = 100;
                                bool isAct = (state == AudioSessionStateActive);

                                AppAudioSession* existing = NULL;
                                for (auto& s : sessions) {
                                    if (s.key == lowerKey) { existing = &s; break; }
                                }
                                if (existing) {
                                    if (std::find(existing->pids.begin(), existing->pids.end(), pid) == existing->pids.end()) {
                                        existing->pids.push_back(pid);
                                    }
                                    if (isAct && !existing->active) {
                                        existing->volume = volPct;
                                        existing->muted = (mute != FALSE);
                                        existing->active = true;
                                    } else if (isAct == existing->active) {
                                        if (volPct > existing->volume) existing->volume = volPct;
                                        existing->muted = existing->muted && (mute != FALSE);
                                    }
                                } else {
                                    std::wstring friendlyName;
                                    HICON hIcon = NULL;
                                    LookupAppMeta(lowerKey, exePath, friendlyName, hIcon);

                                    LPWSTR disp = NULL;
                                    if (SUCCEEDED(ctl->GetDisplayName(&disp)) && disp) {
                                        if (disp[0] && disp[0] != L'@' && wcschr(disp, L'\\') == NULL && wcslen(disp) < 40) {
                                            friendlyName = disp;
                                        }
                                        CoTaskMemFree(disp);
                                    }

                                    AppAudioSession app;
                                    app.key = lowerKey;
                                    app.exePath = exePath;
                                    app.name = friendlyName;
                                    app.pids.push_back(pid);
                                    app.volume = volPct;
                                    app.muted = (mute != FALSE);
                                    app.active = isAct;
                                    app.hIcon = hIcon;
                                    sessions.push_back(std::move(app));
                                }
                            }
                        }
                    }
                }
                if (sav) sav->Release();
                if (ctl2) ctl2->Release();
            }
            ctl->Release();
        }
        enumerator->Release();
    }
    mgr->Release();
}

static void RefreshAppAudioSessions() {
    std::vector<AppAudioSession> list;
    IMMDeviceEnumerator* en = NULL;
    if (FAILED(CoCreateInstance(__uuidof(MMDeviceEnumerator), NULL, CLSCTX_INPROC_SERVER,
                                __uuidof(IMMDeviceEnumerator), (void**)&en)) || !en) return;

    std::wstring consoleId;
    IMMDevice* devConsole = NULL;
    if (SUCCEEDED(en->GetDefaultAudioEndpoint(eRender, eConsole, &devConsole)) && devConsole) {
        LPWSTR id = NULL;
        if (SUCCEEDED(devConsole->GetId(&id)) && id) { consoleId = id; CoTaskMemFree(id); }
        EnumEndpointAppSessions(devConsole, list);
        devConsole->Release();
    }

    IMMDevice* devComm = NULL;
    if (SUCCEEDED(en->GetDefaultAudioEndpoint(eRender, eCommunications, &devComm)) && devComm) {
        LPWSTR id = NULL;
        std::wstring commId;
        if (SUCCEEDED(devComm->GetId(&id)) && id) { commId = id; CoTaskMemFree(id); }
        if (!commId.empty() && commId != consoleId) {
            EnumEndpointAppSessions(devComm, list);
        }
        devComm->Release();
    }
    en->Release();

    std::sort(list.begin(), list.end(), [](const AppAudioSession& a, const AppAudioSession& b) {
        if (a.active != b.active) return a.active > b.active;
        return _wcsicmp(a.name.c_str(), b.name.c_str()) < 0;
    });

    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    if (!g_qsDrag) {
        g_appAudioSessions = std::move(list);
    }
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
}

static void ApplyAppAudioSessionChange(const std::vector<DWORD>& targetPids, const std::wstring& targetKey,
                                       int setVolPct, int setMuteMode) {
    // setVolPct: >= 0 sets scalar volume; setMuteMode: -1 unchanged, 0 unmute, 1 mute
    IMMDeviceEnumerator* en = NULL;
    if (FAILED(CoCreateInstance(__uuidof(MMDeviceEnumerator), NULL, CLSCTX_INPROC_SERVER,
                                __uuidof(IMMDeviceEnumerator), (void**)&en)) || !en) return;

    ERole roles[2] = { eConsole, eCommunications };
    std::wstring seenId;
    for (int r = 0; r < 2; ++r) {
        IMMDevice* dev = NULL;
        if (FAILED(en->GetDefaultAudioEndpoint(eRender, roles[r], &dev)) || !dev) continue;
        LPWSTR id = NULL;
        std::wstring curId;
        if (SUCCEEDED(dev->GetId(&id)) && id) { curId = id; CoTaskMemFree(id); }
        if (r == 1 && curId == seenId) { dev->Release(); continue; }
        seenId = curId;

        IAudioSessionManager2* mgr = NULL;
        if (SUCCEEDED(dev->Activate(__uuidof(IAudioSessionManager2), CLSCTX_ALL, NULL, (void**)&mgr)) && mgr) {
            IAudioSessionEnumerator* enumerator = NULL;
            if (SUCCEEDED(mgr->GetSessionEnumerator(&enumerator)) && enumerator) {
                int count = 0;
                enumerator->GetCount(&count);
                for (int i = 0; i < count; ++i) {
                    IAudioSessionControl* ctl = NULL;
                    if (FAILED(enumerator->GetSession(i, &ctl)) || !ctl) continue;
                    IAudioSessionControl2* ctl2 = NULL;
                    if (SUCCEEDED(ctl->QueryInterface(__uuidof(IAudioSessionControl2), (void**)&ctl2)) && ctl2) {
                        DWORD pid = 0;
                        ctl2->GetProcessId(&pid);
                        bool match = (pid != 0 && std::find(targetPids.begin(), targetPids.end(), pid) != targetPids.end());
                        if (!match && pid != 0 && !targetKey.empty()) {
                            HANDLE hProc = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
                            if (hProc) {
                                wchar_t exeBuf[MAX_PATH] = {};
                                DWORD cch = MAX_PATH;
                                if (QueryFullProcessImageNameW(hProc, 0, exeBuf, &cch)) {
                                    std::wstring lk = exeBuf;
                                    for (auto& ch : lk) ch = (wchar_t)towlower(ch);
                                    if (lk == targetKey) match = true;
                                }
                                CloseHandle(hProc);
                            }
                        }
                        if (match) {
                            ISimpleAudioVolume* sav = NULL;
                            if (SUCCEEDED(ctl->QueryInterface(__uuidof(ISimpleAudioVolume), (void**)&sav)) && sav) {
                                if (setVolPct >= 0) {
                                    sav->SetMasterVolume((float)setVolPct / 100.0f, NULL);
                                }
                                if (setMuteMode >= 0) {
                                    sav->SetMute(setMuteMode ? TRUE : FALSE, NULL);
                                }
                                sav->Release();
                            }
                        }
                        ctl2->Release();
                    }
                    ctl->Release();
                }
                enumerator->Release();
            }
            mgr->Release();
        }
        dev->Release();
    }
    en->Release();
}

static bool SetAppVolumePercent(size_t idx, int pct) {
    if (pct < 0) pct = 0;
    if (pct > 100) pct = 100;
    std::vector<DWORD> pids;
    std::wstring key;
    bool changed = false;

    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    if (idx < g_appAudioSessions.size()) {
        AppAudioSession& s = g_appAudioSessions[idx];
        if (s.volume != pct || (pct > 0 && s.muted)) {
            s.volume = pct;
            if (pct > 0) s.muted = false;
            changed = true;
        }
        pids = s.pids;
        key = s.key;
    }
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);

    if (changed) {
        ApplyAppAudioSessionChange(pids, key, pct, (pct > 0) ? 0 : -1);
    }
    return changed;
}

static void ToggleAppMute(size_t idx) {
    std::vector<DWORD> pids;
    std::wstring key;
    bool newMuted = false;
    bool valid = false;

    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    if (idx < g_appAudioSessions.size()) {
        g_appAudioSessions[idx].muted = !g_appAudioSessions[idx].muted;
        newMuted = g_appAudioSessions[idx].muted;
        pids = g_appAudioSessions[idx].pids;
        key = g_appAudioSessions[idx].key;
        valid = true;
    }
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);

    if (valid) {
        ApplyAppAudioSessionChange(pids, key, -1, newMuted ? 1 : 0);
    }
}

// Undocumented-but-stable COM interface used by every third-party audio switcher.
struct IQsPolicyConfig : public IUnknown {
    virtual HRESULT STDMETHODCALLTYPE GetMixFormat(PCWSTR, void**) = 0;
    virtual HRESULT STDMETHODCALLTYPE GetDeviceFormat(PCWSTR, BOOL, void**) = 0;
    virtual HRESULT STDMETHODCALLTYPE ResetDeviceFormat(PCWSTR) = 0;
    virtual HRESULT STDMETHODCALLTYPE SetDeviceFormat(PCWSTR, void*, void*) = 0;
    virtual HRESULT STDMETHODCALLTYPE GetProcessingPeriod(PCWSTR, BOOL, INT64*, INT64*) = 0;
    virtual HRESULT STDMETHODCALLTYPE SetProcessingPeriod(PCWSTR, INT64*) = 0;
    virtual HRESULT STDMETHODCALLTYPE GetShareMode(PCWSTR, void*) = 0;
    virtual HRESULT STDMETHODCALLTYPE SetShareMode(PCWSTR, void*) = 0;
    virtual HRESULT STDMETHODCALLTYPE GetPropertyValue(PCWSTR, const PROPERTYKEY&, PROPVARIANT*) = 0;
    virtual HRESULT STDMETHODCALLTYPE SetPropertyValue(PCWSTR, const PROPERTYKEY&, PROPVARIANT*) = 0;
    virtual HRESULT STDMETHODCALLTYPE SetDefaultEndpoint(PCWSTR, ERole) = 0;
    virtual HRESULT STDMETHODCALLTYPE SetEndpointVisibility(PCWSTR, BOOL) = 0;
};
static const GUID kQsClsidPolicyConfig =
    { 0x870af99c, 0x171d, 0x4f9e, { 0xaf, 0x0d, 0xe6, 0x3d, 0xf4, 0x0c, 0x2b, 0xc9 } };
static const GUID kQsIidPolicyConfig =
    { 0xf8679f50, 0x850a, 0x41cf, { 0x9c, 0x72, 0x43, 0x0f, 0x29, 0x02, 0x90, 0xc8 } };

static void SetDefaultAudioDevice(const std::wstring& id) {
    IQsPolicyConfig* pc = NULL;
    if (SUCCEEDED(CoCreateInstance(kQsClsidPolicyConfig, NULL, CLSCTX_ALL,
                                   kQsIidPolicyConfig, (void**)&pc)) && pc) {
        pc->SetDefaultEndpoint(id.c_str(), eConsole);
        pc->SetDefaultEndpoint(id.c_str(), eMultimedia);
        pc->SetDefaultEndpoint(id.c_str(), eCommunications);
        pc->Release();
        RegisterAudioEndpointCallback();
    }
}

// ---- Wi-Fi helpers ----
static std::wstring QsSsidToWide(const DOT11_SSID& ssid) {
    wchar_t wbuf[64] = {};
    MultiByteToWideChar(CP_UTF8, 0, (LPCCH)ssid.ucSSID, (int)ssid.uSSIDLength, wbuf, 63);
    return wbuf;
}

static std::wstring QsSsidToHex(const DOT11_SSID& ssid) {
    static const wchar_t* hex = L"0123456789ABCDEF";
    std::wstring out;
    out.reserve(ssid.uSSIDLength * 2);
    for (ULONG i = 0; i < ssid.uSSIDLength && i < 32; ++i) {
        BYTE b = ssid.ucSSID[i];
        out.push_back(hex[(b >> 4) & 0xF]);
        out.push_back(hex[b & 0xF]);
    }
    return out;
}

static std::wstring QsXmlEscape(const std::wstring& s) {
    std::wstring out;
    out.reserve(s.size() + 16);
    for (wchar_t c : s) {
        switch (c) {
            case L'&':  out += L"&amp;"; break;
            case L'<':  out += L"&lt;"; break;
            case L'>':  out += L"&gt;"; break;
            case L'\"': out += L"&quot;"; break;
            case L'\'': out += L"&apos;"; break;
            default:    out.push_back(c); break;
        }
    }
    return out;
}

static void RefreshWifiNetworks(bool scan) {
    std::vector<WifiNet> nets;
    HANDLE h = NULL;
    DWORD ver = 0;
    g_wlanHaveIf = false;
    if (WlanOpenHandle(2, NULL, &ver, &h) == ERROR_SUCCESS) {
        PWLAN_INTERFACE_INFO_LIST ifs = NULL;
        if (WlanEnumInterfaces(h, NULL, &ifs) == ERROR_SUCCESS && ifs) {
            if (ifs->dwNumberOfItems > 0) {
                DWORD pick = 0;
                for (DWORD i = 0; i < ifs->dwNumberOfItems; ++i)
                    if (ifs->InterfaceInfo[i].isState == wlan_interface_state_connected) { pick = i; break; }
                g_wlanGuid = ifs->InterfaceInfo[pick].InterfaceGuid;
                g_wlanHaveIf = true;
                if (scan) WlanScan(h, &g_wlanGuid, NULL, NULL, NULL);
                PWLAN_AVAILABLE_NETWORK_LIST list = NULL;
                if (WlanGetAvailableNetworkList(h, &g_wlanGuid, 0, NULL, &list) == ERROR_SUCCESS && list) {
                    for (DWORD i = 0; i < list->dwNumberOfItems; ++i) {
                        const WLAN_AVAILABLE_NETWORK& n = list->Network[i];
                        WifiNet w = {};
                        w.ssid = QsSsidToWide(n.dot11Ssid);
                        if (w.ssid.empty()) continue;
                        w.ssidHex = QsSsidToHex(n.dot11Ssid);
                        w.profile = n.strProfileName;
                        w.quality = (int)n.wlanSignalQuality;
                        w.secured = n.bSecurityEnabled != FALSE;
                        w.connected = (n.dwFlags & WLAN_AVAILABLE_NETWORK_CONNECTED) != 0;
                        w.saved = (n.dwFlags & WLAN_AVAILABLE_NETWORK_HAS_PROFILE) != 0 && w.profile[0] != 0;
                        w.authAlgo = (DWORD)n.dot11DefaultAuthAlgorithm;
                        w.cipherAlgo = (DWORD)n.dot11DefaultCipherAlgorithm;
                        bool dup = false;
                        for (auto& e : nets) {
                            if (e.ssid == w.ssid) {
                                dup = true;
                                if (w.connected && !e.connected) e = w;
                                else if (w.saved && !e.saved && !e.connected) e = w;
                                else if (!e.connected && w.saved == e.saved && w.quality > e.quality) e = w;
                                break;
                            }
                        }
                        if (!dup) nets.push_back(w);
                    }
                    WlanFreeMemory(list);
                }
            }
            WlanFreeMemory(ifs);
        }
        WlanCloseHandle(h, NULL);
    }
    std::sort(nets.begin(), nets.end(), [](const WifiNet& a, const WifiNet& b) {
        if (a.connected != b.connected) return a.connected;
        return a.quality > b.quality;
    });
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    g_wifiNets = nets;
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
}

static void QsOpenUri(const wchar_t* uri) {
    ShellExecuteW(NULL, L"open", uri, NULL, NULL, SW_SHOWNORMAL);
}

static std::wstring BuildWlanProfileXml(const WifiNet& n, const std::wstring& password,
                                        const wchar_t* authOverride = NULL,
                                        const wchar_t* encOverride = NULL) {
    std::wstring escSsid = QsXmlEscape(n.ssid);
    std::wstring hexSsid = n.ssidHex;
    if (hexSsid.empty()) {
        int u8Len = WideCharToMultiByte(CP_UTF8, 0, n.ssid.c_str(), (int)n.ssid.size(), NULL, 0, NULL, NULL);
        std::string u8(u8Len, 0);
        WideCharToMultiByte(CP_UTF8, 0, n.ssid.c_str(), (int)n.ssid.size(), &u8[0], u8Len, NULL, NULL);
        DOT11_SSID tmp = {};
        tmp.uSSIDLength = std::min<ULONG>((ULONG)u8.size(), 32);
        memcpy(tmp.ucSSID, u8.data(), tmp.uSSIDLength);
        hexSsid = QsSsidToHex(tmp);
    }

    const wchar_t* authStr = L"WPA2PSK";
    const wchar_t* encStr = L"AES";
    if (!n.secured) {
        authStr = L"open";
        encStr = L"none";
    } else {
        if (n.authAlgo == DOT11_AUTH_ALGO_WPA_PSK) authStr = L"WPAPSK";
        else if (n.authAlgo == DOT11_AUTH_ALGO_80211_SHARED_KEY) authStr = L"shared";
        else if (n.authAlgo >= 9) authStr = L"WPA3SAE"; // WPA3-SAE
        else authStr = L"WPA2PSK";

        if (n.cipherAlgo == DOT11_CIPHER_ALGO_TKIP) encStr = L"TKIP";
        else if (n.cipherAlgo == DOT11_CIPHER_ALGO_WEP ||
                 n.cipherAlgo == DOT11_CIPHER_ALGO_WEP40 ||
                 n.cipherAlgo == DOT11_CIPHER_ALGO_WEP104) encStr = L"WEP";
        else encStr = L"AES";
    }
    if (authOverride) authStr = authOverride;
    if (encOverride) encStr = encOverride;

    std::wstring xml = L"<?xml version=\"1.0\"?>\r\n"
                       L"<WLANProfile xmlns=\"http://www.microsoft.com/networking/WLAN/profile/v1\">\r\n"
                       L"    <name>" + escSsid + L"</name>\r\n"
                       L"    <SSIDConfig>\r\n"
                       L"        <SSID>\r\n"
                       L"            <hex>" + hexSsid + L"</hex>\r\n"
                       L"            <name>" + escSsid + L"</name>\r\n"
                       L"        </SSID>\r\n"
                       L"    </SSIDConfig>\r\n"
                       L"    <connectionType>ESS</connectionType>\r\n"
                       L"    <connectionMode>auto</connectionMode>\r\n"
                       L"    <MSM>\r\n"
                       L"        <security>\r\n"
                       L"            <authEncryption>\r\n"
                       L"                <authentication>" + std::wstring(authStr) + L"</authentication>\r\n"
                       L"                <encryption>" + std::wstring(encStr) + L"</encryption>\r\n"
                       L"                <useOneX>false</useOneX>\r\n"
                       L"            </authEncryption>\r\n";
    if (n.secured) {
        std::wstring escPwd = QsXmlEscape(password);
        const wchar_t* keyType = (wcscmp(encStr, L"WEP") == 0) ? L"networkKey" : L"passPhrase";
        xml += L"            <sharedKey>\r\n"
               L"                <keyType>" + std::wstring(keyType) + L"</keyType>\r\n"
               L"                <protected>false</protected>\r\n"
               L"                <keyMaterial>" + escPwd + L"</keyMaterial>\r\n"
               L"            </sharedKey>\r\n";
    }
    xml += L"        </security>\r\n"
           L"    </MSM>\r\n"
           L"</WLANProfile>";
    return xml;
}

struct WifiConnectReq {
    WifiNet net;
    std::wstring password;
};

static DWORD WINAPI WifiConnectWorkerThread(LPVOID lpParam) {
    WifiConnectReq* req = (WifiConnectReq*)lpParam;
    if (!req) {
        InterlockedDecrement(&g_workers);
        return 0;
    }
    WifiNet n = req->net;
    std::wstring pwd = req->password;
    delete req;

    if (!g_wlanHaveIf || InterlockedCompareExchange(&g_statusStop, 0, 0)) {
        ClearConnectingWifiSsidIf(n.ssid);
        if (!InterlockedCompareExchange(&g_statusStop, 0, 0) && g_hQsWnd) {
            PostMessageW(g_hQsWnd, WM_QS_WIFI_DONE, 0, 0);
        }
        InterlockedDecrement(&g_workers);
        return 0;
    }

    HANDLE h = NULL;
    DWORD ver = 0;
    if (WlanOpenHandle(2, NULL, &ver, &h) == ERROR_SUCCESS && h) {
        if (n.connected) {
            WlanDisconnect(h, &g_wlanGuid, NULL);
            for (int step = 0; step < 12 && !InterlockedCompareExchange(&g_statusStop, 0, 0); ++step) {
                Sleep(250);
                if (InterlockedCompareExchange(&g_statusStop, 0, 0)) break;
                PollWifiStatus();
                if (!g_wifiConnected) break;
            }
        } else {
            bool createdNewProfile = false;
            std::wstring profileName = n.saved && !n.profile.empty() ? n.profile : n.ssid;
            if (!n.saved) {
                DWORD reason = 0;
                std::wstring xml = BuildWlanProfileXml(n, pwd);
                DWORD err = WlanSetProfile(h, &g_wlanGuid, 0, xml.c_str(), NULL, TRUE, NULL, &reason);
                if (err != ERROR_SUCCESS && n.secured) {
                    // Fallback to WPA2PSK + AES for WPA2/WPA3 transition networks
                    std::wstring xml2 = BuildWlanProfileXml(n, pwd, L"WPA2PSK", L"AES");
                    err = WlanSetProfile(h, &g_wlanGuid, 0, xml2.c_str(), NULL, TRUE, NULL, &reason);
                }
                if (err == ERROR_SUCCESS) {
                    createdNewProfile = true;
                }
            }

            if ((n.saved || createdNewProfile) && !InterlockedCompareExchange(&g_statusStop, 0, 0)) {
                WLAN_CONNECTION_PARAMETERS p = {};
                p.wlanConnectionMode = wlan_connection_mode_profile;
                p.strProfile = profileName.c_str();
                p.dot11BssType = dot11_BSS_type_any;
                if (WlanConnect(h, &g_wlanGuid, &p, NULL) == ERROR_SUCCESS) {
                    bool connectedOk = false;
                    for (int step = 0; step < 30 && !InterlockedCompareExchange(&g_statusStop, 0, 0); ++step) {
                        Sleep(300);
                        if (InterlockedCompareExchange(&g_statusStop, 0, 0)) break;
                        PollWifiStatus();
                        std::wstring curSsid;
                        if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
                        curSsid = g_wifiSsid;
                        if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
                        if (g_wifiConnected && curSsid == n.ssid) {
                            connectedOk = true;
                            break;
                        }
                    }
                    if (!connectedOk && createdNewProfile && n.secured &&
                        !InterlockedCompareExchange(&g_statusStop, 0, 0)) {
                        // Delete temporary profile on failed password attempt so user can retry
                        WlanDeleteProfile(h, &g_wlanGuid, profileName.c_str(), NULL);
                    }
                } else if (createdNewProfile && n.secured) {
                    WlanDeleteProfile(h, &g_wlanGuid, profileName.c_str(), NULL);
                }
            }
        }
        WlanCloseHandle(h, NULL);
    }

    if (!InterlockedCompareExchange(&g_statusStop, 0, 0)) {
        RefreshWifiNetworks(false);
        PollWifiStatus();
    }
    ClearConnectingWifiSsidIf(n.ssid);
    if (!InterlockedCompareExchange(&g_statusStop, 0, 0)) {
        if (g_hQsWnd) PostMessageW(g_hQsWnd, WM_QS_WIFI_DONE, 0, 0);
        if (g_hBarWnd) PostMessageW(g_hBarWnd, WM_STATUS_UPDATED, 0, 0);
    }
    InterlockedDecrement(&g_workers);
    return 0;
}

// ---- Brightness over WMI (direct COM, no PowerShell start-up delay) ----
static const GUID kQsClsidWbemLocator =
    { 0x4590f811, 0x1d3a, 0x11d0, { 0x89, 0x1f, 0x00, 0xaa, 0x00, 0x4b, 0x2e, 0x24 } };
static const GUID kQsIidWbemLocator =
    { 0xdc12a687, 0x737f, 0x11cf, { 0x88, 0x4d, 0x00, 0xaa, 0x00, 0x4b, 0x2e, 0x24 } };

static int s_wmiBriSupported = 0; // 0 = unknown, 1 = supported, -1 = unsupported

// setValue < 0 reads the current brightness into *out; otherwise sets it.
// Returns false when the WMI path is unavailable so callers can skip brightness.
static bool WmiBrightness(int setValue, int* out) {
    if (s_wmiBriSupported == -1) return false;
    bool ok = false;
    HRESULT hrInit = CoInitializeEx(NULL, COINIT_MULTITHREADED);
    IWbemLocator* loc = NULL;
    IWbemServices* svc = NULL;
    if (SUCCEEDED(CoCreateInstance(kQsClsidWbemLocator, NULL, CLSCTX_INPROC_SERVER,
                                   kQsIidWbemLocator, (void**)&loc)) && loc) {
        BSTR ns = SysAllocString(L"ROOT\\WMI");
        if (SUCCEEDED(loc->ConnectServer(ns, NULL, NULL, NULL, 0, NULL, NULL, &svc)) && svc) {
            CoSetProxyBlanket(svc, RPC_C_AUTHN_WINNT, RPC_C_AUTHZ_NONE, NULL,
                              RPC_C_AUTHN_LEVEL_CALL, RPC_C_IMP_LEVEL_IMPERSONATE, NULL, EOAC_NONE);
            BSTR wql = SysAllocString(L"WQL");
            if (setValue < 0) {
                BSTR q = SysAllocString(L"SELECT * FROM WmiMonitorBrightness");
                IEnumWbemClassObject* en = NULL;
                if (SUCCEEDED(svc->ExecQuery(wql, q, WBEM_FLAG_FORWARD_ONLY | WBEM_FLAG_RETURN_IMMEDIATELY,
                                             NULL, &en)) && en) {
                    IWbemClassObject* obj = NULL;
                    ULONG ret = 0;
                    if (SUCCEEDED(en->Next(2500, 1, &obj, &ret)) && ret && obj) {
                        VARIANT v;
                        VariantInit(&v);
                        if (SUCCEEDED(obj->Get(L"CurrentBrightness", 0, &v, NULL, NULL)) &&
                            SUCCEEDED(VariantChangeType(&v, &v, 0, VT_I4))) {
                            if (out) *out = (int)V_I4(&v);
                            ok = true;
                        }
                        VariantClear(&v);
                        obj->Release();
                    }
                    en->Release();
                }
                SysFreeString(q);
            } else {
                BSTR q = SysAllocString(L"SELECT * FROM WmiMonitorBrightnessMethods");
                IEnumWbemClassObject* en = NULL;
                if (SUCCEEDED(svc->ExecQuery(wql, q, WBEM_FLAG_FORWARD_ONLY | WBEM_FLAG_RETURN_IMMEDIATELY,
                                             NULL, &en)) && en) {
                    IWbemClassObject* obj = NULL;
                    ULONG ret = 0;
                    if (SUCCEEDED(en->Next(2500, 1, &obj, &ret)) && ret && obj) {
                        VARIANT path;
                        VariantInit(&path);
                        BSTR cls = SysAllocString(L"WmiMonitorBrightnessMethods");
                        BSTR method = SysAllocString(L"WmiSetBrightness");
                        IWbemClassObject* clsObj = NULL;
                        IWbemClassObject* inSig = NULL;
                        IWbemClassObject* inst = NULL;
                        if (SUCCEEDED(obj->Get(L"__PATH", 0, &path, NULL, NULL)) && path.vt == VT_BSTR &&
                            SUCCEEDED(svc->GetObject(cls, 0, NULL, &clsObj, NULL)) && clsObj &&
                            SUCCEEDED(clsObj->GetMethod(method, 0, &inSig, NULL)) && inSig &&
                            SUCCEEDED(inSig->SpawnInstance(0, &inst)) && inst) {
                            VARIANT t, b;
                            VariantInit(&t);
                            VariantInit(&b);
                            V_VT(&t) = VT_I4;
                            V_I4(&t) = 1;
                            V_VT(&b) = VT_UI1;
                            V_UI1(&b) = (BYTE)(setValue > 100 ? 100 : setValue);
                            inst->Put(L"Timeout", 0, &t, 0);
                            inst->Put(L"Brightness", 0, &b, 0);
                            ok = SUCCEEDED(svc->ExecMethod(path.bstrVal, method, 0, NULL, inst, NULL, NULL));
                        }
                        if (inst) inst->Release();
                        if (inSig) inSig->Release();
                        if (clsObj) clsObj->Release();
                        SysFreeString(cls);
                        SysFreeString(method);
                        VariantClear(&path);
                        obj->Release();
                    }
                    en->Release();
                }
                SysFreeString(q);
            }
            SysFreeString(wql);
            svc->Release();
        }
        SysFreeString(ns);
        loc->Release();
    }
    if (SUCCEEDED(hrInit)) CoUninitialize();
    if (setValue < 0) s_wmiBriSupported = ok ? 1 : -1;
    return ok;
}

// ---- Power mode (Windows "power mode" overlay schemes) and Energy Saver ----
static const GUID kPmEfficiency =
    { 0x961cc777, 0x2547, 0x4f9d, { 0x81, 0x74, 0x7d, 0x86, 0x18, 0x1b, 0x8a, 0x7a } };
static const GUID kPmBalanced = {};
static const GUID kPmBetterPerformance =
    { 0x3af9b8d9, 0x7c97, 0x431d, { 0xad, 0x78, 0x34, 0xa8, 0xbf, 0xea, 0x43, 0x9f } };
static const GUID kPmPerformance =
    { 0xded574b5, 0x45a0, 0x4f42, { 0x87, 0x37, 0x46, 0x34, 0x5c, 0x09, 0xc2, 0x38 } };
static const GUID kSubEnergySaver =
    { 0xde830923, 0xa562, 0x41af, { 0xa0, 0x86, 0xe3, 0xa2, 0xc6, 0xba, 0xd2, 0xda } };
static const GUID kEsBattThreshold =
    { 0xe69653ca, 0xcf7f, 0x4f05, { 0xaa, 0x73, 0xcb, 0x83, 0x3f, 0xa9, 0x0a, 0xd4 } };

typedef DWORD (WINAPI *PFN_PowerGetOverlay)(GUID*);
typedef DWORD (WINAPI *PFN_PowerSetOverlay)(const GUID*);
typedef DWORD (WINAPI *PFN_PowerGetActiveScheme)(HKEY, GUID**);
typedef DWORD (WINAPI *PFN_PowerReadDC)(HKEY, const GUID*, const GUID*, const GUID*, PDWORD);
typedef DWORD (WINAPI *PFN_PowerWriteDC)(HKEY, const GUID*, const GUID*, const GUID*, DWORD);
typedef DWORD (WINAPI *PFN_PowerWriteAC)(HKEY, const GUID*, const GUID*, const GUID*, DWORD);
typedef DWORD (WINAPI *PFN_PowerSetActiveScheme)(HKEY, const GUID*);

static HMODULE GetPowrProf() {
    static HMODULE m = LoadLibraryW(L"powrprof.dll");
    return m;
}

static bool IsEnergySaverActive() {
    return g_energySaverOn || g_energyAlways;
}

static void PollPowerMode() {
    HMODULE m = GetPowrProf();
    if (!m) { g_powerMode = -1; return; }
    PFN_PowerGetOverlay getActual = (PFN_PowerGetOverlay)GetProcAddress(m, "PowerGetActualOverlayScheme");
    PFN_PowerGetOverlay getUser = (PFN_PowerGetOverlay)GetProcAddress(m,
        g_batteryCharging ? "PowerGetUserConfiguredACPowerMode" : "PowerGetUserConfiguredDCPowerMode");
    GUID cur = {};
    bool ok = (getUser && getUser(&cur) == ERROR_SUCCESS) ||
              (getActual && getActual(&cur) == ERROR_SUCCESS);
    if (ok) {
        if (IsEqualGUID(cur, kPmEfficiency)) g_powerMode = 0;
        else if (IsEqualGUID(cur, kPmPerformance) || IsEqualGUID(cur, kPmBetterPerformance)) g_powerMode = 2;
        else g_powerMode = 1;
    } else {
        g_powerMode = -1;
    }
}

static void SetPowerMode(int mode) {
    if (IsEnergySaverActive()) return;
    HMODULE m = GetPowrProf();
    if (!m) return;
    PFN_PowerSetOverlay setActive = (PFN_PowerSetOverlay)GetProcAddress(m, "PowerSetActiveOverlayScheme");
    PFN_PowerSetOverlay setAC = (PFN_PowerSetOverlay)GetProcAddress(m, "PowerSetUserConfiguredACPowerMode");
    PFN_PowerSetOverlay setDC = (PFN_PowerSetOverlay)GetProcAddress(m, "PowerSetUserConfiguredDCPowerMode");
    const GUID* g = (mode == 0) ? &kPmEfficiency : (mode == 2 ? &kPmPerformance : &kPmBalanced);
    bool ok = false;
    if (setAC) {
        DWORD r = setAC(g);
        if (r != ERROR_SUCCESS && mode == 2) r = setAC(&kPmBetterPerformance);
        if (r == ERROR_SUCCESS) ok = true;
    }
    if (setDC) {
        DWORD r = setDC(g);
        if (r != ERROR_SUCCESS && mode == 2) r = setDC(&kPmBetterPerformance);
        if (r == ERROR_SUCCESS) ok = true;
    }
    if (setActive) {
        DWORD r = setActive(g);
        if (r != ERROR_SUCCESS && mode == 2) r = setActive(&kPmBetterPerformance);
        if (r == ERROR_SUCCESS) ok = true;
    }
    if (ok) g_powerMode = mode;
}

static void PollEnergySaverSetting() {
    HMODULE m = GetPowrProf();
    if (!m) return;
    PFN_PowerGetActiveScheme getScheme = (PFN_PowerGetActiveScheme)GetProcAddress(m, "PowerGetActiveScheme");
    PFN_PowerReadDC readDC = (PFN_PowerReadDC)GetProcAddress(m, "PowerReadDCValueIndex");
    if (!getScheme || !readDC) return;
    GUID* scheme = NULL;
    if (getScheme(NULL, &scheme) == ERROR_SUCCESS && scheme) {
        DWORD v = 0;
        if (readDC(NULL, scheme, &kSubEnergySaver, &kEsBattThreshold, &v) == ERROR_SUCCESS)
            g_energyAlways = (v >= 100);
        LocalFree(scheme);
    }
}

typedef NTSTATUS (NTAPI *PFN_RtlPublishWnfStateData)(
    WNF_STATE_NAME StateName,
    const VOID* TypeId,
    const VOID* Buffer,
    ULONG Length,
    const VOID* ExplicitScope
);

// Energy Saver on = turn on whenever running on battery or publish WNF override;
// off = publish WNF override to disable and clear thresholds.
static void ToggleEnergySaver() {
    bool turnOn = !IsEnergySaverActive();

    // 1. Windows 11 24H2+ native Energy Saver override via WNF
    HMODULE ntdll = GetModuleHandleW(L"ntdll.dll");
    if (ntdll) {
        PFN_RtlPublishWnfStateData pub = (PFN_RtlPublishWnfStateData)GetProcAddress(ntdll, "RtlPublishWnfStateData");
        if (pub) {
            unsigned __int64 wnfId = 0x41C6013DA3BC3075ULL; // WNF_PO_ENERGY_SAVER_OVERRIDE
            WNF_STATE_NAME sn = *(WNF_STATE_NAME*)&wnfId;
            DWORD val = turnOn ? 1 : 2; // 1 = enable, 2 = disable
            pub(sn, NULL, &val, sizeof(val), NULL);
        }
    }

    // 2. Also update traditional battery saver threshold schemes
    HMODULE m = GetPowrProf();
    if (m) {
        PFN_PowerGetActiveScheme getScheme = (PFN_PowerGetActiveScheme)GetProcAddress(m, "PowerGetActiveScheme");
        PFN_PowerWriteDC writeDC = (PFN_PowerWriteDC)GetProcAddress(m, "PowerWriteDCValueIndex");
        PFN_PowerWriteAC writeAC = (PFN_PowerWriteAC)GetProcAddress(m, "PowerWriteACValueIndex");
        PFN_PowerSetActiveScheme setScheme = (PFN_PowerSetActiveScheme)GetProcAddress(m, "PowerSetActiveScheme");
        if (getScheme && writeDC && setScheme) {
            GUID* scheme = NULL;
            if (getScheme(NULL, &scheme) == ERROR_SUCCESS && scheme) {
                writeDC(NULL, scheme, &kSubEnergySaver, &kEsBattThreshold, turnOn ? 100 : 0);
                if (writeAC) writeAC(NULL, scheme, &kSubEnergySaver, &kEsBattThreshold, turnOn ? 100 : 0);
                setScheme(NULL, scheme);
                LocalFree(scheme);
            }
        }
    }

    // 3. Immediately reflect state in local cache
    g_energyAlways = turnOn;
    g_energySaverOn = turnOn;
}

// ---- Project / Display Topology ----
static int g_projTopology = 1; // 1 Internal, 2 Clone/Duplicate, 3 Extend, 4 External

static void PollDisplayTopology() {
    UINT32 pathCount = 0, modeCount = 0;
    if (GetDisplayConfigBufferSizes(QDC_ONLY_ACTIVE_PATHS, &pathCount, &modeCount) == ERROR_SUCCESS && pathCount > 0) {
        std::vector<DISPLAYCONFIG_PATH_INFO> paths(pathCount);
        std::vector<DISPLAYCONFIG_MODE_INFO> modes(modeCount);
        DISPLAYCONFIG_TOPOLOGY_ID topo = (DISPLAYCONFIG_TOPOLOGY_ID)0;
        if (QueryDisplayConfig(QDC_DATABASE_CURRENT, &pathCount, paths.data(), &modeCount, modes.data(), &topo) == ERROR_SUCCESS) {
            if (topo == DISPLAYCONFIG_TOPOLOGY_INTERNAL) g_projTopology = 1;
            else if (topo == DISPLAYCONFIG_TOPOLOGY_CLONE) g_projTopology = 2;
            else if (topo == DISPLAYCONFIG_TOPOLOGY_EXTEND) g_projTopology = 3;
            else if (topo == DISPLAYCONFIG_TOPOLOGY_EXTERNAL) g_projTopology = 4;
        }
    }
}

static void SetDisplayTopology(int topoId) {
    UINT32 flags = SDC_APPLY;
    if (topoId == 1) flags |= SDC_TOPOLOGY_INTERNAL;
    else if (topoId == 2) flags |= SDC_TOPOLOGY_CLONE;
    else if (topoId == 3) flags |= SDC_TOPOLOGY_EXTEND;
    else if (topoId == 4) flags |= SDC_TOPOLOGY_EXTERNAL;
    else return;
    if (SetDisplayConfig(0, NULL, 0, NULL, flags) == ERROR_SUCCESS) {
        g_projTopology = topoId;
    }
}

// ---------------------------------------------------------
// System Tray / Hidden Icons Engine
// ---------------------------------------------------------
using SharedIcon = std::shared_ptr<HICON__>;
static std::atomic<uint64_t> g_nextTrayIconSeq{1};

struct TrayItem {
    std::wstring idKey;
    std::wstring exeName;
    std::wstring exePath;
    std::wstring tooltip;
    HWND hWnd = NULL;
    UINT uID = 0;
    UINT uCallbackMsg = 0;
    UINT uVersion = 0;
    bool hasExplicitVersion = false;
    bool hasGuid = false;
    GUID guidItem = {};
    SharedIcon icon;
    uint64_t iconSeq = 0;
    std::vector<BYTE> pngBytes;
    bool hidden = false;
};

static std::vector<TrayItem> g_liveTrayItems;
static std::vector<TrayItem> g_trayItems;
static HHOOK g_hTrayCallWndHook = NULL;
static HWND g_hHookedTrayWnd = NULL;
static volatile LONG g_trayHookActiveCalls = 0;

#define STATUS_REQ_WIFI_SCAN   0x01
#define STATUS_REQ_WIFI_FAST   0x02
#define STATUS_REQ_BT          0x04
#define STATUS_REQ_AUDIO       0x08
#define STATUS_REQ_TRAY        0x10
#define STATUS_REQ_BRIGHTNESS  0x20
#define STATUS_REQ_TRAY_RESYNC 0x40

static void RequestStatusUpdate(LONG flags);

static std::wstring ExtractBaseExeName(const std::wstring& path) {
    size_t pos = path.find_last_of(L"\\/");
    std::wstring name = (pos != std::wstring::npos) ? path.substr(pos + 1) : path;
    for (auto& ch : name) ch = (wchar_t)towlower(ch);
    return name;
}

static std::wstring FriendlyAppNameFromExe(const std::wstring& exeName) {
    std::wstring base = exeName;
    if (base.size() > 4 && base.substr(base.size() - 4) == L".exe") {
        base = base.substr(0, base.size() - 4);
    }
    if (!base.empty()) base[0] = (wchar_t)towupper(base[0]);
    return base;
}

static LRESULT CALLBACK TrayCallWndProc(int nCode, WPARAM wParam, LPARAM lParam) {
    InterlockedIncrement(&g_trayHookActiveCalls);
    HHOOK hHookSnap = (HHOOK)InterlockedCompareExchangePointer((PVOID*)&g_hTrayCallWndHook, NULL, NULL);
    if (InterlockedCompareExchange(&g_statusStop, 0, 0) != 0 ||
        InterlockedCompareExchange(&g_isShuttingDown, 0, 0) != 0) {
        LRESULT r = CallNextHookEx(hHookSnap, nCode, wParam, lParam);
        InterlockedDecrement(&g_trayHookActiveCalls);
        return r;
    }
    if (nCode >= 0 && lParam) {
        CWPSTRUCT* cwp = (CWPSTRUCT*)lParam;
        if (cwp->message == WM_COPYDATA && cwp->lParam) {
            COPYDATASTRUCT* cds = (COPYDATASTRUCT*)cwp->lParam;
            if (cds->dwData == 1 && cds->cbData >= 0x24 && cds->lpData) {
                const BYTE* p = (const BYTE*)cds->lpData;
                DWORD sig = 0, cmd = 0;
                memcpy(&sig, p + 0x00, sizeof(DWORD));
                memcpy(&cmd, p + 0x04, sizeof(DWORD));
                if (sig == 0x34753423) {
                    ULONG32 rawWnd = 0, rawIcon = 0;
                    UINT uID = 0, uFlags = 0, uCallback = 0, uVersion = 0;
                    DWORD dwState = 0;
                    GUID guidItem = {};
                    memcpy(&rawWnd, p + 0x0C, sizeof(ULONG32));
                    memcpy(&uID, p + 0x10, sizeof(UINT));
                    memcpy(&uFlags, p + 0x14, sizeof(UINT));
                    memcpy(&uCallback, p + 0x18, sizeof(UINT));
                    memcpy(&rawIcon, p + 0x1C, sizeof(ULONG32));
                    if (cds->cbData >= 0x124) memcpy(&dwState, p + 0x120, sizeof(DWORD));
                    if (cds->cbData >= 0x32C) memcpy(&uVersion, p + 0x328, sizeof(UINT));
                    bool pktHasGuid = false;
                    if ((uFlags & NIF_GUID) && cds->cbData >= 0x3C0) {
                        memcpy(&guidItem, p + 0x3B0, sizeof(GUID));
                        GUID zeroGuid = {};
                        pktHasGuid = !IsEqualGUID(guidItem, zeroGuid);
                    }
                    HWND hWnd = (HWND)(ULONG_PTR)rawWnd;
                    HICON hIcon = (HICON)(ULONG_PTR)rawIcon;

                    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
                    if (cmd == NIM_DELETE) {
                        for (auto it = g_liveTrayItems.begin(); it != g_liveTrayItems.end(); ++it) {
                            bool match = (pktHasGuid && it->hasGuid && IsEqualGUID(it->guidItem, guidItem)) ||
                                         (it->hWnd == hWnd && it->uID == uID);
                            if (match) {
                                g_liveTrayItems.erase(it);
                                break;
                            }
                        }
                    } else if (cmd == NIM_ADD || cmd == NIM_MODIFY || cmd == NIM_SETVERSION) {
                        TrayItem* item = NULL;
                        for (auto& existing : g_liveTrayItems) {
                            bool match = (pktHasGuid && existing.hasGuid && IsEqualGUID(existing.guidItem, guidItem)) ||
                                         (hWnd && existing.hWnd == hWnd && existing.uID == uID);
                            if (match) {
                                item = &existing;
                                break;
                            }
                        }
                        if (!item && hWnd) {
                            g_liveTrayItems.push_back(TrayItem{});
                            item = &g_liveTrayItems.back();
                            item->hWnd = hWnd;
                            item->uID = uID;
                        }
                        if (item) {
                            if (hWnd) item->hWnd = hWnd;
                            if (pktHasGuid) {
                                item->hasGuid = true;
                                item->guidItem = guidItem;
                            }
                            if (cmd == NIM_SETVERSION) {
                                item->uVersion = (uVersion <= 4) ? uVersion : 0;
                                item->hasExplicitVersion = true;
                            } else {
                                if ((uFlags & NIF_MESSAGE) && uCallback) item->uCallbackMsg = uCallback;
                                // NIF_SHOWTIP (0x80) is strictly a NOTIFYICON_VERSION_4 flag in Win32
                                if ((uFlags & 0x00000080 /*NIF_SHOWTIP*/) && !item->hasExplicitVersion) {
                                    item->uVersion = 4;
                                    item->hasExplicitVersion = true;
                                } else if (cds->cbData >= 0x32C && uVersion >= 1 && uVersion <= 4 && !item->hasExplicitVersion) {
                                    item->uVersion = uVersion;
                                    item->hasExplicitVersion = true;
                                }
                                if ((uFlags & NIF_TIP) && cds->cbData >= 0x22) {
                                    size_t maxChars = std::min<size_t>(128, (cds->cbData - 0x20) / sizeof(WCHAR));
                                    if (maxChars > 0) {
                                        wchar_t tipBuf[129] = {};
                                        memcpy(tipBuf, p + 0x20, maxChars * sizeof(WCHAR));
                                        tipBuf[maxChars] = L'\0';
                                        if (tipBuf[0]) item->tooltip = tipBuf;
                                    }
                                }
                                if ((uFlags & NIF_STATE) && cds->cbData >= 0x124) {
                                    item->hidden = (dwState & NIS_HIDDEN) != 0;
                                }
                                if ((uFlags & NIF_ICON) && hIcon) {
                                    HICON hCopy = CopyIcon(hIcon);
                                    if (hCopy) {
                                        item->icon = SharedIcon(hCopy, [](HICON h) {
                                            if (h) DestroyIcon(h);
                                        });
                                        item->iconSeq = g_nextTrayIconSeq.fetch_add(1, std::memory_order_relaxed);
                                    }
                                }
                            }
                            if (item->exeName.empty() && item->hWnd && IsWindow(item->hWnd)) {
                                DWORD pid = 0;
                                GetWindowThreadProcessId(item->hWnd, &pid);
                                if (pid) {
                                    HANDLE hProc = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
                                    if (hProc) {
                                        wchar_t exeBuf[MAX_PATH] = {};
                                        DWORD cch = MAX_PATH;
                                        if (QueryFullProcessImageNameW(hProc, 0, exeBuf, &cch)) {
                                            item->exePath = exeBuf;
                                            item->exeName = ExtractBaseExeName(exeBuf);
                                        }
                                        CloseHandle(hProc);
                                    }
                                }
                            }
                        }
                    }
                    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
                }
            }
        }
    }
    LRESULT res = CallNextHookEx(hHookSnap, nCode, wParam, lParam);
    InterlockedDecrement(&g_trayHookActiveCalls);
    return res;
}

static void RemoveTrayCallWndHookSafely() {
    HHOOK hHook = (HHOOK)InterlockedExchangePointer((PVOID*)&g_hTrayCallWndHook, NULL);
    HWND hTray = (HWND)InterlockedExchangePointer((PVOID*)&g_hHookedTrayWnd, NULL);
    if (hHook) {
        UnhookWindowsHookEx(hHook);
        if (hTray && IsWindow(hTray)) {
            DWORD_PTR dummy = 0;
            SendMessageTimeoutW(hTray, WM_NULL, 0, 0, SMTO_ABORTIFHUNG | SMTO_NORMAL, 150, &dummy);
        }
    }
    for (int i = 0; i < 200 && InterlockedCompareExchange(&g_trayHookActiveCalls, 0, 0) > 0; ++i) {
        Sleep(1);
    }
}

static bool EnsureTrayCallWndHook() {
    if (InterlockedCompareExchange(&g_statusStop, 0, 0) != 0 ||
        InterlockedCompareExchange(&g_isShuttingDown, 0, 0) != 0) {
        return false;
    }
    HWND hTray = FindWindowW(L"Shell_TrayWnd", NULL);
    if (!hTray) return false;
    if (g_hTrayCallWndHook && g_hHookedTrayWnd == hTray && IsWindow(hTray)) {
        return true;
    }
    if (g_hTrayCallWndHook) {
        RemoveTrayCallWndHookSafely();
    }
    DWORD trayPid = 0;
    DWORD trayTid = GetWindowThreadProcessId(hTray, &trayPid);
    if (trayTid != 0 && trayPid == GetCurrentProcessId()) {
        HHOOK hNew = SetWindowsHookExW(WH_CALLWNDPROC, TrayCallWndProc, NULL, trayTid);
        if (hNew) {
            InterlockedExchangePointer((PVOID*)&g_hHookedTrayWnd, hTray);
            InterlockedExchangePointer((PVOID*)&g_hTrayCallWndHook, hNew);
            RequestStatusUpdate(STATUS_REQ_TRAY_RESYNC | STATUS_REQ_TRAY);
            return true;
        }
    }
    return false;
}

struct TaskbarPingCtx {
    DWORD selfPid;
    DWORD targetPid;
    UINT msg;
};

static BOOL CALLBACK TaskbarPingEnumProc(HWND hwnd, LPARAM lParam) {
    const auto* ctx = reinterpret_cast<const TaskbarPingCtx*>(lParam);
    DWORD pid = 0;
    GetWindowThreadProcessId(hwnd, &pid);
    if (pid && pid != ctx->selfPid && (ctx->targetPid == 0 || pid == ctx->targetPid)) {
        SendNotifyMessageW(hwnd, ctx->msg, 0, 0);
    }
    return TRUE;
}

static void SendTaskbarCreatedToProcess(DWORD targetPid) {
    if (!g_wmTaskbarCreated) g_wmTaskbarCreated = RegisterWindowMessageW(L"TaskbarCreated");
    if (!g_wmTaskbarCreated) return;
    DWORD selfPid = GetCurrentProcessId();
    if (targetPid == selfPid) return;

    TaskbarPingCtx ctx = { selfPid, targetPid, g_wmTaskbarCreated };
    EnumWindows(TaskbarPingEnumProc, reinterpret_cast<LPARAM>(&ctx));

    HWND hMsg = NULL;
    while ((hMsg = FindWindowExW(HWND_MESSAGE, hMsg, NULL, NULL)) != NULL) {
        DWORD pid = 0;
        GetWindowThreadProcessId(hMsg, &pid);
        if (pid && pid != selfPid && (targetPid == 0 || pid == targetPid)) {
            SendNotifyMessageW(hMsg, g_wmTaskbarCreated, 0, 0);
        }
    }
}

static void BroadcastTaskbarCreatedToTrayApps() {
    SendTaskbarCreatedToProcess(0);
}

struct RunningTrayProc {
    DWORD pid;
    std::wstring exeName;
    std::wstring fullExePath;
    HWND mainHwnd;
};

static BOOL CALLBACK FindProcMainWindowProc(HWND hwnd, LPARAM lParam) {
    auto* procs = (std::vector<RunningTrayProc>*)lParam;
    if (!IsWindowVisible(hwnd)) return TRUE;
    DWORD pid = 0;
    GetWindowThreadProcessId(hwnd, &pid);
    for (auto& p : *procs) {
        if (p.pid == pid && !p.mainHwnd) {
            p.mainHwnd = hwnd;
        }
    }
    return TRUE;
}

static void RefreshTrayIconsList() {
    std::vector<RunningTrayProc> running;
    HANDLE hSnap = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);
    if (hSnap != INVALID_HANDLE_VALUE) {
        PROCESSENTRY32W pe = { sizeof(pe) };
        if (Process32FirstW(hSnap, &pe)) {
            do {
                std::wstring name = pe.szExeFile;
                for (auto& ch : name) ch = (wchar_t)towlower(ch);
                if (name == L"explorer.exe" || name == L"svchost.exe" || name == L"conhost.exe") continue;
                std::wstring fullPath;
                HANDLE hProc = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pe.th32ProcessID);
                if (hProc) {
                    wchar_t exeBuf[MAX_PATH] = {};
                    DWORD cch = MAX_PATH;
                    if (QueryFullProcessImageNameW(hProc, 0, exeBuf, &cch)) {
                        fullPath = exeBuf;
                    }
                    CloseHandle(hProc);
                }
                running.push_back({ pe.th32ProcessID, name, fullPath, NULL });
            } while (Process32NextW(hSnap, &pe));
        }
        CloseHandle(hSnap);
    }
    EnumWindows(FindProcMainWindowProc, (LPARAM)&running);

    std::vector<TrayItem> liveCopy;
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    for (auto it = g_liveTrayItems.begin(); it != g_liveTrayItems.end();) {
        if (!it->hWnd || !IsWindow(it->hWnd)) {
            it = g_liveTrayItems.erase(it);
        } else {
            if (!it->hidden) liveCopy.push_back(*it);
            ++it;
        }
    }
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);

    std::vector<TrayItem> merged;

    // 1. Add all live-hooked non-explorer tray icons
    for (const auto& lv : liveCopy) {
        if (lv.exeName == L"explorer.exe") continue;
        merged.push_back(lv);
    }

    // 2. Supplement with HKCU\Control Panel\NotifyIconSettings for any running tray app
    //    or to enrich PNG snapshots/tooltips on existing items.
    std::vector<DWORD> pidsToPing;
    HKEY hRoot = NULL;
    if (RegOpenKeyExW(HKEY_CURRENT_USER, L"Control Panel\\NotifyIconSettings", 0, KEY_READ, &hRoot) == ERROR_SUCCESS) {
        wchar_t subKeyName[256];
        DWORD idx = 0, nameLen = 256;
        while (RegEnumKeyExW(hRoot, idx++, subKeyName, &nameLen, NULL, NULL, NULL, NULL) == ERROR_SUCCESS) {
            HKEY hSub = NULL;
            if (RegOpenKeyExW(hRoot, subKeyName, 0, KEY_READ, &hSub) == ERROR_SUCCESS) {
                wchar_t exePath[512] = {};
                DWORD sz = sizeof(exePath), type = 0;
                if (RegQueryValueExW(hSub, L"ExecutablePath", NULL, &type, (LPBYTE)exePath, &sz) == ERROR_SUCCESS) {
                    std::wstring baseExe = ExtractBaseExeName(exePath);
                    HWND procHwnd = NULL;
                    DWORD procPid = 0;
                    std::wstring realExePath = exePath;
                    bool isRunning = false;
                    for (const auto& rp : running) {
                        if (rp.exeName == baseExe) {
                            isRunning = true;
                            if (!procPid) procPid = rp.pid;
                            if (rp.mainHwnd) procHwnd = rp.mainHwnd;
                            if (!rp.fullExePath.empty()) realExePath = rp.fullExePath;
                            break;
                        }
                    }
                    if (isRunning) {
                        DWORD iconSize = 0;
                        if (RegQueryValueExW(hSub, L"IconSnapshot", NULL, &type, NULL, &iconSize) == ERROR_SUCCESS && iconSize > 0) {
                            std::vector<BYTE> png(iconSize);
                            if (RegQueryValueExW(hSub, L"IconSnapshot", NULL, &type, png.data(), &iconSize) == ERROR_SUCCESS) {
                                wchar_t tip[256] = {};
                                DWORD tipSz = sizeof(tip);
                                RegQueryValueExW(hSub, L"InitialTooltip", NULL, &type, (LPBYTE)tip, &tipSz);
                                DWORD uid = 0, uidSz = sizeof(uid);
                                bool hasRegUid = (RegQueryValueExW(hSub, L"UID", NULL, &type, (LPBYTE)&uid, &uidSz) == ERROR_SUCCESS);
                                wchar_t guidStr[64] = {};
                                DWORD guidSz = sizeof(guidStr);
                                GUID regGuid = {};
                                bool hasRegGuid = (RegQueryValueExW(hSub, L"IconGuid", NULL, &type, (LPBYTE)guidStr, &guidSz) == ERROR_SUCCESS &&
                                                   SUCCEEDED(CLSIDFromString(guidStr, &regGuid)));

                                bool matchedExisting = false;
                                for (auto& m : merged) {
                                    if (m.exeName == baseExe) {
                                        bool exactIdMatch = (hasRegGuid && m.hasGuid && IsEqualGUID(m.guidItem, regGuid)) ||
                                                            (hasRegUid && m.uID == uid);
                                        if (exactIdMatch || m.pngBytes.empty()) {
                                            if (m.pngBytes.empty() || exactIdMatch) m.pngBytes = png;
                                            if ((m.tooltip.empty() || exactIdMatch) && tip[0]) m.tooltip = tip;
                                        }
                                        if (m.exePath.empty() || m.exePath[0] == L'{') m.exePath = realExePath;
                                        matchedExisting = true;
                                    }
                                }
                                if (!matchedExisting) {
                                    TrayItem item;
                                    item.idKey = subKeyName;
                                    item.exeName = baseExe;
                                    item.exePath = realExePath;
                                    item.tooltip = tip[0] ? tip : FriendlyAppNameFromExe(baseExe);
                                    item.uID = uid;
                                    item.hasGuid = hasRegGuid;
                                    item.guidItem = regGuid;
                                    item.hWnd = procHwnd;
                                    item.pngBytes = std::move(png);
                                    merged.push_back(std::move(item));
                                    if (procPid && g_hTrayCallWndHook &&
                                        std::find(pidsToPing.begin(), pidsToPing.end(), procPid) == pidsToPing.end()) {
                                        pidsToPing.push_back(procPid);
                                    }
                                }
                            }
                        }
                    }
                }
                RegCloseKey(hSub);
            }
            nameLen = 256;
        }
        RegCloseKey(hRoot);
    }

    for (DWORD pid : pidsToPing) {
        SendTaskbarCreatedToProcess(pid);
    }

    for (auto& m : merged) {
        if (m.tooltip.empty()) m.tooltip = FriendlyAppNameFromExe(m.exeName);
        // Trim multi-line tooltips to first line for clean UI display
        size_t nl = m.tooltip.find_first_of(L"\r\n");
        if (nl != std::wstring::npos) m.tooltip = m.tooltip.substr(0, nl);
    }

    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    g_trayItems = std::move(merged);
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
}

struct CachedTrayBmp {
    std::wstring key;
    size_t pngLen;
    uint64_t iconSeq;
    int physSz;
    Bitmap* bmp;
};
static std::vector<CachedTrayBmp> g_trayBmpCache;

static void ClearTrayBmpCache() {
    for (auto& e : g_trayBmpCache) {
        if (e.bmp) delete e.bmp;
    }
    g_trayBmpCache.clear();
}

// Single-threaded (BarThread only) pre-scaled tray icon cache rasterized at physical
// monitor DPI so PNG/HICON decoding happens once per icon and stays sharp on 2K/4K.
static void DrawTrayItemIcon(Graphics* g, const TrayItem& item, RectF dstRect) {
    if (!g) return;

    float s = std::max(0.75f, g_renderScale);
    int physSz = std::max(16, (int)lroundf(dstRect.Width * s));
    std::wstring key = item.idKey + L"|" + item.exeName + L"|" + std::to_wstring(item.uID);
    for (const auto& entry : g_trayBmpCache) {
        if (entry.key == key && entry.pngLen == item.pngBytes.size() &&
            entry.iconSeq == item.iconSeq && entry.physSz == physSz) {
            if (entry.bmp) {
                DrawCrispBitmap1To1(g, entry.bmp, dstRect.X + dstRect.Width * 0.5f, dstRect.Y + dstRect.Height * 0.5f, s);
            }
            return;
        }
    }

    Bitmap* cached = new Bitmap(physSz, physSz, PixelFormat32bppPARGB);
    cached->SetResolution(96.0f, 96.0f);
    bool decoded = false;
    {
        Graphics tg(cached);
        tg.SetSmoothingMode(SmoothingModeHighQuality);
        tg.SetInterpolationMode(InterpolationModeHighQualityBicubic);
        tg.SetPixelOffsetMode(PixelOffsetModeHighQuality);
        tg.Clear(Color(0, 0, 0, 0));

        if (!item.pngBytes.empty()) {
            HGLOBAL hMem = GlobalAlloc(GMEM_MOVEABLE, item.pngBytes.size());
            if (hMem) {
                void* pMem = GlobalLock(hMem);
                if (pMem) {
                    memcpy(pMem, item.pngBytes.data(), item.pngBytes.size());
                    GlobalUnlock(hMem);
                    IStream* pStream = NULL;
                    if (SUCCEEDED(CreateStreamOnHGlobal(hMem, TRUE, &pStream)) && pStream) {
                        Bitmap* src = Bitmap::FromStream(pStream);
                        if (src && src->GetLastStatus() == Ok) {
                            tg.DrawImage(src, RectF(0.0f, 0.0f, (REAL)physSz, (REAL)physSz));
                            decoded = true;
                        }
                        if (src) delete src;
                        pStream->Release();
                    } else {
                        GlobalFree(hMem);
                    }
                } else {
                    GlobalFree(hMem);
                }
            }
        }
        if (!decoded && item.icon) {
            Bitmap* src = Bitmap::FromHICON(item.icon.get());
            if (src && src->GetLastStatus() == Ok) {
                tg.DrawImage(src, RectF(0.0f, 0.0f, (REAL)physSz, (REAL)physSz));
                decoded = true;
            }
            if (src) delete src;
        }
    }
    if (!decoded) {
        delete cached;
        cached = NULL;
    }
    if (g_trayBmpCache.size() > 96) {
        ClearTrayBmpCache();
    }
    g_trayBmpCache.push_back({ key, item.pngBytes.size(), item.iconSeq, physSz, cached });
    if (cached) {
        DrawCrispBitmap1To1(g, cached, dstRect.X + dstRect.Width * 0.5f, dstRect.Y + dstRect.Height * 0.5f, s);
    }
}

void CloseQuickSettings();

static void ActivateTrayIcon(size_t idx, bool rightClick) {
    TrayItem item;
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    if (idx < g_trayItems.size()) item = g_trayItems[idx];
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
    if (item.exeName.empty() && !item.hWnd) return;

    // If uCallbackMsg wasn't captured yet (e.g. right after boot before first resync),
    // ensure our Shell_TrayWnd hook is active, ping that process with TaskbarCreated,
    // and check g_liveTrayItems immediately so right-click works on the very first click!
    if ((!item.hWnd || !IsWindow(item.hWnd) || item.uCallbackMsg == 0) && !item.exeName.empty()) {
        EnsureTrayCallWndHook();
        if (g_hTrayCallWndHook) {
            HANDLE hSnap = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);
            if (hSnap != INVALID_HANDLE_VALUE) {
                PROCESSENTRY32W pe = { sizeof(pe) };
                if (Process32FirstW(hSnap, &pe)) {
                    do {
                        std::wstring name = pe.szExeFile;
                        for (auto& ch : name) ch = (wchar_t)towlower(ch);
                        if (name == item.exeName) {
                            SendTaskbarCreatedToProcess(pe.th32ProcessID);
                        }
                    } while (Process32NextW(hSnap, &pe));
                }
                CloseHandle(hSnap);
            }
            for (int attempt = 0; attempt < 8; ++attempt) {
                bool foundLive = false;
                if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
                for (const auto& lv : g_liveTrayItems) {
                    if (!lv.hidden && lv.hWnd && IsWindow(lv.hWnd) && lv.uCallbackMsg != 0 &&
                        lv.exeName == item.exeName) {
                        bool exactMatch = (item.hasGuid && lv.hasGuid && IsEqualGUID(item.guidItem, lv.guidItem)) ||
                                          (lv.uID == item.uID);
                        if (exactMatch || !foundLive) {
                            item.hWnd = lv.hWnd;
                            item.uID = lv.uID;
                            item.uCallbackMsg = lv.uCallbackMsg;
                            item.uVersion = lv.uVersion;
                            item.hasExplicitVersion = lv.hasExplicitVersion;
                            foundLive = true;
                            if (exactMatch) break;
                        }
                    }
                }
                if (foundLive && idx < g_trayItems.size() && g_trayItems[idx].exeName == item.exeName) {
                    g_trayItems[idx].hWnd = item.hWnd;
                    g_trayItems[idx].uID = item.uID;
                    g_trayItems[idx].uCallbackMsg = item.uCallbackMsg;
                    g_trayItems[idx].uVersion = item.uVersion;
                    g_trayItems[idx].hasExplicitVersion = item.hasExplicitVersion;
                }
                if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
                if (foundLive) break;
                Sleep(15);
            }
        }
    }

    POINT pt;
    GetCursorPos(&pt);

    if (item.hWnd && IsWindow(item.hWnd) && item.uCallbackMsg) {
        DWORD pid = 0;
        GetWindowThreadProcessId(item.hWnd, &pid);
        if (pid) AllowSetForegroundWindow(pid);
        SetForegroundWindow(item.hWnd);

        const bool v4 = (item.uVersion >= 4);
        WPARAM wp = v4 ? MAKEWPARAM(pt.x, pt.y) : (WPARAM)item.uID;
        if (rightClick) {
            LPARAM lpDown = v4 ? MAKELPARAM(WM_RBUTTONDOWN, item.uID) : WM_RBUTTONDOWN;
            LPARAM lpUp   = v4 ? MAKELPARAM(WM_RBUTTONUP, item.uID)   : WM_RBUTTONUP;
            LPARAM lpCtx  = v4 ? MAKELPARAM(WM_CONTEXTMENU, item.uID) : WM_CONTEXTMENU;
            SendNotifyMessageW(item.hWnd, item.uCallbackMsg, wp, lpDown);
            SendNotifyMessageW(item.hWnd, item.uCallbackMsg, wp, lpUp);
            if (item.uVersion >= 3) {
                SendNotifyMessageW(item.hWnd, item.uCallbackMsg, wp, lpCtx);
            }
        } else {
            LPARAM lpDown = v4 ? MAKELPARAM(WM_LBUTTONDOWN, item.uID) : WM_LBUTTONDOWN;
            LPARAM lpUp   = v4 ? MAKELPARAM(WM_LBUTTONUP, item.uID)   : WM_LBUTTONUP;
            LPARAM lpSel  = v4 ? MAKELPARAM(NIN_SELECT, item.uID)     : NIN_SELECT;
            SendNotifyMessageW(item.hWnd, item.uCallbackMsg, wp, lpDown);
            SendNotifyMessageW(item.hWnd, item.uCallbackMsg, wp, lpUp);
            if (item.uVersion >= 3) {
                SendNotifyMessageW(item.hWnd, item.uCallbackMsg, wp, lpSel);
            }
        }
        return;
    }

    // Never fall through to primary-click window activation / URI launch on right-click!
    if (rightClick) {
        if (item.hWnd && IsWindow(item.hWnd)) {
            DWORD pid = 0;
            GetWindowThreadProcessId(item.hWnd, &pid);
            if (pid) AllowSetForegroundWindow(pid);
            SetForegroundWindow(item.hWnd);
            SendNotifyMessageW(item.hWnd, WM_CONTEXTMENU, (WPARAM)item.hWnd, MAKELPARAM(pt.x, pt.y));
        }
        return;
    }

    if (item.hWnd && IsWindow(item.hWnd)) {
        if (IsIconic(item.hWnd)) ShowWindow(item.hWnd, SW_RESTORE);
        else ShowWindow(item.hWnd, SW_SHOW);
        SetForegroundWindow(item.hWnd);
        return;
    }

    if (!item.exeName.empty()) {
        if (item.exeName == L"spotify.exe") {
            QsOpenUri(L"spotify:");
        } else if (item.exeName == L"securityhealthsystray.exe") {
            QsOpenUri(L"windowsdefender:");
        } else if (item.exePath[0] && item.exePath[0] != L'{') {
            ShellExecuteW(NULL, L"open", item.exePath.c_str(), NULL, NULL, SW_SHOWNORMAL);
        }
    }
}

// ---------------------------------------------------------
// Background Hardware Status Polling Thread
// ---------------------------------------------------------
static HANDLE g_hStatusEvent = NULL;
static HANDLE g_hStatusThread = NULL;
static volatile LONG g_statusReqFlags = 0;

static void RequestStatusUpdate(LONG flags) {
    InterlockedOr(&g_statusReqFlags, flags);
    if (g_hStatusEvent) SetEvent(g_hStatusEvent);
}

static bool QsReadDarkStyle();

static DWORD WINAPI StatusMonitorThread(LPVOID) {
    CoInitializeEx(NULL, COINIT_MULTITHREADED);

    // Initial background hardware discovery so everything is preloaded before Quick Settings opens
    PollVirtualDesktops();
    PollDndState();
    PollWifiStatus();
    PollBatteryStatus();
    PollPowerMode();
    PollEnergySaverSetting();
    PollDisplayTopology();
    PollMicStatus();
    g_darkStyle = QsReadDarkStyle();
    RefreshAudioDevices();
    RefreshAppAudioSessions();
    {
        int fastBt = GetBluetoothRadioFast();
        if (fastBt >= 0) g_btRadio = fastBt;
    }
    RefreshBluetoothDevicesNative();
    {
        int bri = -1;
        if (WmiBrightness(-1, &bri) && bri >= 0) g_brightness = bri;
    }
    if (g_hTrayCallWndHook && !InterlockedCompareExchange(&g_statusStop, 0, 0)) {
        BroadcastTaskbarCreatedToTrayApps();
        for (int w = 0; w < 6 && !InterlockedCompareExchange(&g_statusStop, 0, 0); ++w) Sleep(50);
    }
    if (!InterlockedCompareExchange(&g_statusStop, 0, 0)) {
        RefreshTrayIconsList();
        if (g_hBarWnd) PostMessageW(g_hBarWnd, WM_STATUS_UPDATED, 0, 0);
    }

    DWORD tick = 0;
    bool pendingFollowupTrayRefresh = (g_hTrayCallWndHook != NULL);
    while (!InterlockedCompareExchange(&g_statusStop, 0, 0)) {
        DWORD waitMs = (g_qsOpen || g_calOpen) ? 1000 : 2500;
        if (g_hStatusEvent) WaitForSingleObject(g_hStatusEvent, waitMs);
        if (InterlockedCompareExchange(&g_statusStop, 0, 0)) break;

        LONG req = InterlockedExchange(&g_statusReqFlags, 0);
        tick++;

        int oldWifiSig = g_wifiSignal;
        bool oldWifiConn = g_wifiConnected;
        int oldBatPct = g_batteryPercent;
        bool oldBatChg = g_batteryCharging;
        bool oldEs = g_energySaverOn;
        bool oldDnd = g_dndEnabled;

        bool vdChanged = PollVirtualDesktops();
        PollDndState();
        PollWifiStatus();
        PollBatteryStatus();

        if (g_qsOpen || g_calOpen || (tick % 2 == 0) || req != 0) {
            g_darkStyle = QsReadDarkStyle();
            PollPowerMode();
            PollEnergySaverSetting();
            PollDisplayTopology();
            PollMicStatus();
            int fastBt = GetBluetoothRadioFast();
            if (fastBt >= 0) g_btRadio = fastBt;
        }

        if ((req & STATUS_REQ_WIFI_SCAN) || (g_qsOpen && g_qsSub == 1 && (tick % 4 == 0))) {
            RefreshWifiNetworks(true);
        } else if ((req & STATUS_REQ_WIFI_FAST) || (g_qsOpen && g_qsSub == 1)) {
            RefreshWifiNetworks(false);
        }

        if ((req & STATUS_REQ_BT) || (g_qsOpen && g_qsSub == 2 && (tick % 2 == 0))) {
            RefreshBluetoothDevicesNative();
        }

        if ((req & STATUS_REQ_AUDIO) || (g_qsOpen && g_qsSub == 3 && !g_qsDrag)) {
            RefreshAudioDevices();
            RefreshAppAudioSessions();
        }

        if ((req & STATUS_REQ_TRAY_RESYNC) && g_hTrayCallWndHook &&
            !InterlockedCompareExchange(&g_statusStop, 0, 0)) {
            BroadcastTaskbarCreatedToTrayApps();
            for (int w = 0; w < 7 && !InterlockedCompareExchange(&g_statusStop, 0, 0); ++w) Sleep(50);
            if (!InterlockedCompareExchange(&g_statusStop, 0, 0)) {
                RefreshTrayIconsList();
                pendingFollowupTrayRefresh = true;
            }
        } else if ((req & STATUS_REQ_TRAY) || (g_qsOpen && g_qsSub == 7) || pendingFollowupTrayRefresh) {
            pendingFollowupTrayRefresh = false;
            RefreshTrayIconsList();
        }

        if ((req & STATUS_REQ_BRIGHTNESS) && s_wmiBriSupported != -1 && !g_qsDrag && !g_briBusy) {
            int bri = -1;
            if (WmiBrightness(-1, &bri) && bri >= 0) g_brightness = bri;
        }

        bool barChanged = (vdChanged || oldDnd != g_dndEnabled ||
                           oldWifiSig != g_wifiSignal || oldWifiConn != g_wifiConnected ||
                           oldBatPct != g_batteryPercent || oldBatChg != g_batteryCharging ||
                           oldEs != g_energySaverOn);
        if (barChanged && g_hBarWnd) {
            PostMessageW(g_hBarWnd, WM_STATUS_UPDATED, 0, 0);
        }
        if (g_qsOpen && !g_qsDrag && g_hQsWnd) {
            PostMessageW(g_hQsWnd, WM_STATUS_UPDATED, 0, 0);
        }
        if (g_calOpen && g_hCalWnd) {
            PostMessageW(g_hCalWnd, WM_STATUS_UPDATED, 0, 0);
        }
    }

    CoUninitialize();
    return 0;
}

// ---- Dark style ----
static bool QsReadDarkStyle() {
    DWORD v = 1, sz = sizeof(v);
    RegGetValueW(HKEY_CURRENT_USER, L"Software\\Microsoft\\Windows\\CurrentVersion\\Themes\\Personalize",
                 L"AppsUseLightTheme", RRF_RT_REG_DWORD, NULL, &v, &sz);
    return v == 0;
}

static void QsToggleDarkStyle() {
    DWORD light = QsReadDarkStyle() ? 1 : 0;
    const wchar_t* key = L"Software\\Microsoft\\Windows\\CurrentVersion\\Themes\\Personalize";
    RegSetKeyValueW(HKEY_CURRENT_USER, key, L"AppsUseLightTheme", REG_DWORD, &light, sizeof(light));
    RegSetKeyValueW(HKEY_CURRENT_USER, key, L"SystemUsesLightTheme", REG_DWORD, &light, sizeof(light));
    DWORD_PTR res = 0;
    SendMessageTimeoutW(HWND_BROADCAST, WM_SETTINGCHANGE, 0, (LPARAM)L"ImmersiveColorSet",
                        SMTO_ABORTIFHUNG, 1000, &res);
    g_darkStyle = !g_darkStyle;
}

// ---- Drawing primitives ----
// The menu follows the Windows app theme: dark uses the bar's colors, light
// uses a light surface with dark text.
static bool g_qsLight = false;

static Color QsFg(int a = 255) {
    return g_qsLight ? Color((BYTE)a, 25, 25, 28) : Color((BYTE)a, 255, 255, 255);
}

// Translucent tint used for tile/button/track surfaces.
static Color QsOv(int a) {
    if (g_qsLight) return Color((BYTE)(a * 0.45), 0, 0, 0);
    return Color((BYTE)a, 255, 255, 255);
}


static const FontFamily* QsTextFont(bool bold) {
    static FontFamily* regularFam = NULL;
    static FontFamily* boldFam = NULL;
    if (!regularFam) {
        regularFam = new FontFamily(L"Segoe UI");
    }
    if (!boldFam) {
        FontFamily* f = new FontFamily(L"Segoe UI Semibold");
        if (f->IsAvailable()) {
            boldFam = f;
        } else {
            delete f;
            boldFam = regularFam;
        }
    }
    return bold ? boldFam : regularFam;
}

static void QsAddHit(RectF r, int id) {
    if (id) g_qsHits.push_back({ r, id });
}

static void QsFillRound(Graphics* g, RectF r, REAL radius, Color c) {
    if (!g) return;
    GraphicsPath p;
    AddRoundedRect(p, r.X, r.Y, r.Width, r.Height, radius);
    SolidBrush b(c);
    g->FillPath(&b, &p);
}

static Font* QsGetCachedTextFont(REAL px, bool bold) {
    struct CachedFont { int px10; bool bold; Font* font; };
    static std::vector<CachedFont> s_fonts;
    int pxKey = (int)(px * 10.0f + 0.5f);
    for (const auto& cf : s_fonts) {
        if (cf.px10 == pxKey && cf.bold == bold) return cf.font;
    }
    const FontFamily* ff = QsTextFont(bold);
    int style = (bold && ff == QsTextFont(false)) ? FontStyleBold : FontStyleRegular;
    Font* f = new Font(ff, px, style, UnitPixel);
    s_fonts.push_back({ pxKey, bold, f });
    return f;
}

static Font* QsGetCachedIconFont(REAL px) {
    struct CachedIconFont { int px10; Font* font; };
    static std::vector<CachedIconFont> s_iconFonts;
    int pxKey = (int)(px * 10.0f + 0.5f);
    for (const auto& cf : s_iconFonts) {
        if (cf.px10 == pxKey) return cf.font;
    }
    const FontFamily* ff = QsIconFont();
    Font* f = new Font(ff, px, FontStyleRegular, UnitPixel);
    s_iconFonts.push_back({ pxKey, f });
    return f;
}

static void QsText(Graphics* g, const wchar_t* s, RectF r, REAL px, bool bold, Color c,
                   StringAlignment al = StringAlignmentNear) {
    if (!g || !s || !*s) return;
    float sc = std::max(0.60f, g_renderScale);
    if (QueueDWriteText(s, r, px, bold, c, al, sc, true)) {
        return;
    }
    Font* f = QsGetCachedTextFont(px, bold);
    StringFormat sf(StringFormat::GenericTypographic());
    sf.SetAlignment(al);
    sf.SetLineAlignment(StringAlignmentCenter);
    sf.SetTrimming(StringTrimmingEllipsisCharacter);
    sf.SetFormatFlags(StringFormatFlagsNoWrap);
    RectF snapped(floorf(r.X * sc + 0.5f) / sc,
                  floorf(r.Y * sc + 0.5f) / sc,
                  floorf(r.Width * sc + 0.5f) / sc,
                  floorf(r.Height * sc + 0.5f) / sc);
    SolidBrush b(c);
    g->DrawString(s, -1, f, snapped, &sf, &b);
}

struct CachedGlyphBmp { unsigned short code; int physPx10; int bmpSz; ARGB argb; Bitmap* bmp; };
static std::vector<CachedGlyphBmp> g_glyphBmpCache;

static void ClearGlyphBmpCache() {
    for (auto& it : g_glyphBmpCache) {
        if (it.bmp) delete it.bmp;
    }
    g_glyphBmpCache.clear();
}

static Bitmap* QsGetCachedGlyphBitmap(unsigned short code, REAL px, Color c) {
    struct GlyphOffset { unsigned short code; int physPx10; REAL cx; REAL cy; };
    static std::vector<GlyphOffset> s_offsets;

    float sc = std::max(0.60f, g_renderScale);
    REAL physPx = px * sc;
    int physPxKey = (int)(physPx * 10.0f + 0.5f);
    int physPx100 = (int)lroundf(physPx * 100.0f);
    int bmpSz = std::max(24, (int)ceilf(std::max(36.0f, px + 10.0f) * sc));
    if (bmpSz & 1) ++bmpSz; // keep even pixel size for crisp centering
    ARGB argb = c.GetValue();
    for (const auto& it : g_glyphBmpCache) {
        if (it.code == code && it.physPx10 == physPxKey && it.bmpSz == bmpSz && it.argb == argb) {
            return it.bmp;
        }
    }

    wchar_t s[2] = { (wchar_t)code, 0 };
    IDWriteTextFormat* dwIconTf = GetDWriteTextFormat(physPx100, false, false, true,
                                                      DWRITE_TEXT_ALIGNMENT_LEADING, false);

    auto RenderDWriteIconSurface = [&](int surfSz, float drawX, float drawY,
                                       D2D1_COLOR_F col, std::vector<BYTE>& outBytes) -> bool {
        if (!dwIconTf || !EnsureDWriteEngine()) return false;
        HDC memDC = CreateCompatibleDC(NULL);
        if (!memDC) return false;
        BITMAPINFO bi = {};
        bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
        bi.bmiHeader.biWidth = surfSz;
        bi.bmiHeader.biHeight = -surfSz;
        bi.bmiHeader.biPlanes = 1;
        bi.bmiHeader.biBitCount = 32;
        bi.bmiHeader.biCompression = BI_RGB;
        void* dibBits = NULL;
        HBITMAP hDib = CreateDIBSection(NULL, &bi, DIB_RGB_COLORS, &dibBits, NULL, 0);
        if (!hDib || !dibBits) {
            if (hDib) DeleteObject(hDib);
            DeleteDC(memDC);
            return false;
        }
        HBITMAP hOld = (HBITMAP)SelectObject(memDC, hDib);
        memset(dibBits, 0, (size_t)surfSz * surfSz * 4);

        RECT rcBind = { 0, 0, surfSz, surfSz };
        bool ok = false;
        if (SUCCEEDED(g_d2dDCRT->BindDC(memDC, &rcBind))) {
            g_d2dDCRT->BeginDraw();
            g_d2dDCRT->SetTransform(D2D1::Matrix3x2F::Identity());
            g_d2dDCRT->SetTextAntialiasMode(D2D1_TEXT_ANTIALIAS_MODE_GRAYSCALE);
            g_d2dDCRT->Clear(D2D1::ColorF(0.0f, 0.0f, 0.0f, 0.0f));
            g_d2dBrush->SetColor(col);
            g_d2dDCRT->DrawText(s, 1, dwIconTf,
                                D2D1::RectF(drawX, drawY, drawX + (float)surfSz, drawY + (float)surfSz),
                                g_d2dBrush, D2D1_DRAW_TEXT_OPTIONS_NONE, DWRITE_MEASURING_MODE_NATURAL);
            HRESULT hr = g_d2dDCRT->EndDraw();
            if (SUCCEEDED(hr)) {
                GdiFlush();
                outBytes.resize((size_t)surfSz * surfSz * 4);
                memcpy(outBytes.data(), dibBits, outBytes.size());
                ok = true;
            } else if (hr == D2DERR_RECREATE_TARGET) {
                if (g_d2dBrush) { g_d2dBrush->Release(); g_d2dBrush = NULL; }
                if (g_d2dDCRT) { g_d2dDCRT->Release(); g_d2dDCRT = NULL; }
            }
        }
        SelectObject(memDC, hOld);
        DeleteObject(hDib);
        DeleteDC(memDC);
        return ok;
    };

    REAL inkCx = physPx * 0.5f, inkCy = physPx * 0.5f;
    bool foundOffset = false;
    for (const auto& it : s_offsets) {
        if (it.code == code && it.physPx10 == physPxKey) {
            inkCx = it.cx;
            inkCy = it.cy;
            foundOffset = true;
            break;
        }
    }
    if (!foundOffset) {
        const int sz = std::max(64, bmpSz * 2);
        const float pad = floorf(sz * 0.25f);
        std::vector<BYTE> probe;
        if (RenderDWriteIconSurface(sz, pad, pad, D2D1::ColorF(1.0f, 1.0f, 1.0f, 1.0f), probe)) {
            int minX = sz, maxX = -1, minY = sz, maxY = -1;
            for (int yy = 0; yy < sz; ++yy) {
                const BYTE* row = probe.data() + yy * sz * 4;
                for (int xx = 0; xx < sz; ++xx) {
                    if (row[xx * 4 + 3] >= 24) {
                        if (xx < minX) minX = xx;
                        if (xx > maxX) maxX = xx;
                        if (yy < minY) minY = yy;
                        if (yy > maxY) maxY = yy;
                    }
                }
            }
            if (maxX >= minX && maxY >= minY) {
                inkCx = (minX + maxX + 1) * 0.5f - pad;
                inkCy = (minY + maxY + 1) * 0.5f - pad;
            }
        } else {
            Font* f = QsGetCachedIconFont(physPx);
            StringFormat sf(StringFormat::GenericTypographic());
            sf.SetFormatFlags(StringFormatFlagsNoWrap);
            Bitmap tmp(sz, sz, PixelFormat32bppPARGB);
            tmp.SetResolution(96.0f, 96.0f);
            Graphics tg(&tmp);
            tg.SetSmoothingMode(SmoothingModeAntiAlias);
            tg.SetTextRenderingHint(TextRenderingHintAntiAlias);
            tg.Clear(Color(0, 0, 0, 0));
            SolidBrush wb(Color(255, 255, 255, 255));
            tg.DrawString(s, 1, f, PointF(pad, pad), &sf, &wb);
            BitmapData bd = {};
            Rect lr(0, 0, sz, sz);
            if (tmp.LockBits(&lr, ImageLockModeRead, PixelFormat32bppPARGB, &bd) == Ok) {
                int minX = sz, maxX = -1, minY = sz, maxY = -1;
                for (int yy = 0; yy < sz; ++yy) {
                    const BYTE* row = (const BYTE*)bd.Scan0 + yy * bd.Stride;
                    for (int xx = 0; xx < sz; ++xx) {
                        if (row[xx * 4 + 3] >= 24) {
                            if (xx < minX) minX = xx;
                            if (xx > maxX) maxX = xx;
                            if (yy < minY) minY = yy;
                            if (yy > maxY) maxY = yy;
                        }
                    }
                }
                tmp.UnlockBits(&bd);
                if (maxX >= minX && maxY >= minY) {
                    inkCx = (minX + maxX + 1) * 0.5f - pad;
                    inkCy = (minY + maxY + 1) * 0.5f - pad;
                }
            }
        }
        s_offsets.push_back({ code, physPxKey, inkCx, inkCy });
    }

    const float half = bmpSz * 0.5f;
    const float drawX = floorf(half - inkCx + 0.5f);
    const float drawY = floorf(half - inkCy + 0.5f);

    Bitmap* bmp = new Bitmap(bmpSz, bmpSz, PixelFormat32bppPARGB);
    bmp->SetResolution(96.0f, 96.0f);

    std::vector<BYTE> glyphBytes;
    D2D1_COLOR_F dwCol = D2D1::ColorF(c.GetR() / 255.0f, c.GetG() / 255.0f, c.GetB() / 255.0f, c.GetA() / 255.0f);
    if (RenderDWriteIconSurface(bmpSz, drawX, drawY, dwCol, glyphBytes)) {
        BitmapData bd = {};
        Rect wr(0, 0, bmpSz, bmpSz);
        if (bmp->LockBits(&wr, ImageLockModeWrite, PixelFormat32bppPARGB, &bd) == Ok) {
            for (int yy = 0; yy < bmpSz; ++yy) {
                memcpy((BYTE*)bd.Scan0 + yy * bd.Stride, glyphBytes.data() + yy * bmpSz * 4, (size_t)bmpSz * 4);
            }
            bmp->UnlockBits(&bd);
        }
    } else {
        Font* f = QsGetCachedIconFont(physPx);
        StringFormat sf(StringFormat::GenericTypographic());
        sf.SetFormatFlags(StringFormatFlagsNoWrap);
        Graphics bg(bmp);
        bg.SetSmoothingMode(SmoothingModeAntiAlias);
        bg.SetTextRenderingHint(TextRenderingHintAntiAlias);
        bg.Clear(Color(0, 0, 0, 0));
        SolidBrush b(c);
        bg.DrawString(s, 1, f, PointF(drawX, drawY), &sf, &b);
    }

    if (g_glyphBmpCache.size() > 192) {
        ClearGlyphBmpCache();
    }
    g_glyphBmpCache.push_back({ code, physPxKey, bmpSz, argb, bmp });
    return bmp;
}

static void QsGlyph(Graphics* g, unsigned short code, RectF r, REAL px, Color c) {
    if (!g) return;
    Bitmap* bmp = QsGetCachedGlyphBitmap(code, px, c);
    if (!bmp) return;
    float sc = std::max(0.60f, g_renderScale);
    DrawCrispBitmap1To1(g, bmp, r.X + r.Width * 0.5f, r.Y + r.Height * 0.5f, sc);
}

static void QsRotatedGlyph(Graphics* g, unsigned short code, RectF r, REAL px, Color c, float angleDeg) {
    if (!g) return;
    if (fabsf(angleDeg) < 0.1f) {
        QsGlyph(g, code, r, px, c);
        return;
    }
    Bitmap* bmp = QsGetCachedGlyphBitmap(code, px, c);
    if (!bmp) return;
    float sc = std::max(0.75f, g_renderScale);
    REAL logSz = (REAL)bmp->GetWidth() / sc;
    REAL cx = r.X + r.Width * 0.5f;
    REAL cy = r.Y + r.Height * 0.5f;
    GraphicsState st = g->Save();
    g->TranslateTransform(cx, cy);
    g->RotateTransform(angleDeg);
    g->DrawImage(bmp, RectF(-logSz * 0.5f, -logSz * 0.5f, logSz, logSz));
    g->Restore(st);
}

static Color QsAccent(bool hover) {
    int r = GetRValue(g_accentColor), gg = GetGValue(g_accentColor), b = GetBValue(g_accentColor);
    if (hover) {
        r += 18; gg += 18; b += 18;
        if (r > 255) r = 255;
        if (gg > 255) gg = 255;
        if (b > 255) b = 255;
    }
    return Color(255, (BYTE)r, (BYTE)gg, (BYTE)b);
}

static void QsCircleButton(Graphics* g, RectF r, int id, unsigned short glyph, float angleDeg = 0.0f) {
    QsAddHit(r, id);
    if (!g) return;
    QsFillRound(g, r, r.Height / 2.0f, QsOv(g_qsHover == id ? 42 : 18));
    if (angleDeg != 0.0f) QsRotatedGlyph(g, glyph, r, 16.0f, QsFg(), angleDeg);
    else QsGlyph(g, glyph, r, 16.0f, QsFg());
}

static void QsFlatButton(Graphics* g, RectF r, int id, unsigned short glyph, float angleDeg = 0.0f) {
    QsAddHit(r, id);
    if (!g) return;
    if (g_qsHover == id) QsFillRound(g, r, r.Height / 2.0f, QsOv(35));
    QsRotatedGlyph(g, glyph, r, 15.0f, QsFg(), angleDeg);
}

static void QsFlatHover(Graphics* g, RectF r, int id) {
    QsAddHit(r, id);
    if (!g) return;
    if (g_qsHover == id) QsFillRound(g, r, r.Height / 2.0f, QsOv(40));
}

static void QsSlider(Graphics* g, RectF r, int id, REAL v) {
    QsAddHit(r, id);
    if (!g) return;
    if (v < 0.0f) v = 0.0f;
    if (v > 1.0f) v = 1.0f;
    const REAL th = 10.0f;
    REAL cy = r.Y + r.Height / 2.0f;
    RectF trough(r.X, cy - th / 2.0f, r.Width, th);
    QsFillRound(g, trough, th / 2.0f, QsOv(45));
    REAL cx = r.X + QS_HANDLE / 2.0f + v * (r.Width - QS_HANDLE);
    RectF fill(r.X, trough.Y, cx - r.X + 2.0f, th);
    QsFillRound(g, fill, th / 2.0f, QsAccent(false));
    bool active = (g_qsHover == id || g_qsDrag == id);
    REAL hd = QS_HANDLE + (active ? 2.0f : 0.0f);
    SolidBrush hb(Color(255, 255, 255, 255));
    if (g_qsLight) {
        Pen hp(Color(70, 0, 0, 0), 1.0f);
        g->DrawEllipse(&hp, cx - hd / 2.0f, cy - hd / 2.0f, hd, hd);
    }
    g->FillEllipse(&hb, cx - hd / 2.0f, cy - hd / 2.0f, hd, hd);
}

// iconKind: 0 Wi-Fi, 1 Bluetooth, 2 Dark style, 3 Microphone, 4 Power mode, 5 Energy saver
static void QsTile(Graphics* g, RectF r, int idMain, int idArrow, bool active, bool hasArrow,
                   const wchar_t* title, const wchar_t* sub, int iconKind, bool disabled = false) {
    const REAL arrowW = 36.0f;
    RectF mainR(r.X, r.Y, r.Width - (hasArrow ? arrowW : 0.0f), r.Height);
    RectF arrowR(r.X + r.Width - arrowW, r.Y, arrowW, r.Height);
    if (!disabled) {
        QsAddHit(mainR, idMain);
        if (hasArrow) QsAddHit(arrowR, idArrow);
    }
    if (!g) return;

    if (disabled) active = false;
    bool hovMain = !disabled && (g_qsHover == idMain);
    bool hovArrow = !disabled && hasArrow && (g_qsHover == idArrow);
    GraphicsPath pill;
    AddRoundedRect(pill, r.X, r.Y, r.Width, r.Height, r.Height / 2.0f);
    SolidBrush base(disabled ? QsOv(16) : (active ? QsAccent(false) : QsOv(30)));
    g->FillPath(&base, &pill);

    g->SetClip(&pill);
    if (hovMain) {
        SolidBrush hb(QsOv(active ? 30 : 28));
        g->FillRectangle(&hb, mainR);
    }
    if (hasArrow) {
        SolidBrush ab(disabled ? QsOv(10) : (active ? Color(45, 0, 0, 0) : QsOv(20)));
        g->FillRectangle(&ab, arrowR);
        if (hovArrow) {
            SolidBrush hb(QsOv(30));
            g->FillRectangle(&hb, arrowR);
        }
        Pen sep(disabled ? QsOv(22) : (active ? Color(70, 0, 0, 0) : QsOv(40)), 1.0f);
        g->DrawLine(&sep, arrowR.X, r.Y + 8.0f, arrowR.X, r.Y + r.Height - 8.0f);
    }
    g->ResetClip();

    // Icon (always white on an active, accent-colored tile)
    const Color fg = disabled ? QsFg(95) : (active ? Color(255, 255, 255, 255) : QsFg());
    const BYTE savedIconBase = g_iconBase;
    g_iconBase = active ? 255 : (g_qsLight ? 30 : 255);
    REAL icx = r.X + 24.0f, icy = r.Y + r.Height / 2.0f;
    RectF iconBox(icx - 12.0f, icy - 12.0f, 24.0f, 24.0f);
    if (iconKind == 0) {
        DrawGnomeFilledWifi(*g, icx, icy + 7.0f, active && g_wifiConnected, g_wifiSignal);
    } else if (iconKind == 1) {
        QsGlyph(g, 0xE702, iconBox, 18.0f, fg);
    } else if (iconKind == 2) {
        Pen p(fg, 1.7f);
        g->DrawEllipse(&p, icx - 8.0f, icy - 8.0f, 16.0f, 16.0f);
        SolidBrush wb(fg);
        g->FillPie(&wb, icx - 8.0f, icy - 8.0f, 16.0f, 16.0f, 90.0f, 180.0f);
    } else if (iconKind == 4) {
        QsGlyph(g, 0xE945, iconBox, 18.0f, fg);
    } else if (iconKind == 5) {
        DrawGnomeVerticalBattery(*g, icx - 5.0f, icy, 70, false);
    } else if (iconKind == 6) {
        QsGlyph(g, 0xEC15, iconBox, 18.0f, fg); // Cast / Connect
    } else if (iconKind == 7) {
        QsGlyph(g, 0xE7F4, iconBox, 18.0f, fg); // Project / Extend display
    } else {
        QsGlyph(g, 0xE720, iconBox, 18.0f, fg);
    }
    g_iconBase = savedIconBase;

    REAL tx = r.X + 44.0f;
    REAL tw = mainR.X + mainR.Width - tx - 6.0f;
    if (sub && *sub) {
        QsText(g, title, RectF(tx, r.Y + 6.0f, tw, 20.0f), 13.0f, true, fg);
        QsText(g, sub, RectF(tx, r.Y + 24.0f, tw, 18.0f), 12.0f, false,
               disabled ? QsFg(80) : (active ? Color(210, 255, 255, 255) : QsFg(170)));
    } else {
        QsText(g, title, RectF(tx, r.Y, tw, r.Height), 13.0f, true, fg);
    }
    if (hasArrow) {
        int subIdx = (idArrow == QS_WIFI_ARROW) ? 1 :
                     (idArrow == QS_BT_ARROW) ? 2 :
                     (idArrow == QS_PMODE) ? 4 :
                     (idArrow == QS_PROJECT_ARROW) ? 5 : 0;
        float angle = (subIdx >= 1 && subIdx <= 6) ? (g_arrowAnim[subIdx] * 90.0f) : 0.0f;
        QsRotatedGlyph(g, 0xE76C, arrowR, 14.0f, disabled ? QsFg(80) : fg, angle);
    }
}

static void QsSubRow(Graphics* g, RectF r, int id, const wchar_t* text, bool checked,
                     int rightIcon, int quality, bool secured, bool dim, bool spinning = false) {
    QsAddHit(r, dim ? 0 : id);
    if (!g) return;
    if (!dim && g_qsHover == id) QsFillRound(g, r, 14.0f, QsOv(32));
    Color tc = dim ? QsOv(150) : QsFg();
    if (spinning) {
        REAL cx = r.X + 20.0f, cy = r.Y + r.Height / 2.0f;
        REAL radius = 6.0f;
        float startAngle = (float)((GetTickCount64() / 3) % 360);
        Pen sp(QsAccent(false), 2.0f);
        sp.SetStartCap(LineCapRound);
        sp.SetEndCap(LineCapRound);
        g->DrawArc(&sp, cx - radius, cy - radius, radius * 2.0f, radius * 2.0f, startAngle, 270.0f);
    } else if (checked) {
        Pen cp(QsFg(), 2.0f);
        cp.SetLineJoin(LineJoinRound);
        cp.SetStartCap(LineCapRound);
        cp.SetEndCap(LineCapRound);
        REAL cx = r.X + 20.0f, cy = r.Y + r.Height / 2.0f;
        PointF pts[3] = { PointF(cx - 5.0f, cy), PointF(cx - 1.5f, cy + 3.5f), PointF(cx + 5.0f, cy - 4.0f) };
        g->DrawLines(&cp, pts, 3);
    }
    REAL rightPad = rightIcon ? 44.0f : 12.0f;
    QsText(g, text, RectF(r.X + 38.0f, r.Y, r.Width - 38.0f - rightPad, r.Height), 14.0f, false, tc);
    if (rightIcon == 1) {
        REAL cx = r.X + r.Width - 20.0f, cy = r.Y + r.Height / 2.0f;
        GraphicsState wifiSt = g->Save();
        g->TranslateTransform(cx, cy);
        g->ScaleTransform(0.65f, 0.65f);
        DrawGnomeFilledWifi(*g, 0.0f, 6.75f, true, quality);
        g->Restore(wifiSt);
        if (secured) {
            QsGlyph(g, 0xE72E, RectF(r.X + r.Width - 54.0f, r.Y, 22.0f, r.Height), 11.0f,
                    QsOv(190));
        }
    }
}

struct CachedAppBmp {
    HICON hIcon;
    int physSz;
    Bitmap* bmp;
};
static std::vector<CachedAppBmp> g_appBmpCache;

static void ClearAppSessionBmpCache() {
    for (auto& old : g_appBmpCache) {
        if (old.bmp) delete old.bmp;
    }
    g_appBmpCache.clear();
}

static void DrawAppSessionIcon(Graphics* g, const AppAudioSession& app, RectF dstRect) {
    if (!g) return;

    float s = std::max(0.75f, g_renderScale);
    int physSz = std::max(15, (int)lroundf(dstRect.Width * s));
    Bitmap* foundBmp = NULL;
    if (app.hIcon) {
        for (const auto& e : g_appBmpCache) {
            if (e.hIcon == app.hIcon && e.physSz == physSz) {
                foundBmp = e.bmp;
                break;
            }
        }
        if (!foundBmp) {
            Bitmap* src = Bitmap::FromHICON(app.hIcon);
            if (src && src->GetLastStatus() == Ok) {
                foundBmp = new Bitmap(physSz, physSz, PixelFormat32bppPARGB);
                foundBmp->SetResolution(96.0f, 96.0f);
                Graphics tg(foundBmp);
                tg.SetSmoothingMode(SmoothingModeHighQuality);
                tg.SetInterpolationMode(InterpolationModeHighQualityBicubic);
                tg.SetPixelOffsetMode(PixelOffsetModeHighQuality);
                tg.Clear(Color(0, 0, 0, 0));
                tg.DrawImage(src, RectF(0.0f, 0.0f, (REAL)physSz, (REAL)physSz));
                if (g_appBmpCache.size() > 96) {
                    ClearAppSessionBmpCache();
                }
                g_appBmpCache.push_back({ app.hIcon, physSz, foundBmp });
            }
            if (src) delete src;
        }
    }

    if (foundBmp) {
        DrawCrispBitmap1To1(g, foundBmp, dstRect.X + dstRect.Width * 0.5f, dstRect.Y + dstRect.Height * 0.5f, s);
        if (app.muted) {
            SolidBrush dimMask(g_qsLight ? Color(135, 245, 245, 247) : Color(145, 22, 22, 25));
            g->FillEllipse(&dimMask, dstRect.X - 2.0f, dstRect.Y - 2.0f, dstRect.Width + 4.0f, dstRect.Height + 4.0f);
        }
    } else {
        QsGlyph(g, 0xEC4F, dstRect, 15.0f, QsFg(app.muted ? 105 : 230));
    }

    if (app.muted) {
        Pen slashBg(g_qsLight ? Color(220, 245, 245, 247) : Color(220, 24, 24, 26), 3.2f);
        slashBg.SetStartCap(LineCapRound);
        slashBg.SetEndCap(LineCapRound);
        g->DrawLine(&slashBg, dstRect.X + 2.0f, dstRect.Y + 2.0f,
                    dstRect.X + dstRect.Width - 2.0f, dstRect.Y + dstRect.Height - 2.0f);
        Pen slashFg(Color(235, 235, 85, 85), 1.8f);
        slashFg.SetStartCap(LineCapRound);
        slashFg.SetEndCap(LineCapRound);
        g->DrawLine(&slashFg, dstRect.X + 2.0f, dstRect.Y + 2.0f,
                    dstRect.X + dstRect.Width - 2.0f, dstRect.Y + dstRect.Height - 2.0f);
    }
}

// Builds a rounded sub-menu box. kind: 1 Wi-Fi, 2 Bluetooth, 3 Audio output + App Mixer, 4 Power mode, 5 Project, 6 Power, 7 Hidden Icons.
static void QsSubmenu(Graphics* g, REAL x0, REAL cw, REAL& y, int kind) {
    const REAL rowH = 38.0f, pad = 6.0f;

    if (kind == 7) {
        const int cols = 6;
        const REAL cellW = (cw - pad * 2.0f) / (REAL)cols;
        const REAL cellH = 44.0f;
        const REAL footerH = 32.0f;

        if (!g) {
            size_t count = 0;
            if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
            count = g_trayItems.size();
            if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
            int numRows = (count == 0) ? 1 : (int)((count + cols - 1) / cols);
            REAL gridH = (count == 0) ? rowH : (numRows * cellH);
            REAL boxH = pad * 2.0f + gridH + 4.0f + footerH;
            REAL animBoxH = (g_qsSubAnim < 0.999f) ? std::max(1.0f, boxH * g_qsSubAnim) : boxH;
            y += animBoxH + QS_GAP;
            return;
        }

        std::vector<TrayItem> items;
        if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
        items = g_trayItems;
        if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);

        int numRows = items.empty() ? 1 : (int)((items.size() + cols - 1) / cols);
        REAL gridH = items.empty() ? rowH : (numRows * cellH);
        REAL boxH = pad * 2.0f + gridH + 4.0f + footerH;
        REAL animBoxH = boxH;
        if (g_qsSubAnim < 0.999f) {
            animBoxH = boxH * g_qsSubAnim;
            if (animBoxH < 1.0f) animBoxH = 1.0f;
        }

        RectF box(x0, y, cw, animBoxH);
        GraphicsState subState = g->Save();
        g->SetClip(box);
        PushDWriteClip(box, g_renderScale);
        QsFillRound(g, RectF(x0, y, cw, boxH), 20.0f, QsOv(22));

        REAL ry = y + pad;
        std::wstring hoveredLabel = L"Hidden Icons";
        if (items.empty()) {
            QsSubRow(g, RectF(x0 + pad, ry, cw - pad * 2.0f, rowH), 0, L"No hidden icons", false, 0, 0, false, true);
            ry += rowH;
        } else {
            for (size_t i = 0; i < items.size(); ++i) {
                int rIdx = (int)(i / cols);
                int cIdx = (int)(i % cols);
                RectF cellRect(x0 + pad + cIdx * cellW, ry + rIdx * cellH, cellW, cellH);
                int hitId = QS_TRAY_BASE + (int)i;
                QsAddHit(cellRect, hitId);
                if (g_qsHover == hitId) {
                    if (!items[i].tooltip.empty()) hoveredLabel = items[i].tooltip;
                    QsFillRound(g, RectF(cellRect.X + 3.0f, cellRect.Y + 3.0f, cellRect.Width - 6.0f, cellRect.Height - 6.0f), 11.0f, QsOv(38));
                }
                REAL iconSz = 22.0f;
                RectF iconRect(cellRect.X + (cellRect.Width - iconSz) * 0.5f,
                               cellRect.Y + (cellRect.Height - iconSz) * 0.5f,
                               iconSz, iconSz);
                DrawTrayItemIcon(g, items[i], iconRect);
            }
            ry += gridH;
        }
        Pen sep(QsOv(40), 1.0f);
        g->DrawLine(&sep, x0 + 16.0f, ry + 2.0f, x0 + cw - 16.0f, ry + 2.0f);
        QsText(g, hoveredLabel.c_str(), RectF(x0 + 16.0f, ry + 4.0f, cw - 32.0f, footerH),
               12.5f, false, QsFg(185), StringAlignmentCenter);
        PopDWriteClip();
        g->Restore(subState);
        y += animBoxH + QS_GAP;
        return;
    }

    const REAL pwdRowH = 44.0f;
    const REAL appHeaderH = 26.0f;
    const REAL appRowH = 48.0f;
    if (!g) {
        size_t rowCount = 1;
        size_t appCount = 0;
        bool hasPwdBox = false;
        if (kind == 1) {
            if (g_wifiRadio != 0) {
                if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
                rowCount = std::min<size_t>(g_wifiNets.size(), 7);
                if (!g_wifiPwdSsid.empty()) {
                    for (size_t i = 0; i < rowCount; ++i) {
                        if (g_wifiNets[i].ssid == g_wifiPwdSsid) { hasPwdBox = true; break; }
                    }
                }
                if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
                if (rowCount == 0) rowCount = 1;
            }
        } else if (kind == 2) {
            if (g_btRadio != 0) {
                if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
                rowCount = std::min<size_t>(g_btDevs.size(), 7);
                if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
                if (rowCount == 0) rowCount = 1;
            }
        } else if (kind == 4 || kind == 6) {
            rowCount = 3;
        } else if (kind == 5) {
            rowCount = 4;
        } else {
            if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
            rowCount = std::min<size_t>(g_audioDevs.size(), 6);
            appCount = std::min<size_t>(g_appAudioSessions.size(), 6);
            if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
            if (rowCount == 0) rowCount = 1;
        }
        REAL appSecH = (kind == 3 && appCount > 0) ? (6.0f + appHeaderH + appRowH * (REAL)appCount) : 0.0f;
        REAL boxH = pad * 2.0f + rowH * (REAL)(rowCount + 1) + (hasPwdBox ? pwdRowH : 0.0f) + appSecH + 4.0f;
        REAL animBoxH = (g_qsSubAnim < 0.999f) ? std::max(1.0f, boxH * g_qsSubAnim) : boxH;
        y += animBoxH + QS_GAP;
        return;
    }

    struct Row { std::wstring text; int id; bool checked; int icon; int q; bool sec; bool dim; bool spinning = false; };
    std::vector<Row> rows;
    std::vector<AppAudioSession> apps;
    bool hasPwdBox = false;
    const wchar_t* footer = L"Settings";
    if (kind == 1) {
        footer = L"Wi-Fi Settings";
        if (g_wifiRadio == 0) {
            rows.push_back({ L"Wi-Fi is turned off", 0, false, 0, 0, false, true });
        } else {
            if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
            for (size_t i = 0; i < g_wifiNets.size() && i < 7; ++i) {
                const WifiNet& n = g_wifiNets[i];
                bool isSpinning = (!g_connectingWifiSsid.empty() && g_connectingWifiSsid == n.ssid);
                bool isChecked = n.connected && !isSpinning;
                if (!g_wifiPwdSsid.empty() && n.ssid == g_wifiPwdSsid) hasPwdBox = true;
                rows.push_back({ n.ssid, QS_NET_BASE + (int)i, isChecked, 1, n.quality, n.secured, false, isSpinning });
            }
            if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
            if (rows.empty()) rows.push_back({ L"No networks found", 0, false, 0, 0, false, true });
        }
    } else if (kind == 2) {
        footer = L"Bluetooth Settings";
        if (g_btRadio == 0) {
            rows.push_back({ L"Bluetooth is turned off", 0, false, 0, 0, false, true, false });
        } else {
            if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
            for (size_t i = 0; i < g_btDevs.size() && i < 7; ++i) {
                bool isSpinning = (!g_connectingBtName.empty() && g_connectingBtName == g_btDevs[i].name);
                bool isChecked = g_btDevs[i].connected && !isSpinning;
                rows.push_back({ g_btDevs[i].name, QS_BTDEV_BASE + (int)i, isChecked, 0, 0, false, false, isSpinning });
            }
            if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
            if (rows.empty()) rows.push_back({ L"No paired devices", 0, false, 0, 0, false, true, false });
        }
    } else if (kind == 4) {
        footer = L"Power & Battery Settings";
        static const wchar_t* names[3] = { L"Power Saver", L"Balanced", L"Performance" };
        for (int i = 0; i < 3; ++i)
            rows.push_back({ names[i], QS_PM_BASE + i, g_powerMode == i, 0, 0, false, false });
    } else if (kind == 5) {
        footer = L"Display Settings";
        static const wchar_t* names[4] = { L"PC screen only", L"Duplicate", L"Extend", L"Second screen only" };
        for (int i = 0; i < 4; ++i)
            rows.push_back({ names[i], QS_PROJ_BASE + i, g_projTopology == (i + 1), 0, 0, false, false });
    } else if (kind == 6) {
        footer = L"Power & Battery Settings";
        rows.push_back({ L"Suspend", QS_PWR_SLEEP, false, 0, 0, false, false });
        rows.push_back({ L"Power Off", QS_PWR_SHUTDOWN, false, 0, 0, false, false });
        rows.push_back({ L"Restart", QS_PWR_RESTART, false, 0, 0, false, false });
    } else {
        footer = L"Sound Settings";
        if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
        for (size_t i = 0; i < g_audioDevs.size() && i < 6; ++i)
            rows.push_back({ g_audioDevs[i].name, QS_AUDIO_BASE + (int)i, g_audioDevs[i].isDefault, 0, 0, false, false });
        for (size_t i = 0; i < g_appAudioSessions.size() && i < 6; ++i)
            apps.push_back(g_appAudioSessions[i]);
        if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
        if (rows.empty()) rows.push_back({ L"No output devices", 0, false, 0, 0, false, true });
    }

    REAL appSecH = (kind == 3 && !apps.empty()) ? (6.0f + appHeaderH + appRowH * (REAL)apps.size()) : 0.0f;
    REAL boxH = pad * 2.0f + rowH * (REAL)(rows.size() + 1) + (hasPwdBox ? pwdRowH : 0.0f) + appSecH + 4.0f;
    REAL animBoxH = boxH;
    if (g_qsSubAnim < 0.999f) {
        animBoxH = boxH * g_qsSubAnim;
        if (animBoxH < 1.0f) animBoxH = 1.0f;
    }

    RectF box(x0, y, cw, animBoxH);
    GraphicsState subState = g ? g->Save() : 0;
    if (g) {
        g->SetClip(box);
        PushDWriteClip(box, g_renderScale);
        QsFillRound(g, RectF(x0, y, cw, boxH), 20.0f, QsOv(22));
    }
    REAL ry = y + pad;
    for (auto& row : rows) {
        QsSubRow(g, RectF(x0 + pad, ry, cw - pad * 2.0f, rowH), row.id, row.text.c_str(),
                 row.checked, row.icon, row.q, row.sec, row.dim, row.spinning);
        ry += rowH;
        if (kind == 1 && hasPwdBox && row.text == g_wifiPwdSsid) {
            RectF inputR(x0 + pad + 12.0f, ry + 4.0f, cw - pad * 2.0f - 96.0f, 34.0f);
            RectF eyeR(inputR.X + inputR.Width - 30.0f, inputR.Y + 2.0f, 28.0f, 30.0f);
            RectF connR(x0 + cw - pad - 78.0f, ry + 4.0f, 70.0f, 34.0f);

            QsAddHit(RectF(inputR.X, inputR.Y, inputR.Width - 30.0f, inputR.Height), QS_WIFI_PWD_INPUT);
            QsAddHit(eyeR, QS_WIFI_PWD_TOGGLE_SHOW);
            QsAddHit(connR, QS_WIFI_PWD_CONNECT);

            if (g) {
                QsFillRound(g, inputR, 10.0f, QsOv(g_qsLight ? 32 : 42));
                Pen borderPen(g_wifiPwdFocused ? QsAccent(false) : QsOv(65), g_wifiPwdFocused ? 1.5f : 1.0f);
                GraphicsPath ipPath;
                AddRoundedRect(ipPath, inputR.X, inputR.Y, inputR.Width, inputR.Height, 10.0f);
                g->DrawPath(&borderPen, &ipPath);

                std::wstring dispPwd;
                Color pwdColor = QsFg();
                if (g_wifiPwdInput.empty()) {
                    dispPwd = g_wifiPwdFocused ? L"|" : L"Password...";
                    pwdColor = g_wifiPwdFocused ? QsFg() : QsFg(120);
                } else {
                    if (g_wifiPwdShow) dispPwd = g_wifiPwdInput;
                    else dispPwd.assign(g_wifiPwdInput.size(), L'\x2022');
                    if (g_wifiPwdFocused) dispPwd += L"|";
                }
                QsText(g, dispPwd.c_str(), RectF(inputR.X + 10.0f, inputR.Y, inputR.Width - 40.0f, inputR.Height),
                       13.0f, false, pwdColor);

                if (g_qsHover == QS_WIFI_PWD_TOGGLE_SHOW) {
                    QsFillRound(g, eyeR, 8.0f, QsOv(35));
                }
                QsGlyph(g, 0xE7B3, eyeR, 13.5f, g_wifiPwdShow ? QsAccent(false) : QsFg(175));

                bool hovConn = (g_qsHover == QS_WIFI_PWD_CONNECT);
                QsFillRound(g, connR, 10.0f, QsAccent(hovConn));
                QsText(g, L"Connect", connR, 12.5f, true, Color(255, 255, 255, 255), StringAlignmentCenter);
            }
            ry += pwdRowH;
        }
    }

    if (kind == 3 && !apps.empty()) {
        if (g) {
            Pen sep(QsOv(40), 1.0f);
            g->DrawLine(&sep, x0 + 16.0f, ry + 3.0f, x0 + cw - 16.0f, ry + 3.0f);
        }
        ry += 6.0f;
        QsText(g, L"Application Volume", RectF(x0 + 16.0f, ry, cw - 32.0f, appHeaderH),
               12.0f, true, QsFg(155));
        ry += appHeaderH;

        for (size_t i = 0; i < apps.size(); ++i) {
            const AppAudioSession& app = apps[i];
            int muteId = QS_APP_MUTE_BASE + (int)i;
            int volId  = QS_APP_VOL_BASE + (int)i;

            RectF iconBtn(x0 + pad + 4.0f, ry + 10.0f, 28.0f, 28.0f);
            QsAddHit(iconBtn, muteId);
            if (g) {
                if (g_qsHover == muteId) {
                    QsFillRound(g, iconBtn, 14.0f, QsOv(42));
                }
                DrawAppSessionIcon(g, app, RectF(iconBtn.X + 4.0f, iconBtn.Y + 4.0f, 20.0f, 20.0f));

                QsText(g, app.name.c_str(),
                       RectF(x0 + pad + 38.0f, ry + 3.0f, cw - pad * 2.0f - 90.0f, 18.0f),
                       12.5f, app.active, app.muted ? QsFg(125) : QsFg());

                wchar_t pctBuf[16];
                if (app.muted) wcscpy_s(pctBuf, L"Muted");
                else StringCchPrintfW(pctBuf, ARRAYSIZE(pctBuf), L"%d%%", app.volume);
                QsText(g, pctBuf,
                       RectF(x0 + cw - pad - 54.0f, ry + 3.0f, 44.0f, 18.0f),
                       11.5f, false, QsFg(150), StringAlignmentFar);
            }
            QsSlider(g, RectF(x0 + pad + 38.0f, ry + 21.0f, cw - pad * 2.0f - 46.0f, 24.0f),
                     volId, app.muted ? 0.0f : (REAL)app.volume / 100.0f);
            ry += appRowH;
        }
    }

    if (g) {
        Pen sep(QsOv(40), 1.0f);
        g->DrawLine(&sep, x0 + 16.0f, ry + 2.0f, x0 + cw - 16.0f, ry + 2.0f);
    }
    ry += 4.0f;
    QsSubRow(g, RectF(x0 + pad, ry, cw - pad * 2.0f, rowH), QS_SUB_SETTINGS, footer, false, 0, 0, false, false);
    if (g) {
        PopDWriteClip();
        g->Restore(subState);
    }
    y += animBoxH + QS_GAP;
}

// Lays out (and, when g != NULL, draws) the whole menu. Records hit rectangles.
static void QsLayout(Graphics* g, int& outH) {
    g_qsHits.clear();
    const REAL x0 = (REAL)QS_PAD, cw = (REAL)(QS_W - 2 * QS_PAD);
    REAL y = (REAL)QS_PAD;

    // Top row: battery on the left, system buttons (including Hidden Icons arrow) on the right.
    {
        const REAL h = 36.0f, cy = y + h / 2.0f;
        if (g_hasBattery && g) {
            DrawGnomeVerticalBattery(*g, x0 + 8.0f, cy, g_batteryPercent, false);
            wchar_t buf[16];
            StringCchPrintfW(buf, 16, L"%d%%", g_batteryPercent);
            QsText(g, buf, RectF(x0 + 8.0f + 18.0f, y, 80.0f, h),
                   13.5f, true, QsFg());
        }
        REAL bx = x0 + cw - h;
        QsCircleButton(g, RectF(bx, y, h, h), QS_POWER, 0xE7E8);
        bx -= h + 8.0f;
        QsCircleButton(g, RectF(bx, y, h, h), QS_LOCK, 0xE72E);
        bx -= h + 8.0f;
        QsCircleButton(g, RectF(bx, y, h, h), QS_SETTINGS, 0xE713);
        bx -= h + 8.0f;
        QsCircleButton(g, RectF(bx, y, h, h), QS_SHOT, 0xE722);
        bx -= h + 8.0f;
        QsCircleButton(g, RectF(bx, y, h, h), QS_TRAY, 0xE70D, g_arrowAnim[7] * 180.0f);
        y += h + QS_GAP;
        if (g_qsSub == 6 || (g_qsSub == 0 && g_qsSubAnim > 0.001f && g_qsPrevSub == 6)) {
            QsSubmenu(g, x0, cw, y, 6);
        } else if (g_qsSub == 7 || (g_qsSub == 0 && g_qsSubAnim > 0.001f && g_qsPrevSub == 7)) {
            QsSubmenu(g, x0, cw, y, 7);
        }
    }

    // Volume slider + output device chooser
    {
        const REAL h = 36.0f;
        RectF icon(x0, y, h, h);
        QsFlatHover(g, icon, QS_VOL_ICON);
        if (g) DrawGnomeSpeaker(*g, x0 + h / 2.0f - 6.5f, y + h / 2.0f, g_volumeMuted, g_volumePercent);
        RectF arrow(x0 + cw - h, y, h, h);
        QsSlider(g, RectF(x0 + h + 8.0f, y, cw - 2.0f * h - 16.0f, h), QS_VOL_SLIDER,
                 g_volumeMuted ? 0.0f : (REAL)g_volumePercent / 100.0f);
        float volAngle = g_arrowAnim[3] * 180.0f;
        QsFlatButton(g, arrow, QS_VOL_ARROW, 0xE70D, volAngle);
        y += h + QS_GAP;
        if (g_qsSub == 3 || (g_qsSub == 0 && g_qsSubAnim > 0.001f && g_qsPrevSub == 3)) {
            QsSubmenu(g, x0, cw, y, 3);
        }
    }

    // Brightness slider
    if (g_brightness >= 0) {
        const REAL h = 36.0f;
        QsGlyph(g, 0xE706, RectF(x0, y, h, h), 17.0f, QsFg());
        QsSlider(g, RectF(x0 + h + 8.0f, y, cw - h - 8.0f, h), QS_BRI_SLIDER, (REAL)g_brightness / 100.0f);
        y += h + QS_GAP;
    }

    // Quick toggles (two per row), in the order chosen in the mod settings.
    std::vector<std::wstring> tileNames;
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    tileNames = g_tileNames;
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);

    std::vector<int> tiles;
    for (const std::wstring& name : tileNames) {
        int id = 0;
        if (name == L"wifi") { if (g_wifiRadio != -1) id = QS_WIFI; }
        else if (name == L"bluetooth") { if (g_btRadio != -1) id = QS_BT; }
        else if (name == L"darkstyle") id = QS_DARK;
        else if (name == L"microphone") { if (g_micMuted != -1) id = QS_MIC; }
        else if (name == L"powermode") { if (g_powerMode != -1) id = QS_PMODE; }
        else if (name == L"energysaver") { if (g_hasBattery) id = QS_ENERGY; }
        else if (name == L"cast") id = QS_CAST;
        else if (name == L"project") id = QS_PROJECT;
        if (id && std::find(tiles.begin(), tiles.end(), id) == tiles.end()) tiles.push_back(id);
    }

    const REAL tw = (cw - QS_GAP) / 2.0f, th = 48.0f;
    for (size_t i = 0; i < tiles.size(); ++i) {
        REAL tx = x0 + (REAL)(i % 2) * (tw + QS_GAP);
        RectF r(tx, y, tw, th);
        switch (tiles[i]) {
            case QS_WIFI: {
                std::wstring ssidCopy;
                if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
                ssidCopy = g_wifiSsid;
                if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
                const wchar_t* sub = (g_wifiRadio == 0) ? L"Off"
                    : (g_wifiConnected && !ssidCopy.empty() ? ssidCopy.c_str() : L"Not Connected");
                bool active = g_wifiRadio == 1 || (g_wifiRadio == -2 && g_wifiConnected);
                QsTile(g, r, QS_WIFI, QS_WIFI_ARROW, active, true, L"Wi-Fi", sub, 0);
                break;
            }
            case QS_BT: {
                std::wstring sub = L"Off";
                if (g_btRadio != 0) {
                    int n = 0;
                    std::wstring first;
                    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
                    for (auto& d : g_btDevs) if (d.connected) { if (!n) first = d.name; ++n; }
                    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
                    sub = n == 0 ? L"On" : (n == 1 ? first : std::to_wstring(n) + L" Connected");
                }
                QsTile(g, r, QS_BT, QS_BT_ARROW, g_btRadio == 1, true, L"Bluetooth", sub.c_str(), 1);
                break;
            }
            case QS_DARK:
                QsTile(g, r, QS_DARK, 0, g_darkStyle, false, L"Dark Style", NULL, 2);
                break;
            case QS_MIC:
                QsTile(g, r, QS_MIC, 0, g_micMuted == 0, false, L"Microphone", NULL, 3);
                break;
            case QS_PMODE: {
                static const wchar_t* names[3] = { L"Power Saver", L"Balanced", L"Performance" };
                int m = (g_powerMode >= 0 && g_powerMode <= 2) ? g_powerMode : 1;
                bool esOn = IsEnergySaverActive();
                if (esOn && g_qsSub == 4) g_qsSub = 0;
                QsTile(g, r, QS_PMODE, QS_PMODE, !esOn && m != 1, true, L"Power Mode", names[m], 4, esOn);
                break;
            }
            case QS_ENERGY:
                QsTile(g, r, QS_ENERGY, 0, IsEnergySaverActive(), false, L"Energy Saver", NULL, 5);
                break;
            case QS_CAST:
                QsTile(g, r, QS_CAST, 0, false, false, L"Cast", NULL, 6);
                break;
            case QS_PROJECT: {
                static const wchar_t* topoNames[4] = { L"PC Screen", L"Duplicate", L"Extend", L"Second Screen" };
                int tIdx = (g_projTopology >= 1 && g_projTopology <= 4) ? (g_projTopology - 1) : 0;
                QsTile(g, r, QS_PROJECT, QS_PROJECT_ARROW, g_projTopology == 3, true, L"Project", topoNames[tIdx], 7);
                break;
            }
        }
        bool rowEnd = (i % 2 == 1) || i + 1 == tiles.size();
        if (rowEnd) {
            y += th + QS_GAP;
            int activeSub = g_qsSub ? g_qsSub : (g_qsSubAnim > 0.001f ? g_qsPrevSub : 0);
            bool wantSub = false;
            for (size_t k = (i % 2 == 1) ? i - 1 : i; k <= i; ++k) {
                if ((activeSub == 1 && tiles[k] == QS_WIFI) || (activeSub == 2 && tiles[k] == QS_BT) ||
                    (activeSub == 4 && tiles[k] == QS_PMODE && !IsEnergySaverActive()) ||
                    (activeSub == 5 && tiles[k] == QS_PROJECT)) wantSub = true;
            }
            if (wantSub) QsSubmenu(g, x0, cw, y, activeSub);
        }
    }
    if (tiles.empty()) y += QS_GAP;
    outH = (int)ceilf(y - QS_GAP + QS_PAD);
}

static HDC g_qsDC = NULL;
static HBITMAP g_qsDib = NULL;
static HBITMAP g_qsOldBmp = NULL;
static void* g_qsPixels = NULL;
static int g_qsCapW = 0;
static int g_qsCapH = 0;

static void ReleaseQsDib() {
    if (g_qsDib && g_qsDC) {
        SelectObject(g_qsDC, g_qsOldBmp);
        g_qsOldBmp = NULL;
    }
    if (g_qsDib) {
        DeleteObject(g_qsDib);
        g_qsDib = NULL;
    }
    if (g_qsDC) {
        DeleteDC(g_qsDC);
        g_qsDC = NULL;
    }
    g_qsPixels = NULL;
    g_qsCapW = g_qsCapH = 0;
}

static bool IsPointOnAnyBarStatusPill(POINT pt) {
    for (const auto& b : g_bars) {
        if (!b || !b->hwnd || b->isFullscreenHidden) continue;
        if (pt.x >= b->rcMon.left && pt.x < b->rcMon.right &&
            pt.y >= b->rcMon.top && pt.y < b->rcMon.top + b->physBarH) {
            float sc = std::max(0.5f, b->scale);
            int lx = (int)floorf((float)(pt.x - b->rcMon.left) / sc + 0.5f);
            if (lx >= b->statusLeft && lx <= b->statusRight) return true;
        }
    }
    return false;
}

static bool IsPointOnAnyBarClockPill(POINT pt) {
    for (const auto& b : g_bars) {
        if (!b || !b->hwnd || b->isFullscreenHidden) continue;
        if (pt.x >= b->rcMon.left && pt.x < b->rcMon.right &&
            pt.y >= b->rcMon.top && pt.y < b->rcMon.top + b->physBarH) {
            float sc = std::max(0.5f, b->scale);
            int lx = (int)floorf((float)(pt.x - b->rcMon.left) / sc + 0.5f);
            if (lx >= b->clockLeft && lx <= b->clockRight) return true;
        }
    }
    return false;
}

static void QsRedraw() {
    if (!g_hQsWnd || !g_qsOpen) return;

    if (MonitorBar* mb = FindBarByMonitor(g_qsMon)) {
        g_qsMonRect = mb->rcMon;
        g_qsBarPhysH = mb->physBarH;
        g_qsScale = mb->scale;
    } else if (g_qsMonRect.right <= g_qsMonRect.left) {
        if (MonitorBar* pb = GetPrimaryOrFirstBar()) {
            g_qsMon = pb->hMon;
            g_qsMonRect = pb->rcMon;
            g_qsBarPhysH = pb->physBarH;
            g_qsScale = pb->scale;
        } else {
            g_qsMonRect = { 0, 0, GetSystemMetrics(SM_CXSCREEN), GetSystemMetrics(SM_CYSCREEN) };
            g_qsBarPhysH = BAR_HEIGHT;
            g_qsScale = 1.0f;
        }
    }

    g_qsLight = !g_darkStyle;
    g_iconBase = g_qsLight ? 30 : 255;
    int h = 0;
    QsLayout(NULL, h);
    if (h < 40) h = 40;

    int monW = std::max<int>(320, g_qsMonRect.right - g_qsMonRect.left);
    int monH = std::max<int>(240, g_qsMonRect.bottom - g_qsMonRect.top);
    float s = std::max(0.75f, g_qsScale);
    float maxScaleW = (float)(monW - 16) / (float)QS_W;
    float maxScaleH = (float)(monH - g_qsBarPhysH - 12) / (float)h;
    s = std::min(s, std::min(maxScaleW, maxScaleH));
    if (s < 0.60f) s = 0.60f;
    g_qsRenderScale = s;

    int physW = std::max(64, (int)ceilf((float)QS_W * s));
    int physH = std::max(40, (int)ceilf((float)h * s));

    if (!g_qsDC) g_qsDC = CreateCompatibleDC(NULL);
    if (!g_qsDC) return;

    if (physW > g_qsCapW || physH > g_qsCapH || !g_qsDib) {
        int newCapW = std::max(physW + 32, g_qsCapW);
        int newCapH = std::max(physH + 160, std::max(g_qsCapH, 720));
        if (g_qsDib) {
            SelectObject(g_qsDC, g_qsOldBmp);
            DeleteObject(g_qsDib);
            g_qsDib = NULL;
            g_qsPixels = NULL;
        }
        BITMAPINFO bi = {};
        bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
        bi.bmiHeader.biWidth = newCapW;
        bi.bmiHeader.biHeight = -newCapH; // top-down DIB
        bi.bmiHeader.biPlanes = 1;
        bi.bmiHeader.biBitCount = 32;
        bi.bmiHeader.biCompression = BI_RGB;
        g_qsDib = CreateDIBSection(NULL, &bi, DIB_RGB_COLORS, &g_qsPixels, NULL, 0);
        if (!g_qsDib || !g_qsPixels) return;
        g_qsOldBmp = (HBITMAP)SelectObject(g_qsDC, g_qsDib);
        g_qsCapW = newCapW;
        g_qsCapH = newCapH;
    }

    memset(g_qsPixels, 0, (size_t)g_qsCapW * physH * 4);
    g_dwriteQueue.clear();
    g_dwriteClipStack.clear();

    g_renderScale = s;
    {
        Bitmap bmp(physW, physH, g_qsCapW * 4, PixelFormat32bppPARGB, (BYTE*)g_qsPixels);
        bmp.SetResolution(96.0f, 96.0f);
        Graphics g(&bmp);
        g.SetSmoothingMode(SmoothingModeAntiAlias);
        g.SetPixelOffsetMode(PixelOffsetModeHighQuality);
        g.SetCompositingQuality(CompositingQualityHighSpeed);
        g.SetInterpolationMode(InterpolationModeHighQualityBicubic);
        g.SetTextRenderingHint(TextRenderingHintAntiAliasGridFit);
        g.ScaleTransform(s, s);

        BYTE alpha = (BYTE)(g_qsLight ? 250 : 252);
        GraphicsPath bg;
        AddRoundedRect(bg, 0.5f, 0.5f, (REAL)QS_W - 1.0f, (REAL)h - 1.0f, 26.0f);
        SolidBrush bgBrush(g_qsLight
            ? Color(alpha, 245, 245, 247)
            : Color(alpha, 18, 18, 20));
        g.FillPath(&bgBrush, &bg);
        Pen border(QsOv(g_qsLight ? 25 : 30), 1.0f);
        g.DrawPath(&border, &bg);

        int h2 = 0;
        QsLayout(&g, h2);
    }
    g_renderScale = 1.0f;
    g_iconBase = 255;

    FlushDWriteTextQueue(g_qsDC, physW, physH);
    GdiFlush();

    int ySlide = (int)lroundf((1.0f - g_qsOpenAnim) * 8.0f * s);
    int marginRight = (int)lroundf(8.0f * s);
    int marginTop = (int)lroundf(4.0f * s);
    BYTE winAlpha = (BYTE)(std::max(0.0f, std::min(1.0f, g_qsOpenAnim)) * 255.0f + 0.5f);
    POINT dst = {
        g_qsMonRect.right - physW - marginRight,
        g_qsMonRect.top + g_qsBarPhysH + marginTop - ySlide
    };
    POINT src = { 0, 0 };
    SIZE sz = { physW, physH };
    BLENDFUNCTION bf = { AC_SRC_OVER, 0, winAlpha, AC_SRC_ALPHA };
    UpdateLayeredWindow(g_hQsWnd, NULL, &dst, &sz, g_qsDC, &src, 0, &bf, ULW_ALPHA);
}

static bool s_prevMouseDown = false;

static void QsSetWifiPasswordFocus(bool focus) {
    g_wifiPwdFocused = focus;
    if (!g_hQsWnd) return;
    LONG_PTR ex = GetWindowLongPtrW(g_hQsWnd, GWL_EXSTYLE);
    if (focus) {
        if (ex & WS_EX_NOACTIVATE) {
            SetWindowLongPtrW(g_hQsWnd, GWL_EXSTYLE, ex & ~WS_EX_NOACTIVATE);
        }
        AllowSetForegroundWindow(GetCurrentProcessId());
        SetForegroundWindow(g_hQsWnd);
        SetFocus(g_hQsWnd);
    } else {
        if (!(ex & WS_EX_NOACTIVATE)) {
            SetWindowLongPtrW(g_hQsWnd, GWL_EXSTYLE, ex | WS_EX_NOACTIVATE);
        }
    }
}

static void QsStartAnimTimer();

void CloseQuickSettings() {
    if (!g_qsOpen) return;
    g_qsOpen = false;
    g_qsMon = NULL;
    SetConnectingBtName(L"");
    SetConnectingWifiSsid(L"");
    g_wifiPwdSsid.clear();
    g_wifiPwdInput.clear();
    g_wifiPwdShow = false;
    QsSetWifiPasswordFocus(false);
    if (g_hQsWnd) {
        KillTimer(g_hQsWnd, TIMER_QS_ID);
        KillTimer(g_hQsWnd, TIMER_QS_ANIM_ID);
        if (GetCapture() == g_hQsWnd) ReleaseCapture();
        ShowWindow(g_hQsWnd, SW_HIDE);
    }
    AnimRelease(ANIM_CH_QS);
    g_qsSub = 0;
    g_qsPrevSub = 0;
    g_qsSubAnim = 0.0f;
    g_qsOpenAnim = 0.0f;
    for (int k = 0; k < 8; ++k) g_arrowAnim[k] = 0.0f;
    g_qsHover = g_qsDown = g_qsDrag = 0;
    InvalidateAllBars();
}

void CloseCalendarDrawer();

void OpenQuickSettings(MonitorBar* sourceBar = nullptr) {
    if (!g_hQsWnd) return;
    MonitorBar* bar = sourceBar ? sourceBar : GetPrimaryOrFirstBar();
    if (g_qsOpen) {
        if (bar && bar->hMon == g_qsMon) return;
        CloseQuickSettings();
    }
    if (g_calOpen) CloseCalendarDrawer();

    if (bar) {
        g_qsMon = bar->hMon;
        g_qsMonRect = bar->rcMon;
        g_qsBarPhysH = bar->physBarH;
        g_qsScale = bar->scale;
    } else {
        POINT pt = {};
        GetCursorPos(&pt);
        HMONITOR hMon = MonitorFromPoint(pt, MONITOR_DEFAULTTOPRIMARY);
        MONITORINFO mi = { sizeof(mi) };
        if (hMon && GetMonitorInfoW(hMon, &mi)) {
            g_qsMon = hMon;
            g_qsMonRect = mi.rcMonitor;
        } else {
            g_qsMon = NULL;
            g_qsMonRect = { 0, 0, GetSystemMetrics(SM_CXSCREEN), GetSystemMetrics(SM_CYSCREEN) };
        }
        g_qsBarPhysH = BAR_HEIGHT;
        g_qsScale = 1.0f;
    }
    g_qsRenderScale = g_qsScale;

    g_qsOpen = true;
    g_qsSub = 0;
    g_qsPrevSub = 0;
    g_qsSubAnim = 0.0f;
    g_qsOpenAnim = AnimationsEnabled() ? 0.25f : 1.0f;
    g_wifiPwdSsid.clear();
    g_wifiPwdInput.clear();
    g_wifiPwdShow = false;
    QsSetWifiPasswordFocus(false);
    for (int k = 0; k < 8; ++k) g_arrowAnim[k] = 0.0f;
    g_qsHover = g_qsDown = g_qsDrag = 0;
    g_qsTick = 0;
    if (!g_customAccentConfigured) {
        g_accentColor = GetWindowsAccentColor();
    }
    // Instant (<0.1ms) cached/in-proc reads so opening Quick Settings never blocks the UI thread
    PollVolumeStatus();
    g_darkStyle = QsReadDarkStyle();

    s_prevMouseDown = ((GetAsyncKeyState(VK_LBUTTON) & 0x8000) != 0) ||
                      ((GetAsyncKeyState(VK_RBUTTON) & 0x8000) != 0) ||
                      ((GetAsyncKeyState(VK_MBUTTON) & 0x8000) != 0);
    SetTimer(g_hQsWnd, TIMER_QS_ID, 30, NULL);
    QsStartAnimTimer();
    QsRedraw();
    SetWindowPos(g_hQsWnd, HWND_TOPMOST, 0, 0, 0, 0,
                 SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE | SWP_SHOWWINDOW);
    InvalidateAllBars();

    // Trigger asynchronous hardware refresh on the background status thread
    RequestStatusUpdate(STATUS_REQ_BT | STATUS_REQ_AUDIO | STATUS_REQ_TRAY | STATUS_REQ_BRIGHTNESS);
}

void ToggleQuickSettings(MonitorBar* sourceBar = nullptr) {
    MonitorBar* target = sourceBar ? sourceBar : GetPrimaryOrFirstBar();
    if (g_qsOpen) {
        if (target && target->hMon != g_qsMon) {
            OpenQuickSettings(target);
        } else {
            CloseQuickSettings();
        }
    } else {
        OpenQuickSettings(target);
    }
}

static int QsHitTest(int x, int y) {
    PointF p((REAL)x, (REAL)y);
    for (size_t i = g_qsHits.size(); i-- > 0;) {
        if (g_qsHits[i].r.Contains(p)) return g_qsHits[i].id;
    }
    return 0;
}

static bool IsAnyQsSlider(int id) {
    return id == QS_VOL_SLIDER || id == QS_BRI_SLIDER ||
           (id >= QS_APP_VOL_BASE && id < QS_APP_MUTE_BASE);
}

static bool QsSliderDrag(int id, int x) {
    for (auto& h : g_qsHits) {
        if (h.id != id) continue;
        REAL v = ((REAL)x - (h.r.X + QS_HANDLE / 2.0f)) / (h.r.Width - QS_HANDLE);
        if (v < 0.0f) v = 0.0f;
        if (v > 1.0f) v = 1.0f;
        int pct = (int)(v * 100.0f + 0.5f);
        if (id == QS_VOL_SLIDER) {
            int oldV = g_volumePercent;
            bool oldM = g_volumeMuted;
            SetVolumePercent(pct);
            return (g_volumePercent != oldV || g_volumeMuted != oldM);
        } else if (id == QS_BRI_SLIDER) {
            int oldB = g_brightness;
            g_brightness = pct;
            QsRequestBrightness();
            return (g_brightness != oldB);
        } else if (id >= QS_APP_VOL_BASE && id < QS_APP_MUTE_BASE) {
            return SetAppVolumePercent((size_t)(id - QS_APP_VOL_BASE), pct);
        }
        break;
    }
    return false;
}

static ULONGLONG s_lastQsAnimTick = 0;

static void QsStartAnimTimer() {
    AnimRequest(ANIM_CH_QS);
    if (g_hQsWnd) {
        s_lastQsAnimTick = GetTickCount64();
        SetTimer(g_hQsWnd, TIMER_QS_ANIM_ID, 16, NULL);
    }
}

static void QsStartWifiConnect(const WifiNet& n, const std::wstring& password) {
    g_wifiPwdSsid.clear();
    g_wifiPwdInput.clear();
    g_wifiPwdShow = false;
    QsSetWifiPasswordFocus(false);

    SetConnectingWifiSsid(n.ssid);
    QsStartAnimTimer();
    QsRedraw();

    WifiConnectReq* req = new WifiConnectReq{ n, password };
    InterlockedIncrement(&g_workers);
    HANDLE hW = CreateThread(NULL, 0, WifiConnectWorkerThread, req, 0, NULL);
    if (hW) {
        CloseHandle(hW);
    } else {
        InterlockedDecrement(&g_workers);
        delete req;
        SetConnectingWifiSsid(L"");
    }
}

static void QsSubmitWifiPassword() {
    if (g_wifiPwdSsid.empty()) return;
    WifiNet target = {};
    bool found = false;
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    for (const auto& w : g_wifiNets) {
        if (w.ssid == g_wifiPwdSsid) { target = w; found = true; break; }
    }
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
    if (!found) {
        target.ssid = g_wifiPwdSsid;
        target.secured = true;
        target.saved = false;
        target.authAlgo = DOT11_AUTH_ALGO_RSNA_PSK;
        target.cipherAlgo = DOT11_CIPHER_ALGO_CCMP;
    }
    std::wstring pwd = g_wifiPwdInput;
    QsStartWifiConnect(target, pwd);
}

static void QsToggleSubmenu(int which) {
    if (g_qsSub == 1 && which != 1) {
        g_wifiPwdSsid.clear();
        g_wifiPwdInput.clear();
        QsSetWifiPasswordFocus(false);
    }
    if (g_qsSub == which) {
        g_qsPrevSub = g_qsSub;
        g_qsSub = 0;
        if (which == 1) {
            g_wifiPwdSsid.clear();
            g_wifiPwdInput.clear();
            QsSetWifiPasswordFocus(false);
        }
    } else {
        if (g_qsSub != 0 && g_qsSub != which) {
            g_qsSubAnim = 0.0f;
        }
        g_qsPrevSub = which;
        g_qsSub = which;
    }
    QsStartAnimTimer();
    if (which == 1 && g_qsSub == 1) {
        RequestStatusUpdate(STATUS_REQ_WIFI_SCAN);
    } else if (which == 2 && g_qsSub == 2) {
        RequestStatusUpdate(STATUS_REQ_BT);
    } else if (which == 3 && g_qsSub == 3) {
        RequestStatusUpdate(STATUS_REQ_AUDIO);
    } else if (which == 5 && g_qsSub == 5) {
        RequestStatusUpdate(STATUS_REQ_AUDIO);
    } else if (which == 7 && g_qsSub == 7) {
        RequestStatusUpdate(STATUS_REQ_TRAY);
    }
}

static void QsActivate(int id) {
    switch (id) {
        case QS_TRAY:
            QsToggleSubmenu(7);
            break;
        case QS_SHOT:
            CloseQuickSettings();
            keybd_event(VK_LWIN, 0, 0, 0);
            keybd_event(VK_SHIFT, 0, 0, 0);
            keybd_event('S', 0, 0, 0);
            keybd_event('S', 0, KEYEVENTF_KEYUP, 0);
            keybd_event(VK_SHIFT, 0, KEYEVENTF_KEYUP, 0);
            keybd_event(VK_LWIN, 0, KEYEVENTF_KEYUP, 0);
            return;
        case QS_SETTINGS:
            CloseQuickSettings();
            QsOpenUri(L"ms-settings:");
            return;
        case QS_LOCK:
            CloseQuickSettings();
            LockWorkStation();
            return;
        case QS_POWER:
            QsToggleSubmenu(6);
            break;
        case QS_PWR_SLEEP: {
            CloseQuickSettings();
            HMODULE pm = GetPowrProf();
            if (pm) {
                typedef BOOLEAN (WINAPI *PFN_SetSuspendState)(BOOLEAN, BOOLEAN, BOOLEAN);
                PFN_SetSuspendState pSetSuspendState = (PFN_SetSuspendState)GetProcAddress(pm, "SetSuspendState");
                if (pSetSuspendState) pSetSuspendState(FALSE, FALSE, FALSE);
            }
            return;
        }
        case QS_PWR_RESTART: {
            CloseQuickSettings();
            HANDLE hToken = NULL;
            if (OpenProcessToken(GetCurrentProcess(), TOKEN_ADJUST_PRIVILEGES | TOKEN_QUERY, &hToken)) {
                TOKEN_PRIVILEGES tp;
                LookupPrivilegeValueW(NULL, SE_SHUTDOWN_NAME, &tp.Privileges[0].Luid);
                tp.PrivilegeCount = 1;
                tp.Privileges[0].Attributes = SE_PRIVILEGE_ENABLED;
                AdjustTokenPrivileges(hToken, FALSE, &tp, 0, NULL, 0);
                CloseHandle(hToken);
            }
            ExitWindowsEx(EWX_REBOOT | EWX_FORCEIFHUNG, SHTDN_REASON_FLAG_PLANNED);
            return;
        }
        case QS_PWR_SHUTDOWN: {
            CloseQuickSettings();
            HANDLE hToken = NULL;
            if (OpenProcessToken(GetCurrentProcess(), TOKEN_ADJUST_PRIVILEGES | TOKEN_QUERY, &hToken)) {
                TOKEN_PRIVILEGES tp;
                LookupPrivilegeValueW(NULL, SE_SHUTDOWN_NAME, &tp.Privileges[0].Luid);
                tp.PrivilegeCount = 1;
                tp.Privileges[0].Attributes = SE_PRIVILEGE_ENABLED;
                AdjustTokenPrivileges(hToken, FALSE, &tp, 0, NULL, 0);
                CloseHandle(hToken);
            }
            ExitWindowsEx(EWX_POWEROFF | EWX_FORCEIFHUNG, SHTDN_REASON_FLAG_PLANNED);
            return;
        }
        case QS_PWR_LOCK:
            CloseQuickSettings();
            LockWorkStation();
            return;
        case QS_PWR_LOGOUT:
            CloseQuickSettings();
            ExitWindowsEx(EWX_LOGOFF | EWX_FORCEIFHUNG, 0);
            return;
        case QS_VOL_ICON:
            ToggleMuteOutput();
            break;
        case QS_VOL_ARROW:
            QsToggleSubmenu(3);
            break;
        case QS_WIFI_ARROW:
            QsToggleSubmenu(1);
            break;
        case QS_BT_ARROW:
            QsToggleSubmenu(2);
            break;
        case QS_WIFI: {
            bool turnOn = (g_wifiRadio == 0);
            g_wifiRadio = turnOn ? 1 : 0;
            StartPs(1, RadioScript(L"WiFi", turnOn));
            break;
        }
        case QS_BT: {
            bool turnOn = (g_btRadio == 0);
            g_btRadio = turnOn ? 1 : 0;
            StartPs(1, RadioScript(L"Bluetooth", turnOn));
            break;
        }
        case QS_DARK:
            QsToggleDarkStyle();
            break;
        case QS_MIC:
            ToggleMic();
            break;
        case QS_PMODE:
            if (!IsEnergySaverActive()) QsToggleSubmenu(4);
            break;
        case QS_ENERGY:
            ToggleEnergySaver();
            if (IsEnergySaverActive() && g_qsSub == 4) g_qsSub = 0;
            break;
        case QS_CAST:
            CloseQuickSettings();
            TriggerWinShortcut('K');
            return;
        case QS_PROJECT:
        case QS_PROJECT_ARROW:
            QsToggleSubmenu(5);
            break;
        case QS_SUB_SETTINGS:
            CloseQuickSettings();
            QsOpenUri(g_qsSub == 1 ? L"ms-settings:network-wifi"
                    : g_qsSub == 2 ? L"ms-settings:bluetooth"
                    : g_qsSub == 4 || g_qsSub == 6 ? L"ms-settings:powersleep"
                    : g_qsSub == 5 ? L"ms-settings:display" : L"ms-settings:sound");
            return;
        case QS_WIFI_PWD_INPUT:
            QsSetWifiPasswordFocus(true);
            break;
        case QS_WIFI_PWD_TOGGLE_SHOW:
            g_wifiPwdShow = !g_wifiPwdShow;
            QsSetWifiPasswordFocus(true);
            break;
        case QS_WIFI_PWD_CONNECT:
            QsSubmitWifiPassword();
            return;
        default:
            if (id >= QS_APP_MUTE_BASE) {
                ToggleAppMute((size_t)(id - QS_APP_MUTE_BASE));
            } else if (id >= QS_TRAY_BASE && id < QS_APP_VOL_BASE) {
                ActivateTrayIcon((size_t)(id - QS_TRAY_BASE), false);
                return;
            } else if (id >= QS_PROJ_BASE) {
                SetDisplayTopology((id - QS_PROJ_BASE) + 1);
            } else if (id >= QS_PM_BASE) {
                if (!IsEnergySaverActive()) SetPowerMode(id - QS_PM_BASE);
            } else if (id >= QS_BTDEV_BASE) {
                size_t i = (size_t)(id - QS_BTDEV_BASE);
                BtDev dev = {};
                bool valid = false;
                if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
                if (i < g_btDevs.size()) { dev = g_btDevs[i]; valid = true; }
                if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
                if (valid && GetConnectingBtName() != dev.name) {
                    SetConnectingBtName(dev.name);
                    g_connectingBtStart = GetTickCount64();
                    QsStartAnimTimer();
                    QsRedraw();

                    BtDev* pDev = new BtDev(dev);
                    InterlockedIncrement(&g_workers);
                    HANDLE hBt = CreateThread(NULL, 0, dev.connected ? BtDisconnectWorkerThread : BtConnectWorkerThread, pDev, 0, NULL);
                    if (hBt) {
                        CloseHandle(hBt);
                    } else {
                        InterlockedDecrement(&g_workers);
                        delete pDev;
                        SetConnectingBtName(L"");
                    }
                }
                break;
            } else if (id >= QS_NET_BASE) {
                size_t i = (size_t)(id - QS_NET_BASE);
                WifiNet n = {};
                bool valid = false;
                if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
                if (i < g_wifiNets.size()) { n = g_wifiNets[i]; valid = true; }
                if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
                if (valid && GetConnectingWifiSsid() != n.ssid) {
                    if (!n.connected && !n.saved && n.secured) {
                        if (g_wifiPwdSsid == n.ssid) {
                            g_wifiPwdSsid.clear();
                            g_wifiPwdInput.clear();
                            g_wifiPwdShow = false;
                            QsSetWifiPasswordFocus(false);
                        } else {
                            g_wifiPwdSsid = n.ssid;
                            g_wifiPwdInput.clear();
                            g_wifiPwdShow = false;
                            QsSetWifiPasswordFocus(true);
                        }
                    } else {
                        QsStartWifiConnect(n, L"");
                        return;
                    }
                }
            } else if (id >= QS_AUDIO_BASE) {
                size_t i = (size_t)(id - QS_AUDIO_BASE);
                std::wstring devId;
                if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
                if (i < g_audioDevs.size()) devId = g_audioDevs[i].id;
                if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
                if (!devId.empty()) {
                    SetDefaultAudioDevice(devId);
                    PollVolumeStatus();
                    RequestStatusUpdate(STATUS_REQ_AUDIO);
                }
            }
            break;
    }
    QsRedraw();
}

LRESULT CALLBACK QsWndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam) {
    switch (msg) {
        case WM_MOUSEACTIVATE:
            return g_wifiPwdFocused ? MA_ACTIVATE : MA_NOACTIVATE;

        case WM_ERASEBKGND:
            return 1;

        case WM_PAINT: {
            PAINTSTRUCT ps;
            BeginPaint(hwnd, &ps);
            EndPaint(hwnd, &ps);
            return 0;
        }

        case WM_KEYDOWN:
            if (g_qsOpen && g_qsSub == 1 && !g_wifiPwdSsid.empty() && g_wifiPwdFocused) {
                if (wParam == VK_RETURN) {
                    QsSubmitWifiPassword();
                    return 0;
                } else if (wParam == VK_ESCAPE) {
                    g_wifiPwdSsid.clear();
                    g_wifiPwdInput.clear();
                    g_wifiPwdShow = false;
                    QsSetWifiPasswordFocus(false);
                    QsRedraw();
                    return 0;
                } else if (wParam == VK_BACK) {
                    if ((GetKeyState(VK_CONTROL) & 0x8000) != 0) {
                        g_wifiPwdInput.clear();
                    } else if (!g_wifiPwdInput.empty()) {
                        g_wifiPwdInput.pop_back();
                    }
                    QsRedraw();
                    return 0;
                } else if (wParam == 'V' && (GetKeyState(VK_CONTROL) & 0x8000) != 0) {
                    if (OpenClipboard(hwnd)) {
                        HANDLE hData = GetClipboardData(CF_UNICODETEXT);
                        if (hData) {
                            const wchar_t* pText = (const wchar_t*)GlobalLock(hData);
                            if (pText) {
                                for (size_t i = 0; pText[i] && g_wifiPwdInput.size() < 64; ++i) {
                                    if (pText[i] >= 32 && pText[i] != 127) {
                                        g_wifiPwdInput.push_back(pText[i]);
                                    }
                                }
                                GlobalUnlock(hData);
                            }
                        }
                        CloseClipboard();
                        QsRedraw();
                    }
                    return 0;
                }
            }
            return 0;

        case WM_CHAR:
            if (g_qsOpen && g_qsSub == 1 && !g_wifiPwdSsid.empty() && g_wifiPwdFocused) {
                wchar_t ch = (wchar_t)wParam;
                if (ch >= 32 && ch != 127 && g_wifiPwdInput.size() < 64) {
                    g_wifiPwdInput.push_back(ch);
                    QsRedraw();
                }
                return 0;
            }
            return 0;

        case WM_QS_CLOSE:
            CloseQuickSettings();
            return 0;

        case 0x02E0 /*WM_DPICHANGED*/:
            return 0;

        case WM_QS_PSRESULT: {
            std::wstring* s = (std::wstring*)lParam;
            if (s) {
                QsHandlePs((int)wParam, *s);
                delete s;
            }
            if (g_qsOpen && !g_qsDrag) QsRedraw();
            return 0;
        }

        case WM_QS_BT_DONE:
            RequestStatusUpdate(STATUS_REQ_BT);
            if (g_qsOpen && !g_qsDrag) QsRedraw();
            return 0;

        case WM_QS_WIFI_DONE:
            RequestStatusUpdate(STATUS_REQ_WIFI_FAST);
            if (g_qsOpen && !g_qsDrag) QsRedraw();
            return 0;

        case WM_STATUS_UPDATED:
            if (g_qsOpen && !g_qsDrag) QsRedraw();
            return 0;

        case WM_AUDIO_VOLUME_CHANGED: {
            g_volumePercent = (int)wParam;
            g_volumeMuted = (lParam != 0);
            if (g_qsOpen && !g_qsDrag) QsRedraw();
            return 0;
        }

        case WM_LBUTTONDOWN: {
            float invS = 1.0f / std::max(0.5f, g_qsRenderScale);
            int x = (int)floorf((float)((short)LOWORD(lParam)) * invS + 0.5f);
            int y = (int)floorf((float)((short)HIWORD(lParam)) * invS + 0.5f);
            int id = QsHitTest(x, y);
            g_qsDown = id;
            if (IsAnyQsSlider(id)) {
                g_qsDrag = id;
                SetCapture(hwnd);
                QsSliderDrag(id, x);
                QsRedraw();
            }
            return 0;
        }

        case WM_RBUTTONDOWN: {
            float invS = 1.0f / std::max(0.5f, g_qsRenderScale);
            int x = (int)floorf((float)((short)LOWORD(lParam)) * invS + 0.5f);
            int y = (int)floorf((float)((short)HIWORD(lParam)) * invS + 0.5f);
            g_qsDown = QsHitTest(x, y);
            return 0;
        }

        case WM_RBUTTONUP: {
            float invS = 1.0f / std::max(0.5f, g_qsRenderScale);
            int x = (int)floorf((float)((short)LOWORD(lParam)) * invS + 0.5f);
            int y = (int)floorf((float)((short)HIWORD(lParam)) * invS + 0.5f);
            int id = QsHitTest(x, y);
            int down = g_qsDown;
            g_qsDown = 0;
            if (id >= QS_TRAY_BASE && id < QS_APP_VOL_BASE && id == down) {
                ActivateTrayIcon((size_t)(id - QS_TRAY_BASE), true);
            }
            return 0;
        }

        case WM_MOUSEMOVE: {
            float invS = 1.0f / std::max(0.5f, g_qsRenderScale);
            int x = (int)floorf((float)((short)LOWORD(lParam)) * invS + 0.5f);
            int y = (int)floorf((float)((short)HIWORD(lParam)) * invS + 0.5f);
            if (!g_qsTracking) {
                TRACKMOUSEEVENT tme = { sizeof(tme), TME_LEAVE, hwnd, 0 };
                TrackMouseEvent(&tme);
                g_qsTracking = true;
            }
            if (g_qsDrag) {
                if (QsSliderDrag(g_qsDrag, x)) {
                    QsRedraw();
                }
            } else {
                int id = QsHitTest(x, y);
                if (id != g_qsHover) {
                    g_qsHover = id;
                    QsRedraw();
                }
            }
            return 0;
        }

        case WM_MOUSELEAVE:
            g_qsTracking = false;
            if (!g_qsDrag && g_qsHover) {
                g_qsHover = 0;
                QsRedraw();
            }
            return 0;

        case WM_LBUTTONUP: {
            float invS = 1.0f / std::max(0.5f, g_qsRenderScale);
            int x = (int)floorf((float)((short)LOWORD(lParam)) * invS + 0.5f);
            int y = (int)floorf((float)((short)HIWORD(lParam)) * invS + 0.5f);
            if (g_qsDrag) {
                if (GetCapture() == hwnd) ReleaseCapture();
                g_qsDrag = 0;
                g_qsDown = 0;
                QsRedraw();
                return 0;
            }
            int id = QsHitTest(x, y);
            int down = g_qsDown;
            g_qsDown = 0;
            if (id && id == down && !IsAnyQsSlider(id)) QsActivate(id);
            return 0;
        }

        case WM_MOUSEWHEEL:
        case WM_POINTERWHEEL: {
            int delta = GET_WHEEL_DELTA_WPARAM(wParam) / WHEEL_DELTA;
            if (g_qsHover == QS_VOL_SLIDER || g_qsHover == QS_VOL_ICON) {
                SetVolumePercent((g_volumeMuted ? 0 : g_volumePercent) + delta * 5);
                QsRedraw();
            } else if (g_qsHover == QS_BRI_SLIDER && g_brightness >= 0) {
                int b = g_brightness + delta * 5;
                g_brightness = b < 0 ? 0 : (b > 100 ? 100 : b);
                QsRequestBrightness();
                QsRedraw();
            } else if ((g_qsHover >= QS_APP_VOL_BASE && g_qsHover < QS_APP_MUTE_BASE) ||
                       g_qsHover >= QS_APP_MUTE_BASE) {
                size_t idx = (g_qsHover >= QS_APP_MUTE_BASE)
                    ? (size_t)(g_qsHover - QS_APP_MUTE_BASE)
                    : (size_t)(g_qsHover - QS_APP_VOL_BASE);
                int curVol = 0;
                bool valid = false;
                if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
                if (idx < g_appAudioSessions.size()) {
                    curVol = g_appAudioSessions[idx].muted ? 0 : g_appAudioSessions[idx].volume;
                    valid = true;
                }
                if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
                if (valid && SetAppVolumePercent(idx, curVol + delta * 5)) {
                    QsRedraw();
                }
            }
            return 0;
        }

        case WM_CAPTURECHANGED:
            if (g_qsDrag) { g_qsDrag = 0; QsRedraw(); }
            return 0;

        case WM_TIMER:
            if (wParam == TIMER_QS_ANIM_ID && g_qsOpen) {
                if (g_hAnimThread) return 0;
                ULONGLONG now = GetTickCount64();
                float dt = (s_lastQsAnimTick > 0 && now > s_lastQsAnimTick)
                    ? (float)(now - s_lastQsAnimTick) : 15.6f;
                if (dt > 50.0f) dt = 50.0f;
                if (dt < 4.0f) dt = 4.0f;
                s_lastQsAnimTick = now;

                auto StepExp = [dt](float& val, float target) -> bool {
                    float diff = target - val;
                    float adiff = fabsf(diff);
                    float step = adiff * (dt * 0.024f) + (dt * 0.0045f);
                    if (adiff <= step || adiff <= 0.015f) {
                        val = target;
                        return true;
                    }
                    val += (diff > 0.0f) ? step : -step;
                    return false;
                };

                float target = g_qsSub ? 1.0f : 0.0f;
                bool doneSub = StepExp(g_qsSubAnim, target);
                bool allArrowsDone = true;
                for (int k = 1; k <= 7; ++k) {
                    float arrowTarget = (g_qsSub == k) ? 1.0f : 0.0f;
                    if (!StepExp(g_arrowAnim[k], arrowTarget)) {
                        allArrowsDone = false;
                    }
                }
                if (doneSub && g_qsSubAnim == target && allArrowsDone &&
                    GetConnectingBtName().empty() && GetConnectingWifiSsid().empty()) {
                    KillTimer(hwnd, TIMER_QS_ANIM_ID);
                    s_lastQsAnimTick = 0;
                    if (g_qsSub == 0) g_qsPrevSub = 0;
                }
                QsRedraw();
                return 0;
            } else if (wParam == TIMER_QS_ID && g_qsOpen) {
                MonitorBar* qb = FindBarByMonitor(g_qsMon);
                if (qb && qb->isFullscreenHidden) {
                    CloseQuickSettings();
                    return 0;
                }
                if (!g_wifiPwdFocused && (GetAsyncKeyState(VK_ESCAPE) & 0x8000)) {
                    CloseQuickSettings();
                    return 0;
                }
                // Detect mouse clicks outside Quick Settings without installing a system-wide WH_MOUSE_LL hook
                bool mouseDown = ((GetAsyncKeyState(VK_LBUTTON) & 0x8000) != 0) ||
                                 ((GetAsyncKeyState(VK_RBUTTON) & 0x8000) != 0) ||
                                 ((GetAsyncKeyState(VK_MBUTTON) & 0x8000) != 0);
                if (mouseDown && !s_prevMouseDown && !g_qsDrag) {
                    POINT pt;
                    GetCursorPos(&pt);
                    RECT r;
                    if (GetWindowRect(hwnd, &r) && !PtInRect(&r, pt)) {
                        bool onStatusPill = IsPointOnAnyBarStatusPill(pt);
                        bool onPopupMenu = false;
                        HWND hHit = WindowFromPoint(pt);
                        if (hHit) {
                            wchar_t cls[32] = {};
                            if (GetClassNameW(hHit, cls, 32) > 0 && wcscmp(cls, L"#32768") == 0) {
                                onPopupMenu = true;
                            }
                        }
                        if (!onStatusPill && !onPopupMenu) {
                            s_prevMouseDown = mouseDown;
                            CloseQuickSettings();
                            return 0;
                        }
                    }
                }
                s_prevMouseDown = mouseDown;
            }
            return 0;

        case WM_DESTROY:
            ReleaseQsDib();
            if (g_hQsWnd == hwnd) g_hQsWnd = NULL;
            return 0;
    }
    return DefWindowProc(hwnd, msg, wParam, lParam);
}

// ---------------------------------------------------------
// Interactive Calendar & Notification Drawer (GNOME Center Drop-Down)
// ---------------------------------------------------------
#define CAL_W 684
#define CAL_H 428
#define TIMER_CAL_ID 20
#define TIMER_CAL_ANIM_ID 21

enum CalId {
    CAL_NONE = 0,
    CAL_PREV_MONTH = 1,
    CAL_NEXT_MONTH = 2,
    CAL_TODAY_HEADER = 3,
    CAL_DND_TOGGLE = 4,
    CAL_CLEAR_BTN = 5,
    CAL_MEDIA_CARD = 6,
    CAL_MEDIA_PREV = 7,
    CAL_MEDIA_PLAY = 8,
    CAL_MEDIA_NEXT = 9,
    CAL_DAY_BASE = 100,          // 100..141 (42 calendar cells)
    CAL_NOTIF_DISMISS_BASE = 200,// 200..299
    CAL_NOTIF_CARD_BASE = 300    // 300..399
};

struct CalDayCell {
    int year;
    int month;
    int day;
    bool inCurrentMonth;
};

static int g_calViewYear = 2026;
static int g_calViewMonth = 1;
static int g_calSelYear = 2026;
static int g_calSelMonth = 1;
static int g_calSelDay = 1;
static CalDayCell g_calCells[42] = {};
static std::vector<QsHit> g_calHits;
static int g_calHover = 0;
static int g_calDown = 0;
static bool g_calTracking = false;
static float g_calNotifScroll = 0.0f;
static float g_calNotifTargetScroll = 0.0f;
static float g_calNotifMaxScroll = 0.0f;
static float g_calOpenAnim = 1.0f;
static float g_calDndAnim = 0.0f;
static ULONGLONG s_lastCalAnimTick = 0;
static bool s_prevCalMouseDown = false;

static int CalDaysInMonth(int year, int month) {
    static const int kDays[12] = { 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31 };
    if (month < 1 || month > 12) return 30;
    if (month == 2) {
        bool leap = ((year % 4 == 0) && (year % 100 != 0)) || (year % 400 == 0);
        return leap ? 29 : 28;
    }
    return kDays[month - 1];
}

static int CalDayOfWeek(int year, int month, int day) {
    SYSTEMTIME st = {};
    st.wYear = (WORD)year;
    st.wMonth = (WORD)month;
    st.wDay = (WORD)day;
    FILETIME ft = {};
    if (SystemTimeToFileTime(&st, &ft)) {
        SYSTEMTIME out = {};
        if (FileTimeToSystemTime(&ft, &out)) return (int)out.wDayOfWeek;
    }
    return 0;
}

static int CalDaysFromToday(int y, int m, int d, const SYSTEMTIME& today) {
    SYSTEMTIME a = {}, b = {};
    a.wYear = (WORD)y; a.wMonth = (WORD)m; a.wDay = (WORD)d;
    b.wYear = today.wYear; b.wMonth = today.wMonth; b.wDay = today.wDay;
    FILETIME fta = {}, ftb = {};
    if (!SystemTimeToFileTime(&a, &fta) || !SystemTimeToFileTime(&b, &ftb)) return 0;
    ULARGE_INTEGER ua, ub;
    ua.LowPart = fta.dwLowDateTime; ua.HighPart = fta.dwHighDateTime;
    ub.LowPart = ftb.dwLowDateTime; ub.HighPart = ftb.dwHighDateTime;
    LONGLONG diffTicks = (LONGLONG)ua.QuadPart - (LONGLONG)ub.QuadPart;
    return (int)(diffTicks / 864000000000LL);
}

static void CalStepMonth(int delta) {
    int m = g_calViewMonth + delta;
    int y = g_calViewYear;
    while (m < 1) { m += 12; y--; }
    while (m > 12) { m -= 12; y++; }
    if (y < 1970) y = 1970;
    if (y > 2100) y = 2100;
    g_calViewYear = y;
    g_calViewMonth = m;
}

static void CalAddHit(RectF r, int id) {
    if (id) g_calHits.push_back({ r, id });
}

static int CalHitTest(int x, int y) {
    PointF p((REAL)x, (REAL)y);
    for (size_t i = g_calHits.size(); i-- > 0;) {
        if (g_calHits[i].r.Contains(p)) return g_calHits[i].id;
    }
    return 0;
}

static void CalStartAnimTimer() {
    AnimRequest(ANIM_CH_CAL);
    if (g_hCalWnd) {
        s_lastCalAnimTick = GetTickCount64();
        SetTimer(g_hCalWnd, TIMER_CAL_ANIM_ID, 16, NULL);
    }
}

static void CalLayoutAndDraw(Graphics* g) {
    g_calHits.clear();
    if (!g) return;

    SYSTEMTIME today;
    GetLocalTime(&today);

    std::vector<NotifItem> notifs;
    bool dnd = false;
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    notifs = g_notifications;
    dnd = g_dndEnabled;
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);

    const REAL pad = 18.0f;
    const REAL lx = pad;
    const REAL lw = 352.0f;
    const REAL divX = lx + lw + 16.0f;
    const REAL rx = divX + 16.0f;
    const REAL rw = (REAL)CAL_W - rx - pad;

    // ---- LEFT PANE: Media Player + Notification History + DND / Clear ----
    REAL curY = pad;
    const REAL bottomBarH = 34.0f;
    const REAL bottomBarY = (REAL)CAL_H - pad - bottomBarH;

    // 1. Optional Spotify Media Card at top of notification pane
    if (g_spotifyActive && !g_spotifyTitle.empty()) {
        const REAL cardH = 60.0f;
        RectF mediaCard(lx, curY, lw, cardH);
        bool hovMedia = (g_calHover == CAL_MEDIA_CARD);
        QsFillRound(g, mediaCard, 16.0f, QsOv(hovMedia ? 30 : 22));
        CalAddHit(mediaCard, CAL_MEDIA_CARD);

        REAL textX = lx + 48.0f;
        if (g_pSpotifyAlbumBmp) {
            g->DrawImage(g_pSpotifyAlbumBmp, RectF(lx + 8.0f, curY + 8.0f, 44.0f, 44.0f));
            textX = lx + 62.0f;
        } else {
            DrawSpotifySvgLogo(*g, lx + 12.0f, curY + 17.0f, 26.0f);
        }

        REAL btnSz = 28.0f;
        REAL btnsRight = lx + lw - 10.0f;
        RectF nextR(btnsRight - btnSz, curY + (cardH - btnSz) * 0.5f, btnSz, btnSz);
        RectF playR(nextR.X - 4.0f - btnSz, nextR.Y, btnSz, btnSz);
        RectF prevR(playR.X - 4.0f - btnSz, nextR.Y, btnSz, btnSz);

        REAL textW = prevR.X - textX - 8.0f;
        if (!g_spotifyArtist.empty()) {
            QsText(g, g_spotifyTitle.c_str(), RectF(textX, curY + 10.0f, textW, 20.0f), 13.0f, true, QsFg());
            QsText(g, g_spotifyArtist.c_str(), RectF(textX, curY + 30.0f, textW, 18.0f), 12.0f, false, QsFg(165));
        } else {
            QsText(g, g_spotifyTitle.c_str(), RectF(textX, curY, textW, cardH), 13.0f, true, QsFg());
        }

        auto drawMediaBtn = [&](RectF br, int bid, unsigned short glyph) {
            CalAddHit(br, bid);
            if (g_calHover == bid) QsFillRound(g, br, br.Height * 0.5f, QsOv(42));
            QsGlyph(g, glyph, br, 13.5f, QsFg());
        };
        drawMediaBtn(prevR, CAL_MEDIA_PREV, 0xE892);
        drawMediaBtn(playR, CAL_MEDIA_PLAY, g_spotifyPlaying ? 0xE769 : 0xE768);
        drawMediaBtn(nextR, CAL_MEDIA_NEXT, 0xE893);

        curY += cardH + 10.0f;
    }

    // 2. Notification Cards Viewport
    REAL listY = curY;
    REAL listH = (bottomBarY - 12.0f) - listY;
    RectF listClip(lx, listY, lw, listH);

    if (notifs.empty()) {
        g_calNotifScroll = 0.0f;
        g_calNotifTargetScroll = 0.0f;
        g_calNotifMaxScroll = 0.0f;
        REAL midY = listY + listH * 0.5f;
        QsGlyph(g, dnd ? 0xE7ED : 0xEA8F, RectF(lx + lw * 0.5f - 22.0f, midY - 34.0f, 44.0f, 40.0f),
                30.0f, QsFg(75));
        QsText(g, dnd ? L"Do Not Disturb" : L"No Notifications",
               RectF(lx, midY + 8.0f, lw, 24.0f), 14.0f, true, QsFg(115), StringAlignmentCenter);
    } else {
        const REAL cardH = 68.0f;
        const REAL cardGap = 8.0f;
        REAL totalH = (REAL)notifs.size() * cardH + (REAL)(notifs.size() - 1) * cardGap;
        g_calNotifMaxScroll = std::max(0.0f, totalH - listH);
        if (g_calNotifTargetScroll > g_calNotifMaxScroll) g_calNotifTargetScroll = g_calNotifMaxScroll;
        if (g_calNotifTargetScroll < 0.0f) g_calNotifTargetScroll = 0.0f;
        if (g_calNotifScroll > g_calNotifMaxScroll) g_calNotifScroll = g_calNotifMaxScroll;
        if (g_calNotifScroll < 0.0f) g_calNotifScroll = 0.0f;

        GraphicsState clipState = g->Save();
        g->SetClip(listClip);
        PushDWriteClip(listClip, g_renderScale);

        REAL ny = listY - g_calNotifScroll;
        for (size_t i = 0; i < notifs.size() && i < 90; ++i) {
            RectF cr(lx, ny, lw, cardH);
            if (ny + cardH > listY && ny < listY + listH) {
                int cardId = CAL_NOTIF_CARD_BASE + (int)i;
                int dismId = CAL_NOTIF_DISMISS_BASE + (int)i;

                bool hovCard = (g_calHover == cardId || g_calHover == dismId);
                QsFillRound(g, cr, 16.0f, QsOv(hovCard ? 30 : 22));

                RectF visibleCard = cr;
                if (visibleCard.Y < listY) {
                    visibleCard.Height -= (listY - visibleCard.Y);
                    visibleCard.Y = listY;
                }
                if (visibleCard.Y + visibleCard.Height > listY + listH) {
                    visibleCard.Height = (listY + listH) - visibleCard.Y;
                }
                if (visibleCard.Height > 6.0f) {
                    CalAddHit(visibleCard, cardId);
                }

                std::wstring meta = notifs[i].app;
                if (!notifs[i].age.empty()) {
                    meta += L"  \x2022  " + notifs[i].age;
                }
                QsText(g, meta.c_str(), RectF(lx + 14.0f, ny + 6.0f, lw - 52.0f, 16.0f),
                       11.5f, true, QsFg(145));

                RectF xBtn(lx + lw - 30.0f, ny + 5.0f, 22.0f, 22.0f);
                if (xBtn.Y >= listY - 4.0f && xBtn.Y + xBtn.Height <= listY + listH + 4.0f) {
                    CalAddHit(xBtn, dismId);
                }
                if (g_calHover == dismId) {
                    QsFillRound(g, xBtn, 11.0f, QsOv(48));
                }
                QsGlyph(g, 0xE711, xBtn, 10.5f, QsFg(g_calHover == dismId ? 245 : 155));

                QsText(g, notifs[i].title.c_str(),
                       RectF(lx + 14.0f, ny + 23.0f, lw - 28.0f, 19.0f),
                       13.0f, true, QsFg());
                if (!notifs[i].body.empty()) {
                    QsText(g, notifs[i].body.c_str(),
                           RectF(lx + 14.0f, ny + 43.0f, lw - 28.0f, 18.0f),
                           12.0f, false, QsFg(180));
                }
            }
            ny += cardH + cardGap;
        }
        PopDWriteClip();
        g->Restore(clipState);

        // Subtle scrollbar thumb if overflowing
        if (g_calNotifMaxScroll > 1.0f) {
            REAL trackH = listH - 8.0f;
            REAL thumbH = std::max(24.0f, trackH * (listH / totalH));
            REAL thumbY = listY + 4.0f + (g_calNotifScroll / g_calNotifMaxScroll) * (trackH - thumbH);
            QsFillRound(g, RectF(lx + lw + 3.0f, thumbY, 3.0f, thumbH), 1.5f, QsOv(55));
        }
    }

    // 3. Bottom Bar: Do Not Disturb Switch (on the left) + Label + Clear Button
    {
        const REAL swW = 42.0f, swH = 24.0f;
        RectF dndHit(lx, bottomBarY, 178.0f, bottomBarH);
        CalAddHit(dndHit, CAL_DND_TOGGLE);

        RectF swR(lx, bottomBarY + (bottomBarH - swH) * 0.5f, swW, swH);
        bool hovDnd = (g_calHover == CAL_DND_TOGGLE);
        Color swColor = dnd ? QsAccent(hovDnd) : QsOv(hovDnd ? 58 : 42);
        QsFillRound(g, swR, swH * 0.5f, swColor);
        REAL knobSz = 18.0f;
        REAL knobX = swR.X + 3.0f + g_calDndAnim * (swW - knobSz - 6.0f);
        REAL knobY = swR.Y + (swH - knobSz) * 0.5f;
        SolidBrush knobBrush(Color(255, 255, 255, 255));
        g->FillEllipse(&knobBrush, knobX, knobY, knobSz, knobSz);

        QsText(g, L"Do Not Disturb", RectF(lx + swW + 10.0f, bottomBarY, 126.0f, bottomBarH),
               13.0f, true, QsFg(215));

        RectF clearR(lx + lw - 70.0f, bottomBarY + 2.0f, 70.0f, bottomBarH - 4.0f);
        bool canClear = !notifs.empty();
        if (canClear) CalAddHit(clearR, CAL_CLEAR_BTN);
        bool hovClear = canClear && (g_calHover == CAL_CLEAR_BTN);
        QsFillRound(g, clearR, (bottomBarH - 4.0f) * 0.5f,
                    canClear ? QsOv(hovClear ? 46 : 28) : QsOv(14));
        QsText(g, L"Clear", clearR, 12.5f, true,
               canClear ? QsFg() : QsFg(80), StringAlignmentCenter);
    }

    // ---- VERTICAL DIVIDER ----
    {
        Pen divPen(QsOv(32), 1.0f);
        g->DrawLine(&divPen, divX, pad + 2.0f, divX, (REAL)CAL_H - pad - 2.0f);
    }

    // ---- RIGHT PANE: GNOME Interactive Monthly Calendar ----
    {
        // 1. Selected Date Header (click to jump back to Today)
        RectF hdrHit(rx - 4.0f, pad - 2.0f, rw + 8.0f, 56.0f);
        CalAddHit(hdrHit, CAL_TODAY_HEADER);
        if (g_calHover == CAL_TODAY_HEADER) {
            QsFillRound(g, hdrHit, 12.0f, QsOv(24));
        }

        SYSTEMTIME selSt = {};
        selSt.wYear = (WORD)g_calSelYear;
        selSt.wMonth = (WORD)g_calSelMonth;
        selSt.wDay = (WORD)g_calSelDay;
        wchar_t dowName[40] = {}, fullDateStr[64] = {};
        GetDateFormatEx(LOCALE_NAME_USER_DEFAULT, 0, &selSt, L"dddd", dowName, ARRAYSIZE(dowName), NULL);
        GetDateFormatEx(LOCALE_NAME_USER_DEFAULT, 0, &selSt, L"MMMM d, yyyy", fullDateStr, ARRAYSIZE(fullDateStr), NULL);

        QsText(g, dowName, RectF(rx + 2.0f, pad, rw - 4.0f, 18.0f), 13.0f, true, QsFg(165));
        QsText(g, fullDateStr, RectF(rx + 2.0f, pad + 20.0f, rw - 4.0f, 28.0f), 19.0f, true, QsFg());

        // 2. Month Switcher Row
        REAL navY = pad + 62.0f;
        RectF prevBtn(rx, navY, 30.0f, 30.0f);
        RectF nextBtn(rx + rw - 30.0f, navY, 30.0f, 30.0f);
        CalAddHit(prevBtn, CAL_PREV_MONTH);
        CalAddHit(nextBtn, CAL_NEXT_MONTH);
        if (g_calHover == CAL_PREV_MONTH) QsFillRound(g, prevBtn, 15.0f, QsOv(38));
        if (g_calHover == CAL_NEXT_MONTH) QsFillRound(g, nextBtn, 15.0f, QsOv(38));
        QsGlyph(g, 0xE76B, prevBtn, 12.5f, QsFg());
        QsGlyph(g, 0xE76C, nextBtn, 12.5f, QsFg());

        SYSTEMTIME viewSt = {};
        viewSt.wYear = (WORD)g_calViewYear;
        viewSt.wMonth = (WORD)g_calViewMonth;
        viewSt.wDay = 1;
        wchar_t monthYearStr[48] = {};
        GetDateFormatEx(LOCALE_NAME_USER_DEFAULT, 0, &viewSt, L"MMMM yyyy", monthYearStr, ARRAYSIZE(monthYearStr), NULL);
        QsText(g, monthYearStr, RectF(rx + 32.0f, navY, rw - 64.0f, 30.0f),
               13.5f, true, QsFg(), StringAlignmentCenter);

        // 3. Weekday Header Row
        REAL dowY = navY + 36.0f;
        REAL cellW = rw / 7.0f;
        static const wchar_t* const kDowLetters[7] = { L"S", L"M", L"T", L"W", L"T", L"F", L"S" };
        for (int c = 0; c < 7; ++c) {
            QsText(g, kDowLetters[c], RectF(rx + c * cellW, dowY, cellW, 22.0f),
                   11.5f, true, QsFg(130), StringAlignmentCenter);
        }

        // 4. Populate & Render 6 x 7 Day Grid
        int firstDow = CalDayOfWeek(g_calViewYear, g_calViewMonth, 1);
        int daysCur = CalDaysInMonth(g_calViewYear, g_calViewMonth);
        int prevYear = (g_calViewMonth == 1) ? (g_calViewYear - 1) : g_calViewYear;
        int prevMonth = (g_calViewMonth == 1) ? 12 : (g_calViewMonth - 1);
        int nextYear = (g_calViewMonth == 12) ? (g_calViewYear + 1) : g_calViewYear;
        int nextMonth = (g_calViewMonth == 12) ? 1 : (g_calViewMonth + 1);
        int daysPrev = CalDaysInMonth(prevYear, prevMonth);

        REAL gridY = dowY + 24.0f;
        REAL cellH = 35.0f;
        Color acc = QsAccent(false);

        for (int idx = 0; idx < 42; ++idx) {
            CalDayCell cell = {};
            int offset = idx - firstDow;
            if (offset < 0) {
                cell.year = prevYear;
                cell.month = prevMonth;
                cell.day = daysPrev + offset + 1;
                cell.inCurrentMonth = false;
            } else if (offset >= daysCur) {
                cell.year = nextYear;
                cell.month = nextMonth;
                cell.day = offset - daysCur + 1;
                cell.inCurrentMonth = false;
            } else {
                cell.year = g_calViewYear;
                cell.month = g_calViewMonth;
                cell.day = offset + 1;
                cell.inCurrentMonth = true;
            }
            g_calCells[idx] = cell;

            int r = idx / 7;
            int c = idx % 7;
            RectF cellRect(rx + c * cellW, gridY + r * cellH, cellW, cellH);
            int hitId = CAL_DAY_BASE + idx;
            CalAddHit(cellRect, hitId);

            bool isToday = (cell.year == (int)today.wYear &&
                            cell.month == (int)today.wMonth &&
                            cell.day == (int)today.wDay);
            bool isSelected = (cell.year == g_calSelYear &&
                               cell.month == g_calSelMonth &&
                               cell.day == g_calSelDay);
            bool isHov = (g_calHover == hitId);

            REAL pillSz = 30.0f;
            RectF circleR(cellRect.X + (cellW - pillSz) * 0.5f,
                          cellRect.Y + (cellH - pillSz) * 0.5f,
                          pillSz, pillSz);

            if (isToday) {
                SolidBrush tb(QsAccent(isHov));
                g->FillEllipse(&tb, circleR);
            } else if (isSelected) {
                SolidBrush sb(Color(55, acc.GetR(), acc.GetG(), acc.GetB()));
                g->FillEllipse(&sb, circleR);
                Pen sp(acc, 1.5f);
                g->DrawEllipse(&sp, circleR.X + 0.75f, circleR.Y + 0.75f,
                               circleR.Width - 1.5f, circleR.Height - 1.5f);
            } else if (isHov) {
                SolidBrush hb(QsOv(36));
                g->FillEllipse(&hb, circleR);
            }

            wchar_t dayStr[8];
            StringCchPrintfW(dayStr, ARRAYSIZE(dayStr), L"%d", cell.day);
            Color dayFg = isToday ? Color(255, 255, 255, 255)
                        : (cell.inCurrentMonth ? QsFg(235) : QsFg(85));
            QsText(g, dayStr, cellRect, 12.5f, (isToday || isSelected), dayFg, StringAlignmentCenter);
        }

        // 5. Bottom Relative Day Summary Pill
        REAL summaryY = bottomBarY + 2.0f;
        RectF sumPill(rx, summaryY, rw, bottomBarH - 4.0f);
        QsFillRound(g, sumPill, (bottomBarH - 4.0f) * 0.5f, QsOv(18));

        int diffDays = CalDaysFromToday(g_calSelYear, g_calSelMonth, g_calSelDay, today);
        wchar_t relBuf[64];
        if (diffDays == 0) wcscpy_s(relBuf, L"Today");
        else if (diffDays == 1) wcscpy_s(relBuf, L"Tomorrow");
        else if (diffDays == -1) wcscpy_s(relBuf, L"Yesterday");
        else if (diffDays > 1) StringCchPrintfW(relBuf, ARRAYSIZE(relBuf), L"In %d days", diffDays);
        else StringCchPrintfW(relBuf, ARRAYSIZE(relBuf), L"%d days ago", -diffDays);

        bool viewingCurrentMonth = (g_calViewYear == (int)today.wYear && g_calViewMonth == (int)today.wMonth);
        if (!viewingCurrentMonth || diffDays != 0) {
            QsText(g, relBuf, RectF(sumPill.X + 12.0f, sumPill.Y, sumPill.Width * 0.55f, sumPill.Height),
                   12.0f, true, QsFg(195));
            QsText(g, L"Today \x2197", RectF(sumPill.X + sumPill.Width * 0.45f, sumPill.Y, sumPill.Width * 0.55f - 12.0f, sumPill.Height),
                   11.5f, false, QsAccent(false), StringAlignmentFar);
            CalAddHit(sumPill, CAL_TODAY_HEADER);
        } else {
            QsText(g, relBuf, sumPill, 12.0f, true, QsFg(185), StringAlignmentCenter);
        }
    }
}

static HDC g_calDC = NULL;
static HBITMAP g_calDib = NULL;
static HBITMAP g_calOldBmp = NULL;
static void* g_calPixels = NULL;
static int g_calCapW = 0;
static int g_calCapH = 0;

static void ReleaseCalDib() {
    if (g_calDib && g_calDC) {
        SelectObject(g_calDC, g_calOldBmp);
        g_calOldBmp = NULL;
    }
    if (g_calDib) {
        DeleteObject(g_calDib);
        g_calDib = NULL;
    }
    if (g_calDC) {
        DeleteDC(g_calDC);
        g_calDC = NULL;
    }
    g_calPixels = NULL;
    g_calCapW = g_calCapH = 0;
}

static void CalRedraw() {
    if (!g_hCalWnd || !g_calOpen) return;

    if (MonitorBar* mb = FindBarByMonitor(g_calMon)) {
        g_calMonRect = mb->rcMon;
        g_calBarPhysH = mb->physBarH;
        g_calScale = mb->scale;
    } else if (g_calMonRect.right <= g_calMonRect.left) {
        if (MonitorBar* pb = GetPrimaryOrFirstBar()) {
            g_calMon = pb->hMon;
            g_calMonRect = pb->rcMon;
            g_calBarPhysH = pb->physBarH;
            g_calScale = pb->scale;
        } else {
            g_calMonRect = { 0, 0, GetSystemMetrics(SM_CXSCREEN), GetSystemMetrics(SM_CYSCREEN) };
            g_calBarPhysH = BAR_HEIGHT;
            g_calScale = 1.0f;
        }
    }

    g_qsLight = !g_darkStyle;
    g_iconBase = g_qsLight ? 30 : 255;

    int monW = std::max<int>(320, g_calMonRect.right - g_calMonRect.left);
    int monH = std::max<int>(240, g_calMonRect.bottom - g_calMonRect.top);
    float s = std::max(0.75f, g_calScale);
    float maxScaleW = (float)(monW - 16) / (float)CAL_W;
    float maxScaleH = (float)(monH - g_calBarPhysH - 16) / (float)CAL_H;
    s = std::min(s, std::min(maxScaleW, maxScaleH));
    if (s < 0.60f) s = 0.60f;
    g_calRenderScale = s;

    int physW = std::max(128, (int)ceilf((float)CAL_W * s));
    int physH = std::max(128, (int)ceilf((float)CAL_H * s));

    if (!g_calDC) g_calDC = CreateCompatibleDC(NULL);
    if (!g_calDC) return;

    if (!g_calDib || g_calCapW != physW || g_calCapH != physH) {
        if (g_calDib) {
            SelectObject(g_calDC, g_calOldBmp);
            DeleteObject(g_calDib);
            g_calDib = NULL;
            g_calPixels = NULL;
        }
        BITMAPINFO bi = {};
        bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
        bi.bmiHeader.biWidth = physW;
        bi.bmiHeader.biHeight = -physH; // top-down DIB
        bi.bmiHeader.biPlanes = 1;
        bi.bmiHeader.biBitCount = 32;
        bi.bmiHeader.biCompression = BI_RGB;
        g_calDib = CreateDIBSection(NULL, &bi, DIB_RGB_COLORS, &g_calPixels, NULL, 0);
        if (!g_calDib || !g_calPixels) return;
        g_calOldBmp = (HBITMAP)SelectObject(g_calDC, g_calDib);
        g_calCapW = physW;
        g_calCapH = physH;
    }

    memset(g_calPixels, 0, (size_t)physW * physH * 4);
    g_dwriteQueue.clear();
    g_dwriteClipStack.clear();

    g_renderScale = s;
    {
        Bitmap bmp(physW, physH, physW * 4, PixelFormat32bppPARGB, (BYTE*)g_calPixels);
        bmp.SetResolution(96.0f, 96.0f);
        Graphics g(&bmp);
        g.SetSmoothingMode(SmoothingModeAntiAlias);
        g.SetPixelOffsetMode(PixelOffsetModeHighQuality);
        g.SetCompositingQuality(CompositingQualityHighSpeed);
        g.SetInterpolationMode(InterpolationModeHighQualityBicubic);
        g.SetTextRenderingHint(TextRenderingHintAntiAliasGridFit);
        g.ScaleTransform(s, s);

        BYTE alpha = (BYTE)(g_qsLight ? 250 : 252);
        GraphicsPath bg;
        AddRoundedRect(bg, 0.5f, 0.5f, (REAL)CAL_W - 1.0f, (REAL)CAL_H - 1.0f, 26.0f);
        SolidBrush bgBrush(g_qsLight
            ? Color(alpha, 245, 245, 247)
            : Color(alpha, 18, 18, 20));
        g.FillPath(&bgBrush, &bg);
        Pen border(QsOv(g_qsLight ? 25 : 30), 1.0f);
        g.DrawPath(&border, &bg);

        CalLayoutAndDraw(&g);
    }
    g_renderScale = 1.0f;
    g_iconBase = 255;

    FlushDWriteTextQueue(g_calDC, physW, physH);
    GdiFlush();

    int ySlide = (int)lroundf((1.0f - g_calOpenAnim) * 8.0f * s);
    int marginTop = (int)lroundf(4.0f * s);
    BYTE winAlpha = (BYTE)(std::max(0.0f, std::min(1.0f, g_calOpenAnim)) * 255.0f + 0.5f);
    POINT dst = {
        g_calMonRect.left + (monW - physW) / 2,
        g_calMonRect.top + g_calBarPhysH + marginTop - ySlide
    };
    POINT src = { 0, 0 };
    SIZE sz = { physW, physH };
    BLENDFUNCTION bf = { AC_SRC_OVER, 0, winAlpha, AC_SRC_ALPHA };
    UpdateLayeredWindow(g_hCalWnd, NULL, &dst, &sz, g_calDC, &src, 0, &bf, ULW_ALPHA);
}

void CloseCalendarDrawer() {
    if (!g_calOpen) return;
    g_calOpen = false;
    g_calMon = NULL;
    g_calHover = g_calDown = 0;
    AnimRelease(ANIM_CH_CAL);
    if (g_hCalWnd) {
        KillTimer(g_hCalWnd, TIMER_CAL_ID);
        KillTimer(g_hCalWnd, TIMER_CAL_ANIM_ID);
        ShowWindow(g_hCalWnd, SW_HIDE);
    }
    InvalidateAllBars();
}

void OpenCalendarDrawer(MonitorBar* sourceBar = nullptr) {
    if (!g_hCalWnd) return;
    MonitorBar* bar = sourceBar ? sourceBar : GetPrimaryOrFirstBar();
    if (g_calOpen) {
        if (bar && bar->hMon == g_calMon) return;
        CloseCalendarDrawer();
    }
    if (g_qsOpen) CloseQuickSettings();

    if (bar) {
        g_calMon = bar->hMon;
        g_calMonRect = bar->rcMon;
        g_calBarPhysH = bar->physBarH;
        g_calScale = bar->scale;
    } else {
        POINT pt = {};
        GetCursorPos(&pt);
        HMONITOR hMon = MonitorFromPoint(pt, MONITOR_DEFAULTTOPRIMARY);
        MONITORINFO mi = { sizeof(mi) };
        if (hMon && GetMonitorInfoW(hMon, &mi)) {
            g_calMon = hMon;
            g_calMonRect = mi.rcMonitor;
        } else {
            g_calMon = NULL;
            g_calMonRect = { 0, 0, GetSystemMetrics(SM_CXSCREEN), GetSystemMetrics(SM_CYSCREEN) };
        }
        g_calBarPhysH = BAR_HEIGHT;
        g_calScale = 1.0f;
    }
    g_calRenderScale = g_calScale;

    SYSTEMTIME st;
    GetLocalTime(&st);
    g_calViewYear = g_calSelYear = (int)st.wYear;
    g_calViewMonth = g_calSelMonth = (int)st.wMonth;
    g_calSelDay = (int)st.wDay;
    g_calNotifScroll = 0.0f;
    g_calNotifTargetScroll = 0.0f;
    g_calHover = g_calDown = 0;
    g_calOpen = true;

    if (!g_customAccentConfigured) {
        g_accentColor = GetWindowsAccentColor();
    }
    g_darkStyle = QsReadDarkStyle();
    PollDndState();
    g_calDndAnim = g_dndEnabled ? 1.0f : 0.0f;
    g_calOpenAnim = AnimationsEnabled() ? 0.25f : 1.0f;

    s_prevCalMouseDown = ((GetAsyncKeyState(VK_LBUTTON) & 0x8000) != 0) ||
                         ((GetAsyncKeyState(VK_RBUTTON) & 0x8000) != 0) ||
                         ((GetAsyncKeyState(VK_MBUTTON) & 0x8000) != 0);
    SetTimer(g_hCalWnd, TIMER_CAL_ID, 30, NULL);
    CalStartAnimTimer();
    CalRedraw();
    SetWindowPos(g_hCalWnd, HWND_TOPMOST, 0, 0, 0, 0,
                 SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE | SWP_SHOWWINDOW);
    InvalidateAllBars();
}

void ToggleCalendarDrawer(MonitorBar* sourceBar = nullptr) {
    MonitorBar* target = sourceBar ? sourceBar : GetPrimaryOrFirstBar();
    if (g_calOpen) {
        if (target && target->hMon != g_calMon) {
            OpenCalendarDrawer(target);
        } else {
            CloseCalendarDrawer();
        }
    } else {
        OpenCalendarDrawer(target);
    }
}

static void CalActivate(int id) {
    switch (id) {
        case CAL_PREV_MONTH:
            CalStepMonth(-1);
            break;
        case CAL_NEXT_MONTH:
            CalStepMonth(1);
            break;
        case CAL_TODAY_HEADER: {
            SYSTEMTIME st;
            GetLocalTime(&st);
            g_calViewYear = g_calSelYear = (int)st.wYear;
            g_calViewMonth = g_calSelMonth = (int)st.wMonth;
            g_calSelDay = (int)st.wDay;
            break;
        }
        case CAL_DND_TOGGLE:
            ToggleDndState();
            CalStartAnimTimer();
            break;
        case CAL_CLEAR_BTN:
            ClearAllNotifications();
            return;
        case CAL_MEDIA_CARD:
            CloseCalendarDrawer();
            QsOpenUri(L"spotify:");
            return;
        case CAL_MEDIA_PREV:
            ControlSpotifyMedia(-1);
            break;
        case CAL_MEDIA_PLAY:
            ControlSpotifyMedia(0);
            return;
        case CAL_MEDIA_NEXT:
            ControlSpotifyMedia(1);
            break;
        default:
            if (id >= CAL_DAY_BASE && id < CAL_DAY_BASE + 42) {
                const CalDayCell& cell = g_calCells[id - CAL_DAY_BASE];
                g_calSelYear = cell.year;
                g_calSelMonth = cell.month;
                g_calSelDay = cell.day;
                g_calViewYear = cell.year;
                g_calViewMonth = cell.month;
            } else if (id >= CAL_NOTIF_DISMISS_BASE && id < CAL_NOTIF_CARD_BASE) {
                size_t idx = (size_t)(id - CAL_NOTIF_DISMISS_BASE);
                UINT32 targetId = 0;
                bool found = false;
                if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
                if (idx < g_notifications.size()) {
                    targetId = g_notifications[idx].id;
                    found = true;
                }
                if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
                if (found) DismissNotificationById(targetId);
                return;
            } else if (id >= CAL_NOTIF_CARD_BASE) {
                CloseCalendarDrawer();
                TriggerWinShortcut('N');
                return;
            }
            break;
    }
    CalRedraw();
}

LRESULT CALLBACK CalWndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam) {
    switch (msg) {
        case 0x02E0 /*WM_DPICHANGED*/:
            return 0;

        case WM_MOUSEACTIVATE:
            return MA_NOACTIVATE;

        case WM_ERASEBKGND:
            return 1;

        case WM_PAINT: {
            PAINTSTRUCT ps;
            BeginPaint(hwnd, &ps);
            EndPaint(hwnd, &ps);
            return 0;
        }

        case WM_STATUS_UPDATED:
            if (g_calOpen) {
                CalStartAnimTimer();
                CalRedraw();
            }
            return 0;

        case WM_LBUTTONDOWN: {
            float invS = 1.0f / std::max(0.5f, g_calRenderScale);
            int x = (int)floorf((float)((short)LOWORD(lParam)) * invS + 0.5f);
            int y = (int)floorf((float)((short)HIWORD(lParam)) * invS + 0.5f);
            g_calDown = CalHitTest(x, y);
            return 0;
        }

        case WM_LBUTTONUP: {
            float invS = 1.0f / std::max(0.5f, g_calRenderScale);
            int x = (int)floorf((float)((short)LOWORD(lParam)) * invS + 0.5f);
            int y = (int)floorf((float)((short)HIWORD(lParam)) * invS + 0.5f);
            int id = CalHitTest(x, y);
            int down = g_calDown;
            g_calDown = 0;
            if (id && id == down) CalActivate(id);
            return 0;
        }

        case WM_MOUSEMOVE: {
            float invS = 1.0f / std::max(0.5f, g_calRenderScale);
            int x = (int)floorf((float)((short)LOWORD(lParam)) * invS + 0.5f);
            int y = (int)floorf((float)((short)HIWORD(lParam)) * invS + 0.5f);
            if (!g_calTracking) {
                TRACKMOUSEEVENT tme = { sizeof(tme), TME_LEAVE, hwnd, 0 };
                TrackMouseEvent(&tme);
                g_calTracking = true;
            }
            int id = CalHitTest(x, y);
            if (id != g_calHover) {
                g_calHover = id;
                CalRedraw();
            }
            return 0;
        }

        case WM_MOUSELEAVE:
            g_calTracking = false;
            if (g_calHover) {
                g_calHover = 0;
                CalRedraw();
            }
            return 0;

        case WM_MOUSEWHEEL:
        case WM_POINTERWHEEL: {
            POINT pt = { (short)LOWORD(lParam), (short)HIWORD(lParam) };
            ScreenToClient(hwnd, &pt);
            float invS = 1.0f / std::max(0.5f, g_calRenderScale);
            int lx = (int)floorf((float)pt.x * invS + 0.5f);
            int delta = GET_WHEEL_DELTA_WPARAM(wParam);
            if (lx < 386) {
                if (g_calNotifMaxScroll > 0.0f) {
                    g_calNotifTargetScroll -= (REAL)delta * 0.35f;
                    if (g_calNotifTargetScroll < 0.0f) g_calNotifTargetScroll = 0.0f;
                    if (g_calNotifTargetScroll > g_calNotifMaxScroll) g_calNotifTargetScroll = g_calNotifMaxScroll;
                    if (!AnimationsEnabled()) {
                        g_calNotifScroll = g_calNotifTargetScroll;
                        CalRedraw();
                    } else {
                        CalStartAnimTimer();
                    }
                }
            } else {
                CalStepMonth(delta > 0 ? -1 : 1);
                CalRedraw();
            }
            return 0;
        }

        case WM_TIMER:
            if (wParam == TIMER_CAL_ANIM_ID && g_calOpen) {
                if (g_hAnimThread) return 0;
                ULONGLONG now = GetTickCount64();
                float dt = (s_lastCalAnimTick > 0 && now > s_lastCalAnimTick)
                    ? (float)(now - s_lastCalAnimTick) : 15.6f;
                if (dt > 50.0f) dt = 50.0f;
                if (dt < 4.0f) dt = 4.0f;
                s_lastCalAnimTick = now;

                auto StepExp = [dt](float& val, float target) -> bool {
                    float diff = target - val;
                    float adiff = fabsf(diff);
                    float step = adiff * (dt * 0.026f) + (dt * 0.0055f);
                    if (adiff <= step || adiff <= 0.015f) {
                        val = target;
                        return true;
                    }
                    val += (diff > 0.0f) ? step : -step;
                    return false;
                };

                bool doneOpen = StepExp(g_calOpenAnim, 1.0f);
                bool doneDnd  = StepExp(g_calDndAnim, g_dndEnabled ? 1.0f : 0.0f);
                if (doneOpen && doneDnd) {
                    KillTimer(hwnd, TIMER_CAL_ANIM_ID);
                    s_lastCalAnimTick = 0;
                }
                CalRedraw();
                return 0;
            } else if (wParam == TIMER_CAL_ID && g_calOpen) {
                MonitorBar* cb = FindBarByMonitor(g_calMon);
                if ((cb && cb->isFullscreenHidden) || (GetAsyncKeyState(VK_ESCAPE) & 0x8000)) {
                    CloseCalendarDrawer();
                    return 0;
                }
                bool mouseDown = ((GetAsyncKeyState(VK_LBUTTON) & 0x8000) != 0) ||
                                 ((GetAsyncKeyState(VK_RBUTTON) & 0x8000) != 0) ||
                                 ((GetAsyncKeyState(VK_MBUTTON) & 0x8000) != 0);
                if (mouseDown && !s_prevCalMouseDown) {
                    POINT pt;
                    GetCursorPos(&pt);
                    RECT r;
                    if (GetWindowRect(hwnd, &r) && !PtInRect(&r, pt)) {
                        bool onClockPill = IsPointOnAnyBarClockPill(pt);
                        if (!onClockPill) {
                            s_prevCalMouseDown = mouseDown;
                            CloseCalendarDrawer();
                            return 0;
                        }
                    }
                }
                s_prevCalMouseDown = mouseDown;
            }
            return 0;

        case WM_DESTROY:
            ReleaseCalDib();
            if (g_hCalWnd == hwnd) g_hCalWnd = NULL;
            return 0;
    }
    return DefWindowProc(hwnd, msg, wParam, lParam);
}

// ---------------------------------------------------------
// Top Bar Mouse Wheel & Precision Touchpad Two-Finger Scroll
// ---------------------------------------------------------
static volatile LONG g_barHoverZone = 0; // 0 = none, 1 = Activities, 2 = Status
static volatile LONG g_dmActiveGesture = 0;
static volatile LONGLONG g_lastNativeBarScrollTick = 0;
static float g_wsScrollAccum = 0.0f;
static ULONGLONG g_lastWsScrollEvent = 0;
static float g_volScrollAccum = 0.0f;
static ULONGLONG g_lastVolScrollEvent = 0;

static void ResetBarScrollAccumulators() {
    g_wsScrollAccum = 0.0f;
    g_volScrollAccum = 0.0f;
}

static void HandleBarScrollSmooth(MonitorBar* bar, int logicalX, int logicalY, float wheelUnits, bool isHoriz, bool isDiscreteNotch) {
    if (!bar || !bar->hwnd || logicalY < 0 || logicalY >= BAR_HEIGHT || fabsf(wheelUnits) < 0.001f) return;

    ULONGLONG now = GetTickCount64();
    if (logicalX >= bar->actLeft && logicalX <= bar->actRight) {
        // Scroll down (wheelUnits < 0) or scroll right (isHoriz && wheelUnits > 0) => next workspace (+1)
        float stepDelta = isHoriz ? wheelUnits : -wheelUnits;
        if (now - g_lastWsScrollEvent > 320 ||
            (stepDelta > 0.0f && g_wsScrollAccum < 0.0f) ||
            (stepDelta < 0.0f && g_wsScrollAccum > 0.0f)) {
            g_wsScrollAccum = 0.0f;
        }
        g_lastWsScrollEvent = now;
        g_wsScrollAccum += stepDelta;

        float threshold = isDiscreteNotch ? (float)WHEEL_DELTA : 56.0f;
        if (fabsf(g_wsScrollAccum) >= threshold) {
            int dir = (g_wsScrollAccum > 0.0f) ? 1 : -1;
            g_wsScrollAccum -= (float)dir * threshold;
            if (fabsf(g_wsScrollAccum) > threshold * 0.85f) {
                g_wsScrollAccum = (g_wsScrollAccum > 0.0f ? 1.0f : -1.0f) * (threshold * 0.4f);
            }
            StepVirtualDesktop(dir);
        }
    } else if (logicalX >= bar->statusLeft && logicalX <= bar->statusRight) {
        float volDelta = wheelUnits;
        if (now - g_lastVolScrollEvent > 320 ||
            (volDelta > 0.0f && g_volScrollAccum < 0.0f) ||
            (volDelta < 0.0f && g_volScrollAccum > 0.0f)) {
            g_volScrollAccum = 0.0f;
        }
        g_lastVolScrollEvent = now;
        g_volScrollAccum += volDelta;

        float stepThresh = isDiscreteNotch ? (float)WHEEL_DELTA : 36.0f;
        if (fabsf(g_volScrollAccum) >= stepThresh) {
            int steps = (int)(g_volScrollAccum / stepThresh);
            g_volScrollAccum -= (float)steps * stepThresh;
            int stepPct = isDiscreteNotch ? (steps * 5) : (steps * 2);
            if (stepPct == 0) stepPct = (steps > 0) ? 2 : -2;
            SetVolumePercent((g_volumeMuted ? 0 : g_volumePercent) + stepPct);
            InvalidateAllBars();
            if (g_qsOpen) QsRedraw();
        }
    }
}

static void HandleBarScroll(MonitorBar* bar, int logicalX, int logicalY, int wheelDelta, bool isHoriz) {
    if (!bar || wheelDelta == 0) return;
    bool discrete = (abs(wheelDelta) >= WHEEL_DELTA) && ((abs(wheelDelta) % WHEEL_DELTA) == 0);
    HandleBarScrollSmooth(bar, logicalX, logicalY, (float)wheelDelta, isHoriz, discrete);
}

static bool IsClientPtOnScrollableBarPill(const MonitorBar* bar, int logicalX, int logicalY) {
    return bar && logicalY >= 0 && logicalY < BAR_HEIGHT &&
           ((logicalX >= bar->actLeft && logicalX <= bar->actRight) ||
            (logicalX >= bar->statusLeft && logicalX <= bar->statusRight));
}

// 1. Native DirectManipulation viewport per monitor bar for Precision Touchpad two-finger scroll
class BarDirectManipulationHandler : public IDirectManipulationViewportEventHandler {
    LONG m_ref = 1;
    HWND m_hwnd = NULL;
    int m_logicalX = -1;
    int m_logicalY = -1;
    float m_lastX = 0.0f;
    float m_lastY = 0.0f;
    DIRECTMANIPULATION_STATUS m_status = DIRECTMANIPULATION_READY;
public:
    explicit BarDirectManipulationHandler(HWND hwnd) : m_hwnd(hwnd) {}

    void BeginContact(int lx, int ly) {
        m_logicalX = lx;
        m_logicalY = ly;
        m_lastX = 0.0f;
        m_lastY = 0.0f;
    }

    HRESULT STDMETHODCALLTYPE QueryInterface(REFIID riid, void** ppv) override {
        if (!ppv) return E_POINTER;
        if (riid == __uuidof(IUnknown) || riid == __uuidof(IDirectManipulationViewportEventHandler)) {
            *ppv = static_cast<IDirectManipulationViewportEventHandler*>(this);
            AddRef();
            return S_OK;
        }
        *ppv = nullptr;
        return E_NOINTERFACE;
    }
    ULONG STDMETHODCALLTYPE AddRef() override { return InterlockedIncrement(&m_ref); }
    ULONG STDMETHODCALLTYPE Release() override {
        ULONG r = InterlockedDecrement(&m_ref);
        if (r == 0) delete this;
        return r;
    }

    HRESULT STDMETHODCALLTYPE OnViewportStatusChanged(
        IDirectManipulationViewport* viewport,
        DIRECTMANIPULATION_STATUS current,
        DIRECTMANIPULATION_STATUS previous) override {
        m_status = current;
        if (current == DIRECTMANIPULATION_RUNNING) {
            InterlockedExchange(&g_dmActiveGesture, 1);
            InterlockedExchange64(&g_lastNativeBarScrollTick, (LONGLONG)GetTickCount64());
            if (previous != DIRECTMANIPULATION_RUNNING) {
                m_lastX = 0.0f;
                m_lastY = 0.0f;
                ResetBarScrollAccumulators();
            }
            AnimRequest(ANIM_CH_DM);
            if (m_hwnd) SetTimer(m_hwnd, TIMER_DM_UPDATE_ID, 16, NULL);
        } else {
            InterlockedExchange(&g_dmActiveGesture, 0);
            AnimRelease(ANIM_CH_DM);
            if (current == DIRECTMANIPULATION_READY || current == DIRECTMANIPULATION_INERTIA) {
                if (m_hwnd) KillTimer(m_hwnd, TIMER_DM_UPDATE_ID);
                m_lastX = 0.0f;
                m_lastY = 0.0f;
                ResetBarScrollAccumulators();
                if (viewport && previous == DIRECTMANIPULATION_RUNNING) {
                    viewport->ZoomToRect(0.0f, 0.0f, 1000.0f, 1000.0f, FALSE);
                }
            }
        }
        return S_OK;
    }

    HRESULT STDMETHODCALLTYPE OnViewportUpdated(IDirectManipulationViewport*) override {
        return S_OK;
    }

    HRESULT STDMETHODCALLTYPE OnContentUpdated(
        IDirectManipulationViewport*,
        IDirectManipulationContent* content) override {
        if (!content || !m_hwnd || m_status != DIRECTMANIPULATION_RUNNING) return S_OK;
        MonitorBar* bar = FindBarByHwnd(m_hwnd);
        if (!bar) return S_OK;

        float xf[6] = {};
        if (SUCCEEDED(content->GetContentTransform(xf, 6))) {
            float dx = xf[4] - m_lastX;
            float dy = xf[5] - m_lastY;
            m_lastX = xf[4];
            m_lastY = xf[5];
            InterlockedExchange64(&g_lastNativeBarScrollTick, (LONGLONG)GetTickCount64());

            int lx = m_logicalX, ly = m_logicalY;
            if (lx < 0 || ly < 0) {
                POINT pt;
                GetCursorPos(&pt);
                ScreenToClient(m_hwnd, &pt);
                float invS = 1.0f / std::max(0.5f, bar->scale);
                lx = (int)floorf((float)pt.x * invS + 0.5f);
                ly = (int)floorf((float)pt.y * invS + 0.5f);
            }

            if (fabsf(dx) > fabsf(dy)) {
                HandleBarScrollSmooth(bar, lx, ly, -dx * 1.15f, true, false);
            } else {
                HandleBarScrollSmooth(bar, lx, ly, dy * 1.15f, false, false);
            }
        }
        return S_OK;
    }
};

static IDirectManipulationManager* g_dmManager = nullptr;
static IDirectManipulationUpdateManager* g_dmUpdateManager = nullptr;

static void InitBarDirectManipulation(MonitorBar* bar) {
    if (!bar || !bar->hwnd || bar->dmViewport) return;
    if (!g_dmManager) {
        if (FAILED(CoCreateInstance(__uuidof(DirectManipulationManager), nullptr,
                                    CLSCTX_INPROC_SERVER, IID_PPV_ARGS(&g_dmManager))) || !g_dmManager) {
            return;
        }
        g_dmManager->GetUpdateManager(IID_PPV_ARGS(&g_dmUpdateManager));
    }
    if (SUCCEEDED(g_dmManager->CreateViewport(nullptr, bar->hwnd, IID_PPV_ARGS(&bar->dmViewport))) && bar->dmViewport) {
        DIRECTMANIPULATION_CONFIGURATION cfg =
            DIRECTMANIPULATION_CONFIGURATION_INTERACTION |
            DIRECTMANIPULATION_CONFIGURATION_TRANSLATION_X |
            DIRECTMANIPULATION_CONFIGURATION_TRANSLATION_Y;
        bar->dmViewport->AddConfiguration(cfg);
        bar->dmViewport->ActivateConfiguration(cfg);
        bar->dmViewport->SetViewportOptions(DIRECTMANIPULATION_VIEWPORT_OPTIONS_MANUALUPDATE);

        bar->dmHandler = new BarDirectManipulationHandler(bar->hwnd);
        bar->dmViewport->AddEventHandler(bar->hwnd, bar->dmHandler, &bar->dmHandlerCookie);

        RECT vpRect = { 0, 0, 1000, 1000 };
        bar->dmViewport->SetViewportRect(&vpRect);
        g_dmManager->Activate(bar->hwnd);
        bar->dmViewport->Enable();
        if (g_dmUpdateManager) g_dmUpdateManager->Update(nullptr);
    }
}

static void ShutdownBarDirectManipulation(MonitorBar* bar) {
    if (!bar) return;
    InterlockedExchange(&g_dmActiveGesture, 0);
    AnimRelease(ANIM_CH_DM);
    if (bar->hwnd) KillTimer(bar->hwnd, TIMER_DM_UPDATE_ID);
    if (bar->dmViewport) {
        if (bar->dmHandlerCookie) {
            bar->dmViewport->RemoveEventHandler(bar->dmHandlerCookie);
            bar->dmHandlerCookie = 0;
        }
        bar->dmViewport->Disable();
        bar->dmViewport->Abandon();
        bar->dmViewport->Release();
        bar->dmViewport = nullptr;
    }
    if (bar->dmHandler) {
        bar->dmHandler->Release();
        bar->dmHandler = nullptr;
    }
    if (g_dmManager && bar->hwnd) {
        g_dmManager->Deactivate(bar->hwnd);
    }
}

static void ShutdownDirectManipulationManager() {
    if (g_dmUpdateManager) {
        g_dmUpdateManager->Release();
        g_dmUpdateManager = nullptr;
    }
    if (g_dmManager) {
        g_dmManager->Release();
        g_dmManager = nullptr;
    }
}

// 2. Dedicated off-UI-thread Precision Touchpad two-finger scroll sink (0x0D / 0x05).
// Never installs WH_MOUSE_LL and never pumps WM_INPUT on BarThread, eliminating cursor lag.
// Strictly validates Confidence (0x47), exact 2-contact scan frames, co-directional dual-finger
// motion, and stationary OS cursor so 1-finger pointer movement can never switch workspaces.
#define WM_PTP_SET_ACTIVE (WM_APP + 1)

struct PtpDevCache {
    HANDLE hDevice = NULL;
    bool valid = false;
    bool hasConfidenceCap = false;
    std::vector<BYTE> preparsed;
    std::vector<USHORT> contactCols;
    USHORT countCol = 0;
    LONG xMin = 0, xMax = 1200;
    LONG yMin = 0, yMax = 650;
};

struct PtpContactSample {
    ULONG id = 0;
    float nx = 0.0f;
    float ny = 0.0f;
    bool tip = false;
    bool confident = true;
};

static HANDLE g_hPtpThread = NULL;
static DWORD g_dwPtpThreadId = 0;
static HWND g_hPtpSinkWnd = NULL;

static void SetBarHoverScrollZone(int zone) {
    LONG prev = InterlockedExchange(&g_barHoverZone, (LONG)zone);
    if (prev != (LONG)zone) {
        HWND hSink = g_hPtpSinkWnd;
        if (hSink) {
            PostMessageW(hSink, WM_PTP_SET_ACTIVE, (WPARAM)(zone != 0 ? 1 : 0), 0);
        }
    }
}

static bool IsPtpNaturalScrollEnabled() {
    static ULONGLONG s_lastCheck = 0;
    static bool s_natural = true;
    ULONGLONG now = GetTickCount64();
    if (now - s_lastCheck > 3000) {
        s_lastCheck = now;
        HKEY hKey = NULL;
        if (RegOpenKeyExW(HKEY_CURRENT_USER,
                L"Software\\Microsoft\\Windows\\CurrentVersion\\PrecisionTouchPad",
                0, KEY_READ, &hKey) == ERROR_SUCCESS) {
            DWORD val = 0, cb = sizeof(val);
            if (RegQueryValueExW(hKey, L"ScrollDirection", NULL, NULL, (LPBYTE)&val, &cb) == ERROR_SUCCESS) {
                s_natural = (val == 0);
            }
            RegCloseKey(hKey);
        }
    }
    return s_natural;
}

struct PtpWorkerState {
    bool sinkRegistered = false;
    PtpDevCache devCache;
    std::vector<PtpContactSample> frameSamples;
    int frameExpected = 0;
    int frameRemaining = 0;
    bool twoFingerActive = false;
    bool deadzonePassed = false;
    float travelAccum = 0.0f;
    PtpContactSample prevSamples[2] = {};
    POINT prevCursorPt = {};

    void ResetGesture(bool notifyBar) {
        bool wasActive = twoFingerActive;
        frameSamples.clear();
        frameExpected = 0;
        frameRemaining = 0;
        twoFingerActive = false;
        deadzonePassed = false;
        travelAccum = 0.0f;
        if (wasActive && notifyBar && g_hBarWnd) {
            PostMessageW(g_hBarWnd, WM_BAR_PTP_RESET, 0, 0);
        }
    }
};

static const PtpDevCache* GetWorkerPtpDeviceCache(PtpWorkerState& st, HANDLE hDevice) {
    if (st.devCache.hDevice == hDevice) {
        return st.devCache.valid ? &st.devCache : nullptr;
    }
    st.devCache = PtpDevCache{};
    st.devCache.hDevice = hDevice;

    RID_DEVICE_INFO rdi = {};
    rdi.cbSize = sizeof(rdi);
    UINT rdiSz = sizeof(rdi);
    if (GetRawInputDeviceInfoW(hDevice, RIDI_DEVICEINFO, &rdi, &rdiSz) == (UINT)-1 ||
        rdi.dwType != RIM_TYPEHID || rdi.hid.usUsagePage != 0x0D || rdi.hid.usUsage != 0x05) {
        return nullptr;
    }

    UINT ppSz = 0;
    if (GetRawInputDeviceInfoW(hDevice, RIDI_PREPARSEDDATA, NULL, &ppSz) != 0 || ppSz == 0) {
        return nullptr;
    }
    st.devCache.preparsed.resize(ppSz);
    if (GetRawInputDeviceInfoW(hDevice, RIDI_PREPARSEDDATA, st.devCache.preparsed.data(), &ppSz) == (UINT)-1) {
        return nullptr;
    }

    PHIDP_PREPARSED_DATA pData = (PHIDP_PREPARSED_DATA)st.devCache.preparsed.data();
    HIDP_CAPS caps = {};
    if (HidP_GetCaps(pData, &caps) != HIDP_STATUS_SUCCESS || caps.NumberInputValueCaps == 0) {
        return nullptr;
    }

    if (caps.NumberInputButtonCaps > 0) {
        USHORT bLen = caps.NumberInputButtonCaps;
        std::vector<HIDP_BUTTON_CAPS> bCaps(bLen);
        if (HidP_GetButtonCaps(HidP_Input, bCaps.data(), &bLen, pData) == HIDP_STATUS_SUCCESS) {
            for (USHORT i = 0; i < bLen; ++i) {
                const auto& bc = bCaps[i];
                USHORT uMin = bc.IsRange ? bc.Range.UsageMin : bc.NotRange.Usage;
                USHORT uMax = bc.IsRange ? bc.Range.UsageMax : bc.NotRange.Usage;
                if (bc.UsagePage == 0x0D && uMin <= 0x47 && 0x47 <= uMax) {
                    st.devCache.hasConfidenceCap = true;
                    break;
                }
            }
        }
    }

    USHORT vLen = caps.NumberInputValueCaps;
    std::vector<HIDP_VALUE_CAPS> vCaps(vLen);
    if (HidP_GetValueCaps(HidP_Input, vCaps.data(), &vLen, pData) != HIDP_STATUS_SUCCESS) {
        return nullptr;
    }

    for (USHORT i = 0; i < vLen; ++i) {
        const auto& vc = vCaps[i];
        USHORT uMin = vc.IsRange ? vc.Range.UsageMin : vc.NotRange.Usage;
        USHORT uMax = vc.IsRange ? vc.Range.UsageMax : vc.NotRange.Usage;
        if (vc.UsagePage == 0x0D && uMin <= 0x54 && 0x54 <= uMax) {
            st.devCache.countCol = vc.LinkCollection;
        } else if (vc.UsagePage == 0x01 && uMin <= 0x30 && 0x30 <= uMax && vc.LinkCollection != 0) {
            st.devCache.xMin = vc.LogicalMin;
            st.devCache.xMax = (vc.LogicalMax > vc.LogicalMin) ? vc.LogicalMax : (vc.LogicalMin + 1200);
            if (std::find(st.devCache.contactCols.begin(), st.devCache.contactCols.end(), vc.LinkCollection) ==
                st.devCache.contactCols.end()) {
                st.devCache.contactCols.push_back(vc.LinkCollection);
            }
        } else if (vc.UsagePage == 0x01 && uMin <= 0x31 && 0x31 <= uMax && vc.LinkCollection != 0) {
            st.devCache.yMin = vc.LogicalMin;
            st.devCache.yMax = (vc.LogicalMax > vc.LogicalMin) ? vc.LogicalMax : (vc.LogicalMin + 650);
        }
    }

    st.devCache.valid = !st.devCache.contactCols.empty();
    return st.devCache.valid ? &st.devCache : nullptr;
}

static void ProcessWorkerPtpRawInput(PtpWorkerState& st, HRAWINPUT hRawInput) {
    if (!st.sinkRegistered ||
        InterlockedCompareExchange(&g_barHoverZone, 0, 0) == 0) {
        st.ResetGesture(false);
        return;
    }

    ULONGLONG now = GetTickCount64();
    LONGLONG lastNative = InterlockedCompareExchange64(&g_lastNativeBarScrollTick, 0, 0);
    if (InterlockedCompareExchange(&g_dmActiveGesture, 0, 0) != 0 ||
        (lastNative > 0 && now - (ULONGLONG)lastNative < 220)) {
        st.ResetGesture(false);
        return;
    }

    POINT screenPt = {};
    GetCursorPos(&screenPt);

    HWND hTargetBar = NULL;
    int targetLogicalX = -1, targetLogicalY = -1;
    if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
    for (const auto& snap : g_scrollTargetsSnap) {
        if (!snap.hidden && snap.hwnd && PtInRect(&snap.rcBarScreen, screenPt)) {
            float sc = std::max(0.5f, snap.scale);
            int lx = (int)floorf((float)(screenPt.x - snap.rcBarScreen.left) / sc + 0.5f);
            int ly = (int)floorf((float)(screenPt.y - snap.rcBarScreen.top) / sc + 0.5f);
            if (ly >= 0 && ly < BAR_HEIGHT &&
                ((lx >= snap.actLeft && lx <= snap.actRight) ||
                 (lx >= snap.statusLeft && lx <= snap.statusRight))) {
                hTargetBar = snap.hwnd;
                targetLogicalX = lx;
                targetLogicalY = ly;
            }
            break;
        }
    }
    if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);

    if (!hTargetBar) {
        SetBarHoverScrollZone(0);
        st.ResetGesture(false);
        return;
    }

    BYTE stackBuf[512];
    UINT sz = 0;
    if (GetRawInputData(hRawInput, RID_INPUT, NULL, &sz, sizeof(RAWINPUTHEADER)) != 0 || sz == 0) {
        return;
    }
    std::vector<BYTE> heapBuf;
    BYTE* bufPtr = stackBuf;
    if (sz > sizeof(stackBuf)) {
        heapBuf.resize(sz);
        bufPtr = heapBuf.data();
    }
    if (GetRawInputData(hRawInput, RID_INPUT, bufPtr, &sz, sizeof(RAWINPUTHEADER)) != sz) {
        return;
    }

    const RAWINPUT* raw = (const RAWINPUT*)bufPtr;
    if (raw->header.dwType != RIM_TYPEHID || raw->data.hid.dwSizeHid == 0 || raw->data.hid.dwCount == 0) {
        return;
    }

    const PtpDevCache* dev = GetWorkerPtpDeviceCache(st, raw->header.hDevice);
    if (!dev) return;

    PHIDP_PREPARSED_DATA pData = (PHIDP_PREPARSED_DATA)dev->preparsed.data();
    const DWORD repLen = raw->data.hid.dwSizeHid;
    const float xSpan = (float)std::max<LONG>(1, dev->xMax - dev->xMin);
    const float ySpan = (float)std::max<LONG>(1, dev->yMax - dev->yMin);

    for (DWORD r = 0; r < raw->data.hid.dwCount; ++r) {
        PCHAR rep = (PCHAR)(raw->data.hid.bRawData + r * repLen);

        ULONG rawCount = 0;
        bool hasCountField = (HidP_GetUsageValue(HidP_Input, 0x0D, dev->countCol, 0x54,
                                                 &rawCount, pData, rep, repLen) == HIDP_STATUS_SUCCESS);
        if (hasCountField) {
            if (rawCount > 0) {
                st.frameSamples.clear();
                st.frameExpected = (int)rawCount;
                st.frameRemaining = (int)rawCount;
            } else if (st.frameRemaining <= 0) {
                // Contact count 0 at start of frame => all fingers lifted
                st.ResetGesture(true);
                continue;
            }
        } else if (st.frameRemaining <= 0) {
            st.frameSamples.clear();
            st.frameExpected = (int)dev->contactCols.size();
            st.frameRemaining = st.frameExpected;
        }

        for (USHORT col : dev->contactCols) {
            if (st.frameRemaining <= 0) break;

            USAGE usages[8] = {};
            ULONG uLen = 8;
            bool tipSwitch = false;
            bool confident = !dev->hasConfidenceCap;
            if (HidP_GetUsages(HidP_Input, 0x0D, col, usages, &uLen, pData, rep, repLen) == HIDP_STATUS_SUCCESS) {
                for (ULONG u = 0; u < uLen; ++u) {
                    if (usages[u] == 0x42) tipSwitch = true;
                    else if (usages[u] == 0x47) confident = true;
                }
            }

            ULONG contactId = 0, rawX = 0, rawY = 0;
            bool hasId = (HidP_GetUsageValue(HidP_Input, 0x0D, col, 0x51, &contactId, pData, rep, repLen) == HIDP_STATUS_SUCCESS);
            bool hasX  = (HidP_GetUsageValue(HidP_Input, 0x01, col, 0x30, &rawX, pData, rep, repLen) == HIDP_STATUS_SUCCESS);
            bool hasY  = (HidP_GetUsageValue(HidP_Input, 0x01, col, 0x31, &rawY, pData, rep, repLen) == HIDP_STATUS_SUCCESS);

            if (hasId && hasX && hasY && tipSwitch) {
                PtpContactSample smp;
                smp.id = contactId;
                smp.nx = (float)((LONG)rawX - dev->xMin) / xSpan;
                smp.ny = (float)((LONG)rawY - dev->yMin) / ySpan;
                smp.tip = tipSwitch;
                smp.confident = confident;
                st.frameSamples.push_back(smp);
            }
            --st.frameRemaining;
        }

        if (st.frameRemaining <= 0) {
            int activeConfident = 0;
            PtpContactSample cur[2] = {};
            for (const auto& s : st.frameSamples) {
                if (s.tip && s.confident) {
                    if (activeConfident < 2) cur[activeConfident] = s;
                    ++activeConfident;
                }
            }

            bool exactTwoContacts = (activeConfident == 2) &&
                                    (st.frameSamples.size() == 2) &&
                                    (!hasCountField || st.frameExpected == 2) &&
                                    (cur[0].id != cur[1].id);

            if (!exactTwoContacts) {
                st.ResetGesture(true);
            } else if (!st.twoFingerActive) {
                st.twoFingerActive = true;
                st.deadzonePassed = false;
                st.travelAccum = 0.0f;
                st.prevSamples[0] = cur[0];
                st.prevSamples[1] = cur[1];
                st.prevCursorPt = screenPt;
            } else {
                // Guard 1: If the OS cursor moved, Windows is treating this touch as 1-finger pointer motion!
                if (abs(screenPt.x - st.prevCursorPt.x) > 1 || abs(screenPt.y - st.prevCursorPt.y) > 1) {
                    st.deadzonePassed = false;
                    st.travelAccum = 0.0f;
                    st.prevSamples[0] = cur[0];
                    st.prevSamples[1] = cur[1];
                    st.prevCursorPt = screenPt;
                } else {
                    // Match contact IDs between consecutive frames
                    int m0 = (cur[0].id == st.prevSamples[0].id) ? 0 : ((cur[1].id == st.prevSamples[0].id) ? 1 : -1);
                    int m1 = (cur[0].id == st.prevSamples[1].id) ? 0 : ((cur[1].id == st.prevSamples[1].id) ? 1 : -1);
                    if (m0 < 0 || m1 < 0 || m0 == m1) {
                        st.deadzonePassed = false;
                        st.travelAccum = 0.0f;
                        st.prevSamples[0] = cur[0];
                        st.prevSamples[1] = cur[1];
                        st.prevCursorPt = screenPt;
                    } else {
                        float dx0 = cur[m0].nx - st.prevSamples[0].nx;
                        float dy0 = cur[m0].ny - st.prevSamples[0].ny;
                        float dx1 = cur[m1].nx - st.prevSamples[1].nx;
                        float dy1 = cur[m1].ny - st.prevSamples[1].ny;

                        st.prevSamples[0] = cur[m0];
                        st.prevSamples[1] = cur[m1];
                        st.prevCursorPt = screenPt;

                        if (fabsf(dx0) < 0.20f && fabsf(dy0) < 0.20f &&
                            fabsf(dx1) < 0.20f && fabsf(dy1) < 0.20f) {
                            float mag0 = sqrtf(dx0 * dx0 + dy0 * dy0);
                            float mag1 = sqrtf(dx1 * dx1 + dy1 * dy1);
                            float maxMag = std::max(mag0, mag1);
                            float minMag = std::min(mag0, mag1);
                            float dot = dx0 * dx1 + dy0 * dy1;

                            // Guard 2: Both fingers must move together in the same direction
                            // (rejects 1 moving finger + 1 stationary thumb/palm or pinch-zoom).
                            if (maxMag >= 0.0005f && dot > 0.0f && minMag >= 0.28f * maxMag) {
                                float dnx = (dx0 + dx1) * 0.5f;
                                float dny = (dy0 + dy1) * 0.5f;
                                if (!st.deadzonePassed) {
                                    st.travelAccum += sqrtf(dnx * dnx + dny * dny);
                                    if (st.travelAccum >= 0.015f) {
                                        st.deadzonePassed = true;
                                    }
                                }
                                if (st.deadzonePassed) {
                                    bool natural = IsPtpNaturalScrollEnabled();
                                    float sign = natural ? 1.0f : -1.0f;
                                    float horizUnits = (-dnx * sign) * 860.0f;
                                    float vertUnits  = ( dny * sign) * 700.0f;
                                    bool isHoriz = fabsf(horizUnits) > fabsf(vertUnits);
                                    float units = isHoriz ? horizUnits : vertUnits;
                                    short fixed16 = (short)std::max(-32000.0f, std::min(32000.0f, units * 16.0f));
                                    if (fixed16 != 0) {
                                        PostMessageW(hTargetBar, WM_BAR_PTP_SCROLL,
                                                     MAKEWPARAM((WORD)fixed16, isHoriz ? 1 : 0),
                                                     MAKELPARAM((short)targetLogicalX, (short)targetLogicalY));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            st.frameSamples.clear();
        }
    }
}

static LRESULT CALLBACK PtpSinkWndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam) {
    PtpWorkerState* st = (PtpWorkerState*)GetWindowLongPtrW(hwnd, GWLP_USERDATA);
    switch (msg) {
        case WM_PTP_SET_ACTIVE: {
            if (!st) return 0;
            bool wantActive = (wParam != 0) && (InterlockedCompareExchange(&g_barHoverZone, 0, 0) != 0);
            if (wantActive && !st->sinkRegistered) {
                RAWINPUTDEVICE rid = {};
                rid.usUsagePage = 0x0D; // Digitizer
                rid.usUsage = 0x05;     // Precision Touch Pad
                rid.dwFlags = RIDEV_INPUTSINK;
                rid.hwndTarget = hwnd;
                if (RegisterRawInputDevices(&rid, 1, sizeof(rid))) {
                    st->sinkRegistered = true;
                    st->ResetGesture(false);
                }
            } else if (!wantActive && st->sinkRegistered) {
                RAWINPUTDEVICE rid = {};
                rid.usUsagePage = 0x0D;
                rid.usUsage = 0x05;
                rid.dwFlags = RIDEV_REMOVE;
                rid.hwndTarget = NULL;
                RegisterRawInputDevices(&rid, 1, sizeof(rid));
                st->sinkRegistered = false;
                st->ResetGesture(true);
            }
            return 0;
        }
        case WM_INPUT:
            if (st) ProcessWorkerPtpRawInput(*st, (HRAWINPUT)lParam);
            return 0;
        case WM_DESTROY:
            if (st && st->sinkRegistered) {
                RAWINPUTDEVICE rid = {};
                rid.usUsagePage = 0x0D;
                rid.usUsage = 0x05;
                rid.dwFlags = RIDEV_REMOVE;
                rid.hwndTarget = NULL;
                RegisterRawInputDevices(&rid, 1, sizeof(rid));
                st->sinkRegistered = false;
            }
            PostQuitMessage(0);
            return 0;
    }
    return DefWindowProcW(hwnd, msg, wParam, lParam);
}

static DWORD WINAPI TouchpadScrollThread(LPVOID) {
    WNDCLASSEXW wc = { sizeof(WNDCLASSEXW) };
    wc.lpfnWndProc = PtpSinkWndProc;
    wc.hInstance = GetModuleHandleW(NULL);
    wc.lpszClassName = L"WindhawkGnomePtpSinkV1";
    RegisterClassExW(&wc);

    PtpWorkerState state;
    HWND hSink = CreateWindowExW(0, wc.lpszClassName, L"", 0, 0, 0, 0, 0,
                                 HWND_MESSAGE, NULL, wc.hInstance, NULL);
    if (hSink) {
        SetWindowLongPtrW(hSink, GWLP_USERDATA, (LONG_PTR)&state);
        g_hPtpSinkWnd = hSink;
        if (InterlockedCompareExchange(&g_barHoverZone, 0, 0) != 0) {
            PostMessageW(hSink, WM_PTP_SET_ACTIVE, 1, 0);
        }
        MSG msg;
        while (GetMessageW(&msg, NULL, 0, 0) > 0) {
            TranslateMessage(&msg);
            DispatchMessageW(&msg);
        }
        g_hPtpSinkWnd = NULL;
    }

    UnregisterClassW(wc.lpszClassName, wc.hInstance);
    return 0;
}

static Bitmap* CreateRoundedSpotifyAlbumBitmap(const std::vector<BYTE>& rawBytes) {
    if (rawBytes.empty()) return NULL;
    HGLOBAL hMem = GlobalAlloc(GMEM_MOVEABLE, rawBytes.size());
    if (!hMem) return NULL;
    void* pMem = GlobalLock(hMem);
    if (!pMem) {
        GlobalFree(hMem);
        return NULL;
    }
    memcpy(pMem, rawBytes.data(), rawBytes.size());
    GlobalUnlock(hMem);

    IStream* pStream = NULL;
    if (FAILED(CreateStreamOnHGlobal(hMem, TRUE, &pStream)) || !pStream) {
        GlobalFree(hMem);
        return NULL;
    }

    Bitmap* outBmp = NULL;
    Bitmap* src = Bitmap::FromStream(pStream);
    if (src && src->GetLastStatus() == Ok && src->GetWidth() > 0 && src->GetHeight() > 0) {
        // 88x88 (2x supersampled for 44x44 logical rect -> native 1:1 sharpness up to 4K 200%)
        const int sz = 88;
        int sw = (int)src->GetWidth();
        int sh = (int)src->GetHeight();
        int side = std::min(sw, sh);
        int sx = (sw - side) / 2;
        int sy = (sh - side) / 2;

        Bitmap squareBmp(sz, sz, PixelFormat32bppPARGB);
        squareBmp.SetResolution(96.0f, 96.0f);
        {
            Graphics sg(&squareBmp);
            sg.SetInterpolationMode(InterpolationModeHighQualityBicubic);
            sg.SetPixelOffsetMode(PixelOffsetModeHighQuality);
            sg.SetCompositingMode(CompositingModeSourceCopy);
            sg.DrawImage(src, Rect(0, 0, sz, sz), sx, sy, side, side, UnitPixel);
        }

        outBmp = new Bitmap(sz, sz, PixelFormat32bppPARGB);
        outBmp->SetResolution(96.0f, 96.0f);
        {
            Graphics rg(outBmp);
            rg.SetSmoothingMode(SmoothingModeAntiAlias);
            rg.SetPixelOffsetMode(PixelOffsetModeHighQuality);
            rg.Clear(Color(0, 0, 0, 0));

            TextureBrush tb(&squareBmp, WrapModeClamp);
            GraphicsPath clipPath;
            AddRoundedRect(clipPath, 1.0f, 1.0f, (REAL)sz - 2.0f, (REAL)sz - 2.0f, 20.0f);
            rg.FillPath(&tb, &clipPath);

            Pen borderPen(Color(42, 255, 255, 255), 1.8f);
            rg.DrawPath(&borderPen, &clipPath);
        }
    }
    if (src) delete src;
    pStream->Release();
    return outBmp;
}

static void CleanupBarThreadGdiPlusResources() {
    if (g_pSpotifyAlbumBmp) {
        delete g_pSpotifyAlbumBmp;
        g_pSpotifyAlbumBmp = NULL;
    }
    ClearTrayBmpCache();
    ClearGlyphBmpCache();
    ClearAppSessionBmpCache();
    ShutdownDWriteEngine();
}

// ---------------------------------------------------------
// Multi-Monitor Bar Lifecycle & Dynamic DPI Synchronization
// ---------------------------------------------------------
struct EnumMonEntry {
    HMONITOR hMon;
    RECT rcMon;
    bool isPrimary;
};

static BOOL CALLBACK CollectMonitorsEnumProc(HMONITOR hMon, HDC, LPRECT lprc, LPARAM lParam) {
    auto* list = reinterpret_cast<std::vector<EnumMonEntry>*>(lParam);
    MONITORINFO mi = { sizeof(mi) };
    if (GetMonitorInfoW(hMon, &mi)) {
        list->push_back({ hMon, mi.rcMonitor, (mi.dwFlags & MONITORINFOF_PRIMARY) != 0 });
    } else if (lprc) {
        list->push_back({ hMon, *lprc, list->empty() });
    }
    return TRUE;
}

static std::vector<EnumMonEntry> QueryTargetMonitors() {
    std::vector<EnumMonEntry> mons;
    EnumDisplayMonitors(NULL, NULL, CollectMonitorsEnumProc, reinterpret_cast<LPARAM>(&mons));
    if (mons.empty()) {
        HMONITOR hDef = MonitorFromPoint({ 0, 0 }, MONITOR_DEFAULTTOPRIMARY);
        RECT rc = { 0, 0, GetSystemMetrics(SM_CXSCREEN), GetSystemMetrics(SM_CYSCREEN) };
        mons.push_back({ hDef, rc, true });
    }
    // Ensure primary monitor is always index 0 (bound to controller g_hBarWnd)
    for (size_t i = 1; i < mons.size(); ++i) {
        if (mons[i].isPrimary) {
            std::swap(mons[0], mons[i]);
            break;
        }
    }
    mons[0].isPrimary = true;
    if (!g_showOnAllMonitors && mons.size() > 1) {
        mons.resize(1);
    }
    return mons;
}

static bool HasMonitorTopologyOrDpiChanged() {
    std::vector<EnumMonEntry> mons = QueryTargetMonitors();
    if (mons.size() != g_bars.size()) return true;
    for (size_t i = 0; i < mons.size(); ++i) {
        const MonitorBar* b = g_bars[i].get();
        if (!b || !b->hwnd || b->hMon != mons[i].hMon) return true;
        if (!EqualRect(&b->rcMon, &mons[i].rcMon)) return true;
        float sc = 1.0f;
        int bh = BAR_HEIGHT, cr = CORNER_RADIUS, th = TOTAL_WND_HEIGHT;
        ComputeMonitorBarMetrics(mons[i].hMon, mons[i].rcMon, sc, bh, cr, th);
        if (bh != b->physBarH || cr != b->physCornerR) return true;
    }
    return false;
}

static void SyncMonitorBars(HINSTANCE hInst, bool forceRedraw = false) {
    static bool s_inSyncMonitorBars = false;
    if (s_inSyncMonitorBars || InterlockedCompareExchange(&g_isShuttingDown, 0, 0) != 0) {
        return;
    }
    s_inSyncMonitorBars = true;

    std::vector<EnumMonEntry> mons = QueryTargetMonitors();

    // 1. Remove any secondary bars whose monitor was disconnected or disabled
    for (size_t i = g_bars.size(); i-- > 0;) {
        MonitorBar* b = g_bars[i].get();
        if (!b) {
            g_bars.erase(g_bars.begin() + (ptrdiff_t)i);
            continue;
        }
        if (b->hwnd == g_hBarWnd && g_hBarWnd != NULL) continue; // controller stays bound to mons[0]

        bool stillWanted = false;
        for (size_t m = 1; m < mons.size(); ++m) {
            if (mons[m].hMon == b->hMon) {
                stillWanted = true;
                break;
            }
        }
        if (!stillWanted) {
            ShutdownBarDirectManipulation(b);
            RegisterBarSpace(b, false);
            b->ReleaseDib();
            if (b->hwnd) {
                HWND hKill = b->hwnd;
                b->hwnd = NULL;
                SetWindowLongPtrW(hKill, GWLP_USERDATA, 0);
                DestroyWindow(hKill);
            }
            g_bars.erase(g_bars.begin() + (ptrdiff_t)i);
        }
    }

    // 2. Build ordered g_bars first (with zero nullptr holes) before creating windows or registering AppBars
    std::vector<std::unique_ptr<MonitorBar>> ordered;
    ordered.reserve(mons.size());
    std::vector<bool> barChanged(mons.size(), false);
    bool anyGeometryChanged = false;

    for (size_t m = 0; m < mons.size(); ++m) {
        const EnumMonEntry& md = mons[m];
        std::unique_ptr<MonitorBar> barPtr;

        if (m == 0) {
            for (auto& existing : g_bars) {
                if (existing && existing->hwnd == g_hBarWnd && g_hBarWnd != NULL) {
                    barPtr = std::move(existing);
                    break;
                }
            }
        } else {
            for (auto& existing : g_bars) {
                if (existing && existing->hMon == md.hMon && existing->hwnd != g_hBarWnd) {
                    barPtr = std::move(existing);
                    break;
                }
            }
        }

        bool isNewBar = false;
        if (!barPtr) {
            barPtr = std::make_unique<MonitorBar>();
            barPtr->hMon = md.hMon;
            barPtr->isPrimary = (m == 0);
            barPtr->rcMon = md.rcMon;
            ComputeMonitorBarMetrics(md.hMon, md.rcMon, barPtr->scale,
                                     barPtr->physBarH, barPtr->physCornerR, barPtr->physTotalH);
            barPtr->lastReservedBarH = barPtr->physBarH;
            isNewBar = true;
        }

        float newScale = 1.0f;
        int newBarH = BAR_HEIGHT, newCornerR = CORNER_RADIUS, newTotalH = TOTAL_WND_HEIGHT;
        ComputeMonitorBarMetrics(md.hMon, md.rcMon, newScale, newBarH, newCornerR, newTotalH);

        bool changed = isNewBar ||
                       (barPtr->hMon != md.hMon) ||
                       !EqualRect(&barPtr->rcMon, &md.rcMon) ||
                       (barPtr->physBarH != newBarH) ||
                       (barPtr->physCornerR != newCornerR) ||
                       (barPtr->physTotalH != newTotalH);

        barPtr->hMon = md.hMon;
        barPtr->isPrimary = (m == 0);
        barPtr->rcMon = md.rcMon;
        barPtr->scale = newScale;
        barPtr->physBarH = newBarH;
        barPtr->physCornerR = newCornerR;
        barPtr->physTotalH = newTotalH;

        barChanged[m] = changed;
        anyGeometryChanged = anyGeometryChanged || changed;
        ordered.push_back(std::move(barPtr));
    }

    g_bars = std::move(ordered);

    // 3. Create any missing bar HWNDs and synchronize AppBar registration while g_bars is 100% populated
    for (size_t m = 0; m < g_bars.size(); ++m) {
        MonitorBar* b = g_bars[m].get();
        if (!b) continue;

        if (!b->hwnd) {
            int monW = std::max<int>(320, b->rcMon.right - b->rcMon.left);
            HWND hCreated = CreateWindowExW(
                WS_EX_TOPMOST | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE | WS_EX_LAYERED,
                L"WindhawkGnomeTopBarV6", L"GNOME Top Bar",
                WS_POPUP | WS_VISIBLE,
                b->rcMon.left, b->rcMon.top, monW, b->physTotalH,
                NULL, NULL, hInst, b
            );
            b->hwnd = hCreated;
            if (hCreated) {
                SetWindowLongPtrW(hCreated, GWLP_USERDATA, reinterpret_cast<LONG_PTR>(b));
            }
            if (m == 0 && !g_hBarWnd) {
                g_hBarWnd = hCreated;
            }
            InitBarDirectManipulation(b);
        }

        if (barChanged[m] || forceRedraw) {
            b->desktopEdgeCaptured = false;
            ApplyBackdrop(b->hwnd);
            if (!b->isFullscreenHidden) {
                RegisterBarSpace(b, true);
            }
        }
    }

    for (auto& b : g_bars) {
        if (b && b->hwnd && !b->isFullscreenHidden) {
            DrawBar(b.get());
        }
    }
    UpdateScrollTargetsSnapshot();

    if (g_qsOpen) {
        if (!FindBarByMonitor(g_qsMon)) {
            if (MonitorBar* pb = GetPrimaryOrFirstBar()) {
                g_qsMon = pb->hMon;
                g_qsMonRect = pb->rcMon;
                g_qsBarPhysH = pb->physBarH;
                g_qsScale = pb->scale;
            }
        }
        QsRedraw();
    }
    if (g_calOpen) {
        if (!FindBarByMonitor(g_calMon)) {
            if (MonitorBar* pb = GetPrimaryOrFirstBar()) {
                g_calMon = pb->hMon;
                g_calMonRect = pb->rcMon;
                g_calBarPhysH = pb->physBarH;
                g_calScale = pb->scale;
            }
        }
        CalRedraw();
    }

    UpdateFullscreenVisibilityAll();
    if (anyGeometryChanged) {
        PushWindowsOutOfBarSpace();
    }

    s_inSyncMonitorBars = false;
}

// ---------------------------------------------------------
// Startup Warmup: Eliminates first-open hitches by pre-parsing
// fonts, pre-rendering common glyphs, and pre-allocating DIBs
// ---------------------------------------------------------
static void WarmupCachesAndPopups() {
    if (InterlockedCompareExchange(&g_isShuttingDown, 0, 0) != 0) return;

    // 1. Pre-warm DirectWrite + GDI+ fallback fonts so disk font parsing never happens on first click
    EnsureDWriteEngine();
    QsTextFont(false);
    QsTextFont(true);
    QsIconFont();
    GetBarFont();

    // 2. Pre-rasterize common vector glyphs into the glyph cache at the primary monitor's DPI scale
    MonitorBar* warmBar = GetPrimaryOrFirstBar();
    g_renderScale = warmBar ? std::max(0.75f, warmBar->scale) : 1.0f;
    static const unsigned short kWarmGlyphs[] = {
        0xE701, 0xE702, 0xE706, 0xE708, 0xE713, 0xE72E, 0xE749, 0xE767,
        0xE768, 0xE769, 0xE7ED, 0xE7E8, 0xE892, 0xE893, 0xEA8F, 0xE977
    };
    for (unsigned short code : kWarmGlyphs) {
        QsGetCachedGlyphBitmap(code, 16.0f, Color(255, 255, 255, 255));
        QsGetCachedGlyphBitmap(code, 13.5f, Color(255, 255, 255, 255));
    }
    g_renderScale = 1.0f;

    // 3. Pre-allocate Quick Settings DIB and warm layout without presenting
    if (!g_qsOpen && g_hQsWnd) {
        MonitorBar* bar = GetPrimaryOrFirstBar();
        HMONITOR savedMon = g_qsMon;
        RECT savedRc = g_qsMonRect;
        int savedBarH = g_qsBarPhysH;
        float savedScale = g_qsScale;

        if (bar) {
            g_qsMon = bar->hMon;
            g_qsMonRect = bar->rcMon;
            g_qsBarPhysH = bar->physBarH;
            g_qsScale = bar->scale;
        } else {
            g_qsMon = NULL;
            g_qsMonRect = { 0, 0, GetSystemMetrics(SM_CXSCREEN), GetSystemMetrics(SM_CYSCREEN) };
            g_qsBarPhysH = BAR_HEIGHT;
            g_qsScale = 1.0f;
        }
        g_qsRenderScale = g_qsScale;
        g_qsLight = !g_darkStyle;
        g_iconBase = g_qsLight ? 30 : 255;

        int h = 0;
        QsLayout(NULL, h);
        if (h < 40) h = 40;

        float s = std::max(0.75f, g_qsScale);
        int physW = std::max(64, (int)ceilf((float)QS_W * s));
        int physH = std::max(40, (int)ceilf((float)h * s));

        if (!g_qsDC) g_qsDC = CreateCompatibleDC(NULL);
        if (g_qsDC) {
            if (physW > g_qsCapW || physH > g_qsCapH || !g_qsDib) {
                int newCapW = std::max(physW + 32, g_qsCapW);
                int newCapH = std::max(physH + 160, std::max(g_qsCapH, 720));
                if (g_qsDib) {
                    SelectObject(g_qsDC, g_qsOldBmp);
                    DeleteObject(g_qsDib);
                    g_qsDib = NULL;
                    g_qsPixels = NULL;
                }
                BITMAPINFO bi = {};
                bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
                bi.bmiHeader.biWidth = newCapW;
                bi.bmiHeader.biHeight = -newCapH;
                bi.bmiHeader.biPlanes = 1;
                bi.bmiHeader.biBitCount = 32;
                bi.bmiHeader.biCompression = BI_RGB;
                g_qsDib = CreateDIBSection(NULL, &bi, DIB_RGB_COLORS, &g_qsPixels, NULL, 0);
                if (g_qsDib && g_qsPixels) {
                    g_qsOldBmp = (HBITMAP)SelectObject(g_qsDC, g_qsDib);
                    g_qsCapW = newCapW;
                    g_qsCapH = newCapH;
                }
            }
            if (g_qsDib && g_qsPixels) {
                memset(g_qsPixels, 0, (size_t)g_qsCapW * physH * 4);
                g_dwriteQueue.clear();
                g_dwriteClipStack.clear();
                g_renderScale = s;
                {
                    Bitmap bmp(physW, physH, g_qsCapW * 4, PixelFormat32bppPARGB, (BYTE*)g_qsPixels);
                    bmp.SetResolution(96.0f, 96.0f);
                    Graphics g(&bmp);
                    g.SetSmoothingMode(SmoothingModeAntiAlias);
                    g.SetPixelOffsetMode(PixelOffsetModeHighQuality);
                    g.SetCompositingQuality(CompositingQualityHighSpeed);
                    g.SetInterpolationMode(InterpolationModeHighQualityBicubic);
                    g.SetTextRenderingHint(TextRenderingHintAntiAliasGridFit);
                    g.ScaleTransform(s, s);
                    int h2 = 0;
                    QsLayout(&g, h2);
                }
                g_renderScale = 1.0f;
                FlushDWriteTextQueue(g_qsDC, physW, physH);
                GdiFlush();
            }
        }
        g_qsHits.clear();
        g_qsMon = savedMon;
        g_qsMonRect = savedRc;
        g_qsBarPhysH = savedBarH;
        g_qsScale = savedScale;
    }

    // 4. Pre-allocate Calendar DIB without presenting
    if (!g_calOpen && g_hCalWnd) {
        MonitorBar* bar = GetPrimaryOrFirstBar();
        HMONITOR savedMon = g_calMon;
        RECT savedRc = g_calMonRect;
        int savedBarH = g_calBarPhysH;
        float savedScale = g_calScale;

        if (bar) {
            g_calMon = bar->hMon;
            g_calMonRect = bar->rcMon;
            g_calBarPhysH = bar->physBarH;
            g_calScale = bar->scale;
        } else {
            g_calMon = NULL;
            g_calMonRect = { 0, 0, GetSystemMetrics(SM_CXSCREEN), GetSystemMetrics(SM_CYSCREEN) };
            g_calBarPhysH = BAR_HEIGHT;
            g_calScale = 1.0f;
        }
        g_calRenderScale = g_calScale;
        float s = std::max(0.75f, g_calScale);
        int physW = std::max(128, (int)ceilf((float)CAL_W * s));
        int physH = std::max(128, (int)ceilf((float)CAL_H * s));

        if (!g_calDC) g_calDC = CreateCompatibleDC(NULL);
        if (g_calDC) {
            if (!g_calDib || g_calCapW != physW || g_calCapH != physH) {
                if (g_calDib) {
                    SelectObject(g_calDC, g_calOldBmp);
                    DeleteObject(g_calDib);
                    g_calDib = NULL;
                    g_calPixels = NULL;
                }
                BITMAPINFO bi = {};
                bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
                bi.bmiHeader.biWidth = physW;
                bi.bmiHeader.biHeight = -physH;
                bi.bmiHeader.biPlanes = 1;
                bi.bmiHeader.biBitCount = 32;
                bi.bmiHeader.biCompression = BI_RGB;
                g_calDib = CreateDIBSection(NULL, &bi, DIB_RGB_COLORS, &g_calPixels, NULL, 0);
                if (g_calDib && g_calPixels) {
                    g_calOldBmp = (HBITMAP)SelectObject(g_calDC, g_calDib);
                    g_calCapW = physW;
                    g_calCapH = physH;
                }
            }
            if (g_calDib && g_calPixels) {
                memset(g_calPixels, 0, (size_t)physW * physH * 4);
                g_dwriteQueue.clear();
                g_dwriteClipStack.clear();
                g_renderScale = s;
                {
                    Bitmap bmp(physW, physH, physW * 4, PixelFormat32bppPARGB, (BYTE*)g_calPixels);
                    bmp.SetResolution(96.0f, 96.0f);
                    Graphics g(&bmp);
                    g.SetSmoothingMode(SmoothingModeAntiAlias);
                    g.SetPixelOffsetMode(PixelOffsetModeHighQuality);
                    g.SetCompositingQuality(CompositingQualityHighSpeed);
                    g.SetInterpolationMode(InterpolationModeHighQualityBicubic);
                    g.SetTextRenderingHint(TextRenderingHintAntiAliasGridFit);
                    g.ScaleTransform(s, s);
                    CalLayoutAndDraw(&g);
                }
                g_renderScale = 1.0f;
                FlushDWriteTextQueue(g_calDC, physW, physH);
                GdiFlush();
            }
        }
        g_calHits.clear();
        g_calMon = savedMon;
        g_calMonRect = savedRc;
        g_calBarPhysH = savedBarH;
        g_calScale = savedScale;
    }
}

LRESULT CALLBACK BarWndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam) {
    if (msg == WM_NCCREATE) {
        CREATESTRUCTW* cs = reinterpret_cast<CREATESTRUCTW*>(lParam);
        if (cs && cs->lpCreateParams) {
            MonitorBar* mb = reinterpret_cast<MonitorBar*>(cs->lpCreateParams);
            mb->hwnd = hwnd;
            SetWindowLongPtrW(hwnd, GWLP_USERDATA, reinterpret_cast<LONG_PTR>(mb));
        }
        return DefWindowProcW(hwnd, msg, wParam, lParam);
    }

    MonitorBar* bar = FindBarByHwnd(hwnd);

    if (g_wmTaskbarCreated && msg == g_wmTaskbarCreated) {
        if (InterlockedCompareExchange(&g_isShuttingDown, 0, 0) != 0) return 0;
        EnsureTrayCallWndHook();
        if (bar) {
            bar->appBarRegistered = false;
            bar->appBarPosSet = false;
            if (!bar->isFullscreenHidden) {
                RegisterBarSpace(bar, true);
            }
        }
        if (hwnd == g_hBarWnd) {
            g_workAreaRetries = 10;
            SetTimer(hwnd, TIMER_WORKAREA_RETRY_ID, 500, NULL);
        }
        return 0;
    }

    switch (msg) {
        case WM_CREATE: {
            bool isController = (g_hBarWnd == NULL);
            if (isController) {
                g_hBarWnd = hwnd;
                g_wmTaskbarCreated = RegisterWindowMessageW(L"TaskbarCreated");
                EnsureTrayCallWndHook();
                RegisterAudioEndpointCallback();
                PollVolumeStatus();
                StartAnimClock();
                SetTimer(hwnd, TIMER_WARMUP_ID, 1200, NULL);
                g_workAreaRetries = 10;
                SetTimer(hwnd, TIMER_WORKAREA_RETRY_ID, 500, NULL);
                SetTimer(hwnd, TIMER_CLOCK_ID, 1000, NULL);
                SetTimer(hwnd, TIMER_BACKDROP_ID, g_cornerRefreshIntervalMs, NULL);
                InterlockedExchange(&g_statusStop, 0);
                g_hSpotifyThread = CreateThread(NULL, 0, SpotifyMonitorThread, NULL, 0, NULL);
                if (!g_hStatusEvent) g_hStatusEvent = CreateEventW(NULL, FALSE, FALSE, NULL);
                g_hStatusThread = CreateThread(NULL, 0, StatusMonitorThread, NULL, 0, NULL);
                if (!g_hVdStopEvent) g_hVdStopEvent = CreateEventW(NULL, TRUE, FALSE, NULL);
                else ResetEvent(g_hVdStopEvent);
                g_hVdWatchThread = CreateThread(NULL, 0, VirtualDesktopWatchThread, NULL, 0, NULL);
                g_hPtpThread = CreateThread(NULL, 0, TouchpadScrollThread, NULL, 0, &g_dwPtpThreadId);
            }
            ApplyBackdrop(hwnd);
            return 0;
        }

        case WM_APPLY_MOD_SETTINGS:
            if (hwnd == g_hBarWnd) {
                ClearTrayBmpCache();
                ClearGlyphBmpCache();
                ClearAppSessionBmpCache();
                SyncMonitorBars(GetModuleHandleW(NULL), true);
                if (g_hQsWnd) ApplyBackdrop(g_hQsWnd);
                if (g_hCalWnd) ApplyBackdrop(g_hCalWnd);
                KillTimer(hwnd, TIMER_BACKDROP_ID);
                SetTimer(hwnd, TIMER_BACKDROP_ID, g_cornerRefreshIntervalMs, NULL);
                SetTimer(hwnd, TIMER_WARMUP_ID, 400, NULL);
            }
            return 0;

        case WM_CHECK_FULLSCREEN:
            if (hwnd == g_hBarWnd) {
                InterlockedExchange(&g_fsCheckPending, 0);
                UpdateFullscreenVisibilityAll();
            }
            return 0;

        case WM_STATUS_UPDATED:
            InvalidateAllBars();
            return 0;

        case WM_ANIM_FRAME: {
            InterlockedExchange(&g_animFramePosted, 0);
            double nowMs = AnimNowMs();
            static double s_lastFrameMs = 0.0;
            double dtMs = (s_lastFrameMs > 0.0) ? (nowMs - s_lastFrameMs) : 16.0;
            if (dtMs < 1.0) dtMs = 1.0;
            if (dtMs > 66.0) dtMs = 66.0;
            s_lastFrameMs = nowMs;

            bool animsOn = AnimationsEnabled();
            LONG ch = InterlockedCompareExchange(&g_animChannels, 0, 0);

            // 1. DirectManipulation touchpad channel
            if ((ch & ANIM_CH_DM) && g_dmUpdateManager) {
                g_dmUpdateManager->Update(nullptr);
            }

            // 2. Bar Activities hover channel
            if (ch & ANIM_CH_BAR) {
                bool allBarsSettled = true;
                for (auto& b : g_bars) {
                    if (!b || !b->hwnd || b->isFullscreenHidden) continue;
                    float target = b->bHoverActivities ? 1.0f : 0.0f;
                    if (!animsOn) {
                        b->animProgress = target;
                    } else {
                        if (!AnimApproach(b->animProgress, target, (float)dtMs, 75.0f, 0.001f)) {
                            allBarsSettled = false;
                        }
                    }
                    InvalidateRect(b->hwnd, NULL, FALSE);
                }
                if (allBarsSettled) {
                    AnimRelease(ANIM_CH_BAR);
                }
            }

            // 3. Quick Settings open, submenu, chevron, and spinner channels
            if ((ch & ANIM_CH_QS) && g_qsOpen && g_hQsWnd) {
                bool allQsSettled = true;
                float subTarget = g_qsSub ? 1.0f : 0.0f;
                if (!animsOn) {
                    g_qsSubAnim = subTarget;
                    g_qsOpenAnim = 1.0f;
                } else {
                    if (!AnimApproach(g_qsSubAnim, subTarget, (float)dtMs, 80.0f, 0.001f)) {
                        allQsSettled = false;
                    }
                    if (!AnimApproach(g_qsOpenAnim, 1.0f, (float)dtMs, 90.0f, 0.001f)) {
                        allQsSettled = false;
                    }
                }
                for (int k = 1; k <= 7; ++k) {
                    float arrowTarget = (g_qsSub == k) ? 1.0f : 0.0f;
                    if (!animsOn) {
                        g_arrowAnim[k] = arrowTarget;
                    } else {
                        if (!AnimApproach(g_arrowAnim[k], arrowTarget, (float)dtMs, 75.0f, 0.001f)) {
                            allQsSettled = false;
                        }
                    }
                }
                bool isConnecting = !GetConnectingBtName().empty() || !GetConnectingWifiSsid().empty();
                if (isConnecting) {
                    allQsSettled = false;
                }
                if (allQsSettled) {
                    AnimRelease(ANIM_CH_QS);
                    if (g_qsSub == 0) g_qsPrevSub = 0;
                }
                QsRedraw();
            }

            // 4. Calendar drawer open, DND toggle, and smooth scrolling channels
            if ((ch & ANIM_CH_CAL) && g_calOpen && g_hCalWnd) {
                bool allCalSettled = true;
                if (!animsOn) {
                    g_calOpenAnim = 1.0f;
                    g_calDndAnim = g_dndEnabled ? 1.0f : 0.0f;
                    g_calNotifScroll = g_calNotifTargetScroll;
                } else {
                    if (!AnimApproach(g_calOpenAnim, 1.0f, (float)dtMs, 90.0f, 0.001f)) {
                        allCalSettled = false;
                    }
                    float dndTarget = g_dndEnabled ? 1.0f : 0.0f;
                    if (!AnimApproach(g_calDndAnim, dndTarget, (float)dtMs, 80.0f, 0.001f)) {
                        allCalSettled = false;
                    }
                    if (fabsf(g_calNotifTargetScroll - g_calNotifScroll) > 0.01f) {
                        if (!AnimApproach(g_calNotifScroll, g_calNotifTargetScroll, (float)dtMs, 70.0f, 0.002f)) {
                            allCalSettled = false;
                        }
                    }
                }
                if (allCalSettled) {
                    AnimRelease(ANIM_CH_CAL);
                }
                CalRedraw();
            }
            return 0;
        }

        case WM_SETTINGCHANGE:
            if (InterlockedCompareExchange(&g_isShuttingDown, 0, 0) != 0) return 0;
            PollDndState();
            InvalidateAllBars();
            if (g_calOpen) {
                CalStartAnimTimer();
                CalRedraw();
            }
            if (hwnd == g_hBarWnd && wParam == SPI_SETWORKAREA && !g_inWorkAreaUpdate) {
                bool needFix = false;
                for (const auto& b : g_bars) {
                    if (!b || !b->hMon || b->isFullscreenHidden) continue;
                    MONITORINFO mi = { sizeof(mi) };
                    if (GetMonitorInfoW(b->hMon, &mi) &&
                        mi.rcWork.top < mi.rcMonitor.top + b->physBarH) {
                        needFix = true;
                        break;
                    }
                }
                if (needFix) {
                    PushWindowsOutOfBarSpace();
                }
            }
            return 0;

        case WM_DISPLAYCHANGE:
        case 0x02E0 /*WM_DPICHANGED*/:
            if (InterlockedCompareExchange(&g_isShuttingDown, 0, 0) != 0) return 0;
            if (hwnd == g_hBarWnd) {
                SyncMonitorBars(GetModuleHandleW(NULL), true);
            }
            return 0;

        case APPBAR_CALLBACK_MSG:
            if (InterlockedCompareExchange(&g_isShuttingDown, 0, 0) != 0) return 0;
            if (wParam == ABN_POSCHANGED) {
                if (bar && !bar->isFullscreenHidden) {
                    UpdateAppBarPosition(bar);
                }
            } else if (wParam == ABN_FULLSCREENAPP) {
                UpdateFullscreenVisibilityAll();
            }
            return 0;

        case WM_MOUSEACTIVATE:
            return MA_NOACTIVATE;

        case WM_ERASEBKGND:
            return 1;

        case WM_NCHITTEST: {
            POINT pt = { (short)LOWORD(lParam), (short)HIWORD(lParam) };
            ScreenToClient(hwnd, &pt);
            int barH = bar ? bar->physBarH : BAR_HEIGHT;
            if (pt.y >= barH) {
                return HTTRANSPARENT;
            }
            return HTCLIENT;
        }

        case WM_LBUTTONUP: {
            if (!bar) return 0;
            int rawX = (short)LOWORD(lParam);
            int rawY = (short)HIWORD(lParam);
            if (rawY >= bar->physBarH) return 0;

            float invS = 1.0f / std::max(0.5f, bar->scale);
            REAL lx = (REAL)rawX * invS;
            REAL ly = (REAL)rawY * invS;
            int x = (int)floorf(lx + 0.5f);

            if (g_spotifyActive && !g_spotifyTitle.empty()) {
                PointF pt(lx, ly);
                if (bar->spPrevRect.Contains(pt)) {
                    ControlSpotifyMedia(-1);
                    return 0;
                } else if (bar->spPlayRect.Contains(pt)) {
                    ControlSpotifyMedia(0);
                    return 0;
                } else if (bar->spNextRect.Contains(pt)) {
                    ControlSpotifyMedia(1);
                    return 0;
                } else if (bar->spPillRect.Contains(pt)) {
                    QsOpenUri(L"spotify:");
                    return 0;
                }
            }

            if (x >= bar->actLeft && x <= bar->actRight) {
                // Clicking the Overview button triggers GNOME Activities Overview (Task View / Win+Tab).
                // The dots serve purely as an indicator; switching desktops is done via scrolling.
                TriggerWinShortcut(VK_TAB);
                return 0;
            } else if (x >= bar->clockLeft && x <= bar->clockRight) {
                ToggleCalendarDrawer(bar);
            } else if (x >= bar->statusLeft && x <= bar->statusRight) {
                ToggleQuickSettings(bar);
            }
            return 0;
        }

        case WM_MBUTTONUP: {
            if (!bar) return 0;
            int rawX = (short)LOWORD(lParam);
            int rawY = (short)HIWORD(lParam);
            float invS = 1.0f / std::max(0.5f, bar->scale);
            int x = (int)floorf((float)rawX * invS + 0.5f);
            if (rawY < bar->physBarH && x >= bar->actLeft && x <= bar->actRight) {
                CreateNewVirtualDesktop();
            }
            return 0;
        }

        case DM_POINTERHITTEST: {
            UINT32 pointerId = GET_POINTERID_WPARAM(wParam);
            POINTER_INPUT_TYPE pointerType = PT_POINTER;
            if (bar && bar->dmViewport && GetPointerType(pointerId, &pointerType) &&
                (pointerType == PT_TOUCHPAD || pointerType == PT_TOUCH)) {
                POINT pt = { (short)LOWORD(lParam), (short)HIWORD(lParam) };
                POINTER_INFO pi = {};
                if (GetPointerInfo(pointerId, &pi)) {
                    pt = pi.ptPixelLocation;
                }
                ScreenToClient(hwnd, &pt);
                float invS = 1.0f / std::max(0.5f, bar->scale);
                int lx = (int)floorf((float)pt.x * invS + 0.5f);
                int ly = (int)floorf((float)pt.y * invS + 0.5f);
                if (IsClientPtOnScrollableBarPill(bar, lx, ly)) {
                    InterlockedExchange64(&g_lastNativeBarScrollTick, (LONGLONG)GetTickCount64());
                    if (bar->dmHandler) bar->dmHandler->BeginContact(lx, ly);
                    bar->dmViewport->SetContact(pointerId);
                    AnimRequest(ANIM_CH_DM);
                    if (g_dmUpdateManager) g_dmUpdateManager->Update(nullptr);
                    SetTimer(hwnd, TIMER_DM_UPDATE_ID, 16, NULL);
                    return 0;
                }
            }
            break;
        }

        case WM_BAR_PTP_SCROLL: {
            LONGLONG lastNative = InterlockedCompareExchange64(&g_lastNativeBarScrollTick, 0, 0);
            if (bar && InterlockedCompareExchange(&g_dmActiveGesture, 0, 0) == 0 &&
                (lastNative == 0 || GetTickCount64() - (ULONGLONG)lastNative >= 220)) {
                float wheelUnits = (float)((short)LOWORD(wParam)) / 16.0f;
                bool isHoriz = (HIWORD(wParam) != 0);
                int lx = (short)LOWORD(lParam);
                int ly = (short)HIWORD(lParam);
                HandleBarScrollSmooth(bar, lx, ly, wheelUnits, isHoriz, false);
            }
            return 0;
        }

        case WM_BAR_PTP_RESET:
            ResetBarScrollAccumulators();
            return 0;

        case WM_POINTERWHEEL:
        case WM_POINTERHWHEEL:
        case WM_MOUSEWHEEL:
        case WM_MOUSEHWHEEL: {
            if (!bar) return 0;
            InterlockedExchange64(&g_lastNativeBarScrollTick, (LONGLONG)GetTickCount64());
            POINT pt = { (short)LOWORD(lParam), (short)HIWORD(lParam) };
            ScreenToClient(hwnd, &pt);
            float invS = 1.0f / std::max(0.5f, bar->scale);
            int lx = (int)floorf((float)pt.x * invS + 0.5f);
            int ly = (int)floorf((float)pt.y * invS + 0.5f);
            int wheelDelta = GET_WHEEL_DELTA_WPARAM(wParam);
            bool isHoriz = (msg == WM_MOUSEHWHEEL || msg == WM_POINTERHWHEEL);
            HandleBarScroll(bar, lx, ly, wheelDelta, isHoriz);
            return 0;
        }

        case WM_TIMER:
            if (wParam == TIMER_WARMUP_ID && hwnd == g_hBarWnd) {
                KillTimer(hwnd, TIMER_WARMUP_ID);
                WarmupCachesAndPopups();
                return 0;
            } else if (wParam == TIMER_DM_UPDATE_ID) {
                if (g_dmUpdateManager) {
                    g_dmUpdateManager->Update(nullptr);
                }
                return 0;
            } else if (wParam == TIMER_WORKAREA_RETRY_ID && hwnd == g_hBarWnd) {
                PushWindowsOutOfBarSpace();
                if (--g_workAreaRetries <= 0) {
                    KillTimer(hwnd, TIMER_WORKAREA_RETRY_ID);
                }
            } else if (wParam == TIMER_CLOCK_ID && hwnd == g_hBarWnd) {
                EnsureTrayCallWndHook();
                if (HasMonitorTopologyOrDpiChanged()) {
                    SyncMonitorBars(GetModuleHandleW(NULL), false);
                } else {
                    UpdateFullscreenVisibilityAll();
                }
                if (InterlockedCompareExchange(&g_barHoverZone, 0, 0) != 0) {
                    POINT curPt = {};
                    GetCursorPos(&curPt);
                    bool stillOnAnyPill = false;
                    for (const auto& b : g_bars) {
                        if (!b || !b->hwnd || b->isFullscreenHidden) continue;
                        POINT cp = curPt;
                        ScreenToClient(b->hwnd, &cp);
                        float invS = 1.0f / std::max(0.5f, b->scale);
                        int lx = (int)floorf((float)cp.x * invS + 0.5f);
                        int ly = (int)floorf((float)cp.y * invS + 0.5f);
                        if (IsClientPtOnScrollableBarPill(b.get(), lx, ly)) {
                            stillOnAnyPill = true;
                            break;
                        }
                    }
                    if (!stillOnAnyPill) {
                        SetBarHoverScrollZone(0);
                    }
                }
                static wchar_t s_lastClock[64] = {};
                SYSTEMTIME st;
                GetLocalTime(&st);
                wchar_t dateBuf[32], timeBuf[32], fullClock[64];
                GetDateFormatEx(LOCALE_NAME_USER_DEFAULT, 0, &st, L"MMM d", dateBuf, 32, NULL);
                const wchar_t* timePattern = g_clock24Hour ? L"HH':'mm" : L"hh':'mm tt";
                GetTimeFormatEx(LOCALE_NAME_USER_DEFAULT, TIME_NOSECONDS, &st, timePattern, timeBuf, 32);
                StringCchPrintfW(fullClock, 64, L"%s   %s", dateBuf, timeBuf);
                if (wcscmp(fullClock, s_lastClock) != 0) {
                    wcscpy_s(s_lastClock, fullClock);
                    InvalidateAllBars();
                }
            } else if (wParam == TIMER_BACKDROP_ID && hwnd == g_hBarWnd) {
                for (auto& b : g_bars) {
                    if (b && b->hwnd && !b->isFullscreenHidden) {
                        if (RefreshDesktopEdgePixelsFromBar(b.get())) {
                            InvalidateRect(b->hwnd, NULL, FALSE);
                        }
                    }
                }
            } else if (wParam == TIMER_ANIM_ID && bar) {
                if (g_hAnimThread) return 0;
                ULONGLONG now = GetTickCount64();
                float dt = (bar->lastAnimTick > 0 && now > bar->lastAnimTick)
                    ? (float)(now - bar->lastAnimTick) : 15.6f;
                if (dt > 50.0f) dt = 50.0f;
                if (dt < 4.0f) dt = 4.0f;
                bar->lastAnimTick = now;

                float target = bar->bHoverActivities ? 1.0f : 0.0f;
                float diff = target - bar->animProgress;
                float adiff = fabsf(diff);
                float step = adiff * (dt * 0.025f) + (dt * 0.006f);
                if (adiff <= step || adiff <= 0.02f) {
                    bar->animProgress = target;
                    bar->lastAnimTick = 0;
                    KillTimer(hwnd, TIMER_ANIM_ID);
                } else {
                    bar->animProgress += (diff > 0.0f ? step : -step);
                }
                InvalidateRect(hwnd, NULL, FALSE);
            }
            return 0;

        case WM_MOUSEMOVE: {
            if (!bar) return 0;
            int rawX = (short)LOWORD(lParam);
            int rawY = (short)HIWORD(lParam);
            float invS = 1.0f / std::max(0.5f, bar->scale);
            REAL lx = (REAL)rawX * invS;
            REAL ly = (REAL)rawY * invS;
            int x = (int)floorf(lx + 0.5f);
            bool inBarY = (rawY >= 0 && rawY < bar->physBarH);

            bool hoverAct = (inBarY && x >= bar->actLeft && x <= bar->actRight);
            bool hoverClock = (inBarY && x >= bar->clockLeft && x <= bar->clockRight);
            bool hoverStatus = (inBarY && x >= bar->statusLeft && x <= bar->statusRight);

            int spotifyHover = 0;
            if (g_spotifyActive && inBarY) {
                PointF pt(lx, ly);
                if (bar->spPrevRect.Contains(pt)) spotifyHover = 2;
                else if (bar->spPlayRect.Contains(pt)) spotifyHover = 3;
                else if (bar->spNextRect.Contains(pt)) spotifyHover = 4;
            }
            bool needRedraw = false;
            if (spotifyHover != bar->spotifyHover) {
                bar->spotifyHover = spotifyHover;
                needRedraw = true;
            }
            if (hoverClock != bar->bHoverClock) {
                bar->bHoverClock = hoverClock;
                needRedraw = true;
            }
            if (hoverStatus != bar->bHoverStatus) {
                bar->bHoverStatus = hoverStatus;
                needRedraw = true;
            }
            if (hoverAct != bar->bHoverActivities) {
                bar->bHoverActivities = hoverAct;
                if (hoverAct && bar->animProgress < 0.25f && AnimationsEnabled()) {
                    bar->animProgress = 0.25f;
                    needRedraw = true;
                }
                bar->lastAnimTick = GetTickCount64();
                AnimRequest(ANIM_CH_BAR);
                SetTimer(hwnd, TIMER_ANIM_ID, 16, NULL);
            }
            if (needRedraw) {
                InvalidateRect(hwnd, NULL, FALSE);
            }

            SetBarHoverScrollZone(hoverAct ? 1 : (hoverStatus ? 2 : 0));

            if (!bar->bTrackingMouse) {
                TRACKMOUSEEVENT tme = { sizeof(TRACKMOUSEEVENT), TME_LEAVE, hwnd, 0 };
                TrackMouseEvent(&tme);
                bar->bTrackingMouse = true;
            }
            return 0;
        }

        case WM_MOUSELEAVE: {
            if (!bar) return 0;
            bar->bTrackingMouse = false;
            SetBarHoverScrollZone(0);
            if (bar->spotifyHover != 0 || bar->bHoverClock || bar->bHoverStatus) {
                bar->spotifyHover = 0;
                bar->bHoverClock = false;
                bar->bHoverStatus = false;
                InvalidateRect(hwnd, NULL, FALSE);
            }
            if (bar->bHoverActivities) {
                bar->bHoverActivities = false;
                bar->lastAnimTick = GetTickCount64();
                AnimRequest(ANIM_CH_BAR);
                SetTimer(hwnd, TIMER_ANIM_ID, 16, NULL);
            }
            return 0;
        }

        case WM_PAINT: {
            PAINTSTRUCT ps;
            BeginPaint(hwnd, &ps);
            if (bar) {
                DrawBar(bar);
            }
            EndPaint(hwnd, &ps);
            return 0;
        }

        case WM_AUDIO_VOLUME_CHANGED:
            g_volumePercent = (int)wParam;
            g_volumeMuted = (lParam != 0);
            InvalidateAllBars();
            return 0;

        case WM_SPOTIFY_UPDATE: {
            SpotifyUpdateData* pData = (SpotifyUpdateData*)lParam;
            if (pData) {
                ULONGLONG now = GetTickCount64();
                bool reportedPlaying = (pData->status == L"Playing");
                if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
                g_spotifyTitle = pData->title;
                g_spotifyArtist = pData->artist;
                if (now < g_spotifyOptimisticUntil) {
                    if (reportedPlaying == g_spotifyOptimisticPlaying) {
                        g_spotifyOptimisticUntil = 0;
                        g_spotifyPlaying = reportedPlaying;
                    } else {
                        g_spotifyPlaying = g_spotifyOptimisticPlaying;
                    }
                } else {
                    g_spotifyPlaying = reportedPlaying;
                }
                g_spotifyActive = (pData->status == L"Playing" || pData->status == L"Paused") && !g_spotifyTitle.empty();
                if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
                if (!g_spotifyActive && g_pSpotifyAlbumBmp) {
                    delete g_pSpotifyAlbumBmp;
                    g_pSpotifyAlbumBmp = NULL;
                }
                delete pData;
                InvalidateAllBars();
                for (auto& b : g_bars) {
                    if (b && b->hwnd && IsWindowVisible(b->hwnd)) {
                        DrawBar(b.get());
                    }
                }
                if (g_calOpen) CalRedraw();
            }
            return 0;
        }

        case WM_SPOTIFY_ART_UPDATE: {
            auto* pBytes = (std::vector<BYTE>*)lParam;
            if (g_pSpotifyAlbumBmp) {
                delete g_pSpotifyAlbumBmp;
                g_pSpotifyAlbumBmp = NULL;
            }
            if (pBytes) {
                if (!pBytes->empty() && g_spotifyActive) {
                    g_pSpotifyAlbumBmp = CreateRoundedSpotifyAlbumBitmap(*pBytes);
                }
                delete pBytes;
            }
            if (g_calOpen) CalRedraw();
            return 0;
        }

        case WM_NOTIF_UPDATE: {
            auto* pBatch = (std::vector<NotifItem>*)lParam;
            if (pBatch) {
                bool wasEmpty = true, nowEmpty = true;
                if (g_stateCsInit) EnterCriticalSection(&g_stateCs);
                FilterIncomingNotifications(*pBatch);
                wasEmpty = g_notifications.empty();
                nowEmpty = pBatch->empty();
                g_notifications = std::move(*pBatch);
                if (g_stateCsInit) LeaveCriticalSection(&g_stateCs);
                delete pBatch;
                if (wasEmpty != nowEmpty) {
                    InvalidateAllBars();
                }
                if (g_calOpen) CalRedraw();
            }
            return 0;
        }

        case WM_DESTROY: {
            KillTimer(hwnd, TIMER_ANIM_ID);
            KillTimer(hwnd, TIMER_DM_UPDATE_ID);
            KillTimer(hwnd, TIMER_WARMUP_ID);
            if (hwnd != g_hBarWnd) {
                SetWindowLongPtrW(hwnd, GWLP_USERDATA, 0);
                return 0;
            }

            SignalAnimClockStop();
            InterlockedExchange(&g_isShuttingDown, 1);
            InterlockedExchange(&g_statusStop, 1);
            SetBarHoverScrollZone(0);
            RemoveTrayCallWndHookSafely();

            if (g_windowMoveEndHook) { UnhookWinEvent(g_windowMoveEndHook); g_windowMoveEndHook = NULL; }
            if (g_windowMinEndHook)  { UnhookWinEvent(g_windowMinEndHook);  g_windowMinEndHook = NULL; }
            if (g_windowShowHook)    { UnhookWinEvent(g_windowShowHook);    g_windowShowHook = NULL; }
            if (g_fgEventHook)       { UnhookWinEvent(g_fgEventHook);       g_fgEventHook = NULL; }
            if (g_locEventHook)      { UnhookWinEvent(g_locEventHook);      g_locEventHook = NULL; }

            // Signal all background workers immediately so they exit concurrently during window teardown
            if (g_hStatusEvent) SetEvent(g_hStatusEvent);
            if (g_hVdStopEvent) SetEvent(g_hVdStopEvent);
            StopSpotifyMonitor();
            if (g_hPtpSinkWnd) {
                PostMessageW(g_hPtpSinkWnd, WM_CLOSE, 0, 0);
            }

            KillTimer(hwnd, TIMER_CLOCK_ID);
            KillTimer(hwnd, TIMER_WORKAREA_RETRY_ID);
            KillTimer(hwnd, TIMER_BACKDROP_ID);
            CloseQuickSettings();
            CloseCalendarDrawer();

            // Tear down all secondary monitor bars + unreserve AppBar space on every monitor
            for (auto& b : g_bars) {
                if (!b) continue;
                ShutdownBarDirectManipulation(b.get());
                RegisterBarSpace(b.get(), false);
                b->ReleaseDib();
                if (b->hwnd && b->hwnd != hwnd) {
                    HWND hSec = b->hwnd;
                    b->hwnd = NULL;
                    SetWindowLongPtrW(hSec, GWLP_USERDATA, 0);
                    DestroyWindow(hSec);
                }
                b->hwnd = NULL;
            }
            SetWindowLongPtrW(hwnd, GWLP_USERDATA, 0);
            g_bars.clear();
            UpdateScrollTargetsSnapshot();
            ShutdownDirectManipulationManager();

            if (g_hPtpThread) {
                if (WaitForSingleObject(g_hPtpThread, 600) == WAIT_TIMEOUT && g_dwPtpThreadId) {
                    PostThreadMessageW(g_dwPtpThreadId, WM_QUIT, 0, 0);
                    WaitForSingleObject(g_hPtpThread, 400);
                }
                CloseHandle(g_hPtpThread);
                g_hPtpThread = NULL;
                g_dwPtpThreadId = 0;
            }

            HANDLE workerHandles[3] = {};
            DWORD workerCount = 0;
            if (g_hStatusThread)  workerHandles[workerCount++] = g_hStatusThread;
            if (g_hVdWatchThread) workerHandles[workerCount++] = g_hVdWatchThread;
            if (g_hSpotifyThread) workerHandles[workerCount++] = g_hSpotifyThread;
            if (workerCount > 0) {
                WaitForMultipleObjects(workerCount, workerHandles, TRUE, 2500);
            }
            if (g_hStatusThread) {
                CloseHandle(g_hStatusThread);
                g_hStatusThread = NULL;
            }
            if (g_hVdWatchThread) {
                CloseHandle(g_hVdWatchThread);
                g_hVdWatchThread = NULL;
            }
            if (g_hSpotifyThread) {
                CloseHandle(g_hSpotifyThread);
                g_hSpotifyThread = NULL;
            }
            if (g_hStatusEvent) {
                CloseHandle(g_hStatusEvent);
                g_hStatusEvent = NULL;
            }
            if (g_hVdStopEvent) {
                CloseHandle(g_hVdStopEvent);
                g_hVdStopEvent = NULL;
            }
            UnregisterAudioEndpointCallback();
            if (g_hQsWnd) { DestroyWindow(g_hQsWnd); g_hQsWnd = NULL; }
            if (g_hCalWnd) { DestroyWindow(g_hCalWnd); g_hCalWnd = NULL; }
            g_hBarWnd = NULL;
            PostQuitMessage(0);
            return 0;
        }
    }
    return DefWindowProc(hwnd, msg, wParam, lParam);
}

// ---------------------------------------------------------
// Thread & Windhawk Lifecycle
// ---------------------------------------------------------
DWORD WINAPI BarThread(LPVOID) {
    // Ensure Per-Monitor DPI Awareness V2 on this UI thread so Windows DWM never bitmap-stretches
    // our layered surfaces on fractional-DPI (125%, 150%, 175%, 200%) or multi-monitor setups.
    {
        typedef HANDLE (WINAPI *PFN_SetThreadDpiAwarenessContext)(HANDLE);
        HMODULE hUser32 = GetModuleHandleW(L"user32.dll");
        if (hUser32) {
            auto pSetCtx = (PFN_SetThreadDpiAwarenessContext)GetProcAddress(hUser32, "SetThreadDpiAwarenessContext");
            if (pSetCtx) pSetCtx((HANDLE)(LONG_PTR)-4 /*DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2*/);
        }
    }

    CoInitializeEx(NULL, COINIT_APARTMENTTHREADED);

    // Ensure no ghost bars from earlier Windhawk compiles are lingering
    CleanupGhostBars();

    ULONG_PTR gdiplusToken;
    GdiplusStartupInput gdiplusStartupInput;
    GdiplusStartup(&gdiplusToken, &gdiplusStartupInput, NULL);

    // Hook Shell_TrayWnd in explorer.exe (and keep retrying if Explorer is still booting)
    EnsureTrayCallWndHook();

    WNDCLASSEXW wc = { sizeof(WNDCLASSEXW) };
    wc.lpfnWndProc = BarWndProc;
    wc.hInstance = GetModuleHandle(NULL);
    wc.hCursor = LoadCursor(NULL, IDC_ARROW);
    wc.lpszClassName = L"WindhawkGnomeTopBarV6";
    RegisterClassExW(&wc);

    WNDCLASSEXW qwc = { sizeof(WNDCLASSEXW) };
    qwc.lpfnWndProc = QsWndProc;
    qwc.hInstance = wc.hInstance;
    qwc.hCursor = LoadCursor(NULL, IDC_ARROW);
    qwc.lpszClassName = L"WindhawkGnomeQuickSettings";
    RegisterClassExW(&qwc);
    g_hQsWnd = CreateWindowExW(
        WS_EX_TOPMOST | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE | WS_EX_LAYERED,
        qwc.lpszClassName, L"GNOME Quick Settings",
        WS_POPUP, 0, 0, QS_W, 100,
        NULL, NULL, wc.hInstance, NULL);
    ApplyBackdrop(g_hQsWnd);

    WNDCLASSEXW cwc = { sizeof(WNDCLASSEXW) };
    cwc.lpfnWndProc = CalWndProc;
    cwc.hInstance = wc.hInstance;
    cwc.hCursor = LoadCursor(NULL, IDC_ARROW);
    cwc.lpszClassName = L"WindhawkGnomeCalendarDrawer";
    RegisterClassExW(&cwc);
    g_hCalWnd = CreateWindowExW(
        WS_EX_TOPMOST | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE | WS_EX_LAYERED,
        cwc.lpszClassName, L"GNOME Calendar & Notifications",
        WS_POPUP, 0, 0, CAL_W, CAL_H,
        NULL, NULL, wc.hInstance, NULL);
    ApplyBackdrop(g_hCalWnd);

    // Create & synchronize top bars across primary and secondary monitors
    SyncMonitorBars(wc.hInstance, true);

    if (InterlockedCompareExchange(&g_isShuttingDown, 0, 0) == 0 && g_hBarWnd) {
        {
            POINT initPt = {};
            GetCursorPos(&initPt);
            for (const auto& b : g_bars) {
                if (!b || !b->hwnd) continue;
                POINT cp = initPt;
                ScreenToClient(b->hwnd, &cp);
                float invS = 1.0f / std::max(0.5f, b->scale);
                int lx = (int)floorf((float)cp.x * invS + 0.5f);
                int ly = (int)floorf((float)cp.y * invS + 0.5f);
                if (ly >= 0 && ly < BAR_HEIGHT) {
                    if (lx >= b->actLeft && lx <= b->actRight) { SetBarHoverScrollZone(1); break; }
                    if (lx >= b->statusLeft && lx <= b->statusRight) { SetBarHoverScrollZone(2); break; }
                }
            }
        }

        // Clamp windows only after move/size ends, restore from minimize, or newly shown windows
        g_windowMoveEndHook = SetWinEventHook(EVENT_SYSTEM_MOVESIZEEND,
            EVENT_SYSTEM_MOVESIZEEND, NULL, ClampWindowAboveBar, 0, 0,
            WINEVENT_OUTOFCONTEXT | WINEVENT_SKIPOWNPROCESS);
        g_windowMinEndHook = SetWinEventHook(EVENT_SYSTEM_MINIMIZEEND,
            EVENT_SYSTEM_MINIMIZEEND, NULL, ClampWindowAboveBar, 0, 0,
            WINEVENT_OUTOFCONTEXT | WINEVENT_SKIPOWNPROCESS);
        g_windowShowHook = SetWinEventHook(EVENT_OBJECT_SHOW,
            EVENT_OBJECT_SHOW, NULL, ClampWindowAboveBar, 0, 0,
            WINEVENT_OUTOFCONTEXT | WINEVENT_SKIPOWNPROCESS);

        // Immediate fullscreen & UWP / Minecraft transition detection
        g_fgEventHook = SetWinEventHook(EVENT_SYSTEM_FOREGROUND,
            EVENT_SYSTEM_FOREGROUND, NULL, ForegroundAndLocationEventProc, 0, 0,
            WINEVENT_OUTOFCONTEXT | WINEVENT_SKIPOWNPROCESS);
        g_locEventHook = SetWinEventHook(EVENT_OBJECT_LOCATIONCHANGE,
            EVENT_OBJECT_LOCATIONCHANGE, NULL, ForegroundAndLocationEventProc, 0, 0,
            WINEVENT_OUTOFCONTEXT | WINEVENT_SKIPOWNPROCESS);
        UpdateFullscreenVisibilityAll();

        MSG msg;
        while (GetMessage(&msg, NULL, 0, 0) > 0) {
            TranslateMessage(&msg);
            DispatchMessage(&msg);
        }
    } else {
        if (g_hQsWnd) { DestroyWindow(g_hQsWnd); g_hQsWnd = NULL; }
        if (g_hCalWnd) { DestroyWindow(g_hCalWnd); g_hCalWnd = NULL; }
    }

    SetBarHoverScrollZone(0);
    RemoveTrayCallWndHookSafely();
    if (g_windowMoveEndHook) UnhookWinEvent(g_windowMoveEndHook);
    if (g_windowMinEndHook) UnhookWinEvent(g_windowMinEndHook);
    if (g_windowShowHook) UnhookWinEvent(g_windowShowHook);
    if (g_fgEventHook) UnhookWinEvent(g_fgEventHook);
    if (g_locEventHook) UnhookWinEvent(g_locEventHook);
    g_windowMoveEndHook = g_windowMinEndHook = g_windowShowHook = NULL;
    g_fgEventHook = g_locEventHook = NULL;

    UnregisterClassW(wc.lpszClassName, wc.hInstance);
    UnregisterClassW(qwc.lpszClassName, qwc.hInstance);
    UnregisterClassW(cwc.lpszClassName, cwc.hInstance);
    StopAnimClock();
    CleanupBarThreadGdiPlusResources();
    GdiplusShutdown(gdiplusToken);
    CoUninitialize();
    return 0;
}

BOOL Wh_ModInit() {
    InterlockedExchange(&g_isShuttingDown, 0);
    InterlockedExchange(&g_statusStop, 0);
    InitializeCriticalSection(&g_stateCs);
    g_stateCsInit = true;
    LoadModSettings();
    g_hThread = CreateThread(NULL, 0, BarThread, NULL, 0, &g_dwThreadId);
    return TRUE;
}

void Wh_ModSettingsChanged() {
    LoadModSettings();
    if (g_hBarWnd) PostMessageW(g_hBarWnd, WM_APPLY_MOD_SETTINGS, 0, 0);
}

void Wh_ModUninit() {
    InterlockedExchange(&g_isShuttingDown, 1);
    InterlockedExchange(&g_statusStop, 1);
    SignalAnimClockStop();
    // Unhook Shell_TrayWnd on Explorer's main thread first so no cross-thread callback
    // can enter this DLL while teardown runs.
    RemoveTrayCallWndHookSafely();

    if (g_hStatusEvent) SetEvent(g_hStatusEvent);
    if (g_hVdStopEvent) SetEvent(g_hVdStopEvent);
    StopSpotifyMonitor();
    HWND hBar = g_hBarWnd;
    if (hBar) {
        PostMessageW(hBar, WM_CLOSE, 0, 0);
    } else if (g_dwThreadId) {
        PostThreadMessageW(g_dwThreadId, WM_QUIT, 0, 0);
    }
    DWORD barWait = WAIT_OBJECT_0;
    if (g_hThread) {
        barWait = WaitForSingleObject(g_hThread, 8000);
        CloseHandle(g_hThread);
        g_hThread = NULL;
        g_dwThreadId = 0;
        // Let any detached helper worker threads finish before Windhawk unloads the mod DLL.
        for (int i = 0; i < 120 && InterlockedCompareExchange(&g_workers, 0, 0) > 0; ++i) {
            Sleep(50);
        }
    }
    if (g_stateCsInit && barWait == WAIT_OBJECT_0) {
        EnterCriticalSection(&g_stateCs);
        g_liveTrayItems.clear();
        g_trayItems.clear();
        g_dismissedNotifs.clear();
        g_scrollTargetsSnap.clear();
        g_appAudioSessions.clear();
        CleanupAppSessionIcons();
        LeaveCriticalSection(&g_stateCs);
        DeleteCriticalSection(&g_stateCs);
        g_stateCsInit = false;
    }
}
