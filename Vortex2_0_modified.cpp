#define WIN32_LEAN_AND_MEAN
#define UNICODE
#define _UNICODE
#include <windows.h>
#include <windowsx.h>
#include <mmsystem.h>
#include <dwmapi.h>
#include <commdlg.h>
#include <commctrl.h>
#include <tlhelp32.h>
#include <atomic>
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>
#include <thread>
#include <chrono>

#pragma comment(lib, "user32.lib")
#pragma comment(lib, "gdi32.lib")
#pragma comment(lib, "winmm.lib")
#pragma comment(lib, "dwmapi.lib")
#pragma comment(lib, "comdlg32.lib")
#pragma comment(lib, "comctl32.lib")
#pragma comment(lib, "tlhelp32.lib")

// ============================================================================
//  Cles uniques : chaque cle est generee a part (VortexKeyGen.exe) et verifiee ici
//  par signature HMAC-SHA256. Format : VRTX-XXXX-XXXX-XXXX-XXXX
// ============================================================================
namespace vkc {
static const unsigned char kSecret[32] = { 0xF5, 0xC8, 0xCC, 0x0A, 0x03, 0x66, 0x83, 0xB7, 0x80, 0x2C, 0x76, 0xE4, 0x94, 0x1A, 0xA9, 0x23, 0x7E, 0xA7, 0xB8, 0xE8, 0xBD, 0x47, 0x4C, 0xA2, 0x9C, 0x3F, 0xD2, 0xEF, 0x67, 0x78, 0x1E, 0x48 };

static inline unsigned rotr32(unsigned x, int n) { return (x >> n) | (x << (32 - n)); }

static void sha256(const unsigned char *d, size_t n, unsigned char out[32]) {
    static const unsigned K[64] = {
        0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
        0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
        0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
        0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
        0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
        0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
        0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
        0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2 };
    unsigned h[8] = { 0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19 };
    std::vector<unsigned char> m(d, d + n);
    m.push_back(0x80);
    while (m.size() % 64 != 56) m.push_back(0);
    unsigned long long bits = (unsigned long long)n * 8ULL;
    for (int i = 7; i >= 0; --i) m.push_back((unsigned char)(bits >> (i * 8)));
    for (size_t off = 0; off < m.size(); off += 64) {
        unsigned w[64];
        for (int i = 0; i < 16; ++i)
            w[i] = ((unsigned)m[off + i*4] << 24) | ((unsigned)m[off + i*4 + 1] << 16) |
                   ((unsigned)m[off + i*4 + 2] << 8) | (unsigned)m[off + i*4 + 3];
        for (int i = 16; i < 64; ++i) {
            unsigned s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
            unsigned s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        unsigned a=h[0],b=h[1],c=h[2],dd=h[3],e=h[4],f=h[5],g=h[6],hh=h[7];
        for (int i = 0; i < 64; ++i) {
            unsigned S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
            unsigned ch = (e & f) ^ (~e & g);
            unsigned t1 = hh + S1 + ch + K[i] + w[i];
            unsigned S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
            unsigned mj = (a & b) ^ (a & c) ^ (b & c);
            unsigned t2 = S0 + mj;
            hh = g; g = f; f = e; e = dd + t1; dd = c; c = b; b = a; a = t1 + t2;
        }
        h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=dd; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hh;
    }
    for (int i = 0; i < 8; ++i) {
        out[i*4] = (unsigned char)(h[i] >> 24); out[i*4+1] = (unsigned char)(h[i] >> 16);
        out[i*4+2] = (unsigned char)(h[i] >> 8); out[i*4+3] = (unsigned char)h[i];
    }
}

static void hmac(const unsigned char *msg, size_t n, unsigned char out[32]) {
    unsigned char ipad[64], opad[64];
    for (int i = 0; i < 64; ++i) {
        unsigned char k = i < 32 ? kSecret[i] : 0;
        ipad[i] = k ^ 0x36; opad[i] = k ^ 0x5c;
    }
    std::vector<unsigned char> in(ipad, ipad + 64);
    in.insert(in.end(), msg, msg + n);
    unsigned char inner[32];
    sha256(in.data(), in.size(), inner);
    std::vector<unsigned char> o(opad, opad + 64);
    o.insert(o.end(), inner, inner + 32);
    sha256(o.data(), o.size(), out);
}

static const char kAlpha[] = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789";
static const char kTier[4] = { 'H', '3', 'Q', 'X' };
static const int  kTierSec[4] = { 24 * 3600, 7 * 24 * 3600, 30 * 24 * 3600, 0 };

static void mac10(const char *body6, char out[11]) {
    std::string m = std::string("VRTX-KEY|") + std::string(body6, 6);
    unsigned char dg[32];
    hmac((const unsigned char *)m.data(), m.size(), dg);
    unsigned long long acc = 0;
    for (int i = 0; i < 7; ++i) acc = (acc << 8) | dg[i];
    for (int k = 0; k < 10; ++k) out[k] = kAlpha[(acc >> (51 - 5 * k)) & 31];
    out[10] = 0;
}

static int check_body(const char *body16) {
    if (strlen(body16) != 16) return -1;
    int tier = -1;
    for (int i = 0; i < 4; ++i) if (body16[0] == kTier[i]) tier = i;
    if (tier < 0) return -1;
    char mac[11];
    mac10(body16, mac);
    unsigned diff = 0;
    for (int i = 0; i < 10; ++i) diff |= (unsigned)(mac[i] ^ body16[6 + i]);
    return diff == 0 ? tier : -1;
}

static void sig16(const char *msg, char out[17]) {
    std::string m = std::string("VRTX-LIC|") + msg;
    unsigned char dg[32];
    hmac((const unsigned char *)m.data(), m.size(), dg);
    for (int i = 0; i < 8; ++i) sprintf(out + i * 2, "%02X", dg[i]);
    out[16] = 0;
}
} // namespace vkc

// ============================================================================
//  BYPASS SOFT LIMIT — Roblox UserInputService
//  Reset compteur en memoire + NOP check + jitter souris + reset focus
// ============================================================================
static const std::vector<uint8_t> RBX_RATE_PATTERN = {
    0x83, 0xB8, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC,
    0x7F, 0xCC,
    0xC3
};

struct RbxBypass {
    HANDLE   proc        = nullptr;
    uintptr_t check_addr = 0;
    uintptr_t counter    = 0;
    DWORD     pid        = 0;
    std::atomic<bool> active{ false };
    std::thread reset_thread;
};

static RbxBypass g_rbx;

static DWORD rbx_find_pid() {
    HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);
    if (snap == INVALID_HANDLE_VALUE) return 0;
    PROCESSENTRY32W pe{ sizeof(pe) };
    DWORD pid = 0;
    if (Process32FirstW(snap, &pe)) {
        do {
            if (_wcsicmp(pe.szExeFile, L"RobloxPlayerBeta.exe") == 0) { pid = pe.th32ProcessID; break; }
        } while (Process32NextW(snap, &pe));
    }
    CloseHandle(snap);
    return pid;
}

static uintptr_t rbx_module_base(DWORD pid, const wchar_t* name, size_t* size_out) {
    HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPMODULE | TH32CS_SNAPMODULE32, pid);
    if (snap == INVALID_HANDLE_VALUE) return 0;
    MODULEENTRY32W me{ sizeof(me) };
    uintptr_t base = 0;
    if (Module32FirstW(snap, &me)) {
        do {
            if (_wcsicmp(me.szModule, name) == 0) {
                base = reinterpret_cast<uintptr_t>(me.modBaseAddr);
                if (size_out) *size_out = me.modBaseSize;
                break;
            }
        } while (Module32NextW(snap, &me));
    }
    CloseHandle(snap);
    return base;
}

static uintptr_t rbx_scan(HANDLE proc, uintptr_t base, size_t size,
                          const std::vector<uint8_t>& pat) {
    std::vector<uint8_t> buf(size);
    SIZE_T got = 0;
    if (!ReadProcessMemory(proc, reinterpret_cast<LPCVOID>(base),
                           buf.data(), size, &got)) return 0;
    for (size_t i = 0; i + pat.size() <= got; ++i) {
        bool ok = true;
        for (size_t j = 0; j < pat.size(); ++j) {
            if (pat[j] != 0xCC && buf[i + j] != pat[j]) { ok = false; break; }
        }
        if (ok) return base + i;
    }
    return 0;
}

static bool rbx_write(HANDLE proc, uintptr_t addr, const void* data, size_t len) {
    DWORD old = 0;
    if (!VirtualProtectEx(proc, reinterpret_cast<LPVOID>(addr), len,
                          PAGE_EXECUTE_READWRITE, &old)) return false;
    bool ok = WriteProcessMemory(proc, reinterpret_cast<LPVOID>(addr),
                                 data, len, nullptr) != 0;
    VirtualProtectEx(proc, reinterpret_cast<LPVOID>(addr), len, old, &old);
    FlushInstructionCache(proc, reinterpret_cast<LPCVOID>(addr), len);
    return ok;
}

static void rbx_counter_reset_loop(RbxBypass* ctx) {
    int32_t zero = 0;
    DWORD old = 0;
    VirtualProtectEx(ctx->proc, reinterpret_cast<LPVOID>(ctx->counter),
                     4, PAGE_READWRITE, &old);
    while (ctx->active.load(std::memory_order_relaxed)) {
        WriteProcessMemory(ctx->proc, reinterpret_cast<LPVOID>(ctx->counter),
                           &zero, 4, nullptr);
        std::this_thread::sleep_for(std::chrono::milliseconds(5));
    }
}

static bool rbx_bypass_start() {
    if (g_rbx.active.load()) return true;

    DWORD pid = rbx_find_pid();
    if (!pid) return false;

    HANDLE proc = OpenProcess(
        PROCESS_VM_READ | PROCESS_VM_WRITE | PROCESS_VM_OPERATION,
        FALSE, pid);
    if (!proc) return false;

    size_t mod_size = 0;
    uintptr_t base = rbx_module_base(pid, L"RobloxPlayerBeta.exe", &mod_size);
    if (!base) { CloseHandle(proc); return false; }

    uintptr_t check = rbx_scan(proc, base, mod_size, RBX_RATE_PATTERN);
    if (!check) { CloseHandle(proc); return false; }

    g_rbx.proc        = proc;
    g_rbx.pid         = pid;
    g_rbx.check_addr  = check;
    g_rbx.counter     = check + 2;
    g_rbx.active.store(true);

    uint8_t nop[2] = { 0x90, 0x90 };
    rbx_write(proc, check + 7, nop, 2);

    g_rbx.reset_thread = std::thread(rbx_counter_reset_loop, &g_rbx);
    return true;
}

static void rbx_bypass_stop() {
    if (!g_rbx.active.exchange(false)) return;
    if (g_rbx.reset_thread.joinable()) g_rbx.reset_thread.join();
    if (g_rbx.proc) { CloseHandle(g_rbx.proc); g_rbx.proc = nullptr; }
}

static void rbx_reset_focus() {
    HWND victim = FindWindowW(L"Notepad", nullptr);
    if (!victim) victim = GetShellWindow();
    if (!victim) return;

    HWND roblox = nullptr;
    EnumWindows([](HWND h, LPARAM lp) -> BOOL {
        wchar_t t[256];
        GetWindowTextW(h, t, 256);
        if (wcsstr(t, L"Roblox")) { *reinterpret_cast<HWND*>(lp) = h; return FALSE; }
        return TRUE;
    }, reinterpret_cast<LPARAM>(&roblox));
    if (!roblox) return;

    SetForegroundWindow(victim);
    std::this_thread::sleep_for(std::chrono::milliseconds(15));
    SetForegroundWindow(roblox);
}

// ============================================================================
//  Suite du fichier original (inchange)
// ============================================================================
static const wchar_t *kClassName = L"WaveMacroV3Wnd";
static const int kWinW = 760;
static const int kWinH = 500;
static const int kMinKps = 1;
static const int kMaxKps = 5000;
static const int kBurstChunk = 25;
static const int kMaxTotalCps = 3000;
static const int kMaxBurst = 100;
static const double kMaxBurstHz = 100.0;

enum ActMode { MODE_HOLD = 0, MODE_TOGGLE = 1 };
enum TabId { TAB_CORE = 0, TAB_BINDS = 1, TAB_POWER = 2, TAB_PROFILES = 3, TAB_RATE = 4 };

struct AccessKey {
    const wchar_t *code;
    int durationSec;
};

static const bool kAcceptLegacyKeys = true;
static const AccessKey kKeys[] = {
    { L"WAVE-24H-TURQ-E2K8", 24 * 3600 },
    { L"WAVE-7D-TURQ-A4F2",  7 * 24 * 3600 },
    { L"WAVE-30D-TURQ-C91B", 30 * 24 * 3600 },
    { L"WAVE-LIFE-TURQ-9X3Q", 0 },
};
static const int kKeyCount = 4;
static const __int64 kLifetimeExpire = 4102444800LL;

static HWND g_hwnd = nullptr;
static HWND g_editKps = nullptr;
static HWND g_editKey = nullptr;
static const double kMaxKeyHz = 200.0;
static HFONT g_font = nullptr;
static HFONT g_fontSm = nullptr;
static HFONT g_fontMd = nullptr;
static HFONT g_fontBig = nullptr;
static HFONT g_fontTab = nullptr;
static HFONT g_fontTitle = nullptr;
static HBRUSH g_brEdit = nullptr;

static std::atomic<bool> g_running{true};
static std::atomic<bool> g_unlocked{false};
static std::atomic<bool> g_macroOn{false};
static std::atomic<int>  g_mode{MODE_TOGGLE};
static std::atomic<int>  g_targetKps{12};
static std::atomic<int>  g_bindVk{'C'};
static std::atomic<int>  g_boostVk{VK_SHIFT};
static std::atomic<bool> g_burstOn{false};
static std::atomic<int>  g_burst{8};
static std::atomic<int>  g_panicVk{VK_F8};
static std::atomic<int>  g_hideVk{VK_INSERT};
static std::atomic<bool> g_topmost{false};
static std::atomic<bool> g_sound{false};
static std::atomic<bool> g_efKeys{true};
static std::atomic<bool> g_cpsMode{false};
static const ULONG_PTR kInjectTag = 0x56525458;
static std::atomic<int>  g_lang{0};
#define TR(fr, en) (g_lang.load(std::memory_order_relaxed) == 1 ? (en) : (fr))
static const int kExtraSlots = 4;
static std::atomic<int>  g_extraVk[kExtraSlots]   = { {'E'}, {'F'}, {0}, {0} };
static std::atomic<int>  g_extraScan[kExtraSlots] = { {0}, {0}, {0}, {0} };
static std::atomic<int>  g_waitingSlot{-1};
#define WM_VORTEX_TOGGLE_HIDE (WM_APP + 7)
#ifndef MAPVK_VK_TO_VSC_EX
#define MAPVK_VK_TO_VSC_EX 4
#endif
static std::atomic<long long> g_totalClicks{0};
static std::atomic<int>  g_bestKps{0};
static std::atomic<int>  g_activeSec{0};
static std::atomic<bool> g_waitingBind{false};
static std::atomic<bool> g_waitingBoost{false};
static std::atomic<bool> g_boostOn{false};
static std::atomic<bool> g_lifetime{false};
static std::atomic<int>  g_actualKps{0};
static std::atomic<bool> g_bypassOk{false};

static int g_tab = TAB_CORE;
static bool g_sliderDrag = false;
static bool g_burstDrag = false;
static RECT rcBurstSlider;
static bool g_hoverMin = false;
static bool g_hoverClose = false;
static bool g_hoverConnect = false;
static __int64 g_expireAt = 0;
static int g_keyDays = 0;
static wchar_t g_loginMsg[96] = L"Entre ta cle d'acces pour continuer";

static wchar_t g_logs[8][96];
static int g_logCount = 0;

static RECT rcMinBtn, rcCloseBtn, rcReset, rcHold, rcToggle, rcBindBtn;
static RECT rcSlider, rcTab[5], rcCard[4], rcConnect, rcBoostBtn, rcBoostBind, rcChangeKey;
static RECT rcTheme[8], rcBg[6], rcPickAccent, rcPickBg;
static RECT rcTop, rcSound, rcProf[3], rcEfBtn, rcSlot[kExtraSlots], rcBurstToggle, rcLang, rcLangLogin;

static const int kThemeCount = 8;
static const int kBgCount = 6;
static int g_theme = 0;
static int g_bgId = 0;

static COLORREF C_BG     = RGB(8, 12, 16);
static COLORREF C_PANEL  = RGB(14, 22, 28);
static COLORREF C_CARD   = RGB(16, 26, 34);
static COLORREF C_LINE   = RGB(28, 52, 58);
static COLORREF C_TEXT   = RGB(230, 248, 246);
static COLORREF C_MUTED  = RGB(110, 150, 148);
static COLORREF C_DARK   = RGB(10, 40, 42);
static COLORREF C_ACCENT = RGB(40, 220, 210);
static COLORREF C_GREEN  = RGB(40, 220, 210);
static COLORREF C_RED    = RGB(220, 80, 90);
static COLORREF C_IDLE   = RGB(90, 120, 120);

static COLORREF g_customColors[16] = {};

static const wchar_t *kThemeNames[8] = {
    L"Turquoise", L"Vert", L"Violet", L"Bleu",
    L"Rouge", L"Or", L"Blanc", L"Rose pastel"
};
static const COLORREF kThemeAccent[8] = {
    RGB(40, 220, 210), RGB(80, 220, 120), RGB(180, 120, 255), RGB(70, 150, 255),
    RGB(255, 90, 100), RGB(240, 190, 70), RGB(230, 235, 240), RGB(255, 198, 214)
};
static const COLORREF kBgPresets[6] = {
    RGB(8, 12, 16), RGB(18, 18, 22), RGB(8, 16, 32),
    RGB(28, 16, 18), RGB(236, 232, 226), RGB(248, 248, 250)
};

static int clampi(int v) { return v < 0 ? 0 : (v > 255 ? 255 : v); }
static int lum(COLORREF c) {
    return (GetRValue(c) * 299 + GetGValue(c) * 587 + GetBValue(c) * 114) / 1000;
}
static COLORREF on_accent() {
    return lum(C_ACCENT) > 150 ? RGB(12, 14, 16) : RGB(245, 248, 250);
}

static void refresh_brushes() {
    if (g_brEdit) DeleteObject(g_brEdit);
    g_brEdit = CreateSolidBrush(C_PANEL);
    if (g_hwnd) InvalidateRect(g_hwnd, nullptr, FALSE);
}

static void apply_background(COLORREF bg) {
    C_BG = bg;
    int r = GetRValue(bg), g = GetGValue(bg), b = GetBValue(bg);
    if (lum(bg) < 140) {
        C_PANEL = RGB(clampi(r + 10), clampi(g + 12), clampi(b + 14));
        C_CARD  = RGB(clampi(r + 18), clampi(g + 20), clampi(b + 22));
        C_LINE  = RGB(clampi(r + 32), clampi(g + 40), clampi(b + 44));
        C_TEXT  = RGB(232, 244, 246);
        C_MUTED = RGB(120, 148, 150);
        C_IDLE  = RGB(96, 118, 120);
    } else {
        C_PANEL = RGB(255, 255, 255);
        C_CARD  = RGB(248, 248, 250);
        C_LINE  = RGB(clampi(r - 36), clampi(g - 36), clampi(b - 36));
        C_TEXT  = RGB(28, 30, 34);
        C_MUTED = RGB(108, 112, 118);
        C_IDLE  = RGB(140, 140, 144);
    }
    C_RED = RGB(220, 80, 90);
    refresh_brushes();
}

static void apply_accent(COLORREF ac) {
    C_ACCENT = ac;
    C_GREEN = ac;
    g_theme = -1;
    for (int i = 0; i < kThemeCount; ++i) if (kThemeAccent[i] == ac) g_theme = i;
    refresh_brushes();
}

static void apply_theme(int id) {
    if (id < 0 || id >= kThemeCount) id = 0;
    g_theme = id;
    apply_accent(kThemeAccent[id]);
}

static bool pick_color(COLORREF *out) {
    CHOOSECOLORW cc = {};
    cc.lStructSize = sizeof(cc);
    cc.hwndOwner = g_hwnd;
    cc.lpCustColors = g_customColors;
    cc.rgbResult = *out;
    cc.Flags = CC_FULLOPEN | CC_RGBINIT;
    if (!ChooseColorW(&cc)) return false;
    *out = cc.rgbResult;
    return true;
}

static void ini_path(wchar_t *path) {
    GetModuleFileNameW(nullptr, path, MAX_PATH);
    wchar_t *slash = wcsrchr(path, L'\\');
    if (slash) wcscpy(slash + 1, L"wave_macro.ini");
    else wcscpy(path, L"wave_macro.ini");
}

static CRITICAL_SECTION g_logCs;
static void log_line(const wchar_t *msg) {
    EnterCriticalSection(&g_logCs);
    SYSTEMTIME st;
    GetLocalTime(&st);
    wchar_t line[96];
    swprintf(line, 96, L"[%02d:%02d:%02d] %s", st.wHour, st.wMinute, st.wSecond, msg);
    if (g_logCount < 8) {
        wcscpy(g_logs[g_logCount++], line);
    } else {
        for (int i = 0; i < 7; ++i) wcscpy(g_logs[i], g_logs[i + 1]);
        wcscpy(g_logs[7], line);
    }
    LeaveCriticalSection(&g_logCs);
    if (g_hwnd) InvalidateRect(g_hwnd, nullptr, FALSE);
}

static DWORD g_waitSince = 0;
static const wchar_t *vk_name(int vk);
static bool g_down[256] = {};
static HHOOK g_kbHook = nullptr;
static HHOOK g_msHook = nullptr;
static HANDLE g_wake = nullptr;
static std::atomic<int> g_toggleEdge{0};

static void accept_captured(int vk) {
    if (vk == VK_LBUTTON) return;
    if (g_waitingBoost.load()) {
        g_boostVk.store(vk);
        g_waitingBoost.store(false);
        wchar_t msg[48];
        swprintf(msg, 48, L"BURST key -> %s", vk_name(vk));
        log_line(msg);
    } else if (g_waitingBind.load()) {
        g_bindVk.store(vk);
        g_waitingBind.store(false);
        wchar_t msg[48];
        swprintf(msg, 48, L"BIND -> %s", vk_name(vk));
        log_line(msg);
    }
}

static void set_extra_slot(int i, int vk) {
    if (i < 0 || i >= kExtraSlots) return;
    int sc = 0;
    if (vk > 0 && vk < 256 && vk != VK_LBUTTON) sc = (int)MapVirtualKeyW((UINT)vk, MAPVK_VK_TO_VSC_EX);
    g_extraScan[i].store(sc);
    g_extraVk[i].store(sc ? vk : 0);
}

static const wchar_t *vk_name(int vk) {
    switch (vk) {
        case VK_LBUTTON:   return TR(L"Clic gauche", L"Left click");
        case VK_RBUTTON:   return TR(L"Clic droit", L"Right click");
        case VK_MBUTTON:   return TR(L"Molette", L"Wheel");
        case VK_XBUTTON1:  return TR(L"Souris X1", L"Mouse X1");
        case VK_XBUTTON2:  return TR(L"Souris X2", L"Mouse X2");
        case VK_SPACE:     return L"SPACE";
        case VK_SHIFT: case VK_LSHIFT: case VK_RSHIFT: return L"SHIFT";
        case VK_CONTROL: case VK_LCONTROL: case VK_RCONTROL: return L"CTRL";
        case VK_MENU: case VK_LMENU: case VK_RMENU: return L"ALT";
        case VK_RETURN:    return L"ENTER";
        case VK_CAPITAL:   return L"CAPS";
        case VK_BACK:      return L"BKSP";
        case VK_TAB:       return L"TAB";
        case VK_ESCAPE:    return L"ESC";
        case VK_INSERT:    return L"INS";
        case VK_DELETE:    return L"DEL";
        case VK_HOME:      return L"HOME";
        case VK_END:       return L"END";
        case VK_PRIOR:     return L"PGUP";
        case VK_NEXT:      return L"PGDN";
        case VK_LEFT:      return L"LEFT";
        case VK_RIGHT:     return L"RIGHT";
        case VK_UP:        return L"UP";
        case VK_DOWN:      return L"DOWN";
        case VK_F1: return L"F1"; case VK_F2: return L"F2";
        case VK_F3: return L"F3"; case VK_F4: return L"F4";
        case VK_F5: return L"F5"; case VK_F6: return L"F6";
        case VK_F7: return L"F7"; case VK_F8: return L"F8";
        case VK_F9: return L"F9"; case VK_F10: return L"F10";
        case VK_F11: return L"F11"; case VK_F12: return L"F12";
        default: break;
    }
    static wchar_t buf[16];
    if ((vk >= '0' && vk <= '9') || (vk >= 'A' && vk <= 'Z')) {
        buf[0] = (wchar_t)vk; buf[1] = 0; return buf;
    }
    swprintf(buf, 16, L"0x%02X", vk);
    return buf;
}

static void send_left_clicks(int n) {
    if (n < 1) n = 1;
    if (n > 16) n = 16;
    INPUT in[32];
    ZeroMemory(in, sizeof(in));
    for (int i = 0; i < n; ++i) {
        in[i * 2].type = INPUT_MOUSE;
        in[i * 2].mi.dwFlags = MOUSEEVENTF_LEFTDOWN;
        in[i * 2 + 1].type = INPUT_MOUSE;
        in[i * 2 + 1].mi.dwFlags = MOUSEEVENTF_LEFTUP;
    }
    SendInput((UINT)(n * 2), in, sizeof(INPUT));
}

static void precise_wait_ms(double ms) {
    if (ms <= 0.0) return;
    LARGE_INTEGER freq, start, now;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&start);
    const double ticks = ms * (double)freq.QuadPart / 1000.0;
    if (ms > 1.6) Sleep((DWORD)(ms - 1.05));
    do {
        QueryPerformanceCounter(&now);
    } while ((double)(now.QuadPart - start.QuadPart) < ticks);
}

static bool vk_held(int vk) {
    if (vk <= 0 || vk > 255) return false;
    if (vk == VK_SHIFT) return g_down[VK_LSHIFT] || g_down[VK_RSHIFT] || g_down[VK_SHIFT] || (GetAsyncKeyState(VK_SHIFT) & 0x8000);
    if (vk == VK_CONTROL) return g_down[VK_LCONTROL] || g_down[VK_RCONTROL] || g_down[VK_CONTROL] || (GetAsyncKeyState(VK_CONTROL) & 0x8000);
    if (vk == VK_MENU) return g_down[VK_LMENU] || g_down[VK_RMENU] || g_down[VK_MENU] || (GetAsyncKeyState(VK_MENU) & 0x8000);
    if (g_down[vk]) return true;
    return (GetAsyncKeyState(vk) & 0x8000) != 0;
}

static bool is_bind_vk(int vk) {
    int bind = g_bindVk.load();
    if (vk == bind) return true;
    if (bind == VK_SHIFT && (vk == VK_LSHIFT || vk == VK_RSHIFT)) return true;
    if (bind == VK_CONTROL && (vk == VK_LCONTROL || vk == VK_RCONTROL)) return true;
    if (bind == VK_MENU && (vk == VK_LMENU || vk == VK_RMENU)) return true;
    return false;
}

static void mark_vk(int vk, bool down) {
    if (vk <= 0 || vk > 255 || vk == VK_LBUTTON) return;
    bool was = g_down[vk];
    g_down[vk] = down;
    if (g_wake) SetEvent(g_wake);
    if (!down || was) return;
    {
        int ws = g_waitingSlot.load();
        if (ws >= 0 && GetTickCount() - g_waitSince > 160) {
            g_waitingSlot.store(-1);
            wchar_t msg[64];
            if (vk == VK_ESCAPE) {
                set_extra_slot(ws, 0);
                swprintf(msg, 64, TR(L"Touche %d videe", L"Key %d cleared"), ws + 1);
            } else {
                set_extra_slot(ws, vk);
                int nv = g_extraVk[ws].load();
                if (nv) swprintf(msg, 64, TR(L"Touche %d -> %s", L"Key %d -> %s"), ws + 1, vk_name(nv));
                else    swprintf(msg, 64, TR(L"Touche %d non supportee", L"Key %d not supported"), ws + 1);
            }
            log_line(msg);
            if (g_hwnd) InvalidateRect(g_hwnd, nullptr, FALSE);
            return;
        }
    }
    if (vk == g_panicVk.load()) {
        g_macroOn.store(false);
        g_boostOn.store(false);
        log_line(TR(L"PANIC : tout coupe", L"PANIC: all stopped"));
        if (g_hwnd) InvalidateRect(g_hwnd, nullptr, FALSE);
        return;
    }
    if (vk == g_hideVk.load() && g_hwnd && g_unlocked.load()) {
        PostMessageW(g_hwnd, WM_VORTEX_TOGGLE_HIDE, 0, 0);
        return;
    }
    if ((g_waitingBind.load() || g_waitingBoost.load()) && GetTickCount() - g_waitSince > 160) {
        accept_captured(vk);
        return;
    }
    if (g_unlocked.load() && !g_waitingBind.load() && !g_waitingBoost.load() && is_bind_vk(vk)
        && g_mode.load() == MODE_TOGGLE) {
        g_toggleEdge.store(1);
    }
}

static LRESULT CALLBACK LowKb(int n, WPARAM w, LPARAM l) {
    if (n == HC_ACTION) {
        auto *k = (KBDLLHOOKSTRUCT *)l;
        if (k->dwExtraInfo == kInjectTag) return CallNextHookEx(g_kbHook, n, w, l);
        int vk = (int)k->vkCode;
        bool down = (w == WM_KEYDOWN || w == WM_SYSKEYDOWN);
        bool up = (w == WM_KEYUP || w == WM_SYSKEYUP);
        if (down) mark_vk(vk, true);
        else if (up) mark_vk(vk, false);
        if (g_unlocked.load() && !g_waitingBind.load() && !g_waitingBoost.load() && g_waitingSlot.load() < 0
            && (is_bind_vk(vk) || vk == g_panicVk.load() || vk == g_hideVk.load()))
            return 1;
    }
    return CallNextHookEx(g_kbHook, n, w, l);
}

static LRESULT CALLBACK LowMs(int n, WPARAM w, LPARAM l) {
    if (n == HC_ACTION) {
        auto *m = (MSLLHOOKSTRUCT *)l;
        int vk = 0;
        bool down = false;
        switch (w) {
            case WM_RBUTTONDOWN: vk = VK_RBUTTON; down = true; break;
            case WM_RBUTTONUP: vk = VK_RBUTTON; break;
            case WM_MBUTTONDOWN: vk = VK_MBUTTON; down = true; break;
            case WM_MBUTTONUP: vk = VK_MBUTTON; break;
            case WM_XBUTTONDOWN:
            case WM_XBUTTONUP:
                vk = (HIWORD(m->mouseData) == XBUTTON1) ? VK_XBUTTON1 : VK_XBUTTON2;
                down = (w == WM_XBUTTONDOWN);
                break;
            default: break;
        }
        if (vk) mark_vk(vk, down);
    }
    return CallNextHookEx(g_msHook, n, w, l);
}

static bool bind_down() {
    return vk_held(g_bindVk.load());
}

static void normalize_key(const wchar_t *in, wchar_t *out, int outN) {
    int j = 0;
    for (int i = 0; in[i] && j < outN - 1; ++i) {
        wchar_t c = in[i];
        if (c == L'-' || c == L' ' || c == L'_') continue;
        if (c >= L'a' && c <= L'z') c = (wchar_t)(c - L'a' + L'A');
        out[j++] = c;
    }
    out[j] = 0;
}

static unsigned key_hash(const wchar_t *s) {
    unsigned h = 2166136261u;
    for (; *s; ++s) {
        h ^= (unsigned)*s;
        h *= 16777619u;
    }
    return h;
}

static void to_narrow(const wchar_t *w, char *out, int n) {
    int j = 0;
    for (; w[j] && j < n - 1; ++j) out[j] = (w[j] < 128) ? (char)w[j] : '?';
    out[j] = 0;
}

static bool check_key(const wchar_t *typed, wchar_t *normOut, int *durOut) {
    wchar_t a[64];
    normalize_key(typed, a, 64);
    if (!a[0]) return false;
    wcscpy(normOut, a);
    if (kAcceptLegacyKeys) {
        for (int i = 0; i < kKeyCount; ++i) {
            wchar_t b[64];
            normalize_key(kKeys[i].code, b, 64);
            if (wcscmp(a, b) == 0) { *durOut = kKeys[i].durationSec; return true; }
        }
    }
    char nar[64];
    to_narrow(a, nar, 64);
    if (strlen(nar) != 20 || strncmp(nar, "VRTX", 4) != 0) return false;
    int tier = vkc::check_body(nar + 4);
    if (tier < 0) return false;
    *durOut = vkc::kTierSec[tier];
    return true;
}

static void lic_sig(const wchar_t *h, __int64 a, __int64 e, int d, char out[17]) {
    char hn[40];
    to_narrow(h, hn, 40);
    char msg[160];
    snprintf(msg, sizeof msg, "%s|%lld|%lld|%d", hn, (long long)a, (long long)e, d);
    vkc::sig16(msg, out);
}

static void lic_write(const wchar_t *hashBuf, __int64 a, __int64 e, int d, const wchar_t *path) {
    wchar_t ab[32], eb[32], db[16], sb[24];
    swprintf(ab, 32, L"%lld", (long long)a);
    swprintf(eb, 32, L"%lld", (long long)e);
    swprintf(db, 16, L"%d", d);
    char sg[17];
    lic_sig(hashBuf, a, e, d, sg);
    for (int i = 0; i < 17; ++i) sb[i] = (wchar_t)sg[i];
    WritePrivateProfileStringW(L"lic", L"h", hashBuf, path);
    WritePrivateProfileStringW(L"lic", L"a", ab, path);
    WritePrivateProfileStringW(L"lic", L"e", eb, path);
    WritePrivateProfileStringW(L"lic", L"d", db, path);
    WritePrivateProfileStringW(L"lic", L"s", sb, path);
}

static bool lic_read(wchar_t *hashBuf, __int64 *a, __int64 *e, int *d, const wchar_t *path) {
    wchar_t ab[32] = {}, eb[32] = {}, db[16] = {}, sb[40] = {};
    hashBuf[0] = 0;
    GetPrivateProfileStringW(L"lic", L"h", L"", hashBuf, 32, path);
    GetPrivateProfileStringW(L"lic", L"a", L"", ab, 32, path);
    GetPrivateProfileStringW(L"lic", L"e", L"", eb, 32, path);
    GetPrivateProfileStringW(L"lic", L"d", L"", db, 16, path);
    GetPrivateProfileStringW(L"lic", L"s", L"", sb, 40, path);
    if (!hashBuf[0] || !eb[0] || !db[0] || !sb[0]) return false;
    *a = _wtoi64(ab);
    *e = _wtoi64(eb);
    *d = _wtoi(db);
    char want[17], got[40];
    lic_sig(hashBuf, *a, *e, *d, want);
    to_narrow(sb, got, 40);
    return strcmp(want, got) == 0;
}

static __int64 now_unix() {
    FILETIME ft;
    GetSystemTimeAsFileTime(&ft);
    ULARGE_INTEGER u;
    u.LowPart = ft.dwLowDateTime;
    u.HighPart = ft.dwHighDateTime;
    return (__int64)((u.QuadPart - 116444736000000000ULL) / 10000000ULL);
}

static bool is_lifetime() {
    return g_expireAt >= kLifetimeExpire - 100000;
}

static int seconds_left() {
    if (!g_unlocked.load() || g_expireAt <= 0) return 0;
    if (is_lifetime()) return 0x7fffffff;
    __int64 n = now_unix();
    if (n >= g_expireAt) return 0;
    __int64 d = g_expireAt - n;
    if (d > 0x7fffffff) return 0x7fffffff;
    return (int)d;
}

static void format_left(wchar_t *buf, int n) {
    if (is_lifetime()) { swprintf(buf, n, L"LIFETIME"); return; }
    int s = seconds_left();
    if (s <= 0) { swprintf(buf, n, TR(L"EXPIRE", L"EXPIRED")); return; }
    int d = s / 86400;
    int h = (s % 86400) / 3600;
    int m = (s % 3600) / 60;
    if (d > 0) swprintf(buf, n, TR(L"%dj %02dh", L"%dd %02dh"), d, h);
    else if (h > 0) swprintf(buf, n, L"%dh %02dmin", h, m);
    else swprintf(buf, n, L"%d min", m);
}

static void apply_unlock(const AccessKey *k, __int64 expireAt, bool first) {
    g_unlocked.store(true);
    g_lifetime.store(k->durationSec == 0 || expireAt >= kLifetimeExpire - 100000);
    g_expireAt = expireAt;
    g_keyDays = k->durationSec / 86400;
    if (g_editKey) ShowWindow(g_editKey, SW_HIDE);
    if (g_editKps) ShowWindow(g_editKps, SW_SHOW);
    if (g_lifetime.load()) {
        if (g_theme >= 0 && g_theme < kThemeCount) apply_theme(g_theme);
        else apply_accent(C_ACCENT);
    } else {
        apply_background(kBgPresets[0]);
        apply_theme(0);
    }
    if (first) {
        wchar_t msg[64];
        if (k->durationSec == 0)
            swprintf(msg, 64, TR(L"Cle lifetime activee", L"Lifetime key activated"));
        else if (k->durationSec >= 86400)
            swprintf(msg, 64, TR(L"Cle activee (%d jours)", L"Key activated (%d days)"), k->durationSec / 86400);
        else
            swprintf(msg, 64, TR(L"Cle activee (%d heures)", L"Key activated (%d hours)"), k->durationSec / 3600);
        log_line(msg);
        log_line(TR(L"Clic gauche uniquement", L"Left click only"));
        log_line(TR(L"Regle la cadence puis utilise ton bind", L"Set your rate then use your bind"));
    }
    if (g_hwnd) InvalidateRect(g_hwnd, nullptr, FALSE);
}

static void lock_session(const wchar_t *reason) {
    g_unlocked.store(false);
    g_macroOn.store(false);
    g_boostOn.store(false);
    g_lifetime.store(false);
    g_expireAt = 0;
    wcscpy(g_loginMsg, reason);
    if (g_editKps) ShowWindow(g_editKps, SW_HIDE);
    if (g_editKey) ShowWindow(g_editKey, SW_SHOW);
    if (g_hwnd) InvalidateRect(g_hwnd, nullptr, FALSE);
}

static void try_connect() {
    wchar_t typed[64] = {};
    if (g_editKey) GetWindowTextW(g_editKey, typed, 64);
    wchar_t norm[64];
    int dur = 0;
    if (!check_key(typed, norm, &dur)) {
        wcscpy(g_loginMsg, TR(L"Cle invalide", L"Invalid key"));
        if (g_hwnd) InvalidateRect(g_hwnd, nullptr, FALSE);
        return;
    }
    wchar_t path[MAX_PATH];
    ini_path(path);
    wchar_t hashBuf[32];
    swprintf(hashBuf, 32, L"%08X", key_hash(norm));

    __int64 start = now_unix();
    wchar_t oldH[32] = {};
    __int64 oa = 0, oe = 0;
    int od = 0;
    if (lic_read(oldH, &oa, &oe, &od, path) && wcscmp(oldH, hashBuf) == 0 && oa > 100000) start = oa;
    __int64 exp = (dur == 0) ? kLifetimeExpire : (start + dur);
    if (dur != 0 && now_unix() >= exp) {
        wcscpy(g_loginMsg, TR(L"Cette cle a expire", L"This key has expired"));
        if (g_hwnd) InvalidateRect(g_hwnd, nullptr, FALSE);
        return;
    }
    lic_write(hashBuf, start, exp, dur, path);
    static AccessKey ak;
    ak.code = nullptr;
    ak.durationSec = dur;
    apply_unlock(&ak, exp, true);
}

static bool resume_license() {
    wchar_t path[MAX_PATH];
    ini_path(path);
    wchar_t h[32] = {};
    __int64 a = 0, e = 0;
    int d = 0;
    if (!lic_read(h, &a, &e, &d, path)) return false;
    if (d == 0) { if (e != kLifetimeExpire) return false; }
    else if (e <= now_unix()) return false;
    if (!kAcceptLegacyKeys) {
        for (int i = 0; i < kKeyCount; ++i) {
            wchar_t norm[64], hh[32];
            normalize_key(kKeys[i].code, norm, 64);
            swprintf(hh, 32, L"%08X", key_hash(norm));
            if (wcscmp(hh, h) == 0) return false;
        }
    }
    static AccessKey ak;
    ak.code = nullptr;
    ak.durationSec = d;
    apply_unlock(&ak, e, true);
    return true;
}

static void set_kps(int v) {
    if (v < kMinKps) v = kMinKps;
    if (v > kMaxKps) v = kMaxKps;
    if (v == g_targetKps.load()) {
        wchar_t t[16];
        swprintf(t, 16, L"%d", v);
        if (g_editKps) SetWindowTextW(g_editKps, t);
        return;
    }
    g_targetKps.store(v);
    wchar_t t[16];
    swprintf(t, 16, L"%d", v);
    if (g_editKps) SetWindowTextW(g_editKps, t);
    wchar_t msg[48];
    swprintf(msg, 48, g_cpsMode.load() ? L"CPS -> %d" : L"KPS -> %d", v);
    log_line(msg);
}

static void set_burst(int v) {
    if (v < 1) v = 1;
    if (v > kMaxBurst) v = kMaxBurst;
    if (v == g_burst.load()) return;
    g_burst.store(v);
}

static DWORD WINAPI clicker_thread(LPVOID) {
    SetThreadPriority(GetCurrentThread(), THREAD_PRIORITY_ABOVE_NORMAL);

    HANDLE hrTimer = CreateWaitableTimerExW(nullptr, nullptr, 0x00000002, TIMER_ALL_ACCESS);

    LARGE_INTEGER freq;
    QueryPerformanceFrequency(&freq);
    const double qpcMs = (double)freq.QuadPart / 1000.0;
    auto qpc_now = [&]() -> LONGLONG { LARGE_INTEGER q; QueryPerformanceCounter(&q); return q.QuadPart; };

    auto wait_until = [&](LONGLONG due) {
        LONGLONG start = qpc_now();
        for (;;) {
            LONGLONG now = qpc_now();
            double remMs = (double)(due - now) / qpcMs;
            if (remMs <= 0.0) return;
            if ((double)(now - start) / qpcMs >= 5.0) return;
            if (hrTimer && remMs > 0.9) {
                double sleepMs = remMs - 0.6;
                if (sleepMs > 5.0) sleepMs = 5.0;
                LARGE_INTEGER li;
                li.QuadPart = -(LONGLONG)(sleepMs * 10000.0);
                if (SetWaitableTimer(hrTimer, &li, 0, nullptr, nullptr, FALSE))
                    WaitForSingleObject(hrTimer, 20);
            } else if (!hrTimer && remMs > 2.0) {
                Sleep((DWORD)(remMs - 1.5));
            } else {
                YieldProcessor();
            }
        }
    };

    static INPUT burstBuf[2 * kMaxBurst + 2 * kExtraSlots];
    bool prevBind = false;
    DWORD lastToggle = 0;
    DWORD lastLic = GetTickCount();
    bool lifetime = false;

    int    bucketCnt[4] = {0, 0, 0, 0};
    double bucketMs[4]  = {0, 0, 0, 0};
    int    bucketIdx = 0;
    int    curCount = 0;
    LONGLONG winStart = qpc_now();
    double activeAccMs = 0.0;

    LONGLONG due = 0;
    bool wasOn = false;
    LONGLONG selfChk = 0;
    unsigned keyTick = 0;
    bool overSelf = false;

    double scale = 1.0;
    double ceilScale = 1.0;
    double sendEmaMs = 0.0;
    LONGLONG onSince = 0, healthChk = 0;
    int lateCnt = 0, clkCnt = 0, rejCnt = 0, chunkRem = 0;
    unsigned resetCounter = 0;
    bool bypassLogged = false;

    auto flush_stats = [&](bool macroNow) {
        LONGLONG nq = qpc_now();
        double elapsed = (double)(nq - winStart) / qpcMs;
        if (elapsed < 250.0) return;
        bucketCnt[bucketIdx] = curCount;
        bucketMs[bucketIdx]  = elapsed;
        bucketIdx = (bucketIdx + 1) & 3;
        int sumC = 0; double sumMs = 0;
        for (int i = 0; i < 4; ++i) { sumC += bucketCnt[i]; sumMs += bucketMs[i]; }
        int got = sumMs > 0 ? (int)((double)sumC * 1000.0 / sumMs + 0.5) : 0;
        if (got > kMaxKps * kMaxBurst) got = kMaxKps * kMaxBurst;
        g_actualKps.store(got, std::memory_order_relaxed);
        if (got > g_bestKps.load()) g_bestKps.store(got);
        g_totalClicks.fetch_add(curCount);
        if (macroNow) {
            activeAccMs += elapsed;
            while (activeAccMs >= 1000.0) { g_activeSec.fetch_add(1); activeAccMs -= 1000.0; }
        }
        curCount = 0;
        winStart = nq;
    };

    while (g_running.load(std::memory_order_relaxed)) {
        if (!g_unlocked.load(std::memory_order_relaxed) || g_waitingBind.load(std::memory_order_relaxed) || g_waitingBoost.load(std::memory_order_relaxed) || g_waitingSlot.load(std::memory_order_relaxed) >= 0) {
            g_macroOn.store(false, std::memory_order_relaxed);
            g_actualKps.store(0, std::memory_order_relaxed);
            for (int i = 0; i < 4; ++i) { bucketCnt[i] = 0; bucketMs[i] = 0; }
            curCount = 0; wasOn = false;
            winStart = qpc_now();
            if (g_wake) WaitForSingleObject(g_wake, 4);
            else Sleep(4);
            continue;
        }

        DWORD tick = GetTickCount();
        if (!lifetime && (tick - lastLic) >= 1000) {
            lastLic = tick;
            lifetime = is_lifetime();
            if (!lifetime && seconds_left() <= 0) {
                lock_session(TR(L"Cle expiree. Entre une nouvelle cle.", L"Key expired. Enter a new key."));
                Sleep(50);
                continue;
            }
        }

        const bool down = bind_down();
        int mode = g_mode.load(std::memory_order_relaxed);
        if (mode == MODE_TOGGLE) {
            bool edge = g_toggleEdge.exchange(0) != 0;
            bool polled = down && !prevBind;
            DWORD nowTick = GetTickCount();
            if ((edge || polled) && (nowTick - lastToggle) > 150) {
                lastToggle = nowTick;
                bool now = !g_macroOn.load(std::memory_order_relaxed);
                g_macroOn.store(now, std::memory_order_relaxed);
            }
        } else {
            g_macroOn.store(down, std::memory_order_relaxed);
        }
        prevBind = down;

        int bvk = g_boostVk.load(std::memory_order_relaxed);
        bool macro = g_macroOn.load(std::memory_order_relaxed);
        int burstN = g_burst.load(std::memory_order_relaxed);
        if (burstN < 1) burstN = 1;
        if (burstN > kMaxBurst) burstN = kMaxBurst;
        const bool bursting = macro && g_burstOn.load(std::memory_order_relaxed);
        g_boostOn.store(bursting, std::memory_order_relaxed);

        static double burstRamp = 1.0;
        static DWORD burstStart = 0;
        static double burstCeiling = 45.0;
        if (bursting) {
            if (burstStart == 0) burstStart = GetTickCount();
            double elapsed = (GetTickCount() - burstStart) / 1000.0;
            double target = 1.0 + (burstCeiling - 1.0) * (elapsed >= 4.0 ? 1.0 : elapsed / 4.0);
            if (target > burstCeiling) target = burstCeiling;
            burstRamp = burstRamp * 0.8 + target * 0.2;
            burstN = (int)(burstRamp + 0.5);
            if (burstN < 1) burstN = 1;
            if (burstN > (int)burstCeiling) burstN = (int)burstCeiling;

            if (rejCnt > 2 || sendEmaMs > 2.5) {
                burstCeiling *= 0.7;
                if (burstCeiling < 8.0) burstCeiling = 8.0;
                burstRamp = burstCeiling * 0.6;
                scale *= 0.75;
            } else if (elapsed > 1.5 && rejCnt == 0 && lateCnt < 3) {
                burstCeiling += 0.4;
                if (burstCeiling > 90.0) burstCeiling = 90.0;
            }
        } else {
            burstStart = 0;
            burstRamp = 1.0;
            burstN = 1;
        }

        int curKps = g_targetKps.load(std::memory_order_relaxed);
        if (curKps < 1) curKps = 1;
        if (curKps > kMaxKps) curKps = kMaxKps;
        int chunks = 1;
        if (bursting) {
            chunks = (burstN + kBurstChunk - 1) / kBurstChunk;
            if (curKps > (int)kMaxBurstHz) curKps = (int)kMaxBurstHz;
            if ((double)curKps * burstN > kMaxTotalCps) {
                curKps = kMaxTotalCps / burstN;
                if (curKps < 1) curKps = 1;
            }
            curKps *= chunks;
        }

        if (macro) {
            LONGLONG now = qpc_now();
            if (!wasOn) {
                due = now; wasOn = true; onSince = now; healthChk = now;
                sendEmaMs = 0.0; lateCnt = 0; clkCnt = 0; rejCnt = 0;
                // ==== BYPASS : tente d'activer au premier clic ====
                if (!g_bypassOk.load()) {
                    bool ok = rbx_bypass_start();
                    g_bypassOk.store(ok);
                    if (!bypassLogged) {
                        bypassLogged = true;
                        log_line(ok ? TR(L"BYPASS actif", L"BYPASS active")
                                    : TR(L"BYPASS echoue (pattern ?)", L"BYPASS failed (pattern?)"));
                    }
                }
            }

            // ==== BYPASS : jitter souris ====
            {
                int jx = (rand() % 7) - 3;
                int jy = (rand() % 7) - 3;
                INPUT jit[2]{};
                jit[0].type = INPUT_MOUSE; jit[0].mi.dx = jx; jit[0].mi.dy = jy;
                jit[0].mi.dwFlags = MOUSEEVENTF_MOVE;
                jit[1].type = INPUT_MOUSE; jit[1].mi.dx = -jx; jit[1].mi.dy = -jy;
                jit[1].mi.dwFlags = MOUSEEVENTF_MOVE;
                SendInput(2, jit, sizeof(INPUT));
            }

            // ==== BYPASS : reset focus toutes les 15 actions ====
            if (++resetCounter % 15 == 0) {
                rbx_reset_focus();
            }

            bool keysActive = false;
            if (!g_cpsMode.load(std::memory_order_relaxed) && g_efKeys.load(std::memory_order_relaxed))
                for (int i = 0; i < kExtraSlots; ++i) if (g_extraScan[i].load(std::memory_order_relaxed)) keysActive = true;

            double effKps = (double)curKps;
            if (curKps > 150 || keysActive || bursting) {
                double sinceMs = (double)(now - onSince) / qpcMs;
                double ramp = (curKps > 150) ? 0.3 + 0.7 * (sinceMs >= 400.0 ? 1.0 : sinceMs / 400.0) : 1.0;
                effKps = (double)curKps * scale * ramp;
                double floorLim = bursting ? 10.0 * chunks : 60.0;
                double floorKps = curKps < floorLim ? (double)curKps : floorLim;
                if (effKps < floorKps) effKps = floorKps;
                if ((double)(now - healthChk) / qpcMs >= 100.0) {
                    healthChk = now;
                    double intervalMs = 1000.0 / effKps;
                    bool bad = sendEmaMs > 0.35 * intervalMs || (clkCnt >= 5 && lateCnt * 4 > clkCnt) || rejCnt > 0;
                    if (bad) {
                        ceilScale = scale * 0.92; if (ceilScale < 0.25) ceilScale = 0.25;
                        scale *= 0.8; if (scale < 0.25) scale = 0.25;
                    } else {
                        scale += 0.02;
                        if (scale > ceilScale) scale = ceilScale;
                        ceilScale += 0.003; if (ceilScale > 1.0) ceilScale = 1.0;
                    }
                    lateCnt = 0; clkCnt = 0; rejCnt = 0;
                }
            }
            const unsigned keyEvery = bursting ? (unsigned)chunks : (effKps > kMaxKeyHz ? (unsigned)(effKps / kMaxKeyHz + 0.999) : 1u);
            const double intervalCnt = (1000.0 / effKps) * qpcMs;

            if (now >= due) {
                if ((double)(now - selfChk) / qpcMs >= 50.0) {
                    selfChk = now;
                    POINT pt;
                    overSelf = false;
                    RECT wr;
                    if (g_hwnd && IsWindowVisible(g_hwnd) && GetCursorPos(&pt) && GetWindowRect(g_hwnd, &wr) && PtInRect(&wr, pt)) {
                        HWND under = WindowFromPoint(pt);
                        overSelf = under && GetAncestor(under, GA_ROOT) == g_hwnd;
                    }
                    HWND fg = GetForegroundWindow();
                    if (fg) {
                        DWORD fgPid = 0;
                        GetWindowThreadProcessId(fg, &fgPid);
                        if (fgPid == GetCurrentProcessId()) overSelf = true;
                    }
                }
                if (!overSelf) {
                    INPUT dn[kExtraSlots + 1] = {}, up[kExtraSlots + 1] = {};
                    int n = 0;
                    if (keysActive && (keyTick++ % keyEvery) == 0) {
                        int usedSc[kExtraSlots];
                        int nu = 0;
                        for (int i = 0; i < kExtraSlots; ++i) {
                            int sc = g_extraScan[i].load(std::memory_order_relaxed);
                            if (!sc) continue;
                            bool dup = false;
                            for (int j = 0; j < nu; ++j) if (usedSc[j] == sc) dup = true;
                            if (dup) continue;
                            usedSc[nu++] = sc;
                            DWORD fl = KEYEVENTF_SCANCODE | (((sc & 0xFF00) == 0xE000) ? KEYEVENTF_EXTENDEDKEY : 0);
                            dn[n].type = INPUT_KEYBOARD; dn[n].ki.wScan = (WORD)(sc & 0xFF);
                            dn[n].ki.dwFlags = fl; dn[n].ki.dwExtraInfo = kInjectTag;
                            up[n].type = INPUT_KEYBOARD; up[n].ki.wScan = (WORD)(sc & 0xFF);
                            up[n].ki.dwFlags = fl | KEYEVENTF_KEYUP; up[n].ki.dwExtraInfo = kInjectTag;
                            ++n;
                        }
                    }
                    dn[n].type = INPUT_MOUSE; dn[n].mi.dwFlags = MOUSEEVENTF_LEFTDOWN;
                    up[n].type = INPUT_MOUSE; up[n].mi.dwFlags = MOUSEEVENTF_LEFTUP;
                    ++n;
                    LONGLONG t0 = qpc_now();
                    double sentMs;
                    int sendN = burstN;
                    if (bursting && chunks > 1) {
                        sendN = burstN / chunks;
                        chunkRem += burstN % chunks;
                        if (chunkRem >= chunks) { ++sendN; chunkRem -= chunks; }
                    }
                    if (sendN > 1) {
                        const int nk = n - 1;
                        int m = 0;
                        for (int i = 0; i < nk; ++i) burstBuf[m++] = dn[i];
                        for (int c = 0; c < sendN; ++c) { burstBuf[m++] = dn[nk]; burstBuf[m++] = up[nk]; }
                        for (int i = 0; i < nk; ++i) burstBuf[m++] = up[i];
                        if (SendInput((UINT)m, burstBuf, sizeof(INPUT)) < (UINT)m) ++rejCnt;
                        sentMs = (double)(qpc_now() - t0) / qpcMs;
                    } else if (curKps <= 250) {
                        if (SendInput(n, dn, sizeof(INPUT)) < (UINT)n) ++rejCnt;
                        LONGLONG t1 = qpc_now();
                        while ((double)(qpc_now() - t1) < 0.2 * qpcMs) YieldProcessor();
                        LONGLONG t2 = qpc_now();
                        if (SendInput(n, up, sizeof(INPUT)) < (UINT)n) ++rejCnt;
                        sentMs = (double)((t1 - t0) + (qpc_now() - t2)) / qpcMs;
                    } else {
                        INPUT all[2 * (kExtraSlots + 1)] = {};
                        for (int i = 0; i < n; ++i) { all[i] = dn[i]; all[n + i] = up[i]; }
                        if (SendInput(n * 2, all, sizeof(INPUT)) < (UINT)(n * 2)) ++rejCnt;
                        sentMs = (double)(qpc_now() - t0) / qpcMs;
                    }
                    sendEmaMs = sendEmaMs * 0.9 + sentMs * 0.1;
                    curCount += sendN;
                }
                ++clkCnt;
                if ((double)(now - due) > 2.0 * intervalCnt) ++lateCnt;
                due += (LONGLONG)intervalCnt;
                LONGLONG after = qpc_now();
                if ((double)(after - due) > 2.0 * intervalCnt) due = after;
            } else {
                wait_until(due);
            }
        } else {
            wasOn = false;
            if (g_wake) WaitForSingleObject(g_wake, 1);
            else Sleep(1);
        }

        flush_stats(macro);
    }

    if (hrTimer) CloseHandle(hrTimer);
    return 0;
}

static DWORD g_hookTid = 0;
static DWORD WINAPI hook_thread(LPVOID) {
    SetThreadPriority(GetCurrentThread(), THREAD_PRIORITY_HIGHEST);
    MSG m;
    PeekMessageW(&m, nullptr, WM_USER, WM_USER, PM_NOREMOVE);
    g_kbHook = SetWindowsHookExW(WH_KEYBOARD_LL, LowKb, GetModuleHandleW(nullptr), 0);
    while (GetMessageW(&m, nullptr, 0, 0) > 0) {
        TranslateMessage(&m);
        DispatchMessageW(&m);
    }
    if (g_kbHook) { UnhookWindowsHookEx(g_kbHook); g_kbHook = nullptr; }
    return 0;
}

static void layout_rects() {
    SetRect(&rcMinBtn, kWinW - 72, 10, kWinW - 44, 38);
    SetRect(&rcCloseBtn, kWinW - 40, 10, kWinW - 12, 38);
    SetRect(&rcConnect, (kWinW - 180) / 2, 300, (kWinW - 180) / 2 + 180, 340);
    SetRect(&rcChangeKey, 500, 424, 700, 458);
    for (int i = 0; i < kThemeCount; ++i) {
        int x = 58 + i * 42;
        SetRect(&rcTheme[i], x, 236, x + 34, 270);
    }
    for (int i = 0; i < kBgCount; ++i) {
        int x = 58 + i * 42;
        SetRect(&rcBg[i], x, 352, x + 34, 386);
    }
    SetRect(&rcPickAccent, 500, 236, 680, 270);
    SetRect(&rcPickBg, 500, 352, 680, 386);
    SetRect(&rcTop, 40, 268, 220, 304);
    SetRect(&rcSound, 236, 268, 400, 304);
    for (int i = 0; i < 3; ++i)
        SetRect(&rcProf[i], 40 + i * 120, 318, 148 + i * 120, 354);
    SetRect(&rcEfBtn, 40, 130, 200, 180);
    for (int i = 0; i < kExtraSlots; ++i) SetRect(&rcSlot[i], 216 + i * 84, 130, 216 + i * 84 + 76, 180);
    SetRect(&rcBurstToggle, 40, 200, 360, 250);
    SetRect(&rcLang, 40, 424, 240, 458);
    SetRect(&rcLangLogin, (kWinW - 200) / 2, 440, (kWinW - 200) / 2 + 200, 472);

    int tabX = 20;
    for (int i = 0; i < 5; ++i) {
        SetRect(&rcTab[i], tabX, 56, tabX + 80, 84);
        tabX += 88;
    }

    SetRect(&rcReset, kWinW - 112, 112, kWinW - 36, 136);
    SetRect(&rcSlider, 28, 236, kWinW - 130, 260);

    int cardY = 278;
    int cardH = 190;
    int gap = 12;
    int cardW = (kWinW - 28 * 2 - gap * 3) / 4;
    for (int i = 0; i < 4; ++i) {
        int x = 28 + i * (cardW + gap);
        SetRect(&rcCard[i], x, cardY, x + cardW, cardY + cardH);
    }

    SetRect(&rcHold, rcCard[1].left + 16, rcCard[1].top + 78, rcCard[1].left + 80, rcCard[1].top + 112);
    SetRect(&rcToggle, rcCard[1].left + 88, rcCard[1].top + 78, rcCard[1].right - 16, rcCard[1].top + 112);
    SetRect(&rcBindBtn, rcCard[2].left + 16, rcCard[2].top + 78, rcCard[2].right - 16, rcCard[2].top + 112);
    SetRect(&rcBoostBtn, rcCard[3].left + 16, rcCard[3].top + 96, rcCard[3].right - 16, rcCard[3].top + 128);
    SetRect(&rcBurstSlider, rcCard[3].left + 24, rcCard[3].top + 146, rcCard[3].right - 24, rcCard[3].top + 168);
    SetRect(&rcBoostBind, rcCard[2].left + 16, rcCard[2].top + 128, rcCard[2].right - 16, rcCard[2].top + 154);
}

static void round_rect(HDC dc, RECT r, int rad, COLORREF fill, COLORREF stroke, int sw) {
    HBRUSH br = CreateSolidBrush(fill);
    HPEN pen = CreatePen(PS_SOLID, sw, stroke);
    HGDIOBJ ob = SelectObject(dc, br);
    HGDIOBJ op = SelectObject(dc, pen);
    RoundRect(dc, r.left, r.top, r.right, r.bottom, rad, rad);
    SelectObject(dc, ob);
    SelectObject(dc, op);
    DeleteObject(br);
    DeleteObject(pen);
}

static void fill_bg(HDC dc, RECT r, COLORREF c) {
    HBRUSH br = CreateSolidBrush(c);
    FillRect(dc, &r, br);
    DeleteObject(br);
}

static void draw_text(HDC dc, RECT r, const wchar_t *s, HFONT f, COLORREF col, UINT fmt) {
    HGDIOBJ of = SelectObject(dc, f);
    SetBkMode(dc, TRANSPARENT);
    SetTextColor(dc, col);
    DrawTextW(dc, s, -1, &r, fmt);
    SelectObject(dc, of);
}

static bool hit(const RECT &r, int x, int y) {
    return x >= r.left && x < r.right && y >= r.top && y < r.bottom;
}

static int kps_from_slider(int x) {
    int w = rcSlider.right - rcSlider.left;
    if (w < 1) w = 1;
    double t = (double)(x - rcSlider.left) / (double)w;
    if (t < 0) t = 0;
    if (t > 1) t = 1;
    return kMinKps + (int)(t * (kMaxKps - kMinKps) + 0.5);
}

static void paint(HWND h) {
    PAINTSTRUCT ps;
    HDC hdc = BeginPaint(h, &ps);
    RECT cr;
    GetClientRect(h, &cr);
    HDC mdc = CreateCompatibleDC(hdc);
    HBITMAP bmp = CreateCompatibleBitmap(hdc, cr.right, cr.bottom);
    HGDIOBJ old = SelectObject(mdc, bmp);

    fill_bg(mdc, cr, C_BG);

    RECT ttitle = {22, 14, 420, 38};
    draw_text(mdc, ttitle, L"VORTEX2.1", g_fontMd, C_ACCENT, DT_LEFT | DT_VCENTER | DT_SINGLELINE);

    draw_text(mdc, rcMinBtn, L"—", g_fontMd, g_hoverMin ? C_TEXT : C_MUTED, DT_CENTER | DT_VCENTER | DT_SINGLELINE);
    draw_text(mdc, rcCloseBtn, L"✕", g_fontMd, g_hoverClose ? C_RED : C_MUTED, DT_CENTER | DT_VCENTER | DT_SINGLELINE);

    if (!g_unlocked.load()) {
        RECT sub = {0, 120, kWinW, 160};
        draw_text(mdc, sub, TR(L"Connexion", L"Login"), g_fontTitle, C_TEXT, DT_CENTER | DT_SINGLELINE);
        RECT hint = {80, 168, kWinW - 80, 210};
        draw_text(mdc, hint, g_loginMsg, g_font, C_MUTED, DT_CENTER | DT_WORDBREAK);

        RECT box = {(kWinW - 360) / 2, 230, (kWinW - 360) / 2 + 360, 272};
        round_rect(mdc, box, 10, C_PANEL, C_LINE, 1);

        COLORREF btn = g_hoverConnect ? RGB(30, 200, 190) : C_ACCENT;
        round_rect(mdc, rcConnect, 10, btn, btn, 1);
        draw_text(mdc, rcConnect, TR(L"SE CONNECTER", L"CONNECT"), g_fontMd, RGB(8, 16, 18), DT_CENTER | DT_VCENTER | DT_SINGLELINE);

        RECT foot = {40, 360, kWinW - 40, 430};
        draw_text(mdc, foot, TR(L"La cle active un acces limite dans le temps.\nUne fois connecte, la macro se souvient de ta session.",
                                L"The key grants time-limited access.\nOnce logged in, the macro remembers your session."),
                  g_fontSm, C_MUTED, DT_CENTER | DT_WORDBREAK);
        round_rect(mdc, rcLangLogin, 8, C_PANEL, C_LINE, 1);
        draw_text(mdc, rcLangLogin, TR(L"Langue : Francais", L"Language: English"), g_fontSm, C_TEXT,
                  DT_CENTER | DT_VCENTER | DT_SINGLELINE);
    } else {
        RECT pill = {kWinW - 280, 12, kWinW - 86, 36};
        round_rect(mdc, pill, 16, C_PANEL, C_LINE, 1);
        wchar_t left[32], pillTxt[64];
        format_left(left, 32);
        if (is_lifetime()) swprintf(pillTxt, 64, L"  LIFETIME");
        else swprintf(pillTxt, 64, TR(L"  %s restant", L"  %s left"), left);
        draw_text(mdc, pill, pillTxt, g_fontSm, C_ACCENT, DT_CENTER | DT_VCENTER | DT_SINGLELINE);

        const wchar_t *tabs[] = {L"CORE", L"BINDS", L"KEYS", L"PROFILES", L"RATE"};
        for (int i = 0; i < 5; ++i) {
            COLORREF col = (g_tab == i) ? C_ACCENT : C_MUTED;
            draw_text(mdc, rcTab[i], tabs[i], g_fontTab, col, DT_LEFT | DT_VCENTER | DT_SINGLELINE);
            if (g_tab == i) {
                HPEN pen = CreatePen(PS_SOLID, 2, C_ACCENT);
                HGDIOBJ op = SelectObject(mdc, pen);
                MoveToEx(mdc, rcTab[i].left, rcTab[i].bottom - 2, nullptr);
                LineTo(mdc, rcTab[i].left + 36, rcTab[i].bottom - 2);
                SelectObject(mdc, op);
                DeleteObject(pen);
            }
        }

        RECT panel = {16, 92, kWinW - 16, kWinH - 16};
        round_rect(mdc, panel, 18, C_PANEL, C_LINE, 1);

        if (g_tab == TAB_CORE) {
            RECT logBox = {28, 104, kWinW - 28, 214};
            round_rect(mdc, logBox, 12, C_CARD, C_LINE, 1);
            RECT logTitle = {40, 110, 220, 130};
            draw_text(mdc, logTitle, L"LOGS", g_fontSm, C_MUTED, DT_LEFT | DT_VCENTER | DT_SINGLELINE);
            round_rect(mdc, rcReset, 12, C_PANEL, C_LINE, 1);
            draw_text(mdc, rcReset, L"RESET", g_fontSm, C_TEXT, DT_CENTER | DT_VCENTER | DT_SINGLELINE);

            int savedDC = SaveDC(mdc);
            IntersectClipRect(mdc, logBox.left + 8, logBox.top + 28, logBox.right - 8, logBox.bottom - 8);
            int ly = 134;
            int maxLines = (logBox.bottom - 8 - ly) / 18;
            int start = 0;
            if (g_logCount > maxLines) start = g_logCount - maxLines;
            for (int i = start; i < g_logCount; ++i) {
                RECT lr = {40, ly, logBox.right - 16, ly + 18};
                draw_text(mdc, lr, g_logs[i], g_fontSm, C_TEXT, DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_NOPREFIX);
                ly += 18;
            }
            RestoreDC(mdc, savedDC);
        }

        if (g_tab == TAB_CORE) {
            RECT kpsL = {28, 222, 100, 258};
            const wchar_t *rateLbl = g_cpsMode.load() ? L"CPS" : L"KPS";
            draw_text(mdc, kpsL, rateLbl, g_fontSm, C_MUTED, DT_LEFT | DT_VCENTER | DT_SINGLELINE);

            int midY = (rcSlider.top + rcSlider.bottom) / 2;
            HPEN track = CreatePen(PS_SOLID, 3, RGB(30, 55, 58));
            HGDIOBJ op = SelectObject(mdc, track);
            MoveToEx(mdc, rcSlider.left, midY, nullptr);
            LineTo(mdc, rcSlider.right, midY);
            SelectObject(mdc, op);
            DeleteObject(track);

            double t = (double)(g_targetKps.load() - kMinKps) / (double)(kMaxKps - kMinKps);
            int kx = rcSlider.left + (int)(t * (rcSlider.right - rcSlider.left));
            HPEN filled = CreatePen(PS_SOLID, 3, C_ACCENT);
            op = SelectObject(mdc, filled);
            MoveToEx(mdc, rcSlider.left, midY, nullptr);
            LineTo(mdc, kx, midY);
            SelectObject(mdc, op);
            DeleteObject(filled);

            HBRUSH thumb = CreateSolidBrush(C_ACCENT);
            HPEN tpen = CreatePen(PS_SOLID, 1, C_ACCENT);
            op = SelectObject(mdc, thumb);
            HGDIOBJ ope = SelectObject(mdc, tpen);
            Ellipse(mdc, kx - 7, midY - 7, kx + 7, midY + 7);
            SelectObject(mdc, op);
            SelectObject(mdc, ope);
            DeleteObject(thumb);
            DeleteObject(tpen);

            wchar_t actualLbl[24];
            swprintf(actualLbl, 24, g_cpsMode.load() ? L"ACTUAL CPS" : L"ACTUAL KPS");
            const wchar_t *labels[] = {actualLbl, L"MODE", L"BIND", L"STATUS"};
            for (int i = 0; i < 4; ++i) {
                round_rect(mdc, rcCard[i], 14, C_CARD, C_LINE, 1);
                RECT lab = {rcCard[i].left + 14, rcCard[i].top + 12, rcCard[i].right - 8, rcCard[i].top + 34};
                draw_text(mdc, lab, labels[i], g_fontSm, C_MUTED, DT_LEFT | DT_VCENTER | DT_SINGLELINE);
            }

            RECT av = {rcCard[0].left + 14, rcCard[0].top + 50, rcCard[0].right - 8, rcCard[0].bottom - 16};
            wchar_t num[16];
            swprintf(num, 16, L"%d", g_actualKps.load());
            draw_text(mdc, av, num, g_fontBig, C_TEXT, DT_LEFT | DT_TOP | DT_SINGLELINE);

            round_rect(mdc, rcHold, 10, g_mode.load() == MODE_HOLD ? C_ACCENT : C_PANEL,
                       g_mode.load() == MODE_HOLD ? C_ACCENT : C_LINE, 1);
            draw_text(mdc, rcHold, L"Hold", g_fontSm,
                      g_mode.load() == MODE_HOLD ? on_accent() : C_TEXT,
                      DT_CENTER | DT_VCENTER | DT_SINGLELINE);

            round_rect(mdc, rcToggle, 10, g_mode.load() == MODE_TOGGLE ? C_ACCENT : C_PANEL,
                       g_mode.load() == MODE_TOGGLE ? C_ACCENT : C_LINE, 1);
            draw_text(mdc, rcToggle, L"Toggle", g_fontSm,
                      g_mode.load() == MODE_TOGGLE ? on_accent() : C_TEXT,
                      DT_CENTER | DT_VCENTER | DT_SINGLELINE);

            round_rect(mdc, rcBindBtn, 10, C_PANEL, C_LINE, 1);
            const wchar_t *bname = g_waitingBind.load() ? L"..." : vk_name(g_bindVk.load());
            draw_text(mdc, rcBindBtn, bname, g_fontMd, C_TEXT, DT_CENTER | DT_VCENTER | DT_SINGLELINE);

            RECT st = {rcCard[3].left + 18, rcCard[3].top + 52, rcCard[3].right - 8, rcCard[3].top + 88};
            const wchar_t *stTxt = L"•  Idle";
            COLORREF stCol = C_IDLE;
            if (g_macroOn.load()) { stTxt = L"•  Active"; stCol = C_ACCENT; }
            draw_text(mdc, st, stTxt, g_fontMd, stCol, DT_LEFT | DT_VCENTER | DT_SINGLELINE);

            const wchar_t *boostLbl = g_burstOn.load() ? L"BURST ON" : L"BURST OFF";
            bool bOn = g_burstOn.load();
            round_rect(mdc, rcBoostBtn, 10, bOn ? C_ACCENT : C_PANEL, bOn ? C_ACCENT : C_LINE, 1);
            draw_text(mdc, rcBoostBtn, boostLbl, g_fontSm,
                      bOn ? on_accent() : C_TEXT, DT_CENTER | DT_VCENTER | DT_SINGLELINE);
        } else if (g_tab == TAB_BINDS) {
            RECT c1 = {40, 118, 360, 230};
            RECT c2 = {376, 118, kWinW - 40, 230};
            round_rect(mdc, c1, 12, C_CARD, C_LINE, 1);
            round_rect(mdc, c2, 12, C_CARD, C_LINE, 1);

            RECT t1 = {56, 128, 340, 150};
            draw_text(mdc, t1, TR(L"TOUCHES", L"KEYS"), g_fontSm, C_MUTED, DT_LEFT | DT_VCENTER | DT_SINGLELINE);
            wchar_t lines[180];
            swprintf(lines, 180, TR(L"Macro    %s\nBurst    %s\nPanique  F8\nCacher   Inser", L"Macro    %s\nBurst    %s\nPanic    F8\nHide     Insert"),
                     vk_name(g_bindVk.load()), g_burstOn.load() ? L"ON" : L"OFF");
            RECT b1 = {56, 154, 340, 222};
            draw_text(mdc, b1, lines, g_font, C_TEXT, DT_LEFT | DT_TOP);

            RECT t2 = {392, 128, kWinW - 56, 150};
            draw_text(mdc, t2, L"SESSION", g_fontSm, C_MUTED, DT_LEFT | DT_VCENTER | DT_SINGLELINE);
            wchar_t stt[120];
            const wchar_t *maxLbl = g_cpsMode.load() ? L"CPS max" : L"KPS max";
            swprintf(stt, 120, TR(L"Clics     %lld\n%s   %d\nActif     %ds", L"Clicks    %lld\n%s   %d\nActive    %ds"),
                     g_totalClicks.load(), maxLbl, g_bestKps.load(), g_activeSec.load());
            RECT b2 = {392, 154, kWinW - 56, 222};
            draw_text(mdc, b2, stt, g_font, C_TEXT, DT_LEFT | DT_TOP);

            round_rect(mdc, rcTop, 8, g_topmost.load() ? C_ACCENT : C_PANEL, C_ACCENT, 1);
            draw_text(mdc, rcTop, TR(L"Toujours devant", L"Always on top"), g_fontSm,
                      g_topmost.load() ? on_accent() : C_ACCENT, DT_CENTER | DT_VCENTER | DT_SINGLELINE);
            for (int i = 0; i < 3; ++i) {
                wchar_t pl[12];
                swprintf(pl, 12, TR(L"Profil %d", L"Profile %d"), i + 1);
                round_rect(mdc, rcProf[i], 8, C_PANEL, C_LINE, 1);
                draw_text(mdc, rcProf[i], pl, g_fontSm, C_TEXT, DT_CENTER | DT_VCENTER | DT_SINGLELINE);
            }
            RECT note = {40, 366, kWinW - 40, 400};
            draw_text(mdc, note, TR(L"Shift + clic sur un profil pour le sauvegarder.", L"Shift + click a profile to save it."), g_fontSm, C_MUTED, DT_LEFT | DT_TOP);
        } else if (g_tab == TAB_POWER) {
            {
                bool ef = g_efKeys.load();
                round_rect(mdc, rcEfBtn, 10, ef ? C_ACCENT : C_PANEL, C_ACCENT, 1);
                draw_text(mdc, rcEfBtn, ef ? TR(L"Touches : ON", L"Keys: ON") : TR(L"Touches : OFF", L"Keys: OFF"), g_fontMd,
                          ef ? on_accent() : C_ACCENT, DT_CENTER | DT_VCENTER | DT_SINGLELINE);

                bool bOn = g_burstOn.load();
                round_rect(mdc, rcBurstToggle, 10, bOn ? C_ACCENT : C_PANEL, C_ACCENT, 1);
                const wchar_t *burstTxt = bOn ? L"BURST : ON" : L"BURST : OFF";
                draw_text(mdc, rcBurstToggle, burstTxt, g_fontMd,
                          bOn ? on_accent() : C_ACCENT, DT_CENTER | DT_VCENTER | DT_SINGLELINE);

                for (int i = 0; i < kExtraSlots; ++i) {
                    bool wt = (g_waitingSlot.load() == i);
                    int vkx = g_extraVk[i].load();
                    round_rect(mdc, rcSlot[i], 8, C_PANEL, wt ? C_ACCENT : C_LINE, wt ? 2 : 1);
                    const wchar_t *nm = wt ? L"..." : (vkx ? vk_name(vkx) : L"+");
                    draw_text(mdc, rcSlot[i], nm, g_fontMd, ((vkx && ef) || wt) ? C_TEXT : C_MUTED,
                              DT_CENTER | DT_VCENTER | DT_SINGLELINE);
                }
                RECT efd = {556, 130, kWinW - 40, 180};
                draw_text(mdc, efd,
                          TR(L"Touches envoyees avec chaque clic (mode KPS uniquement). Clique une case puis appuie sur une touche (Echap = vider).",
                             L"Keys sent with every click (KPS mode only). Click a slot then press a key (Esc = clear)."),
                          g_fontSm, C_MUTED, DT_LEFT | DT_VCENTER | DT_WORDBREAK);
            }

            RECT info = {40, 270, kWinW - 40, 450};
            draw_text(mdc, info,
                      TR(L"La macro ne demarre QUE quand tu utilises ton bind (Hold : tant que tu maintiens, Toggle : un appui pour demarrer, un autre pour arreter).\nLe bouton BURST (en dessous des touches) multiplie les clics quand la macro tourne.\nChaque case ci-dessus = une touche envoyee avec chaque clic (E et F par defaut).",
                         L"The macro ONLY starts when you use your bind (Hold: while held, Toggle: press once to start, again to stop).\nThe BURST button (below the keys) multiplies clicks while the macro is running.\nEach slot above = a key sent with every click (E and F by default)."),
                      g_font, C_MUTED, DT_LEFT | DT_TOP | DT_WORDBREAK);
        } else if (g_tab == TAB_RATE) {
            RECT title = {40, 120, kWinW - 40, 160};
            draw_text(mdc, title, TR(L"Choisis le mode de cadence", L"Choose the rate mode"), g_fontMd, C_TEXT, DT_CENTER | DT_VCENTER | DT_SINGLELINE);

            RECT kpsBtn = {120, 200, 340, 280};
            RECT cpsBtn = {420, 200, 640, 280};

            bool isCps = g_cpsMode.load();
            round_rect(mdc, kpsBtn, 14, !isCps ? C_ACCENT : C_PANEL, C_ACCENT, 2);
            draw_text(mdc, kpsBtn, L"KPS", g_fontTitle, !isCps ? on_accent() : C_TEXT, DT_CENTER | DT_VCENTER | DT_SINGLELINE);
            RECT kpsDesc = {120, 290, 340, 340};
            draw_text(mdc, kpsDesc, TR(L"Touches + clic", L"Keys + click"), g_fontSm, C_MUTED, DT_CENTER | DT_TOP);

            round_rect(mdc, cpsBtn, 14, isCps ? C_ACCENT : C_PANEL, C_ACCENT, 2);
            draw_text(mdc, cpsBtn, L"CPS", g_fontTitle, isCps ? on_accent() : C_TEXT, DT_CENTER | DT_VCENTER | DT_SINGLELINE);
            RECT cpsDesc = {420, 290, 640, 340};
            draw_text(mdc, cpsDesc, TR(L"Clics seulement", L"Clicks only"), g_fontSm, C_MUTED, DT_CENTER | DT_TOP);

            RECT note = {60, 360, kWinW - 60, 440};
            draw_text(mdc, note,
                      TR(L"Le mode choisi s'applique immediatement a la cadence.\nKPS envoie les touches supplementaires avec chaque clic.\nCPS envoie uniquement le clic gauche.",
                         L"The selected mode applies immediately to the rate.\nKPS sends the extra keys with every click.\nCPS sends only the left click."),
                      g_font, C_MUTED, DT_CENTER | DT_TOP | DT_WORDBREAK);
        } else {
            RECT cardInfo = {40, 116, kWinW - 40, 176};
            round_rect(mdc, cardInfo, 12, C_CARD, C_LINE, 1);
            wchar_t info[180];
            wchar_t left[32];
            format_left(left, 32);
            swprintf(info, 180, L"%s   |   Burst 1-%d   |   %s", g_lifetime.load() ? L"Lifetime" : L"Standard", kMaxBurst, left);
            RECT it = {58, 128, kWinW - 58, 152};
            draw_text(mdc, it, info, g_fontMd, C_TEXT, DT_LEFT | DT_VCENTER | DT_SINGLELINE);
            RECT is = {58, 150, kWinW - 58, 170};
            draw_text(mdc, is, TR(L"Theme, fond, et cle", L"Theme, background and key"), g_fontSm, C_MUTED, DT_LEFT | DT_VCENTER | DT_SINGLELINE);

            RECT cardT = {40, 192, kWinW - 40, 292};
            round_rect(mdc, cardT, 12, C_CARD, C_LINE, 1);
            RECT labT = {58, 204, 200, 226};
            draw_text(mdc, labT, L"THEME", g_fontSm, C_MUTED, DT_LEFT | DT_VCENTER | DT_SINGLELINE);
            for (int i = 0; i < kThemeCount; ++i) {
                bool on = (g_theme == i);
                round_rect(mdc, rcTheme[i], 8, kThemeAccent[i], on ? C_TEXT : C_LINE, on ? 2 : 1);
            }
            round_rect(mdc, rcPickAccent, 8, C_ACCENT, C_LINE, 1);
            draw_text(mdc, rcPickAccent, TR(L"Couleur theme", L"Theme color"), g_fontSm, on_accent(),
                      DT_CENTER | DT_VCENTER | DT_SINGLELINE);

            RECT cardB = {40, 308, kWinW - 40, 408};
            round_rect(mdc, cardB, 12, C_CARD, C_LINE, 1);
            RECT labB = {58, 320, 200, 342};
            draw_text(mdc, labB, TR(L"FOND", L"BACKGROUND"), g_fontSm, C_MUTED, DT_LEFT | DT_VCENTER | DT_SINGLELINE);
            for (int i = 0; i < kBgCount; ++i) {
                bool on = (C_BG == kBgPresets[i]);
                round_rect(mdc, rcBg[i], 8, kBgPresets[i], on ? C_ACCENT : C_LINE, on ? 2 : 1);
            }
            round_rect(mdc, rcPickBg, 8, C_PANEL, C_ACCENT, 1);
            draw_text(mdc, rcPickBg, TR(L"Couleur fond", L"Background color"), g_fontSm, C_ACCENT,
                      DT_CENTER | DT_VCENTER | DT_SINGLELINE);

            round_rect(mdc, rcLang, 10, C_PANEL, C_ACCENT, 1);
            draw_text(mdc, rcLang, TR(L"Langue : Francais", L"Language: English"), g_fontMd, C_ACCENT,
                      DT_CENTER | DT_VCENTER | DT_SINGLELINE);
            round_rect(mdc, rcChangeKey, 10, C_PANEL, C_ACCENT, 1);
            draw_text(mdc, rcChangeKey, TR(L"Changer la cle", L"Change key"), g_fontMd, C_ACCENT,
                      DT_CENTER | DT_VCENTER | DT_SINGLELINE);
        }
    }

    BitBlt(hdc, 0, 0, cr.right, cr.bottom, mdc, 0, 0, SRCCOPY);
    SelectObject(mdc, old);
    DeleteObject(bmp);
    DeleteDC(mdc);
    EndPaint(h, &ps);
}

static void apply_topmost() {
    if (!g_hwnd) return;
    SetWindowPos(g_hwnd, g_topmost.load() ? HWND_TOPMOST : HWND_NOTOPMOST,
                 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
}

static void save_profile(int n) {
    if (n < 0 || n > 2) return;
    wchar_t path[MAX_PATH], sec[16], buf[32];
    ini_path(path);
    swprintf(sec, 16, L"p%d", n);
    swprintf(buf, 32, L"%d", g_targetKps.load());
    WritePrivateProfileStringW(sec, L"kps", buf, path);
    swprintf(buf, 32, L"%d", g_mode.load());
    WritePrivateProfileStringW(sec, L"mode", buf, path);
    swprintf(buf, 32, L"%d", g_bindVk.load());
    WritePrivateProfileStringW(sec, L"bind", buf, path);
    swprintf(buf, 32, L"%d", g_boostVk.load());
    WritePrivateProfileStringW(sec, L"boost", buf, path);
    swprintf(buf, 32, L"%d", g_burst.load());
    WritePrivateProfileStringW(sec, L"burst", buf, path);
    wchar_t msg[32];
    swprintf(msg, 32, TR(L"Profil %d sauvegarde", L"Profile %d saved"), n + 1);
    log_line(msg);
}

static void load_profile(int n) {
    if (n < 0 || n > 2) return;
    wchar_t path[MAX_PATH], sec[16];
    ini_path(path);
    swprintf(sec, 16, L"p%d", n);
    int kps = (int)GetPrivateProfileIntW(sec, L"kps", -1, path);
    if (kps < 0) { log_line(TR(L"Profil vide", L"Empty profile")); return; }
    int mode = (int)GetPrivateProfileIntW(sec, L"mode", MODE_TOGGLE, path);
    int bind = (int)GetPrivateProfileIntW(sec, L"bind", 'C', path);
    int boost = (int)GetPrivateProfileIntW(sec, L"boost", VK_SHIFT, path);
    set_burst((int)GetPrivateProfileIntW(sec, L"burst", g_burst.load(), path));
    if (kps < kMinKps) kps = kMinKps;
    if (kps > kMaxKps) kps = kMaxKps;
    g_targetKps.store(kps);
    g_mode.store(mode == MODE_HOLD ? MODE_HOLD : MODE_TOGGLE);
    if (bind > 0 && bind != VK_LBUTTON) g_bindVk.store(bind);
    if (boost > 0 && boost != VK_LBUTTON) g_boostVk.store(boost);
    wchar_t t[16];
    swprintf(t, 16, L"%d", kps);
    if (g_editKps) SetWindowTextW(g_editKps, t);
    wchar_t msg[32];
    swprintf(msg, 32, TR(L"Profil %d charge", L"Profile %d loaded"), n + 1);
    log_line(msg);
    if (g_hwnd) InvalidateRect(g_hwnd, nullptr, FALSE);
}

static void save_ini() {
    wchar_t path[MAX_PATH];
    ini_path(path);
    wchar_t buf[32];
    swprintf(buf, 32, L"%d", g_targetKps.load());
    WritePrivateProfileStringW(L"wave", L"kps", buf, path);
    swprintf(buf, 32, L"%d", g_mode.load());
    WritePrivateProfileStringW(L"wave", L"mode", buf, path);
    swprintf(buf, 32, L"%d", g_bindVk.load());
    WritePrivateProfileStringW(L"wave", L"bind", buf, path);
    swprintf(buf, 32, L"%d", g_boostVk.load());
    WritePrivateProfileStringW(L"wave", L"boost", buf, path);
    WritePrivateProfileStringW(L"wave", L"burston", g_burstOn.load() ? L"1" : L"0", path);
    swprintf(buf, 32, L"%d", g_burst.load());
    WritePrivateProfileStringW(L"wave", L"burst", buf, path);
    swprintf(buf, 32, L"%d", g_theme);
    WritePrivateProfileStringW(L"wave", L"theme", buf, path);
    swprintf(buf, 32, L"%u", (unsigned)C_ACCENT);
    WritePrivateProfileStringW(L"wave", L"accent", buf, path);
    swprintf(buf, 32, L"%u", (unsigned)C_BG);
    WritePrivateProfileStringW(L"wave", L"bg", buf, path);
    WritePrivateProfileStringW(L"wave", L"top", g_topmost.load() ? L"1" : L"0", path);
    WritePrivateProfileStringW(L"wave", L"sound", L"0", path);
    WritePrivateProfileStringW(L"wave", L"efkeys", g_efKeys.load() ? L"1" : L"0", path);
    WritePrivateProfileStringW(L"wave", L"cpsmode", g_cpsMode.load() ? L"1" : L"0", path);
    WritePrivateProfileStringW(L"wave", L"lang", g_lang.load() == 1 ? L"1" : L"0", path);
    for (int i = 0; i < kExtraSlots; ++i) {
        wchar_t nm[8], vv[16];
        swprintf(nm, 8, L"ek%d", i);
        swprintf(vv, 16, L"%d", g_extraVk[i].load());
        WritePrivateProfileStringW(L"wave", nm, vv, path);
    }
}

static void load_ini() {
    wchar_t path[MAX_PATH];
    ini_path(path);
    int kps = (int)GetPrivateProfileIntW(L"wave", L"kps", 12, path);
    int mode = (int)GetPrivateProfileIntW(L"wave", L"mode", MODE_TOGGLE, path);
    int bind = (int)GetPrivateProfileIntW(L"wave", L"bind", 'C', path);
    int boost = (int)GetPrivateProfileIntW(L"wave", L"boost", VK_SHIFT, path);
    set_burst((int)GetPrivateProfileIntW(L"wave", L"burst", 10, path));
    g_burstOn.store(GetPrivateProfileIntW(L"wave", L"burston", 0, path) != 0);
    if (kps < kMinKps) kps = kMinKps;
    if (kps > kMaxKps) kps = kMaxKps;
    g_targetKps.store(kps);
    g_mode.store(mode == MODE_HOLD ? MODE_HOLD : MODE_TOGGLE);
    if (bind > 0 && bind != VK_LBUTTON) g_bindVk.store(bind);
    if (boost > 0 && boost != VK_LBUTTON) g_boostVk.store(boost);
    int th = (int)GetPrivateProfileIntW(L"wave", L"theme", 0, path);
    g_theme = th;
    unsigned acc = (unsigned)GetPrivateProfileIntW(L"wave", L"accent", (int)RGB(40, 220, 210), path);
    unsigned bg = (unsigned)GetPrivateProfileIntW(L"wave", L"bg", (int)RGB(8, 12, 16), path);
    if (acc == (unsigned)RGB(255, 120, 180)) acc = (unsigned)RGB(255, 198, 214);
    C_ACCENT = (COLORREF)acc;
    C_GREEN = C_ACCENT;
    apply_background((COLORREF)bg);
    g_topmost.store(GetPrivateProfileIntW(L"wave", L"top", 0, path) != 0);
    g_sound.store(false);
    g_efKeys.store(GetPrivateProfileIntW(L"wave", L"efkeys", 1, path) != 0);
    g_cpsMode.store(GetPrivateProfileIntW(L"wave", L"cpsmode", 0, path) != 0);
    g_lang.store(GetPrivateProfileIntW(L"wave", L"lang", 0, path) == 1 ? 1 : 0);
    for (int i = 0; i < kExtraSlots; ++i) {
        wchar_t nm[8];
        swprintf(nm, 8, L"ek%d", i);
        set_extra_slot(i, (int)GetPrivateProfileIntW(L"wave", nm, i == 0 ? 'E' : (i == 1 ? 'F' : 0), path));
    }
    wcscpy(g_loginMsg, TR(L"Entre ta cle d'acces pour continuer", L"Enter your access key to continue"));
}

static void toggle_lang() {
    const wchar_t *frd = L"Entre ta cle d'acces pour continuer";
    const wchar_t *end = L"Enter your access key to continue";
    bool wasDefault = !wcscmp(g_loginMsg, frd) || !wcscmp(g_loginMsg, end);
    int nl = g_lang.load() == 1 ? 0 : 1;
    g_lang.store(nl);
    if (wasDefault) wcscpy(g_loginMsg, nl == 1 ? end : frd);
    wchar_t path[MAX_PATH];
    ini_path(path);
    WritePrivateProfileStringW(L"wave", L"lang", nl == 1 ? L"1" : L"0", path);
    log_line(TR(L"Langue : Francais", L"Language: English"));
    if (g_hwnd) InvalidateRect(g_hwnd, nullptr, FALSE);
}

static LRESULT CALLBACK NoBeepEditProc(HWND h, UINT m, WPARAM w, LPARAM l, UINT_PTR, DWORD_PTR) {
    if (m == WM_CHAR && (w == VK_RETURN || w == VK_ESCAPE || w == VK_TAB)) return 0;
    return DefSubclassProc(h, m, w, l);
}

static LRESULT CALLBACK WndProc(HWND h, UINT m, WPARAM w, LPARAM l) {
    switch (m) {
    case WM_CREATE: {
        g_fontSm = CreateFontW(-13, 0, 0, 0, FW_NORMAL, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI");
        g_font = CreateFontW(-15, 0, 0, 0, FW_NORMAL, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI");
        g_fontMd = CreateFontW(-16, 0, 0, 0, FW_SEMIBOLD, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI");
        g_fontTab = CreateFontW(-14, 0, 0, 0, FW_SEMIBOLD, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI");
        g_fontBig = CreateFontW(-42, 0, 0, 0, FW_SEMIBOLD, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI");
        g_fontTitle = CreateFontW(-28, 0, 0, 0, FW_SEMIBOLD, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI");
        g_brEdit = CreateSolidBrush(C_PANEL);
        layout_rects();
        load_ini();

        g_editKey = CreateWindowExW(0, L"EDIT", L"",
            WS_CHILD | WS_VISIBLE | ES_CENTER | ES_AUTOHSCROLL,
            (kWinW - 340) / 2, 238, 340, 24, h, (HMENU)60, nullptr, nullptr);
        SendMessageW(g_editKey, WM_SETFONT, (WPARAM)g_fontMd, TRUE);
        SetWindowSubclass(g_editKey, NoBeepEditProc, 1, 0);

        g_editKps = CreateWindowExW(0, L"EDIT", L"12",
            WS_CHILD | ES_CENTER,
            kWinW - 116, 228, 80, 28, h, (HMENU)50, nullptr, nullptr);
        SendMessageW(g_editKps, WM_SETFONT, (WPARAM)g_fontMd, TRUE);
        SetWindowSubclass(g_editKps, NoBeepEditProc, 2, 0);
        wchar_t t[16];
        swprintf(t, 16, L"%d", g_targetKps.load());
        SetWindowTextW(g_editKps, t);

        if (!resume_license()) {
            ShowWindow(g_editKps, SW_HIDE);
            ShowWindow(g_editKey, SW_SHOW);
        } else {
            ShowWindow(g_editKey, SW_HIDE);
            ShowWindow(g_editKps, SW_SHOW);
        }

        SetTimer(h, 1, 400, nullptr);
        SetTimer(h, 2, 20, nullptr);
        return 0;
    }
    case WM_VORTEX_TOGGLE_HIDE:
        ShowWindow(h, IsWindowVisible(h) ? SW_HIDE : SW_SHOW);
        return 0;
    case WM_ERASEBKGND:
        return 1;
    case WM_PAINT:
        paint(h);
        return 0;
    case WM_CTLCOLOREDIT: {
        HDC dc = (HDC)w;
        SetBkColor(dc, C_PANEL);
        SetTextColor(dc, C_TEXT);
        return (LRESULT)g_brEdit;
    }
    case WM_COMMAND:
        if (LOWORD(w) == 50 && (HIWORD(w) == EN_CHANGE || HIWORD(w) == EN_KILLFOCUS) && g_editKps) {
            wchar_t txt[16] = {};
            GetWindowTextW(g_editKps, txt, 16);
            int v = _wtoi(txt);
            if (v > kMaxKps) v = kMaxKps;
            if (v >= kMinKps && v != g_targetKps.load()) {
                g_targetKps.store(v);
                if (g_hwnd) InvalidateRect(g_hwnd, nullptr, FALSE);
            }
        }
        if (LOWORD(w) == 60 && HIWORD(w) == EN_CHANGE) {
            wcscpy(g_loginMsg, TR(L"Entre ta cle d'acces pour continuer", L"Enter your access key to continue"));
        }
        return 0;
    case WM_LBUTTONDOWN: {
        int x = GET_X_LPARAM(l), y = GET_Y_LPARAM(l);
        if (hit(rcCloseBtn, x, y)) { DestroyWindow(h); return 0; }
        if (hit(rcMinBtn, x, y)) { ShowWindow(h, SW_MINIMIZE); return 0; }

        if (!g_unlocked.load()) {
            if (hit(rcConnect, x, y)) { try_connect(); return 0; }
            if (hit(rcLangLogin, x, y)) { toggle_lang(); return 0; }
            ReleaseCapture();
            SendMessageW(h, WM_NCLBUTTONDOWN, HTCAPTION, l);
            return 0;
        }

        for (int i = 0; i < 5; ++i) if (hit(rcTab[i], x, y)) {
            g_tab = i;
            g_waitingSlot.store(-1);
            ShowWindow(g_editKps, (g_tab == TAB_CORE) ? SW_SHOW : SW_HIDE);
            InvalidateRect(h, nullptr, FALSE);
            return 0;
        }
        if (g_tab == TAB_PROFILES) {
            if (g_lifetime.load()) {
                for (int i = 0; i < kThemeCount; ++i) if (hit(rcTheme[i], x, y)) {
                    apply_theme(i);
                    wchar_t msg[48];
                    swprintf(msg, 48, L"Theme -> %s", kThemeNames[i]);
                    log_line(msg);
                    return 0;
                }
                for (int i = 0; i < kBgCount; ++i) if (hit(rcBg[i], x, y)) {
                    g_bgId = i;
                    apply_background(kBgPresets[i]);
                    log_line(TR(L"Fond change", L"Background changed"));
                    return 0;
                }
                if (hit(rcPickAccent, x, y)) {
                    COLORREF c = C_ACCENT;
                    if (pick_color(&c)) {
                        apply_accent(c);
                        log_line(TR(L"Couleur theme perso", L"Custom theme color"));
                    }
                    return 0;
                }
                if (hit(rcPickBg, x, y)) {
                    COLORREF c = C_BG;
                    if (pick_color(&c)) {
                        apply_background(c);
                        log_line(TR(L"Couleur fond perso", L"Custom background color"));
                    }
                    return 0;
                }
            }
        }
        if (g_tab == TAB_POWER && hit(rcEfBtn, x, y)) {
            g_efKeys.store(!g_efKeys.load());
            log_line(g_efKeys.load() ? TR(L"Touches + clic on", L"Keys + click on") : TR(L"Touches + clic off", L"Keys + click off"));
            InvalidateRect(h, nullptr, FALSE);
            return 0;
        }
        if (g_tab == TAB_POWER && hit(rcBurstToggle, x, y)) {
            g_burstOn.store(!g_burstOn.load());
            g_burst.store(100);
            log_line(g_burstOn.load() ? L"BURST ON" : L"BURST OFF");
            InvalidateRect(h, nullptr, FALSE);
            return 0;
        }
        if (g_tab == TAB_POWER) {
            for (int i = 0; i < kExtraSlots; ++i) if (hit(rcSlot[i], x, y)) {
                g_waitingBind.store(false);
                g_waitingBoost.store(false);
                g_macroOn.store(false);
                g_waitingSlot.store(i);
                g_waitSince = GetTickCount();
                wchar_t msg[64];
                swprintf(msg, 64, TR(L"Touche %d -> appuie sur une touche", L"Key %d -> press a key"), i + 1);
                log_line(msg);
                InvalidateRect(h, nullptr, FALSE);
                return 0;
            }
        }
        if (g_tab == TAB_BINDS) {
            if (hit(rcTop, x, y)) {
                g_topmost.store(!g_topmost.load());
                apply_topmost();
                log_line(g_topmost.load() ? TR(L"Toujours devant on", L"Always on top on") : TR(L"Toujours devant off", L"Always on top off"));
                InvalidateRect(h, nullptr, FALSE);
                return 0;
            }
            for (int i = 0; i < 3; ++i) if (hit(rcProf[i], x, y)) {
                if (GetKeyState(VK_SHIFT) & 0x8000) save_profile(i);
                else load_profile(i);
                return 0;
            }
        }
        if (g_tab == TAB_PROFILES && hit(rcLang, x, y)) { toggle_lang(); return 0; }
        if (g_tab == TAB_PROFILES && hit(rcChangeKey, x, y)) {
            save_ini();
            if (g_editKey) SetWindowTextW(g_editKey, L"");
            lock_session(TR(L"Nouvelle cle : colle-la puis SE CONNECTER", L"New key: paste it then CONNECT"));
            g_tab = TAB_CORE;
            if (g_editKey) SetFocus(g_editKey);
            log_line(TR(L"Session fermee, changement de cle", L"Session closed, changing key"));
            return 0;
        }
        if (g_tab == TAB_RATE) {
            RECT kpsBtn = {120, 200, 340, 280};
            RECT cpsBtn = {420, 200, 640, 280};
            if (hit(kpsBtn, x, y)) {
                g_cpsMode.store(false);
                log_line(TR(L"Mode KPS (touches + clic)", L"KPS mode (keys + click)"));
                InvalidateRect(h, nullptr, FALSE);
                return 0;
            }
            if (hit(cpsBtn, x, y)) {
                g_cpsMode.store(true);
                log_line(TR(L"Mode CPS (clics seulement)", L"CPS mode (clicks only)"));
                InvalidateRect(h, nullptr, FALSE);
                return 0;
            }
        }
        if (g_tab == TAB_CORE) {
            if (hit(rcReset, x, y)) {
                g_logCount = 0;
                log_line(L"LOGS CLEARED");
                return 0;
            }
            if (hit(rcHold, x, y)) { g_mode.store(MODE_HOLD); log_line(L"MODE -> Hold"); return 0; }
            if (hit(rcToggle, x, y)) { g_mode.store(MODE_TOGGLE); log_line(L"MODE -> Toggle"); return 0; }
            if (hit(rcBindBtn, x, y)) {
                g_waitingBind.store(true);
                g_waitingSlot.store(-1);
                g_waitingBoost.store(false);
                g_macroOn.store(false);
                g_waitSince = GetTickCount();
                log_line(TR(L"BIND -> bouton souris ou touche", L"BIND -> mouse button or key"));
                InvalidateRect(h, nullptr, FALSE);
                return 0;
            }
            if (hit(rcBoostBtn, x, y)) {
                g_burstOn.store(!g_burstOn.load());
                g_burst.store(8);
                log_line(g_burstOn.load() ? L"BURST ON" : L"BURST OFF");
                InvalidateRect(h, nullptr, FALSE);
                return 0;
            }
            RECT slHit = rcSlider;
            InflateRect(&slHit, 8, 12);
            if (hit(slHit, x, y)) {
                g_sliderDrag = true;
                SetCapture(h);
                set_kps(kps_from_slider(x));
                InvalidateRect(h, nullptr, FALSE);
                return 0;
            }
        }
        ReleaseCapture();
        SendMessageW(h, WM_NCLBUTTONDOWN, HTCAPTION, l);
        return 0;
    }
    case WM_MOUSEMOVE: {
        int x = GET_X_LPARAM(l), y = GET_Y_LPARAM(l);
        bool hm = hit(rcMinBtn, x, y), hc = hit(rcCloseBtn, x, y);
        bool hcon = !g_unlocked.load() && hit(rcConnect, x, y);
        if (hm != g_hoverMin || hc != g_hoverClose || hcon != g_hoverConnect) {
            g_hoverMin = hm; g_hoverClose = hc; g_hoverConnect = hcon;
            InvalidateRect(h, nullptr, FALSE);
        }
        if (g_sliderDrag) {
            set_kps(kps_from_slider(x));
            InvalidateRect(h, nullptr, FALSE);
        }
        return 0;
    }
    case WM_LBUTTONUP:
        if (g_sliderDrag || g_burstDrag) {
            g_sliderDrag = false;
            g_burstDrag = false;
            ReleaseCapture();
        }
        return 0;
    case WM_KEYDOWN:
        if (!g_unlocked.load() && w == VK_RETURN) {
            try_connect();
            return 0;
        }
        if (is_bind_vk((int)w) || (int)w == g_panicVk.load() || (int)w == g_hideVk.load())
            return 0;
        break;
    case WM_CHAR:
    case WM_SYSCHAR:
    case WM_DEADCHAR:
    case WM_SYSDEADCHAR:
        return 0;
    case WM_MENUCHAR:
        return MAKELRESULT(0, MNC_CLOSE);
    case WM_SYSKEYDOWN:
    case WM_SYSKEYUP:
        if (is_bind_vk((int)w) || (int)w == g_panicVk.load() || (int)w == g_hideVk.load())
            return 0;
        break;
    case WM_SYSCOMMAND:
        if ((w & 0xFFF0) == SC_KEYMENU) return 0;
        break;
    case WM_RBUTTONDOWN:
    case WM_MBUTTONDOWN:
    case WM_XBUTTONDOWN:
        if (g_waitingBind.load() || g_waitingBoost.load()) {
            int vk = VK_RBUTTON;
            if (m == WM_MBUTTONDOWN) vk = VK_MBUTTON;
            if (m == WM_XBUTTONDOWN) vk = (GET_XBUTTON_WPARAM(w) == XBUTTON1) ? VK_XBUTTON1 : VK_XBUTTON2;
            accept_captured(vk);
            InvalidateRect(h, nullptr, FALSE);
            return 0;
        }
        break;
    case WM_TIMER:
        if (w == 1 && IsWindowVisible(h) && !IsIconic(h)) InvalidateRect(h, nullptr, FALSE);
        if (w == 2 && (g_waitingBind.load() || g_waitingBoost.load())) {
            if (GetTickCount() - g_waitSince < 160) return 0;
            const int mouseVk[] = { VK_RBUTTON, VK_MBUTTON, VK_XBUTTON1, VK_XBUTTON2 };
            for (int i = 0; i < 4; ++i) {
                if (vk_held(mouseVk[i])) {
                    accept_captured(mouseVk[i]);
                    InvalidateRect(h, nullptr, FALSE);
                    return 0;
                }
            }
            for (int vk = 0x08; vk <= 0xFE; ++vk) {
                if (vk_held(vk)) {
                    accept_captured(vk);
                    InvalidateRect(h, nullptr, FALSE);
                    break;
                }
            }
        }
        return 0;
    case WM_DESTROY:
        save_ini();
        g_running.store(false);
        KillTimer(h, 1);
        KillTimer(h, 2);
        rbx_bypass_stop();
        if (g_font) DeleteObject(g_font);
        if (g_fontSm) DeleteObject(g_fontSm);
        if (g_fontMd) DeleteObject(g_fontMd);
        if (g_fontBig) DeleteObject(g_fontBig);
        if (g_fontTab) DeleteObject(g_fontTab);
        if (g_fontTitle) DeleteObject(g_fontTitle);
        if (g_brEdit) DeleteObject(g_brEdit);
        if (g_hookTid) PostThreadMessageW(g_hookTid, WM_QUIT, 0, 0);
        PostQuitMessage(0);
        return 0;
    }
    return DefWindowProcW(h, m, w, l);
}

int WINAPI wWinMain(HINSTANCE inst, HINSTANCE, PWSTR, int) {
    FreeConsole();
    SystemParametersInfoW(SPI_SETBEEP, FALSE, nullptr, 0);
    InitializeCriticalSection(&g_logCs);
    g_wake = CreateEventW(nullptr, FALSE, FALSE, nullptr);
    {
        struct PPT { ULONG Version; ULONG ControlMask; ULONG StateMask; } pt = { 1, 0x1 | 0x4, 0 };
        typedef BOOL (WINAPI *SetProcInfo_t)(HANDLE, int, LPVOID, DWORD);
        HMODULE k32 = GetModuleHandleW(L"kernel32.dll");
        SetProcInfo_t spi = k32 ? (SetProcInfo_t)GetProcAddress(k32, "SetProcessInformation") : nullptr;
        if (spi) spi(GetCurrentProcess(), 4, &pt, sizeof(pt));
    }
    SetPriorityClass(GetCurrentProcess(), NORMAL_PRIORITY_CLASS);
    timeBeginPeriod(1);

    WNDCLASSEXW wc = {};
    wc.cbSize = sizeof(wc);
    wc.lpfnWndProc = WndProc;
    wc.hInstance = inst;
    wc.hCursor = LoadCursor(nullptr, IDC_ARROW);
    wc.hbrBackground = (HBRUSH)CreateSolidBrush(C_BG);
    wc.lpszClassName = kClassName;
    wc.hIcon = LoadIcon(nullptr, IDI_APPLICATION);
    RegisterClassExW(&wc);

    g_hwnd = CreateWindowExW(WS_EX_APPWINDOW, kClassName, L"Vortex2.1",
                             WS_POPUP | WS_MINIMIZEBOX,
                             CW_USEDEFAULT, CW_USEDEFAULT, kWinW, kWinH,
                             nullptr, nullptr, inst, nullptr);
    if (!g_hwnd) {
        MessageBoxW(nullptr, TR(L"Impossible de creer la fenetre Vortex2.1.", L"Unable to create the Vortex2.1 window."), L"Vortex2.1", MB_ICONERROR);
        timeEndPeriod(1);
        return 1;
    }

    HRGN rgn = CreateRoundRectRgn(0, 0, kWinW + 1, kWinH + 1, 20, 20);
    SetWindowRgn(g_hwnd, rgn, TRUE);

    enum { DWMWA_WINDOW_CORNER_PREFERENCE = 33 };
    int pref = 2;
    DwmSetWindowAttribute(g_hwnd, DWMWA_WINDOW_CORNER_PREFERENCE, &pref, sizeof(pref));

    ShowWindow(g_hwnd, SW_SHOW);
    apply_topmost();
    UpdateWindow(g_hwnd);
    HANDLE hth = CreateThread(nullptr, 0, hook_thread, nullptr, 0, &g_hookTid);

    HANDLE th = CreateThread(nullptr, 0, clicker_thread, nullptr, 0, nullptr);

    MSG msg;
    while (GetMessageW(&msg, nullptr, 0, 0) > 0) {
        if (g_editKey && IsWindowVisible(g_editKey) && msg.message == WM_KEYDOWN && msg.wParam == VK_RETURN) {
            try_connect();
            continue;
        }
        if (g_unlocked.load() && (msg.message == WM_KEYDOWN || msg.message == WM_KEYUP || msg.message == WM_CHAR || msg.message == WM_SYSKEYDOWN || msg.message == WM_SYSKEYUP || msg.message == WM_SYSCHAR)) {
            int vk = (int)msg.wParam;
            if (is_bind_vk(vk) || vk == g_panicVk.load() || vk == g_hideVk.load())
                continue;
    
        }
        TranslateMessage(&msg);
        DispatchMessageW(&msg);
    }

    g_running.store(false);
    if (g_wake) SetEvent(g_wake);
    if (th) {
        WaitForSingleObject(th, 1500);
        CloseHandle(th);
    }
    if (hth) { WaitForSingleObject(hth, 500); CloseHandle(hth); }
    if (g_wake) CloseHandle(g_wake);
    DeleteCriticalSection(&g_logCs);
    timeEndPeriod(1);
    return 0;
}

int WINAPI WinMain(HINSTANCE inst, HINSTANCE prev, LPSTR, int show) {
    FreeConsole();
    return wWinMain(inst, prev, GetCommandLineW(), show);
}
