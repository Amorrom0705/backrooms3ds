/*
 * BACKROOMS: EL TIO RAUL
 * Juego 3D en primera persona (raycaster propio, render por software).
 * Unica dependencia: libX11 (+ libpulse-simple o libasound opcionales para el sonido).
 *
 * Compilar:  gcc -O2 -o backrooms.x86_64 backrooms.c -lX11 -lm -lpthread -ldl
 */

#include <3ds.h>
#pragma GCC optimize ("O3", "fast-math")
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include "font.h"

#define MAXW 400
#define MAXH 240
static int g_rw = 400, g_rh = 240;
#define RW g_rw
#define RH g_rh
#define MW 56
#define MH 56
#define TS 64
#define PL 0.8333f
#define PI_F 3.14159265f
#define TAU_F 6.2831853f
#define SR 22050

/* ============================================================ utilidades */
static uint32_t rs = 2463534242u;
static uint32_t rnd32(void) { rs ^= rs << 13; rs ^= rs >> 17; rs ^= rs << 5; return rs; }
static int rnd(int n) { return (int)(rnd32() % (uint32_t)n); }
static float frnd(void) { return (rnd32() & 0xFFFFFF) / 16777216.0f; }
static uint32_t hash32(uint32_t x) {
    x ^= x >> 16; x *= 0x7feb352dU; x ^= x >> 15; x *= 0x846ca68bU; x ^= x >> 16; return x;
}
static float hash2(int x, int y, int s) {
    return (hash32((uint32_t)x * 374761393u + (uint32_t)y * 668265263u + (uint32_t)s * 2246822519u) & 0xFFFF) / 65535.0f;
}
static float vnoiseP(float x, float y, int per, int s) {
    int xi = (int)floorf(x), yi = (int)floorf(y);
    float fx = x - xi, fy = y - yi;
    fx = fx * fx * (3 - 2 * fx); fy = fy * fy * (3 - 2 * fy);
    int x0 = ((xi % per) + per) % per, x1 = (x0 + 1) % per;
    int y0 = ((yi % per) + per) % per, y1 = (y0 + 1) % per;
    float a = hash2(x0, y0, s), b = hash2(x1, y0, s), c = hash2(x0, y1, s), d = hash2(x1, y1, s);
    return (a + (b - a) * fx) + ((c + (d - c) * fx) - (a + (b - a) * fx)) * fy;
}
static inline int clampi(int v, int lo, int hi) { return v < lo ? lo : (v > hi ? hi : v); }
static inline float clampf(float v, float lo, float hi) { return v < lo ? lo : (v > hi ? hi : v); }
static inline uint32_t RGB(int r, int g, int b) {
    return ((uint32_t)clampi(r, 0, 255) << 16) | ((uint32_t)clampi(g, 0, 255) << 8) | (uint32_t)clampi(b, 0, 255);
}
static inline uint32_t shade(uint32_t c, float f) {
    int fi = (int)(f * 256.0f); if (fi < 0) fi = 0; if (fi > 420) fi = 420;
    int r = (((c >> 16) & 255) * fi) >> 8, g = (((c >> 8) & 255) * fi) >> 8, b = ((c & 255) * fi) >> 8;
    if (r > 255) r = 255;
    if (g > 255) g = 255;
    if (b > 255) b = 255;
    return ((uint32_t)r << 16) | ((uint32_t)g << 8) | (uint32_t)b;
}
static inline uint32_t blend(uint32_t d, uint32_t s, int a) {
    a += a >> 7; int ia = 256 - a;
    int r = ((((d >> 16) & 255) * ia) + (((s >> 16) & 255) * a)) >> 8;
    int g = ((((d >> 8) & 255) * ia) + (((s >> 8) & 255) * a)) >> 8;
    int b = (((d & 255) * ia) + ((s & 255) * a)) >> 8;
    return ((uint32_t)r << 16) | ((uint32_t)g << 8) | (uint32_t)b;
}

/* ============================================================ estado global */
static uint32_t fbmem[MAXW * MAXH];
static uint32_t *fb = fbmem;
static float zbuf[MAXW];
static float shakeJ;
static float inFw, inSt, inTurn;
static uint8_t map[MH][MW];      /* 0 suelo, 1 pared, 3 puerta de salida */
static int distS[MH][MW];        /* BFS desde el spawn */
static int distP[MH][MW];        /* BFS desde el jugador */
static int explored[MH][MW];

enum { ST_TITLE, ST_PLAY, ST_PAUSE, ST_DEAD, ST_WIN };
static int state = ST_TITLE;

static float px, py, yaw, pitchPx, bobPhase, bobAmt, stepAcc, stamina = 1.0f;
static int exhausted, moving, sprinting;
static float gt, deadT, winT;
static int bottles, doorOpen, doorX, doorY;
static float bx[3], by[3]; static int bgot[3];
static float rx, ry, raulTimer, raulTalkT, raulStepAcc, raulStuckT, raulLX, raulLY, raulAnim;
static int raulActive;
static int showMap;
static float fear, fearS;
static float gfl = 1.0f, nextCut, cutT;
static int kW, kA, kS, kD, kL, kR, kShift;
static uint32_t gameSeed;
static float flowT;
static int pathDistRaul;
static float raulAware, lastKX, lastKY, wanderT; static int wasAware, rtx = -1, rty = -1; static int distR[MH][MW];

/* ============================================================ audio compartido */
typedef struct {
    volatile int step, rstep, pickup, death, win, voice, door, cut;
    volatile int voiceSyl;
    volatile float voiceGain, voicePan, fear, rdist, rpan, hum, master;
} AudioShared;
static AudioShared AS = { .master = 1.0f, .hum = 1.0f };

/* ============================================================ texturas */
static uint32_t T_wall[3][TS * TS], T_door[2][TS * TS], T_floor[TS * TS], T_ceil[TS * TS], T_panel[TS * TS];

static void gen_wall(int v) {
    int br = 198, bg = 178, bb = 86;
    if (v == 1) { br = 207; bg = 187; bb = 93; }
    if (v == 2) { br = 189; bg = 168; bb = 78; }
    for (int y = 0; y < TS; y++) for (int x = 0; x < TS; x++) {
        float n1 = vnoiseP(x / 4.0f, y / 4.0f, 16, v + 10);
        float n2 = hash2(x, y, v + 3);
        float r = br, g = bg, b = bb;
        float d = 0;
        if ((x % 16) >= 8) d -= 6;
        if (x % 8 == 0) d -= 16;
        int dx = (x % 16) - 8, dy = (y % 16) - 8;
        int m = abs(dx) + abs(dy);
        if (m >= 4 && m <= 5) d -= 9;
        d += (n2 - 0.5f) * 12.0f + (n1 - 0.5f) * 20.0f;
        float streak = vnoiseP(x / 2.0f, 0.5f, 32, 77 + v);
        float yy = y / 63.0f;
        d -= yy * yy * yy * 38.0f * streak;
        r += d; g += d; b += d * 1.1f;
        float st = vnoiseP(x / 8.0f, y / 8.0f, 8, v * 5 + 3);
        if (st > 0.66f) { float k = (st - 0.66f) * 130.0f; r -= k; g -= k * 1.25f; b -= k * 1.9f; }
        if (y >= 57) {
            float k = (n2 - 0.5f) * 14.0f;
            r = 112 + k; g = 92 + k; b = 52 + k;
            if (y == 57) { r = 70; g = 58; b = 30; }
        }
        T_wall[v][y * TS + x] = RGB((int)r, (int)g, (int)b);
    }
}
static void gen_door(void) {
    for (int y = 0; y < TS; y++) for (int x = 0; x < TS; x++) {
        float n = hash2(x, y, 41) * 10.0f;
        int r = 62 + (int)n, g = 78 + (int)n, b = 68 + (int)n;
        if (x < 4 || x > 59 || y < 3) { r = 30; g = 38; b = 34; }
        if (y >= 33 && y <= 36 && x > 8 && x < 56) { r = 150; g = 150; b = 155; }
        if (y >= 5 && y <= 19 && x >= 12 && x <= 51) { r = 20; g = 175; b = 80; }
        if (y >= 5 && y <= 19 && x >= 12 && x <= 51 && (x == 12 || x == 51 || y == 5 || y == 19)) { r = 12; g = 110; b = 50; }
        T_door[0][y * TS + x] = RGB(r, g, b);
    }
    /* hombrecillo corriendo, en blanco */
    for (int y = 7; y < 18; y++) for (int x = 18; x < 46; x++) {
        int hx = x - 32, hy = y - 7; int w = 0;
        if (hx * hx + (hy - 1) * (hy - 1) <= 2) w = 1;
        if (abs(hx - (hy - 3) / 2) <= 0 && hy >= 3 && hy <= 7) w = 1;
        if (hy == 5 && hx >= -3 && hx <= 3) w = 1;
        if ((hy == 8 && hx >= -1 && hx <= 1) || (hy == 9 && abs(hx) == 2) || (hy == 10 && abs(hx) == 3)) w = 1;
        if (x >= 38 && x <= 46 && y == 12) w = 1;
        if (x == 46 && y >= 10 && y <= 14 && (x - 46 + abs(y - 12)) == 0) w = 1;
        if (x >= 43 && x <= 45 && abs(y - 12) == (46 - x) - 0 && y != 12) w = 1;
        if (w) T_door[0][y * TS + x] = RGB(250, 250, 250);
    }
    for (int y = 25; y < 31; y++) for (int x = 48; x < 54; x++) T_door[0][y * TS + x] = RGB(220, 30, 30);
    for (int y = 0; y < TS; y++) for (int x = 0; x < TS; x++) {
        float dx = (x - 32) / 32.0f, dy = (y - 32) / 36.0f;
        float d = sqrtf(dx * dx + dy * dy);
        float k = 1.0f - d * 0.45f;
        int r = (int)(255 * k), g = (int)(252 * k), b = (int)(232 * k);
        if (x < 3 || x > 60 || y < 2) { r = 40; g = 60; b = 50; }
        T_door[1][y * TS + x] = RGB(r, g, b);
    }
}
static void gen_floor(void) {
    for (int y = 0; y < TS; y++) for (int x = 0; x < TS; x++) {
        float n = hash2(x, y, 5), n2 = hash2(x >> 1, y, 9);
        float lo = vnoiseP(x / 16.0f, y / 16.0f, 4, 6);
        float d = (n - 0.5f) * 26.0f + (n2 - 0.5f) * 10.0f + (lo - 0.5f) * 34.0f;
        float wet = vnoiseP(x / 8.0f, y / 8.0f, 8, 12);
        if (wet > 0.7f) d -= (wet - 0.7f) * 90.0f;
        T_floor[y * TS + x] = RGB((int)(148 + d), (int)(124 + d), (int)(58 + d * 0.8f));
    }
}
static void gen_ceil(void) {
    for (int y = 0; y < TS; y++) for (int x = 0; x < TS; x++) {
        float n = hash2(x, y, 21);
        float d = (n - 0.5f) * 14.0f;
        if (n > 0.97f) d -= 40;
        int r = 198 + (int)d, g = 192 + (int)d, b = 160 + (int)d;
        float st = vnoiseP(x / 16.0f, y / 16.0f, 4, 33);
        if (st > 0.68f) { float k = (st - 0.68f) * 110.0f; r -= (int)k; g -= (int)(k * 1.2f); b -= (int)(k * 1.8f); }
        if (x == 0 || y == 0) { r = 110; g = 108; b = 92; }
        else if (x == 1 || y == 1) { r += 12; g += 12; b += 12; }
        T_ceil[y * TS + x] = RGB(r, g, b);
        T_panel[y * TS + x] = RGB(r, g, b);
    }
    for (int y = 10; y < 54; y++) for (int x = 6; x < 58; x++) {
        int edge = (x == 6 || x == 57 || y == 10 || y == 53);
        uint32_t c;
        if (edge) c = RGB(95, 95, 85);
        else {
            int tube = (y >= 18 && y <= 27) || (y >= 36 && y <= 45);
            c = tube ? RGB(255, 255, 246) : RGB(232, 228, 200);
            c |= 0xFF000000u;
        }
        T_panel[y * TS + x] = c;
    }
}

/* ============================================================ sprites procedurales */
typedef struct { int w, h; uint32_t *p; } Cv;
static void cv_px(Cv *c, int x, int y, uint32_t col) {
    if (x < 0 || y < 0 || x >= c->w || y >= c->h) return;
    c->p[y * c->w + x] = 0xFF000000u | col;
}
static void cv_ell(Cv *c, float cx, float cy, float rx_, float ry_, uint32_t col) {
    for (int y = (int)floorf(cy - ry_); y <= (int)ceilf(cy + ry_); y++)
        for (int x = (int)floorf(cx - rx_); x <= (int)ceilf(cx + rx_); x++) {
            float dx = (x + 0.5f - cx) / rx_, dy = (y + 0.5f - cy) / ry_;
            if (dx * dx + dy * dy <= 1.0f) cv_px(c, x, y, col);
        }
}
static void cv_rect(Cv *c, int x0, int y0, int x1, int y1, uint32_t col) {
    for (int y = y0; y < y1; y++) for (int x = x0; x < x1; x++) cv_px(c, x, y, col);
}
static void cv_line(Cv *c, float x0, float y0, float x1, float y1, float th, uint32_t col) {
    float l = hypotf(x1 - x0, y1 - y0); int n = (int)(l * 2) + 1;
    for (int i = 0; i <= n; i++) {
        float t = (float)i / n;
        cv_ell(c, x0 + (x1 - x0) * t, y0 + (y1 - y0) * t, th / 2, th / 2, col);
    }
}
static void cv_outline(Cv *c) {
    uint32_t *cp = malloc(sizeof(uint32_t) * c->w * c->h);
    memcpy(cp, c->p, sizeof(uint32_t) * c->w * c->h);
    for (int y = 0; y < c->h; y++) for (int x = 0; x < c->w; x++) {
        if ((cp[y * c->w + x] >> 24) < 255) continue;
        int edge = 0;
        if (x == 0 || y == 0 || x == c->w - 1 || y == c->h - 1) edge = 1;
        else if ((cp[y * c->w + x - 1] >> 24) == 0 || (cp[y * c->w + x + 1] >> 24) == 0 ||
                 (cp[(y - 1) * c->w + x] >> 24) == 0 || (cp[(y + 1) * c->w + x] >> 24) == 0) edge = 1;
        if (edge) {
            uint32_t v = cp[y * c->w + x];
            c->p[y * c->w + x] = 0xFF000000u | shade(v & 0xFFFFFF, 0.38f);
        }
    }
    free(cp);
}

#define RAUL_W 72
#define RAUL_H 100
static uint32_t S_raul[2][RAUL_W * RAUL_H];
#define BOT_W 28
#define BOT_H 48
static uint32_t S_bottle[BOT_W * BOT_H];

static void gen_raul(int fr) {
    Cv c = { RAUL_W, RAUL_H, S_raul[fr] };
    memset(c.p, 0, sizeof(uint32_t) * RAUL_W * RAUL_H);
    const uint32_t SKIN = RGB(226, 174, 136), SKIN2 = RGB(196, 140, 104), HAIR = RGB(46, 34, 28);
    const uint32_t RED = RGB(176, 38, 44), RED2 = RGB(146, 28, 34), RED3 = RGB(200, 62, 62);
    const uint32_t TROU = RGB(88, 90, 106), SHOE = RGB(52, 36, 28);
    int lb = fr ? 95 : 91, rb = fr ? 91 : 95;
    /* piernas */
    cv_rect(&c, 24, 70, 36, lb, TROU); cv_rect(&c, 37, 70, 49, rb, TROU);
    cv_rect(&c, 36, 74, 37, 92, RGB(60, 62, 72));
    cv_ell(&c, 29, lb, 8, 3.6f, SHOE); cv_ell(&c, 44, rb, 8, 3.6f, SHOE);
    /* cuello */
    cv_rect(&c, 31, 30, 42, 39, SKIN2);
    /* brazo izquierdo (extendido para agarrarte) */
    float sw = fr ? 2.0f : -2.0f;
    cv_line(&c, 17, 43, 8, 52 + sw, 10, RED);
    cv_line(&c, 8, 52 + sw, 4, 38 + sw, 6.5f, SKIN);
    cv_ell(&c, 4, 34 + sw, 5, 5.5f, SKIN);
    cv_line(&c, 1.5f, 29 + sw, 2.5f, 32 + sw, 2, SKIN); cv_line(&c, 4.5f, 28 + sw, 4.5f, 31 + sw, 2, SKIN); cv_line(&c, 7.5f, 29 + sw, 6.5f, 32 + sw, 2, SKIN);
    /* torso / barriga (polo rojo) */
    cv_ell(&c, 36, 57, 22, 21, RED);
    cv_rect(&c, 16, 38, 57, 58, RED);
    cv_ell(&c, 18, 43, 6.5f, 6.5f, RED); cv_ell(&c, 55, 43, 6.5f, 6.5f, RED);
    cv_ell(&c, 28, 54, 10, 11, RED3);
    cv_line(&c, 36, 39, 36, 55, 1.4f, RED2);
    cv_px(&c, 36, 43, RGB(240, 230, 210)); cv_px(&c, 36, 48, RGB(240, 230, 210));
    cv_ell(&c, 31, 39, 5, 3, RED2); cv_ell(&c, 41, 39, 5, 3, RED2);
    cv_rect(&c, 24, 62, 49, 64, RED2);
    /* brazo derecho con chancla en alto */
    float sw2 = fr ? -2.0f : 2.0f;
    cv_line(&c, 55, 43, 63, 37, 10, RED);
    cv_line(&c, 63, 37, 64, 24 + sw2, 6.5f, SKIN);
    /* chancla */
    cv_ell(&c, 64, 11 + sw2, 5.5f, 10, RGB(40, 108, 205));
    cv_ell(&c, 64, 11 + sw2, 3.5f, 8, RGB(70, 140, 230));
    cv_line(&c, 64, 4 + sw2, 61, 13 + sw2, 1.6f, RGB(235, 235, 245));
    cv_line(&c, 64, 4 + sw2, 67, 13 + sw2, 1.6f, RGB(235, 235, 245));
    cv_ell(&c, 64, 22 + sw2, 5, 4.5f, SKIN);
    /* cabeza */
    cv_ell(&c, 24, 22, 3.2f, 4.6f, SKIN2); cv_ell(&c, 48, 22, 3.2f, 4.6f, SKIN2);
    cv_ell(&c, 36, 20, 13, 16, SKIN);
    cv_ell(&c, 25, 12, 3.4f, 5.2f, HAIR); cv_ell(&c, 47, 12, 3.4f, 5.2f, HAIR);
    cv_ell(&c, 34, 8, 6, 3, RGB(242, 204, 172));
    for (int y = 26; y < 36; y++) for (int x = 24; x < 49; x++) {
        float dx = (x - 36) / 13.0f, dy = (y - 20) / 16.0f;
        if (dx * dx + dy * dy <= 1.0f && hash2(x, y, 3) < 0.38f) cv_px(&c, x, y, RGB(172, 122, 94));
    }
    cv_ell(&c, 36, 23, 3.6f, 4.6f, RGB(214, 152, 114));
    cv_px(&c, 34, 26, RGB(120, 70, 56)); cv_px(&c, 38, 26, RGB(120, 70, 56));
    /* ojos furiosos */
    cv_ell(&c, 30, 17.5f, 4.3f, 3.4f, RGB(250, 250, 245)); cv_ell(&c, 42, 17.5f, 4.3f, 3.4f, RGB(250, 250, 245));
    cv_ell(&c, 31, 18, 1.7f, 1.9f, RGB(15, 10, 10)); cv_ell(&c, 41, 18, 1.7f, 1.9f, RGB(15, 10, 10));
    cv_line(&c, 24, 10, 34, 14.5f, 2.6f, RGB(28, 20, 16)); cv_line(&c, 48, 10, 38, 14.5f, 2.6f, RGB(28, 20, 16));
    /* bigote */
    cv_ell(&c, 36, 29, 10.5f, 3.2f, RGB(28, 20, 16));
    cv_line(&c, 27, 29, 24, 35, 2.2f, RGB(28, 20, 16)); cv_line(&c, 45, 29, 48, 35, 2.2f, RGB(28, 20, 16));
    /* boca gritando */
    float my = fr ? 36.5f : 35.5f, mry = fr ? 4.6f : 3.4f;
    cv_ell(&c, 36, my, 6.2f, mry, RGB(98, 12, 22));
    cv_rect(&c, 31, (int)(my - mry + 0.5f), 42, (int)(my - mry + 2.6f), RGB(244, 240, 224));
    cv_ell(&c, 36, my + mry - 1.5f, 3, 1.6f, RGB(200, 70, 80));
    cv_outline(&c);
}
static void gen_bottle(void) {
    Cv c = { BOT_W, BOT_H, S_bottle };
    memset(c.p, 0, sizeof(uint32_t) * BOT_W * BOT_H);
    for (int y = 0; y < BOT_H; y++) for (int x = 0; x < BOT_W; x++) {
        float dx = (x - 14) / 13.5f, dy = (y - 26) / 22.0f;
        float d = dx * dx + dy * dy;
        if (d < 1.0f) {
            int a = (int)(110.0f * (1.0f - d) * (1.0f - d));
            c.p[y * BOT_W + x] = ((uint32_t)a << 24) | RGB(255, 240, 150);
        }
    }
    cv_rect(&c, 12, 10, 17, 20, RGB(232, 230, 215));
    cv_rect(&c, 11, 6, 18, 10, RGB(60, 90, 205));
    cv_ell(&c, 14, 21, 6, 3, RGB(240, 238, 222));
    cv_rect(&c, 8, 21, 21, 42, RGB(240, 238, 222));
    cv_ell(&c, 14, 42, 6.5f, 3, RGB(240, 238, 222));
    cv_rect(&c, 8, 28, 21, 38, RGB(226, 84, 66));
    cv_ell(&c, 14.5f, 33, 3.4f, 2.6f, RGB(252, 242, 222));
    cv_line(&c, 9.5f, 23, 9.5f, 40, 1, RGB(255, 255, 255));
}

/* ============================================================ generacion de mapa */
static void divide(int x0, int y0, int x1, int y1, int depth) {
    int w = x1 - x0, h = y1 - y0;
    int canH = h >= 8, canV = w >= 8;
    if ((!canH && !canV) || (depth >= 2 && rnd(100) < 18)) {
        if (w >= 7 && h >= 7 && rnd(100) < 45)
            for (int y = y0 + 2; y < y1 - 1; y += 3) for (int x = x0 + 2; x < x1 - 1; x += 3) map[y][x] = 1;
        return;
    }
    int horiz;
    if (canH && !canV) horiz = 1; else if (canV && !canH) horiz = 0; else horiz = (h > w) ? 1 : (w > h) ? 0 : rnd(2);
    if (horiz) {
        int wy = y0 + 3 + rnd(h - 5);
        for (int x = x0; x < x1; x++) map[wy][x] = 1;
        int ng = 1 + (rnd(100) < 40);
        for (int k = 0; k < ng; k++) { int g = 1 + rnd(2); int gx = x0 + rnd(w - g + 1); for (int i = 0; i < g; i++) map[wy][gx + i] = 0; }
        divide(x0, y0, x1, wy, depth + 1); divide(x0, wy + 1, x1, y1, depth + 1);
    } else {
        int wx = x0 + 3 + rnd(w - 5);
        for (int y = y0; y < y1; y++) map[y][wx] = 1;
        int ng = 1 + (rnd(100) < 40);
        for (int k = 0; k < ng; k++) { int g = 1 + rnd(2); int gy = y0 + rnd(h - g + 1); for (int i = 0; i < g; i++) map[gy + i][wx] = 0; }
        divide(x0, y0, wx, y1, depth + 1); divide(wx + 1, y0, x1, y1, depth + 1);
    }
}

static int qx[MW * MH], qy[MW * MH];
static int passable8(int x, int y, int dx, int dy) {
    int nx = x + dx, ny = y + dy;
    if (nx < 0 || ny < 0 || nx >= MW || ny >= MH) return 0;
    if (map[ny][nx] != 0) return 0;
    if (dx && dy) { if (map[y][x + dx] != 0 || map[y + dy][x] != 0) return 0; }
    return 1;
}
static void bfs(int sx, int sy, int out[MH][MW]) {
    for (int y = 0; y < MH; y++) for (int x = 0; x < MW; x++) out[y][x] = 9999;
    if (sx < 0 || sy < 0 || sx >= MW || sy >= MH || map[sy][sx] != 0) return;
    int h = 0, t = 0; qx[t] = sx; qy[t++] = sy; out[sy][sx] = 0;
    while (h < t) {
        int x = qx[h], y = qy[h]; h++;
        for (int dy = -1; dy <= 1; dy++) for (int dx = -1; dx <= 1; dx++) {
            if (!dx && !dy) continue;
            if (!passable8(x, y, dx, dy)) continue;
            if (out[y + dy][x + dx] != 9999) continue;
            out[y + dy][x + dx] = out[y][x] + 1; qx[t] = x + dx; qy[t++] = y + dy;
        }
    }
}

static void genMap(void) {
    memset(map, 1, sizeof map);
    for (int y = 1; y < MH - 1; y++) for (int x = 1; x < MW - 1; x++) map[y][x] = 0;
    divide(1, 1, MW - 1, MH - 1, 0);
    for (int y = 2; y < MH - 2; y++) for (int x = 2; x < MW - 2; x++) if (map[y][x] == 1) {
        int hor = map[y][x - 1] == 1 && map[y][x + 1] == 1 && map[y - 1][x] == 0 && map[y + 1][x] == 0;
        int ver = map[y - 1][x] == 1 && map[y + 1][x] == 1 && map[y][x - 1] == 0 && map[y][x + 1] == 0;
        if ((hor || ver) && rnd(100) < 7) map[y][x] = 0;
    }
    /* quedarse solo con la mayor zona conectada */
    static int comp[MH][MW]; memset(comp, 0, sizeof comp);
    int best = 0, bestId = 0, id = 0;
    for (int y = 1; y < MH - 1; y++) for (int x = 1; x < MW - 1; x++) {
        if (map[y][x] != 0 || comp[y][x]) continue;
        id++; int h = 0, t = 0; qx[t] = x; qy[t++] = y; comp[y][x] = id;
        while (h < t) {
            int cx = qx[h], cy = qy[h]; h++;
            static const int d4[4][2] = { {1,0},{-1,0},{0,1},{0,-1} };
            for (int k = 0; k < 4; k++) {
                int nx = cx + d4[k][0], ny = cy + d4[k][1];
                if (map[ny][nx] == 0 && !comp[ny][nx]) { comp[ny][nx] = id; qx[t] = nx; qy[t++] = ny; }
            }
        }
        if (t > best) { best = t; bestId = id; }
    }
    for (int y = 0; y < MH; y++) for (int x = 0; x < MW; x++) if (map[y][x] == 0 && comp[y][x] != bestId) map[y][x] = 1;
}

/* ============================================================ iluminacion */
static float LS[18][18]; static unsigned char PT[18][18];
static void initLights(void) {
    for (int b = 0; b < 16; b++) for (int a = 0; a < 16; a++) {
        float r = hash2(a, b, gameSeed & 0xFFFF);
        PT[b + 1][a + 1] = r < 0.13f ? 2 : (r < 0.36f ? 1 : 0);
    }
}
static void updateLights(float t) {
    for (int b = 0; b < 16; b++) for (int a = 0; a < 16; a++) {
        int ty = PT[b + 1][a + 1]; float s = 1.0f;
        if (ty == 2) s = 0.0f;
        else if (ty == 1) {
            float sd = hash2(a, b, 7);
            float uu = t * (1.6f + sd * 2.4f) + sd * 10.0f; float u = uu - floorf(uu);
            s = (u < 0.09f) ? 0.15f : (u < 0.13f ? 0.7f : (u > 0.9f && u < 0.93f ? 0.0f : 1.0f));
        }
        LS[b + 1][a + 1] = s;
    }
}
static float fogLUT[1024];            /* exp(-d*0.075) para d = i/16 */
static inline float fogf_(float d) { int i = (int)(d * 16.0f); if (i > 1023) i = 1023; if (i < 0) i = 0; return fogLUT[i]; }
static float sinLUT[2048];
static inline float fsin(float x) { return sinLUT[(int)(x * 325.94932f) & 2047]; }
static inline float softclip(float x) { return x / (1.0f + fabsf(x)); }
static void initLUTs(void) {
    for (int i = 0; i < 1024; i++) fogLUT[i] = expf(-(i / 16.0f) * 0.075f);
    for (int i = 0; i < 2048; i++) sinLUT[i] = sinf(i * TAU_F / 2048.0f);
}
static inline float lightAt(float x, float y) {
    int a0 = (int)((x - 2.5f) * 0.25f + 64.0f) - 64, b0 = (int)((y - 2.5f) * 0.25f + 64.0f) - 64;
    float sum = 0;
    for (int j = 0; j < 2; j++) for (int i = 0; i < 2; i++) {
        int a = a0 + i, b = b0 + j;
        if (a < -1 || b < -1 || a > 15 || b > 15) continue;
        float s = LS[b + 1][a + 1]; if (s <= 0) continue;
        float dx = x - (a * 4 + 2.5f), dy = y - (b * 4 + 2.5f);
        sum += s / (1.0f + (dx * dx + dy * dy) * 0.14f);
    }
    float v = 0.05f + 0.64f * sum;
    return (v > 1.1f ? 1.1f : v) * gfl;
}

/* ============================================================ colisiones / LOS */
static int solidCell(int x, int y) {
    if (x < 0 || y < 0 || x >= MW || y >= MH) return 1;
    uint8_t t = map[y][x];
    if (t == 1) return 1;
    if (t == 3) return !doorOpen;
    return 0;
}
static int blockedAt(float x, float y, float r) {
    return solidCell((int)floorf(x - r), (int)floorf(y - r)) || solidCell((int)floorf(x + r), (int)floorf(y - r)) ||
           solidCell((int)floorf(x - r), (int)floorf(y + r)) || solidCell((int)floorf(x + r), (int)floorf(y + r));
}
static void tryMove(float *x, float *y, float dx, float dy, float r) {
    if (!blockedAt(*x + dx, *y, r)) *x += dx;
    if (!blockedAt(*x, *y + dy, r)) *y += dy;
}
static int hasLOS(float ax, float ay, float bx_, float by_) {
    float dx = bx_ - ax, dy = by_ - ay; float l = sqrtf(dx * dx + dy * dy);
    int n = (int)(l / 0.15f) + 1;
    for (int i = 1; i < n; i++) {
        float t = (float)i / n;
        if (map[(int)(ay + dy * t)][(int)(ax + dx * t)] != 0) return 0;
    }
    return 1;
}

/* ============================================================ subtitulos */
typedef struct { char t[220]; float dur; int kind; } Sub;
static Sub subq[8]; static int subn; static Sub subcur; static float subT; static int subOn;
static void say(const char *s, float dur, int kind) {
    Sub n; snprintf(n.t, sizeof n.t, "%s", s); n.dur = dur; n.kind = kind;
    if (!subOn) { subcur = n; subT = dur; subOn = 1; }
    else if (subn < 8) subq[subn++] = n;
}
static void subUpdate(float dt) {
    if (!subOn) return;
    subT -= dt;
    if (subT <= 0) {
        subOn = 0;
        if (subn > 0) { subcur = subq[0]; memmove(&subq[0], &subq[1], sizeof(Sub) * (subn - 1)); subn--; subT = subcur.dur; subOn = 1; }
    }
}
static const char *RAUL_LINES[] = {
    "¡SOBRIIINO! ¡Ven aquí, que te estoy hablando!",
    "¿Y novia, qué? ¿Para cuándo?",
    "¡Con la chancla te voy a coger!",
    "Te voy a explicar lo de las criptomonedas...",
    "En mis tiempos esto no pasaba...",
    "¡Que te enseño las fotos de mis vacaciones!",
    "¿Ya has comido? ¡COME!",
    "¡Te voy a contar mi anécdota de la mili!",
    "Yo a tu edad ya tenía tres trabajos.",
    "¡Ya verás cuando se lo cuente a tu madre!",
    "Esto lo arreglo yo en cinco minutos, ¡déjame!",
    "¡No corras, que te da flato!",
};
#define NRAUL (int)(sizeof RAUL_LINES / sizeof RAUL_LINES[0])
static const char *RAUL_SEARCH[] = {
    "¿Dónde te has metido, sobrino?",
    "Sé que estás por aquí... te huelo el miedo.",
    "¡Sal, que no muerdo! Solo quiero hablar...",
    "¿Sobrino? ¡Que se enfría la comida!",
    "Mmm... aquí había alguien.",
};
#define NSEARCH (int)(sizeof RAUL_SEARCH / sizeof RAUL_SEARCH[0])

/* ============================================================ texto */
static inline void pset(int x, int y, uint32_t c) { if ((unsigned)x < RW && (unsigned)y < RH) fb[y * RW + x] = c; }
static void rectA(int x0, int y0, int x1, int y1, uint32_t col, int a) {
    x0 = clampi(x0, 0, RW); x1 = clampi(x1, 0, RW); y0 = clampi(y0, 0, RH); y1 = clampi(y1, 0, RH);
    for (int y = y0; y < y1; y++) for (int x = x0; x < x1; x++) fb[y * RW + x] = blend(fb[y * RW + x], col, a);
}
static int utf8next(const char **p) {
    const unsigned char *s = (const unsigned char *)*p; int c = *s;
    if (!c) return 0;
    if (c < 0x80) { *p += 1; return c; }
    if ((c & 0xE0) == 0xC0 && s[1]) { *p += 2; return ((c & 0x1F) << 6) | (s[1] & 0x3F); }
    if ((c & 0xF0) == 0xE0 && s[1] && s[2]) { *p += 3; return '?'; }
    if ((c & 0xF8) == 0xF0 && s[1] && s[2] && s[3]) { *p += 4; return '?'; }
    *p += 1; return '?';
}
static int textW(const char *s, int sc) { int n = 0; while (utf8next(&s)) n++; return n * FONT_ADV * sc; }
static void drawChar(int cp, int x, int y, int sc, uint32_t col) {
    if (cp < 32 || cp > 255) cp = '?';
    const unsigned char *g = FONT[cp - 32];
    for (int r = 0; r < FONT_H; r++) for (int c = 0; c < FONT_W; c++) if (g[r] & (0x80 >> c))
        for (int dy = 0; dy < sc; dy++) for (int dx = 0; dx < sc; dx++) pset(x + c * sc + dx, y + r * sc + dy, col);
}
static void drawText(int x, int y, const char *s, int sc, uint32_t col, int shadow) {
    if (shadow) { const char *p = s; int cx = x; int c; while ((c = utf8next(&p))) { drawChar(c, cx + sc, y + sc, sc, 0x000000); cx += FONT_ADV * sc; } }
    const char *p = s; int cx = x; int c;
    while ((c = utf8next(&p))) { drawChar(c, cx, y, sc, col); cx += FONT_ADV * sc; }
}
static void drawTextC(int y, const char *s, int sc, uint32_t col) { drawText((RW - textW(s, sc)) / 2, y, s, sc, col, 1); }
/* parte el texto en dos lineas si es muy ancho */
static void drawWrapped(int y, const char *s, int sc, uint32_t col, int bg) {
    int w = textW(s, sc);
    if (w <= RW - 24) {
        if (bg) rectA((RW - w) / 2 - 6, y - 3, (RW + w) / 2 + 6, y + FONT_H * sc + 3, 0x000000, 150);
        drawTextC(y, s, sc, col); return;
    }
    char a[220], b[220]; int n = (int)strlen(s), mid = n / 2, cut = -1;
    for (int d = 0; d < n; d++) {
        if (mid + d < n && s[mid + d] == ' ') { cut = mid + d; break; }
        if (mid - d > 0 && s[mid - d] == ' ') { cut = mid - d; break; }
    }
    if (cut < 0) cut = mid;
    snprintf(a, sizeof a, "%.*s", cut, s); snprintf(b, sizeof b, "%s", s + cut + (s[cut] == ' '));
    int w2 = textW(a, sc) > textW(b, sc) ? textW(a, sc) : textW(b, sc);
    if (bg) rectA((RW - w2) / 2 - 6, y - 3, (RW + w2) / 2 + 6, y + FONT_H * sc * 2 + 5, 0x000000, 150);
    drawTextC(y, a, sc, col); drawTextC(y + FONT_H * sc + 1, b, sc, col);
}

/* ============================================================ render 3D */
static uint8_t vig[MAXW * MAXH];
static void initVig(void) {
    for (int y = 0; y < RH; y++) for (int x = 0; x < RW; x++) {
        float nx = (x - RW / 2) / (RW / 2.0f), ny = (y - RH / 2) / (RH / 2.0f);
        float d = nx * nx * 0.55f + ny * ny * 0.75f;
        float v = 1.0f - 0.62f * d * d; if (v < 0.18f) v = 0.18f;
        vig[y * RW + x] = (uint8_t)(v * 255);
    }
}

static float curDirX, curDirY, curPlX, curPlY; static int curHz;

static void render_world(void) {
    float dirX = cosf(yaw), dirY = sinf(yaw);
    float plX = -dirY * PL, plY = dirX * PL;
    curDirX = dirX; curDirY = dirY; curPlX = plX; curPlY = plY;
    float shake = fearS * fearS * 2.6f;
    float rsc = RH / 240.0f;
    int hz = RH / 2 + (int)(pitchPx * rsc) + (int)(sinf(bobPhase) * 2.4f * bobAmt * rsc) + (shake > 0.05f ? (int)(shakeJ * shake * 2 * rsc) : 0);
    curHz = hz;

    /* suelo y techo */
    for (int y = 0; y < RH; y++) {
        int p = y - hz;
        uint32_t *dst = &fb[y * RW];
        if (p == 0) { for (int x = 0; x < RW; x++) dst[x] = 0x15130a; continue; }
        int isFloor = p > 0;
        float rowDist = (0.5f * RH) / (float)abs(p);
        if (rowDist > 45.0f) { for (int x = 0; x < RW; x++) dst[x] = 0x100e07; continue; }
        float fogv = fogf_(rowDist);
        float wx = px + rowDist * (dirX - plX), wy = py + rowDist * (dirY - plY);
        float sx = rowDist * 2.0f * plX / RW, sy = rowDist * 2.0f * plY / RW;
        int u = (int)((wx + 1024.0f) * 1048576.0f), v = (int)((wy + 1024.0f) * 1048576.0f);
        int su = (int)(sx * 1048576.0f), sv = (int)(sy * 1048576.0f);
        float kf = (isFloor ? 1.05f : 1.1f) * fogv;
        float Lc = lightAt(wx, wy) * kf, Ln = Lc, dL = 0;
        for (int x = 0; x < RW; x++, u += su, v += sv) {
            if ((x & 3) == 0) {
                Lc = (x == 0) ? Lc : Ln;
                Ln = lightAt(wx + (x + 4) * sx, wy + (x + 4) * sy) * kf;
                dL = (Ln - Lc) * 0.25f;
            }
            float Lp = Lc + dL * (float)(x & 3);
            int tx = (u >> 14) & 63, ty = (v >> 14) & 63;
            if (isFloor) {
                dst[x] = shade(T_floor[ty * TS + tx], Lp);
            } else {
                int cx = (u >> 20) - 1024, cy = (v >> 20) - 1024;
                int pan = ((cx & 3) == 2 && (cy & 3) == 2 && cx >= 0 && cy >= 0 && cx < MW && cy < MH);
                if (pan) {
                    uint32_t tex = T_panel[ty * TS + tx];
                    if ((tex >> 24) == 0xFF) {
                        float sl = LS[(cy >> 2) + 1][(cx >> 2) + 1] * gfl;
                        int r = (int)(120 + 135 * sl), g = (int)(118 + 132 * sl), b = (int)(100 + 125 * sl);
                        dst[x] = shade(RGB(r, g, b), 0.3f + 0.7f * fogv);
                        continue;
                    }
                    dst[x] = shade(tex & 0xFFFFFF, Lp);
                } else dst[x] = shade(T_ceil[ty * TS + tx], Lp);
            }
        }
    }

    /* paredes */
    float doorPulse = 0.85f + 0.15f * sinf(gt * 4.0f);
    for (int x = 0; x < RW; x++) {
        float camX = 2.0f * x / RW - 1.0f;
        float rdx = dirX + plX * camX, rdy = dirY + plY * camX;
        int mx = (int)px, my = (int)py;
        float ddx = fabsf(rdx) < 1e-8f ? 1e30f : fabsf(1.0f / rdx), ddy = fabsf(rdy) < 1e-8f ? 1e30f : fabsf(1.0f / rdy);
        int stx, sty; float sdx, sdy;
        if (rdx < 0) { stx = -1; sdx = (px - mx) * ddx; } else { stx = 1; sdx = (mx + 1.0f - px) * ddx; }
        if (rdy < 0) { sty = -1; sdy = (py - my) * ddy; } else { sty = 1; sdy = (my + 1.0f - py) * ddy; }
        int side = 0, hit = 0;
        while (!hit) {
            if (sdx < sdy) { sdx += ddx; mx += stx; side = 0; } else { sdy += ddy; my += sty; side = 1; }
            if (mx < 0 || my < 0 || mx >= MW || my >= MH) { hit = 2; break; }
            if (map[my][mx] != 0) hit = 1;
        }
        if (hit == 2) { zbuf[x] = 1e9f; continue; }
        float perp = side == 0 ? sdx - ddx : sdy - ddy;
        if (perp < 0.05f) perp = 0.05f;
        zbuf[x] = perp;
        int lineH = (int)(RH / perp);
        int ds = hz - lineH / 2, de = hz + lineH / 2;
        float wallX = side == 0 ? py + perp * rdy : px + perp * rdx; wallX -= floorf(wallX);
        int tx = (int)(wallX * TS); if (tx > 63) tx = 63;
        if (side == 0 && rdx > 0) tx = TS - 1 - tx;
        if (side == 1 && rdy < 0) tx = TS - 1 - tx;
        int tile = map[my][mx];
        const uint32_t *T = tile == 3 ? T_door[doorOpen] : T_wall[hash32((uint32_t)(mx * 73 + my * 151)) % 3];
        float hx = px + perp * rdx, hy = py + perp * rdy;
        if (side == 0) hx -= stx * 0.3f; else hy -= sty * 0.3f;
        float L = lightAt(hx, hy);
        float f = L * fogf_(perp) * (side ? 0.84f : 1.0f) * 1.05f;
        if (tile == 3) { float mn = doorOpen ? 0.95f * doorPulse : 0.5f; if (f < mn) f = mn; }
        float step = (float)TS / lineH;
        int y0 = ds < 0 ? 0 : ds, y1 = de >= RH ? RH - 1 : de;
        float tp = (y0 - ds) * step;
        for (int y = y0; y <= y1; y++) {
            int ty = (int)tp & (TS - 1); tp += step;
            fb[y * RW + x] = shade(T[ty * TS + tx], f);
        }
    }
}

typedef struct { float x, y, d; int kind; } Spr;
static void render_sprites(void) {
    Spr sp[6]; int n = 0;
    for (int i = 0; i < 3; i++) if (!bgot[i]) { sp[n].x = bx[i]; sp[n].y = by[i]; sp[n].kind = 1; n++; }
    if (raulActive) { sp[n].x = rx; sp[n].y = ry; sp[n].kind = 0; n++; }
    for (int i = 0; i < n; i++) { float dx = sp[i].x - px, dy = sp[i].y - py; sp[i].d = dx * dx + dy * dy; }
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (sp[j].d > sp[i].d) { Spr t = sp[i]; sp[i] = sp[j]; sp[j] = t; }
    float inv = 1.0f / (curPlX * curDirY - curDirX * curPlY);
    for (int i = 0; i < n; i++) {
        float sx = sp[i].x - px, sy = sp[i].y - py;
        float tX = inv * (curDirY * sx - curDirX * sy);
        float tY = inv * (-curPlY * sx + curPlX * sy);
        if (tY < 0.15f) continue;
        int scrX = (int)((RW / 2) * (1.0f + tX / tY));
        const uint32_t *tex; int tw, th; float scale, lift = 0, bright;
        float L = lightAt(sp[i].x, sp[i].y); float fog = fogf_(sqrtf(sp[i].d));
        if (sp[i].kind == 0) {
            tex = S_raul[((int)(raulAnim * 3.0f)) & 1]; tw = RAUL_W; th = RAUL_H; scale = 0.78f;
            bright = L * fog * 1.15f; if (bright < 0.2f) bright = 0.2f;
            lift = 0.0f;
        } else {
            tex = S_bottle; tw = BOT_W; th = BOT_H; scale = 0.28f;
            lift = 0.10f + 0.03f * sinf(gt * 2.5f + sp[i].x);
            bright = 0.85f + 0.15f * sinf(gt * 3.0f);
        }
        float hpx = scale * RH / tY;
        float bottomY = curHz + (RH / 2.0f) / tY - lift * RH / tY;
        if (sp[i].kind == 0) bottomY += sinf(raulAnim * 18.0f) * 0.02f * RH / tY;
        float topY = bottomY - hpx;
        float wpx = hpx * (float)tw / th;
        int sX = (int)(scrX - wpx / 2), eX = (int)(scrX + wpx / 2);
        float us = tw / wpx, vsc = th / hpx; int yy0 = (int)topY, yy1 = (int)bottomY;
        int ya = yy0 < 0 ? 0 : yy0, yb = yy1 >= RH ? RH - 1 : yy1;
        for (int x = (sX < 0 ? 0 : sX); x <= (eX >= RW ? RW - 1 : eX); x++) {
            if (tY >= zbuf[x]) continue;
            int u = (int)((x - sX) * us); if (u < 0 || u >= tw) continue;
            for (int y = ya; y <= yb; y++) {
                int v = (int)((y - topY) * vsc); if (v < 0 || v >= th) continue;
                uint32_t t = tex[v * tw + u]; int a = t >> 24; if (!a) continue;
                uint32_t c = shade(t & 0xFFFFFF, bright);
                fb[y * RW + x] = a >= 255 ? c : blend(fb[y * RW + x], c, a);
            }
        }
    }
}

static void post(void) {
    int fz = (int)(fearS * 256.0f); if (fz > 256) fz = 256;
    int vscale = 256 + (fz >> 1), gf = 256 - ((fz * 77) >> 8), bf = 256 - ((fz * 115) >> 8), namp = 102 + ((fz * 307) >> 8);
    uint32_t q = rs; int n = RW * RH;
    for (int i = 0; i < n; i++) {
        uint32_t c = fb[i];
        int vv = 256 - (((255 - vig[i]) * vscale) >> 8); if (vv < 26) vv = 26;
        q ^= q << 13; q ^= q >> 17; q ^= q << 5;
        int nz = ((((int)(q & 15)) - 8) * namp) >> 8;
        int r = ((((c >> 16) & 255) * vv) >> 8) + nz;
        int g = (((((c >> 8) & 255) * vv) >> 8) * gf >> 8) + nz;
        int b = (((((c & 255) * vv) >> 8) * bf) >> 8) + nz;
        if (r < 0) r = 0; else if (r > 255) r = 255;
        if (g < 0) g = 0; else if (g > 255) g = 255;
        if (b < 0) b = 0; else if (b > 255) b = 255;
        fb[i] = ((uint32_t)r << 16) | ((uint32_t)g << 8) | (uint32_t)b;
    }
    rs = q;
}

static void blitScaled(const uint32_t *tex, int tw, int sx0, int sy0, int sx1, int sy1,
                       float dx0, float dy0, float dx1, float dy1, float bright, int red) {
    for (int y = (int)(dy0 < 0 ? 0 : dy0); y < (int)(dy1 > RH ? RH : dy1); y++) {
        float v = (y - dy0) / (dy1 - dy0);
        int ty = sy0 + (int)(v * (sy1 - sy0));
        for (int x = (int)(dx0 < 0 ? 0 : dx0); x < (int)(dx1 > RW ? RW : dx1); x++) {
            float u = (x - dx0) / (dx1 - dx0);
            int tx = sx0 + (int)(u * (sx1 - sx0));
            uint32_t t = tex[ty * tw + tx]; if (!(t >> 24)) continue;
            uint32_t c = shade(t & 0xFFFFFF, bright);
            if (red) c = RGB(((c >> 16) & 255) + 40, ((c >> 8) & 255) * 0.7f, (c & 255) * 0.7f);
            fb[y * RW + x] = c;
        }
    }
}

static void drawMinimap(void) {
    int ox = RW - MW * 2 - 8, oy = 8;
    rectA(ox - 3, oy - 3, ox + MW * 2 + 3, oy + MH * 2 + 3, 0x000000, 170);
    for (int y = 0; y < MH; y++) for (int x = 0; x < MW; x++) {
        if (!explored[y][x]) continue;
        uint32_t c = map[y][x] == 0 ? RGB(150, 130, 60) : (map[y][x] == 3 ? RGB(40, 230, 110) : RGB(60, 52, 28));
        for (int j = 0; j < 2; j++) for (int i = 0; i < 2; i++) pset(ox + x * 2 + i, oy + y * 2 + j, c);
    }
    int ppx = ox + (int)(px * 2), ppy = oy + (int)(py * 2);
    if (((int)(gt * 3)) & 1) for (int j = -1; j <= 1; j++) for (int i = -1; i <= 1; i++) pset(ppx + i, ppy + j, RGB(255, 255, 255));
    else pset(ppx, ppy, RGB(255, 255, 255));
}

static void drawHUD(void) {
    /* mira */
    pset(RW / 2, RH / 2, RGB(255, 255, 220)); pset(RW / 2 - 1, RH / 2, RGB(255, 255, 220)); pset(RW / 2 + 1, RH / 2, RGB(255, 255, 220));
    /* resistencia */
    int bw = 70; int x0 = 10, y0 = RH - 16;
    rectA(x0 - 2, y0 - 2, x0 + bw + 2, y0 + 7, 0x000000, 140);
    rectA(x0, y0, x0 + (int)(bw * stamina), y0 + 5, exhausted ? RGB(210, 60, 50) : RGB(235, 215, 110), 230);
    drawText(x0, y0 - 15, "RESISTENCIA", 1, RGB(235, 225, 170), 1);
    char b[64]; snprintf(b, sizeof b, "Agua de almendra: %d/3", bottles);
    drawText(RW - textW(b, 1) - 10, RH - 20, b, 1, bottles == 3 ? RGB(120, 255, 150) : RGB(250, 240, 190), 1);
    if (doorOpen) drawText(RW - 178, RH - 36, "¡LA SALIDA ESTÁ ABIERTA!", 1, RGB(120, 255, 150), 1);
    if (subOn) drawWrapped(RH - 82, subcur.t, 1, subcur.kind ? RGB(255, 120, 100) : RGB(245, 240, 215), 1);
}

static void render_overlay(void) {
    if (state == ST_PLAY || state == ST_PAUSE) drawHUD();
    if (state == ST_TITLE) {
        rectA(0, 0, RW, RH, 0x000000, 150);
        drawTextC(10, "BACKROOMS", 4, RGB(240, 220, 90));
        drawTextC(74, "EL TÍO RAÚL", 3, RGB(230, 60, 55));
        drawTextC(130, "Pad: mover   L/R: correr   Y/A: girar", 1, RGB(235, 230, 205));
        drawTextC(146, "Tocar pantalla de abajo: mirar", 1, RGB(235, 230, 205));
        drawTextC(162, "START: pausa   SELECT: calidad", 1, RGB(235, 230, 205));
        drawTextC(184, "Encuentra 3 botellas de agua de almendra y escapa.", 1, RGB(250, 245, 200));
        if (((int)(gt * 2)) & 1) drawTextC(206, "Pulsa START", 2, RGB(255, 255, 255));
    }
    if (state == ST_PAUSE) {
        rectA(0, 0, RW, RH, 0x000000, 150);
        drawTextC(40, "PAUSA", 4, RGB(240, 220, 90));
        drawTextC(104, "START: continuar", 1, RGB(235, 230, 205));
        drawTextC(122, "Y: mapa nuevo     B: salir", 1, RGB(235, 230, 205));
    }
    if (state == ST_DEAD) {
        float t = deadT;
        for (int i = 0; i < RW * RH; i++) { uint32_t c = fb[i]; fb[i] = RGB(((c >> 16) & 255) / 2 + (int)(60 * (t < 0.6f)), ((c >> 8) & 255) / 4, (c & 255) / 4); }
        if (t < 2.4f) {
            float z = clampf(t / 0.25f, 0.0f, 1.0f); z = 0.4f + 0.6f * z;
            float jx = shakeJ * 14.0f * (t < 1.6f ? 1 : 0.3f), jy = -shakeJ * 9.0f;
            float dh = RH * 1.9f * z; float dw = dh * 52.0f / 46.0f;
            float cx = RW / 2 + jx, cy = RH * 0.55f + jy;
            blitScaled(S_raul[1], RAUL_W, 10, 0, 62, 46, cx - dw / 2, cy - dh / 2, cx + dw / 2, cy + dh / 2, 1.0f, 1);
        } else {
            rectA(0, 0, RW, RH, 0x000000, 200);
            drawTextC(60, "TE HA PILLADO TU TÍO RAÚL", 2, RGB(235, 60, 50));
            drawTextC(110, "\"¡Ya verás cuando se lo cuente a tu madre!\"", 1, RGB(240, 230, 210));
            drawTextC(130, "Ahora te toca escuchar su anécdota de la mili.", 1, RGB(240, 230, 210));
            drawTextC(180, "Pulsa A para reintentarlo", 2, RGB(255, 255, 255));
        }
    }
    if (state == ST_WIN) {
        rectA(0, 0, RW, RH, 0xFFF8DC, (int)clampf(winT * 120.0f, 0, 190));
        if (winT > 1.0f) {
            drawTextC(40, "¡HAS ESCAPADO!", 3, RGB(30, 130, 60));
            char b[96]; int sec = (int)gt; snprintf(b, sizeof b, "Tiempo: %02d:%02d", sec / 60, sec % 60);
            drawTextC(100, b, 2, RGB(40, 40, 40));
            drawTextC(150, "Tu tío Raúl se quedó contándole la mili a la moqueta.", 1, RGB(40, 40, 40));
            drawTextC(170, "Cuando salgas, él ya estará en la sobremesa...", 1, RGB(40, 40, 40));
            drawTextC(205, "Pulsa A para jugar otra vez (mapa nuevo)", 1, RGB(30, 30, 30));
        }
    }
}

/* ============================================================ logica de juego */
static void newGame(uint32_t seed) {
    gameSeed = seed; rs = seed ? seed : 1; for (int i = 0; i < 8; i++) rnd32();
    for (;;) {
        genMap();
        /* spawn */
        int sx = -1, sy = -1;
        for (int k = 0; k < 4000; k++) {
            int x = 3 + rnd(MW - 6), y = 3 + rnd(MH - 6);
            if (map[y][x] != 0) continue;
            int ok = 1; for (int j = -1; j <= 1; j++) for (int i = -1; i <= 1; i++) if (map[y + j][x + i] != 0) ok = 0;
            if (ok) { sx = x; sy = y; break; }
        }
        if (sx < 0) continue;
        bfs(sx, sy, distS);
        /* puerta */
        int bd = -1, dx_ = 0, dy_ = 0, fx = 0, fy = 0;
        for (int y = 1; y < MH - 1; y++) for (int x = 1; x < MW - 1; x++) {
            if (map[y][x] != 0 || distS[y][x] >= 9999) continue;
            int cx = -1, cy = -1;
            if (x == 1) { cx = 0; cy = y; } else if (x == MW - 2) { cx = MW - 1; cy = y; }
            else if (y == 1) { cx = x; cy = 0; } else if (y == MH - 2) { cx = x; cy = MH - 1; }
            if (cx < 0) continue;
            if (cy == 0 || cy == MH - 1) { if (cx < 1 || cx > MW - 2) continue; }
            if (distS[y][x] > bd) { bd = distS[y][x]; dx_ = cx; dy_ = cy; fx = x; fy = y; }
        }
        if (bd < 40) continue;
        (void)fx; (void)fy;
        map[dy_][dx_] = 3; doorX = dx_; doorY = dy_;
        /* botellas */
        int nb = 0; int minD = 16;
        for (int att = 0; att < 20000 && nb < 3; att++) {
            if (att == 8000) minD = 10;
            int x = 2 + rnd(MW - 4), y = 2 + rnd(MH - 4);
            if (map[y][x] != 0 || distS[y][x] < minD || distS[y][x] >= 9999) continue;
            float cxf = x + 0.5f, cyf = y + 0.5f; int ok = 1;
            for (int i = 0; i < nb; i++) if (hypotf(bx[i] - cxf, by[i] - cyf) < 14.0f) ok = 0;
            if (hypotf(doorX - cxf, doorY - cyf) < 8.0f) ok = 0;
            if (!ok) continue;
            bx[nb] = cxf; by[nb] = cyf; nb++;
        }
        if (nb < 3) continue;
        px = sx + 0.5f; py = sy + 0.5f;
        break;
    }
    { float bl = -1, by_ = 0; for (int a = 0; a < 24; a++) { float ya = a * TAU_F / 24, l = 0;
        while (l < 30 && map[(int)(py + sinf(ya) * l)][(int)(px + cosf(ya) * l)] == 0) l += 0.2f;
        if (l > bl + 0.01f) { bl = l; by_ = ya; } } yaw = by_; }
    pitchPx = 0; bobPhase = 0; bobAmt = 0; stepAcc = 0; stamina = 1; exhausted = 0;
    bottles = 0; doorOpen = 0; for (int i = 0; i < 3; i++) bgot[i] = 0;
    raulActive = 0; raulAware = 6.0f; wasAware = 1; rtx = -1; raulTimer = 20.0f; raulTalkT = 5.0f; raulAnim = 0; raulStepAcc = 0; raulStuckT = 0;
    memset(explored, 0, sizeof explored);
    gt = 0; fear = fearS = 0; flowT = 0; nextCut = 20.0f + frnd() * 15.0f; cutT = 0; gfl = 1.0f;
    subn = 0; subOn = 0; deadT = 0; winT = 0;
    initLights();
    bfs((int)px, (int)py, distP);
}

static void raulSay(const char **lines, int n) {
    char b[260]; snprintf(b, sizeof b, "TÍO RAÚL: %s", lines[rnd(n)]);
    say(b, 3.2f, 1);
}
static void raulVoice(float d, float pan) {
    AS.voiceGain = clampf(1.15f - d / 28.0f, 0.12f, 1.0f); AS.voicePan = pan; AS.voiceSyl = 9 + rnd(6); AS.voice++;
}

static void update(float dt) {
    gt += dt; raulAnim += dt;
    /* luces: apagon ocasional */
    nextCut -= dt;
    if (nextCut <= 0 && cutT <= 0) { cutT = 0.9f; nextCut = 22.0f + frnd() * 25.0f; AS.cut++; }
    if (cutT > 0) { cutT -= dt; gfl = (hash2((int)(gt * 18), 5, 3) < 0.55f) ? 0.12f : 0.8f; if (cutT <= 0) gfl = 1.0f; }
    else gfl = 1.0f;
    AS.hum = gfl > 0.5f ? 1.0f : 0.2f;
    updateLights(gt);
    /* movimiento */
    float dirX = cosf(yaw), dirY = sinf(yaw);
    float fw = inFw, st = inSt;
    yaw += inTurn * 2.2f * dt;
    float len = sqrtf(fw * fw + st * st);
    moving = len > 0.01f;
    sprinting = moving && kShift && stamina > 0.0f && !exhausted && fw > 0;
    float spd = 2.3f * (len > 1.0f ? 1.0f : len);
    if (sprinting) { spd = 3.9f; stamina -= 0.22f * dt; if (stamina <= 0) { stamina = 0; exhausted = 1; } }
    else { stamina += (moving ? 0.12f : 0.2f) * dt; if (stamina > 1) stamina = 1; if (exhausted && stamina > 0.3f) exhausted = 0; }
    if (moving) {
        fw /= len; st /= len;
        float mx_ = (dirX * fw - dirY * st) * spd * dt, my_ = (dirY * fw + dirX * st) * spd * dt;
        float ox = px, oy = py;
        tryMove(&px, &py, mx_, my_, 0.25f);
        float moved = hypotf(px - ox, py - oy);
        bobPhase += moved * 3.2f; stepAcc += moved;
        if (stepAcc > (sprinting ? 1.05f : 0.85f)) { stepAcc = 0; AS.step++; }
    }
    bobAmt += ((moving ? 1.0f : 0.0f) - bobAmt) * clampf(dt * 8.0f, 0, 1);
    /* explorar minimapa */
    for (int j = -3; j <= 3; j++) for (int i = -3; i <= 3; i++) {
        int cx = (int)px + i, cy = (int)py + j;
        if (cx >= 0 && cy >= 0 && cx < MW && cy < MH && i * i + j * j <= 12) explored[cy][cx] = 1;
    }
    /* botellas */
    for (int i = 0; i < 3; i++) if (!bgot[i] && hypotf(bx[i] - px, by[i] - py) < 0.7f) {
        bgot[i] = 1; bottles++; AS.pickup++;
        char b[160];
        if (bottles < 3) { snprintf(b, sizeof b, "Botella %d/3. Se oyen pasos pesados en algún sitio...", bottles); say(b, 3.5f, 0); }
        else { doorOpen = 1; AS.door++; say("¡Las tres botellas! Una puerta de salida se ha encendido. ¡CORRE!", 5.0f, 0); }
    }
    /* guion inicial */
    static int introStage = 0;
    if (gt < 0.05f) introStage = 0;
    if (introStage == 0 && gt > 0.5f) { say("Fuiste al baño en casa de tu tío Raúl... y abriste la puerta equivocada.", 4.0f, 0); introStage++; }
    if (introStage == 1 && gt > 5.0f) { say("Moqueta húmeda, luces que zumban... y un leve olor a croquetas.", 4.0f, 0); introStage++; }
    if (introStage == 2 && gt > 9.5f) { say("Encuentra 3 botellas de agua de almendra para abrir la salida.", 4.5f, 0); introStage++; }
    if (introStage == 3 && gt > 14.5f) { say("Correr hace ruido: Raúl te oye. Si te pierde de vista, te buscará.", 5.0f, 0); introStage++; }
    /* Raul */
    if (!raulActive) {
        raulTimer -= dt;
        if (raulTimer <= 0) {
            bfs((int)px, (int)py, distP);
            int bestD = -1, bxx = 0, byy = 0, cnt = 0;
            for (int y = 1; y < MH - 1; y++) for (int x = 1; x < MW - 1; x++) {
                int d = distP[y][x]; if (map[y][x] != 0 || d >= 9999) continue;
                if (d >= 30 && d <= 50 && rnd(++cnt) == 0) { bxx = x; byy = y; bestD = d; }
            }
            if (bestD < 0) for (int y = 1; y < MH - 1; y++) for (int x = 1; x < MW - 1; x++) {
                int d = distP[y][x]; if (map[y][x] != 0 || d >= 9999) continue;
                if (d > bestD) { bestD = d; bxx = x; byy = y; }
            }
            rx = bxx + 0.5f; ry = byy + 0.5f; raulActive = 1; raulLX = rx; raulLY = ry; raulTalkT = 0.2f;
        }
    } else {
        flowT -= dt;
        if (flowT <= 0) { bfs((int)px, (int)py, distP); flowT = 0.15f; }
        float dx = px - rx, dy = py - ry; float d = sqrtf(dx * dx + dy * dy);
        int los = d < 14.0f && hasLOS(rx, ry, px, py);
        int cx = (int)rx, cy = (int)ry;
        pathDistRaul = distP[cy][cx];
        float hear = sprinting ? 13.0f : (moving ? 5.0f : 2.0f);
        if (los) raulAware = 4.0f;
        else if (pathDistRaul < hear) raulAware = fmaxf(raulAware, 1.5f);
        else raulAware -= dt;
        int aware = raulAware > 0;
        float sp, tx, ty;
        if (aware) {
            lastKX = px; lastKY = py; wasAware = 1;
            sp = 2.0f + 0.28f * bottles; if (los) sp *= 1.1f; if (pathDistRaul > 28) sp *= 1.5f;
            if (los && d < 9.0f) { tx = px; ty = py; }
            else {
                int best = distP[cy][cx], bxc = cx, byc = cy;
                for (int j = -1; j <= 1; j++) for (int i = -1; i <= 1; i++) {
                    if (!i && !j) continue;
                    if (!passable8(cx, cy, i, j)) continue;
                    if (distP[cy + j][cx + i] < best) { best = distP[cy + j][cx + i]; bxc = cx + i; byc = cy + j; }
                }
                if (bxc == cx && byc == cy) { tx = px; ty = py; } else { tx = bxc + 0.5f; ty = byc + 0.5f; }
            }
        } else {
            if (wasAware) { wasAware = 0; rtx = (int)lastKX; rty = (int)lastKY; bfs(rtx, rty, distR); wanderT = 20.0f; raulTalkT = fminf(raulTalkT, 2.5f); }
            wanderT -= dt;
            if (rtx < 0 || hypotf(rx - (rtx + 0.5f), ry - (rty + 0.5f)) < 0.9f || wanderT <= 0) {
                int found = 0;
                for (int tries = 0; tries < 400 && !found; tries++) {
                    int x = 1 + rnd(MW - 2), y = 1 + rnd(MH - 2);
                    if (map[y][x] != 0) continue;
                    int dd = distP[y][x]; if (dd < 6 || dd > 26) continue;
                    rtx = x; rty = y; found = 1;
                }
                if (!found) { rtx = (int)px; rty = (int)py; }
                bfs(rtx, rty, distR); wanderT = 20.0f;
            }
            sp = 1.7f + 0.2f * bottles;
            int best = distR[cy][cx], bxc = cx, byc = cy;
            for (int j = -1; j <= 1; j++) for (int i = -1; i <= 1; i++) {
                if (!i && !j) continue;
                if (!passable8(cx, cy, i, j)) continue;
                if (distR[cy + j][cx + i] < best) { best = distR[cy + j][cx + i]; bxc = cx + i; byc = cy + j; }
            }
            if (bxc == cx && byc == cy) { tx = rtx + 0.5f; ty = rty + 0.5f; } else { tx = bxc + 0.5f; ty = byc + 0.5f; }
        }
        float ddx = tx - rx, ddy = ty - ry; float l = hypotf(ddx, ddy);
        if (l > 0.001f) {
            ddx /= l; ddy /= l; float mv = sp * dt;
            float ox = rx, oy = ry; tryMove(&rx, &ry, ddx * mv, ddy * mv, 0.28f);
            raulStepAcc += hypotf(rx - ox, ry - oy);
            if (raulStepAcc > 0.8f) { raulStepAcc = 0; AS.rstep++; }
        }
        raulStuckT += dt;
        if (raulStuckT > 1.2f) { if (hypotf(rx - raulLX, ry - raulLY) < 0.3f) { rx = cx + 0.5f; ry = cy + 0.5f; } raulLX = rx; raulLY = ry; raulStuckT = 0; }
        /* audio / miedo */
        float rxn = (rx - px) / (d + 0.001f), ryn = (ry - py) / (d + 0.001f);
        float pan = clampf(rxn * (-dirY) + ryn * dirX, -1, 1);
        AS.rdist = d; AS.rpan = pan;
        float tf = clampf(1.0f - d / 14.0f, 0, 1); tf = powf(tf, 1.2f);
        if (los) tf = fmaxf(tf, clampf(1.0f - d / 20.0f, 0, 1));
        else if (!aware) tf *= 0.6f;
        fear = tf;
        raulTalkT -= dt;
        if (raulTalkT <= 0 && d < 32.0f) {
            if (aware) raulSay(RAUL_LINES, NRAUL); else raulSay(RAUL_SEARCH, NSEARCH);
            raulVoice(d, pan); raulTalkT = (aware ? 6.0f : 8.0f) + frnd() * 5.0f;
        }
        if (d < 0.75f) { state = ST_DEAD; deadT = 0; AS.death++; }
    }
    if (!raulActive) fear = 0;
    fearS += (fear - fearS) * clampf(dt * 3.0f, 0, 1);
    AS.fear = fearS;
    if (doorOpen && (int)px == doorX && (int)py == doorY) { state = ST_WIN; winT = 0; AS.win++; }
    subUpdate(dt);
}

/* ============================================================ audio */
typedef struct { int type; float t, amp, gl, gr, a, b, s1, s2, ph; } Shot;
#define NSHOT 48
static float nzf(uint32_t *r) { *r ^= *r << 13; *r ^= *r >> 17; *r ^= *r << 5; return ((*r & 0xFFFF) / 32768.0f) - 1.0f; }
static void addShot(Shot *sh, int type, float t0, float amp, float pan, float a, float b) {
    for (int i = 0; i < NSHOT; i++) if (!sh[i].type) {
        Shot *s = &sh[i]; memset(s, 0, sizeof *s);
        s->type = type; s->t = t0; s->amp = amp;
        s->gl = sqrtf((1.0f - pan) * 0.5f); s->gr = sqrtf((1.0f + pan) * 0.5f); s->a = a; s->b = b; return;
    }
}
static float shotSample(Shot *s, uint32_t *r) {
    const float dt = 1.0f / SR; float t = s->t; s->t += dt; if (t < 0) return 0;
    float m = 0;
    switch (s->type) {
    case 1: { float d = 0.15f; if (t > d) { s->type = 0; return 0; } float e = 1 - t / d; e *= e; s->s1 += 0.12f * (nzf(r) - s->s1); m = s->s1 * e * 3.0f; break; }
    case 2: { float d = 0.4f; if (t > d) { s->type = 0; return 0; } s->ph += TAU_F * s->a * dt; m = fsin(s->ph) * expf(-t * 13.0f); s->s1 += 0.08f * (nzf(r) - s->s1); m += s->s1 * expf(-t * 24.0f) * 1.5f; break; }
    case 3: { float d = 1.8f; if (t > d) { s->type = 0; return 0; } s->ph += TAU_F * s->a * dt; m = (fsin(s->ph) + 0.4f * fsin(2 * s->ph)) * expf(-t * 3.0f) * 0.5f; break; }
    case 4: { float d = 1.9f; if (t > d) { s->type = 0; return 0; } float f = 1500.0f - t * 800.0f; if (f < 300) f = 300; s->ph += TAU_F * f * dt;
              float saw = (s->ph / TAU_F - floorf(s->ph / TAU_F)) * 2 - 1; m = (saw * 0.6f + nzf(r) * 0.5f) * (1 - t / d); break; }
    case 5: { float d = 0.14f; if (t > d) { s->type = 0; return 0; } s->ph += s->a * dt; float x = 2 * (s->ph - floorf(s->ph)) - 1;
              float ff = 2 * fsin(PI_F * s->b / SR); s->s1 += ff * s->s2; float hi = x - s->s1 - 0.25f * s->s2; s->s2 += ff * hi;
              float env = (t < 0.012f ? t / 0.012f : 1.0f) * expf(-t * 15.0f); m = s->s2 * 0.9f * env; break; }
    case 6: { float d = 1.0f; if (t > d) { s->type = 0; return 0; } float f = 200 + t * 900; s->ph += TAU_F * f * dt; m = fsin(s->ph) * (1 - t / d) * 0.4f; break; }
    }
    return m * s->amp;
}

static Shot ash[NSHOT]; static uint32_t arng = 12345u;
static int a_ls, a_lrs, a_lpk, a_ld, a_lw, a_lv, a_ldr, a_lc;
static float a_hp, a_h2, a_dr1, a_dr2, a_dsp, a_hb, a_fearA, a_hissLP, a_humA = 1.0f;
static void audio_fill(float *out, int N) {
    Shot *sh = ash; uint32_t *rng = &arng;
    if (AS.step != a_ls) { a_ls = AS.step; addShot(sh, 1, 0, 0.35f, 0, 0, 0); }
    if (AS.rstep != a_lrs) {
        a_lrs = AS.rstep; float d = AS.rdist; float a = clampf(1.0f - d / 24.0f, 0, 1); a = a * a * 1.1f;
        addShot(sh, 2, 0, a, AS.rpan, 46.0f, 0);
    }
    if (AS.pickup != a_lpk) { a_lpk = AS.pickup; addShot(sh, 3, 0, 0.35f, 0, 880, 0); addShot(sh, 3, -0.09f, 0.3f, 0, 1109, 0); addShot(sh, 3, -0.18f, 0.3f, 0, 1319, 0); }
    if (AS.death != a_ld) { a_ld = AS.death; addShot(sh, 4, 0, 0.7f, 0, 0, 0); addShot(sh, 2, 0, 1.4f, 0, 40, 0); }
    if (AS.win != a_lw) { a_lw = AS.win; float n[4] = { 523, 659, 784, 1047 }; for (int i = 0; i < 4; i++) addShot(sh, 3, -0.14f * i, 0.4f, 0, n[i], 0); }
    if (AS.door != a_ldr) { a_ldr = AS.door; addShot(sh, 6, 0, 0.7f, 0, 0, 0); addShot(sh, 3, -0.3f, 0.4f, 0, 1568, 0); }
    if (AS.cut != a_lc) { a_lc = AS.cut; addShot(sh, 2, 0, 0.7f, 0, 38, 0); }
    if (AS.voice != a_lv) {
        a_lv = AS.voice; int n = AS.voiceSyl; float g = AS.voiceGain, pn = AS.voicePan;
        static const float fm[5] = { 500, 700, 900, 1150, 600 };
        for (int k = 0; k < n; k++) {
            float pitch = 82.0f + (nzf(rng) * 0.5f + 0.5f) * 40.0f + ((k % 4) == 3 ? 25.0f : 0.0f);
            addShot(sh, 5, -0.11f * k, 1.3f * g, pn, pitch, fm[(nzf(rng) > 0 ? 1 : 0) + (int)((nzf(rng) * 0.5f + 0.5f) * 3.99f)]);
        }
    }
    for (int i = 0; i < N; i++) {
        float fa = AS.fear; a_fearA += (fa - a_fearA) * 0.0003f;
        float hmt = AS.hum; a_humA += (hmt - a_humA) * 0.002f;
        a_hp += TAU_F * 50.0f / SR; if (a_hp > TAU_F) a_hp -= TAU_F;
        float hp = a_hp;
        float hum = (0.5f * fsin(hp) + 0.35f * fsin(2 * hp) + 0.22f * fsin(3 * hp) + 0.10f * fsin(6 * hp)) * 0.055f * a_humA;
        a_h2 += TAU_F * 120.0f / SR; if (a_h2 > TAU_F) a_h2 -= TAU_F;
        hum += fsin(a_h2) * 0.008f * a_humA * (0.6f + 0.4f * fsin(a_dsp * 7.0f));
        a_hissLP += 0.2f * (nzf(rng) - a_hissLP); hum += a_hissLP * 0.012f * a_humA;
        a_dr1 += TAU_F * 43.0f / SR; if (a_dr1 > TAU_F) a_dr1 -= TAU_F;
        a_dr2 += TAU_F * 43.8f / SR; if (a_dr2 > TAU_F) a_dr2 -= TAU_F;
        a_dsp += 1.0f / SR; if (a_dsp > 600.0f) a_dsp -= 600.0f;
        float drone = (fsin(a_dr1) + fsin(a_dr2)) * 0.022f * (0.7f + 0.3f * fsin(a_dsp * 0.4f));
        drone += fsin(TAU_F * 233.0f * a_dsp) * fsin(TAU_F * 5.5f * a_dsp) * 0.018f * a_fearA;
        float L = hum + drone, R = hum + drone;
        if (a_fearA > 0.1f) {
            a_hb += (55.0f + 95.0f * a_fearA) / 60.0f / SR;
            if (a_hb >= 1.0f) { a_hb -= 1.0f; addShot(sh, 2, 0, 0.55f * a_fearA + 0.1f, 0, 58, 0); addShot(sh, 2, -0.24f, 0.4f * a_fearA, 0, 48, 0); }
        }
        for (int k = 0; k < NSHOT; k++) if (sh[k].type) { float m = shotSample(&sh[k], rng); L += m * sh[k].gl; R += m * sh[k].gr; }
        float ms = AS.master * 0.9f;
        out[i * 2] = softclip(L * ms) * 0.92f; out[i * 2 + 1] = softclip(R * ms) * 0.92f;
    }
}


/* ============================================================ plataforma Nintendo 3DS */
static uint32_t hudmem[MAXW * MAXH], botmem[320 * 240];
static int g_ww = 400, g_wh = 240, quality = 1, xm[400];
static float titleT; static uint32_t baseSeed; static int gamesCount; static volatile int running = 1;

static int loadQ(int def) {
    FILE *f = fopen("sdmc:/3ds/backrooms3ds.cfg", "r"); if (!f) return def;
    int q = fgetc(f) - '0'; fclose(f); return (q >= 1 && q <= 3) ? q : def;
}
static void saveQ(void) { FILE *f = fopen("sdmc:/3ds/backrooms3ds.cfg", "w"); if (f) { fputc('0' + quality, f); fclose(f); } }
static uint32_t nextSeed(void) { return baseSeed ^ ((uint32_t)(gt * 1000.0f) * 2654435761u) ^ ((uint32_t)(++gamesCount) * 0x9e3779b9u); }
static void setDims(int w, int h, uint32_t *b) { g_rw = w; g_rh = h; fb = b; }
static void applyQuality(void) {
    g_ww = MAXW / quality; g_wh = MAXH / quality;
    for (int x = 0; x < 400; x++) xm[x] = x * g_ww / 400;
    setDims(g_ww, g_wh, fbmem); initVig();
}
static void upscale(void) {
    for (int y = 0; y < 240; y++) {
        const uint32_t *src = &fbmem[(y * g_wh / 240) * g_ww]; uint32_t *dst = &hudmem[y * 400];
        for (int x = 0; x < 400; x++) dst[x] = src[xm[x]];
    }
}
/* los framebuffers de la 3DS son BGR8 rotados: columna a columna, de abajo arriba */
static void writeFB(u8 *dst, const uint32_t *src, int w) {
    for (int x0 = 0; x0 < w; x0 += 8) for (int y0 = 0; y0 < 240; y0 += 8)
        for (int x = x0; x < x0 + 8; x++) {
            u8 *col = dst + x * 240 * 3;
            for (int y = y0; y < y0 + 8; y++) { uint32_t c = src[y * w + x]; u8 *p = col + (239 - y) * 3; p[0] = (u8)c; p[1] = (u8)(c >> 8); p[2] = (u8)(c >> 16); }
        }
}
static void renderEye(float off) {
    float opx = px, opy = py;
    px += -sinf(yaw) * off; py += cosf(yaw) * off;
    setDims(g_ww, g_wh, g_ww == 400 ? hudmem : fbmem);
    render_world(); render_sprites(); post();
    px = opx; py = opy;
    if (g_ww != 400) upscale();
    setDims(400, 240, hudmem);
    render_overlay();
    setDims(g_ww, g_wh, fbmem);
}

static void drawBottom(void) {
    setDims(320, 240, botmem);
    for (int i = 0; i < 320 * 240; i++) fb[i] = 0x0c0b06;
    int ox = 6, oy = 6;
    rectA(ox - 2, oy - 2, ox + MW * 3 + 2, oy + MH * 3 + 2, 0x2a2410, 255);
    for (int y = 0; y < MH; y++) for (int x = 0; x < MW; x++) {
        if (!explored[y][x]) continue;
        uint32_t c = map[y][x] == 0 ? RGB(150, 130, 60) : (map[y][x] == 3 ? RGB(40, 230, 110) : RGB(70, 60, 30));
        for (int j = 0; j < 3; j++) for (int i = 0; i < 3; i++) pset(ox + x * 3 + i, oy + y * 3 + j, c);
    }
    for (int i = 0; i < 3; i++) if (!bgot[i] && explored[(int)by[i]][(int)bx[i]]) {
        int bxp = ox + (int)(bx[i] * 3), byp = oy + (int)(by[i] * 3);
        for (int j = -1; j <= 1; j++) for (int k = -1; k <= 1; k++) pset(bxp + k, byp + j, RGB(255, 245, 120));
    }
    int ppx = ox + (int)(px * 3), ppy = oy + (int)(py * 3);
    for (int j = -2; j <= 2; j++) for (int k = -2; k <= 2; k++) pset(ppx + k, ppy + j, RGB(255, 255, 255));
    for (int k = 3; k < 8; k++) pset(ppx + (int)(cosf(yaw) * k), ppy + (int)(sinf(yaw) * k), RGB(255, 80, 60));
    int x0 = 186; char b[48];
    drawText(x0, 8, "BOTELLAS", 1, RGB(235, 225, 170), 1);
    snprintf(b, sizeof b, "%d/3", bottles); drawText(x0, 26, b, 3, bottles == 3 ? RGB(120, 255, 150) : RGB(250, 240, 190), 1);
    drawText(x0, 70, "RESISTENCIA", 1, RGB(235, 225, 170), 1);
    rectA(x0, 88, x0 + 100, 96, 0x000000, 200);
    rectA(x0 + 1, 89, x0 + 1 + (int)(98 * stamina), 95, exhausted ? RGB(210, 60, 50) : RGB(235, 215, 110), 255);
    if (raulActive && fearS > 0.3f && ((int)(gt * 4)) & 1) drawText(x0, 112, "¡PELIGRO!", 2, RGB(240, 60, 50), 1);
    snprintf(b, sizeof b, "Resol.: %dx%d", g_ww, g_wh); drawText(x0, 150, b, 1, RGB(180, 175, 140), 1);
    drawText(6, 182, "Pad: mover  L/R: correr  Tocar/C: mirar", 1, RGB(200, 195, 160), 0);
    drawText(6, 198, "Y/A: girar  X/B: arriba/abajo", 1, RGB(200, 195, 160), 0);
    drawText(6, 214, "START: pausa   SELECT: calidad", 1, RGB(200, 195, 160), 0);
    setDims(g_ww, g_wh, fbmem);
}

/* ---- audio (NDSP) en un hilo propio ---- */
#define ANB 4
#define ANS 1024
static void audioThread(void *arg) {
    (void)arg;
    if (R_FAILED(ndspInit())) return;   /* sin dspfirm.cdc no hay sonido, pero el juego sigue */
    ndspSetOutputMode(NDSP_OUTPUT_STEREO);
    ndspChnSetInterp(0, NDSP_INTERP_LINEAR); ndspChnSetRate(0, (float)SR); ndspChnSetFormat(0, NDSP_FORMAT_STEREO_PCM16);
    float mix[12]; memset(mix, 0, sizeof mix); mix[0] = 1.0f; mix[1] = 1.0f; ndspChnSetMix(0, mix);
    int16_t *buf = (int16_t *)linearAlloc(ANB * ANS * 2 * sizeof(int16_t));
    ndspWaveBuf wb[ANB]; memset(wb, 0, sizeof wb);
    static float tmp[ANS * 2];
    for (int i = 0; i < ANB; i++) { wb[i].data_vaddr = &buf[i * ANS * 2]; wb[i].nsamples = ANS; wb[i].status = NDSP_WBUF_DONE; }
    while (running) {
        for (int i = 0; i < ANB; i++) if (wb[i].status == NDSP_WBUF_DONE) {
            audio_fill(tmp, ANS);
            int16_t *o = &buf[i * ANS * 2];
            for (int k = 0; k < ANS * 2; k++) { float v = tmp[k]; if (v > 1) v = 1; if (v < -1) v = -1; o[k] = (int16_t)(v * 30000.0f); }
            DSP_FlushDataCache(o, ANS * 2 * sizeof(int16_t));
            ndspChnWaveBufAdd(0, &wb[i]);
        }
        svcSleepThread(4000000LL);
    }
    ndspChnWaveBufClear(0); linearFree(buf); ndspExit();
}

int main(int argc, char **argv) {
    (void)argc; (void)argv;
    gfxInitDefault(); gfxSet3D(true); gfxSetDoubleBuffering(GFX_BOTTOM, false);
    bool isNew = false; APT_CheckNew3DS(&isNew); if (isNew) osSetSpeedupEnable(true);
    int haveIr = R_SUCCEEDED(irrstInit());
    gen_wall(0); gen_wall(1); gen_wall(2); gen_door(); gen_floor(); gen_ceil(); gen_raul(0); gen_raul(1); gen_bottle();
    initLUTs();
    quality = loadQ(isNew ? 1 : 3);
#ifdef HOST_TEST
    if (getenv("HQ")) quality = atoi(getenv("HQ"));
#endif
    applyQuality();
    baseSeed = (uint32_t)osGetTime(); newGame(baseSeed); state = ST_TITLE;
    APT_SetAppCpuTimeLimit(30);
    Thread th = threadCreate(audioThread, NULL, 32 * 1024, 0x18, 1, false);
    if (!th) th = threadCreate(audioThread, NULL, 32 * 1024, 0x18, -2, false);
    u64 last = osGetTime(); int frame = 0; int tPrev = 0, tx0 = 0, ty0 = 0;
    while (aptMainLoop() && running) {
        hidScanInput(); u32 kd = hidKeysDown(), kh = hidKeysHeld();
        circlePosition cp; hidCircleRead(&cp);
        circlePosition cs; cs.dx = 0; cs.dy = 0;
        if (haveIr) { irrstScanInput(); irrstCstickRead(&cs); }
        touchPosition tp; hidTouchRead(&tp);
        u64 now = osGetTime(); float dt = (float)(now - last) / 1000.0f; last = now; if (dt > 0.1f) dt = 0.1f; if (dt < 0) dt = 0;
#ifdef HOST_TEST
        if (frame == 900) { state = ST_DEAD; deadT = 0.5f; } if (frame == 920) deadT = 3.0f;
        if (frame == 940) { state = ST_WIN; winT = 2.0f; } if (frame == 960) state = ST_PAUSE;
#endif
        if (kd & KEY_SELECT) { quality = quality % 3 + 1; applyQuality(); saveQ(); }
        switch (state) {
        case ST_TITLE: if (kd & (KEY_START | KEY_A)) { newGame(nextSeed()); state = ST_PLAY; } break;
        case ST_PLAY: if (kd & KEY_START) { state = ST_PAUSE; inFw = inSt = inTurn = 0; kShift = 0; } break;
        case ST_PAUSE: if (kd & KEY_START) state = ST_PLAY; else if (kd & KEY_Y) { newGame(nextSeed()); state = ST_PLAY; } else if (kd & KEY_B) running = 0; break;
        case ST_DEAD: if ((kd & (KEY_A | KEY_START)) && deadT > 2.4f) { newGame(nextSeed()); state = ST_PLAY; } break;
        case ST_WIN: if ((kd & (KEY_A | KEY_START)) && winT > 1.0f) { newGame(nextSeed()); state = ST_PLAY; } break;
        }
        if (state == ST_PLAY) {
            float fx = cp.dx / 150.0f, fy = cp.dy / 150.0f, mag = sqrtf(fx * fx + fy * fy);
            if (mag < 0.14f) { fx = fy = 0; } else if (mag > 1.0f) { fx /= mag; fy /= mag; }
            inSt = fx; inFw = fy; kShift = (kh & (KEY_L | KEY_R)) != 0;
            float csx = cs.dx / 150.0f, csy = cs.dy / 150.0f; if (fabsf(csx) < 0.15f) csx = 0; if (fabsf(csy) < 0.15f) csy = 0;
            inTurn = ((kh & (KEY_A | KEY_DRIGHT)) ? 1.0f : 0.0f) - ((kh & (KEY_Y | KEY_DLEFT)) ? 1.0f : 0.0f) + csx * 1.2f;
            float pd = ((kh & (KEY_X | KEY_DUP)) ? 1.0f : 0.0f) - ((kh & (KEY_B | KEY_DDOWN)) ? 1.0f : 0.0f) + csy;
            pitchPx = clampf(pitchPx + pd * 110.0f * dt, -56.0f, 56.0f);
            if (kh & KEY_TOUCH) {
                if (tPrev) { yaw += (tp.px - tx0) * 0.006f; pitchPx = clampf(pitchPx - (tp.py - ty0) * 0.5f, -56.0f, 56.0f); }
                tx0 = tp.px; ty0 = tp.py; tPrev = 1;
            } else tPrev = 0;
        }
        AS.master = state == ST_PAUSE ? 0.3f : 1.0f;
        if (state == ST_PLAY) update(dt);
        else if (state == ST_TITLE) { titleT += dt; gt += dt; yaw += dt * 0.12f; updateLights(gt); AS.fear = 0; }
        else if (state == ST_DEAD) { deadT += dt; gt += dt; updateLights(gt); }
        else if (state == ST_WIN) { winT += dt; updateLights(gt); }
        shakeJ = frnd() - 0.5f;
        /* pantalla superior, con 3D estereoscopico si el deslizador esta activo */
        float sl = osGet3DSliderState();
        u8 *fl = gfxGetFramebuffer(GFX_TOP, GFX_LEFT, NULL, NULL), *fr = gfxGetFramebuffer(GFX_TOP, GFX_RIGHT, NULL, NULL);
        uint32_t rs0 = rs;
        if (sl > 0.03f) {
            renderEye(-0.04f * sl); writeFB(fl, hudmem, 400);
            rs = rs0; renderEye(0.04f * sl); writeFB(fr, hudmem, 400);
        } else { renderEye(0); writeFB(fl, hudmem, 400); memcpy(fr, fl, 400 * 240 * 3); }
        /* pantalla inferior: mapa e informacion (cada 3 fotogramas) */
        if (frame % 6 == 0) { drawBottom(); writeFB(gfxGetFramebuffer(GFX_BOTTOM, GFX_LEFT, NULL, NULL), botmem, 320); }
        gfxFlushBuffers(); gfxSwapBuffers(); gspWaitForVBlank();
        while ((osGetTime() - now) < 30) gspWaitForVBlank();   /* tope de 30 fps: ritmo estable */
        frame++;
    }
    running = 0; threadJoin(th, U64_MAX); threadFree(th);
    if (haveIr) irrstExit();
    gfxExit();
    return 0;
}
