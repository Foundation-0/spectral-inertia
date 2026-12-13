/* Integer replay for the fixed witnesses. Matrix entries are numerators.
 * No unbounded input: |A| <= 134, |v| <= 1, |2M| <= 3. Even expanding
 * the cubic determinants of the dual sums fits in signed 64 bits. */
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

typedef int64_t Z;
typedef struct { Z e[3][3]; } Matrix;

static Z minor2(Matrix a, int i, int j)
{
    return a.e[i][i]*a.e[j][j] - a.e[i][j]*a.e[j][i];
}

static Z det3(Matrix a)
{
    Z (*m)[3] = a.e;
    return m[0][0]*minor2(a, 1, 2)
         - m[0][1]*(m[1][0]*m[2][2] - m[1][2]*m[2][0])
         + m[0][2]*(m[1][0]*m[2][1] - m[1][1]*m[2][0]);
}

/* Non-strict leading minors alone do not decide semidefiniteness. */
static bool psd(Matrix a)
{
    for (int i = 0; i < 3; ++i) {
        if (a.e[i][i] < 0) return false;
        for (int j = 0; j < i; ++j)
            if (a.e[i][j] != a.e[j][i] || minor2(a, i, j) < 0) return false;
    }
    return det3(a) >= 0;
}

static Matrix mode(Matrix w, Z scale, unsigned mask)
{
    Matrix a = {0};
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            a.e[i][j] = ((mask & (1u << i)) ? w.e[i][j] : 0)
                         - (i == j ? scale : 0);
    return a;
}

/* w and d share a denominator s. The equilibrium is x/t. */
static bool network(Matrix w, Z s, const Z d[3], const Z x[3], Z t)
{
    Matrix a = mode(w, s, 7);
    for (int i = 0; i < 3; ++i) {
        Z r = d[i]*t;
        for (int j = 0; j < 3; ++j) r += a.e[i][j]*x[j];
        if (r || x[i] <= 0 || a.e[i][i] >= 0) return false;
        for (int j = 0; j < i; ++j)
            if (minor2(a, i, j) <= 0) return false;
    }
    if (det3(a) >= 0) return false;
    for (unsigned m = 0; m < 8; ++m) {
        Matrix b = mode(w, s, m);
        Z c1 = -b.e[0][0] - b.e[1][1] - b.e[2][2];
        Z c2 = minor2(b, 0, 1) + minor2(b, 0, 2) + minor2(b, 1, 2);
        Z c3 = -det3(b);
        if (c1 <= 0 || c2 <= 0 || c3 <= 0 || c1*c2 <= c3) return false;
    }
    return true;
}

/* Y = vv', z = Av or (2M)v. The discrete matrices are padded by zero.
 * D is scaled by s in continuous time and by 4 in discrete time. */
static bool dual(Matrix a, Matrix b, const Z v[2][3], bool discrete, Matrix *out)
{
    Matrix sum = {0};
    Z mass = 0;
    for (int k = 0; k < 2; ++k) {
        Matrix op = k ? b : a, y = {0};
        Z z[3] = {0};
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j) {
                z[i] += op.e[i][j]*v[k][j];
                y.e[i][j] = v[k][i]*v[k][j];
            }
        if (!psd(y)) return false;
        for (int i = 0; i < 3; ++i) {
            mass += y.e[i][i];
            for (int j = 0; j < 3; ++j)
                sum.e[i][j] += discrete ? z[i]*z[j] - 4*y.e[i][j]
                                         : z[i]*v[k][j] + v[k][i]*z[j];
        }
    }
    *out = sum;
    return mass > 0 && psd(sum);
}

static bool switching(Matrix *c, Matrix *d, Matrix *s)
{
    Matrix w = {{{0,-4,0},{4,0,1},{1,0,0}}};
    Matrix u = {{{-114,-38,57},{76,19,57},{0,-76,19}}};
    Matrix m = {{{0,3,0}}}, n = {{{0},{-3,0,0}}};
    const Z vc[2][3] = {{1,-1,0},{1,1,0}};
    const Z vs[2][3] = {{0,1,1},{0,1,-1}};
    const Z vd[2][3] = {{0,1,0},{1,0,0}};

    /* Opposite single shears: trace zero and det = p*t*(1-t)/4.
     * Check max det <= p/16 < (7/8)^2 and det(-I - MN) < 0. */
    Z p = -m.e[0][1]*n.e[1][0];
    if (m.e[0][0] || m.e[1][0] || m.e[1][1] ||
        n.e[0][0] || n.e[0][1] || n.e[1][1] ||
        4*p >= 49 || 4-p >= 0) return false;
    return network(w, 1, (Z[]){5,-4,0}, (Z[]){1,1,1}, 1)
        && network(u, 20, (Z[]){-18,-56,77}, (Z[]){4333,912818,906966}, 912742)
        && dual(mode(w, 1, 1), mode(w, 1, 2), vc, false, c)
        && dual(mode(u, 20, 2), mode(u, 20, 4), vs, false, s)
        && dual(m, n, vd, true, d);
}

/* The first three pivots are 1. Eliminate the three unit couplings
 * from the last diagonal to recover the scaled fourth leading minor. */
static Z schur(Z last, Z scale)
{
    return last - scale - scale - scale;
}

enum { DEPTH = 15, CAPACITY = 128 };
typedef struct { unsigned i, j, k; } Tile;
typedef struct { Tile tiles[CAPACITY]; unsigned count; } Cover;
typedef struct { Z det, lower; } Test;

static Z absolute(Z x) { return x < 0 ? -x : x; }

/* Coordinates in units of 2^-16, determinants in units of 2^-32.
 * 0 <= i,j < 2^k and k <= 15, so |dx|, |dy| < 65536. */
static Test inertia(Tile t, unsigned gamma)
{
    Z h = INT64_C(1) << (DEPTH - t.k);
    Z dx = (2*t.i+1)*h - 33*512, dy = (2*t.j+1)*h - 65*512;
    Z scale = INT64_C(1) << 32;
    Z last = 3*scale + dx*dx + dy*dy - 128*128 + gamma*4096;
    Z det = schur(last, scale);
    return (Test){det, det - 2*h*(absolute(dx) + absolute(dy))};
}

static bool assemble(Cover *out, Tile t, unsigned gamma)
{
    Test q = inertia(t, gamma);
    if (q.det > 0 && q.lower > 0) {
        if (out->count == CAPACITY) return false;
        out->tiles[out->count++] = t;
        return true;
    }
    if (t.k == DEPTH) return false;
    for (unsigned b = 0; b < 4; ++b) {
        Tile child = {2*t.i + b%2, 2*t.j + b/2, t.k+1};
        if (!assemble(out, child, gamma)) return false;
    }
    return true;
}

/* Word-wise FNV recurrence, with specified unsigned wraparound. */
static void mix(uint64_t *hash, uint64_t value)
{
    *hash = (*hash ^ value) * UINT64_C(1099511628211);
}

/* Every dyadic square occupies one contiguous interval in Morton order
 * on depth-15 cells. Exact adjacency detects overlaps as well as holes.
 * For gamma=0 the bottom half consists of the first two root quadrants. */
static bool verify(const Cover *cover, unsigned gamma, uint64_t *hash)
{
    uint64_t next = 0, target = UINT64_C(1) << (2*DEPTH - (gamma == 0));
    if (cover->count > CAPACITY || (gamma != 0 && gamma != 5)) return false;
    for (unsigned a = 0; a < cover->count; ++a) {
        Tile t = cover->tiles[a];
        if (t.k > DEPTH || t.i >= (1u<<t.k) || t.j >= (1u<<t.k)) return false;
        uint64_t offset = 0, size = UINT64_C(1) << (2*(DEPTH-t.k));
        for (unsigned b = t.k; b > 0; --b) {
            unsigned bit = 1u << (b-1);
            offset = 4*offset + (t.j & bit ? 2u : 0u) + (t.i & bit ? 1u : 0u);
        }
        if (offset*size != next) return false;
        next += size;
        Test q = inertia(t, gamma);
        if (q.det <= 0 || q.lower <= 0) return false;
        mix(hash, gamma);
        mix(hash, t.i);
        mix(hash, t.j);
        mix(hash, t.k);
        mix(hash, (uint64_t)q.det);
        mix(hash, (uint64_t)q.lower);
    }
    return next == target;
}

static bool negative_controls(Cover test)
{
    /* All leading minors nonnegative, but the third diagonal is negative. */
    Matrix bad = {{{1,0,0},{0,0,0},{0,0,-1}}}, out;
    const Z empty[2][3] = {{0},{0}};
    if (psd(bad) || dual(bad, bad, empty, false, &out)) return false;
    uint64_t h = 0;
    if (test.count < 2) return false;
    --test.count;
    if (verify(&test, 5, &h)) return false;
    ++test.count;
    /* Exchange a leaf for a duplicate of equal area, then try a whole
     * square with positive centre but insufficient margin. */
    unsigned i = 1;
    while (i < test.count && test.tiles[i].k != test.tiles[0].k) ++i;
    if (i == test.count) return false;
    test.tiles[i] = test.tiles[0];
    if (verify(&test, 5, &h)) return false;
    test.count = 1;
    test.tiles[0] = (Tile){0,0,0};
    return !verify(&test, 5, &h);
}

/* q(i/n,j/n) in units of (512 n)^-2. */
static Z point(Z i, Z j, Z n)
{
    Z dx = 512*i - 132*n, dy = 512*j - 260*n;
    Z unit = 512*512*n*n;
    return schur(3*unit + dx*dx + dy*dy - n*n, unit);
}

static unsigned grids(uint64_t *hash)
{
    unsigned count = 0;
    /* At the minimiser one damping step in units of (512*128)^-2
     * equals 4096. Four steps give equality, five give strictness. */
    if (point(33, 65, 128) != -4*4096 || point(1, 1, 2) <= 0) return 0;
    for (Z n = 15; n <= 63; n = 2*n+1) {
        for (Z j = 0; j <= n; ++j)
            for (Z i = 0; i <= n; ++i) {
                Z q = point(i, j, n);
                if (q <= 0) return 0;
                mix(hash, (uint64_t)q);
                ++count;
            }
    }
    return count;
}

static bool benchmark(void)
{
    /* Every square at depths 0 to 12, for both shifts. Include failures.
     * Consume both the centre determinant and the certified margin. */
    uint64_t checks = 0, passes = 0, checksum = 0;
    clock_t start = clock();
    for (unsigned k = 0; k <= 12; ++k)
        for (unsigned j = 0; j < (1u<<k); ++j)
            for (unsigned i = 0; i < (1u<<k); ++i)
                for (unsigned g = 0; g <= 5; g += 5) {
                    Test q = inertia((Tile){i,j,k}, g);
                    ++checks;
                    passes += q.det > 0 && q.lower > 0;
                    mix(&checksum, (uint64_t)q.det);
                    mix(&checksum, (uint64_t)q.lower);
                }
    clock_t stop = clock();
    if (start == (clock_t)-1 || stop == (clock_t)-1 || stop <= start) return false;
    fprintf(stderr, "checks=%" PRIu64 " passes=%" PRIu64 " checksum=%016" PRIx64
            " checks_per_cpu_second=%" PRIu64 "\n", checks, passes, checksum,
            checks*(uint64_t)CLOCKS_PER_SEC/(uint64_t)(stop-start));
    return true;
}

int main(int argc, char **argv)
{
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--bench"))) return 2;
    uint64_t hash = UINT64_C(14695981039346656037);
    Cover safe = {0}, repaired = {0};
    Matrix c, d, s;
    if (!switching(&c, &d, &s)
        || !assemble(&safe, (Tile){0,0,1}, 0)
        || !assemble(&safe, (Tile){1,0,1}, 0)
        || !assemble(&repaired, (Tile){0,0,0}, 5)
        || !verify(&safe, 0, &hash)
        || !verify(&repaired, 5, &hash)
        || !negative_controls(repaired)) return 1;
    unsigned grid = grids(&hash);
    if (!grid || (argc == 2 && !benchmark())) return 1;
    printf("{\"continuous\":[%" PRId64 ",%" PRId64 ",%" PRId64 "],"
           "\"discrete\":[%" PRId64 ",%" PRId64 "],\"grid\":%u,"
           "\"hash\":\"%016" PRIx64 "\",\"repaired\":%u,"
           "\"sabau\":[%" PRId64 ",%" PRId64 ",%" PRId64 ",%" PRId64
           ",%" PRId64 ",%" PRId64 "],\"safe\":%u}\n",
           c.e[0][0], c.e[1][1], c.e[2][2], d.e[0][0], d.e[1][1], grid,
           hash, repaired.count, s.e[0][0], s.e[0][1], s.e[0][2], s.e[1][1],
           s.e[1][2], s.e[2][2], safe.count);
    return 0;
}
