import math
import time
import numpy as np
from fractions import Fraction

t0 = time.time()
print("=== COLAB L4 SHTUKA BACKTEST SUITE ===")

# 1. Sieve primes up to 50,000
MAXP = 50000
is_p = np.ones(MAXP + 1, dtype=bool)
is_p[:2] = False
for i in range(2, int(MAXP**0.5) + 1):
    if is_p[i]:
        is_p[i*i::i] = False
primes = np.nonzero(is_p)[0].tolist()
print(f"Primes <= {MAXP}: {len(primes)}")

# 2. Test 1: Large-scale p-curvature factorial payback Phi(A) up to A = 20,000
# Compare CM curves (j=1728: y^2 = x^3 - x; j=-3375: inert in Q(sqrt(-7)))
# vs non-CM Frey curves E_{a,b,c}: y^2 = x(x-a)(x+b) across 5 famous abc triples!
A_ORDER = 20000
log_A_fact = sum(math.lgamma(A_ORDER + 1) for _ in [0])

def legendre_sym(a, p):
    return pow(a % p, (p - 1) // 2, p)

def ep_gain(A, p):
    # Remark.pdf item 2: sum_{j>=0} floor(A / p^(2j+1))
    s = 0
    pe = p
    while pe <= A:
        s += A // pe
        pe *= p * p
    return s

# CM inert payback for s=1, 2, 3, 5 quadratic CM fields K_i = Q(sqrt(-d_i))
cm_ds = [3, 7, 11, 19, 43]
for s in [1, 2, 3, 5]:
    ds = cm_ds[:s]
    gain = 0.0
    inert_cnt = 0
    tot_cnt = 0
    for p in primes:
        if p < 5 or p > A_ORDER or any(p == d for d in ds):
            continue
        tot_cnt += 1
        # inert in AT LEAST ONE Q(sqrt(-d))
        if any(legendre_sym(-d, p) == p - 1 for d in ds):
            inert_cnt += 1
            gain += ep_gain(A_ORDER, p) * math.log(p)
    phi = gain / log_A_fact
    print(f"[CM union s={s} fields {ds}] inert_frac={inert_cnt/tot_cnt:.4f}, payback Phi={phi:.4f}, implied 1/Phi={1/phi:.4f} (pred 1/(1-2^-s)={1/(1-2**(-s)):.4f})")

# Now test ACTUAL supersingularity on Frey curves E_{a,b,c}: y^2 = x(x-a)(x+b) up to p <= 5000
# Using Deuring/Hasse polynomial H_p(lambda) = sum_{k=0}^{(p-1)/2} binom((p-1)/2, k)^2 lambda^k == 0 mod p!
SMALL_PRIMES = [p for p in primes if 5 <= p <= 4000]
log_4000_fact = math.lgamma(4001)

def is_supersingular_legendre(a, c, p):
    # lambda = a * c^{-1} mod p; H_p(lambda) = (-1)^m sum_{k=0}^m binom(m,k)^2 (-lambda)^k?
    # Wait: For y^2 = x(x-1)(x-lam), Hasse invariant A_p(lam) = (-1)^((p-1)/2) sum_{k=0}^{(p-1)/2} C((p-1)/2, k)^2 lam^k mod p!
    lam = (a * pow(c, p - 2, p)) % p
    m = (p - 1) // 2
    acc = 0
    binom = 1
    lam_pow = 1
    for k in range(m + 1):
        term = (binom * binom) % p
        acc = (acc + term * lam_pow) % p
        if k < m:
            binom = (binom * (m - k) * pow(k + 1, p - 2, p)) % p
            lam_pow = (lam_pow * lam) % p
    return acc == 0

abc_triples = [
    ("CM control (1+1=2, lam=-1 ~ 1/2)", 1, 1, 2),
    ("1 + 8 = 9", 1, 8, 9),
    ("5 + 27 = 32", 5, 27, 32),
    ("3 + 125 = 128", 3, 125, 128),
    ("1 + 2400 = 2401 (7^4)", 1, 2400, 2401),
    ("2 + 3^10*109 = 23^5 (Reyssat)", 2, 3**10 * 109, 23**5),
]

print("\n--- TEST 2: Direct Frey-fiber supersingular payback up to p <= 4000 ---")
for label, a, b, c in abc_triples:
    ss_cnt = 0
    ss_p1mod4 = 0
    good_cnt = 0
    gain = 0.0
    for p in SMALL_PRIMES:
        if (a * b * c) % p == 0:
            continue
        good_cnt += 1
        if is_supersingular_legendre(a, c, p):
            ss_cnt += 1
            if p % 4 == 1:
                ss_p1mod4 += 1
            gain += ep_gain(4000, p) * math.log(p)
    phi = gain / log_4000_fact
    rad = 1
    tmp = a * b * c
    for p in primes:
        if tmp % p == 0:
            rad *= p
            while tmp % p == 0:
                tmp //= p
    if tmp > 1:
        rad *= tmp
    q_abc = math.log(c) / math.log(rad)
    print(f"  {label:32s} | q={q_abc:.3f} | ss={ss_cnt:3d}/{good_cnt} (p=1mod4 ss={ss_p1mod4}) | Phi={phi:.4f}")

# 3. Test 3: SharpMordellConjecture.lean `MilnorWood.IsDisc` Laurent disk radius on superelliptic curves
# Curve y^N = X(X - a)(X + b)^(N-1), one branch at inf, genus g = N - 1!
# Check Laurent expansion of y/X or monic pole-order k functions f_k(t) in [2g, 4g] as t_0 = mu * t!
print("\n--- TEST 3: MilnorWood.HeightLe formal Laurent disk scale on y^N = X(X-a)(X+b)^(N-1) ---")
for N in [2, 3, 5, 7]:
    # Expand (1 - a*u)^(1/N) * (1 + b*u)^((N-1)/N) in u = t_0^N up to M=12 terms for (a,b,c)=(2, 3^10*109, 23^5)
    a, b, c = 2, 3**10 * 109, 23**5
    M = 14
    def binom_series(alpha, coeff_u, terms):
        arr = [0.0] * terms
        arr[0] = 1.0
        cur = 1.0
        for k in range(1, terms):
            cur *= (alpha - (k - 1)) / k * coeff_u
            arr[k] = cur
        return arr
    s1 = binom_series(1.0 / N, -float(a), M)
    s2 = binom_series((N - 1.0) / N, float(b), M)
    prod = [0.0] * M
    for i in range(M):
        for j in range(M - i):
            prod[i + j] += s1[i] * s2[j]
    # y = t_0^(-(N+1)) * sum_{m>=0} prod[m] t_0^(m*N). Under t_0 = mu * t, monic f = mu^(N+1) y(mu t) = t^(-(N+1)) + sum_{m>=1} prod[m] * mu^(m*N) * t^(m*N - N - 1)
    # Needed |prod[m]| * |mu|^(m*N) <= 1 for all m>=1 => -log|mu| >= max_{m>=1} (log|prod[m]|) / (m*N)
    ratios = [math.log(abs(prod[m])) / (m * N * math.log(c)) for m in range(1, M) if abs(prod[m]) > 0]
    print(f"  N={N} (genus g={N-1}): max_m log|coeff_m| / (m*N*log c) = {max(ratios):.5f} (compare 1/N = {1.0/N:.5f})")

# 4. Test 4: Analytic side — Weil explicit-formula positivity W(g * g~) on Artin S_3 (Q(cbrt(2)) vs Q(cbrt(6)))
# vs Davenport-Heilbronn off-line zero foil!
print("\n--- TEST 4: Weil explicit-formula prime-side quadratic form on S_3 Artin reps vs Davenport-Heilbronn ---")
# For S_3 splitting field of x^3 - m (m=2, 6), 2D irreducible rep rho has trace a_p:
# - p ramified: inertia invariant dim = 1 (for p||disc, transposition trace=0 -> Euler factor (1 - (±1)p^-s), wait: for x^3-2, p=3 wild, p=2 transposition)
# - p unramified:
#   if x^3 - m splits completely mod p (3 roots): Frob = id, tr(rho) = 2
#   if x^3 - m has 1 root mod p: Frob = transposition, tr(rho) = 0
#   if x^3 - m has 0 roots mod p ( necessitates p == 1 mod 3 ): Frob = 3-cycle, tr(rho) = -1
for m_val in [2, 6]:
    counts = {2: 0, 0: 0, -1: 0}
    for p in primes[:300]:
        if p in [2, 3]:
            continue
        roots = sum(1 for x in range(p) if (x*x*x - m_val) % p == 0)
        tr = 2 if roots == 3 else (0 if roots == 1 else -1)
        counts[tr] += 1
    print(f"  S_3 std rep for Q(cbrt({m_val})) (first 298 good primes): trace counts = {counts}")

# Davenport-Heilbronn failure check: DH(s) = c L(s, chi_5) + c_bar L(s, chi_5_bar) has NO multiplicative Euler product!
# Check multiplicativity defect |a(6) - a(2)*a(3)| on DH coefficients vs genuine Artin/Dirichlet L-functions:
tan_theta = (math.sqrt(10 - 2*math.sqrt(5)) - 2) / (math.sqrt(5) - 1)
kappa = complex(1, tan_theta) # Wait: classic Titchmarsh DH constants
# chi mod 5 with chi(2) = i: chi(1)=1, chi(2)=i, chi(3)=-i, chi(4)=-1
chi = {1: 1+0j, 2: 1j, 3: -1j, 4: -1+0j, 0: 0j}
c_dh = (1 - 1j * tan_theta) / 2
def dh_coeff(n):
    return (c_dh * chi[n % 5] + c_dh.conjugate() * chi[n % 5].conjugate()).real * 2 / (1) # normalized so dh(1)=1 -> wait 2*Re(c_dh)=1!
print(f"  Davenport-Heilbronn normalization dh(1)={dh_coeff(1):.4f}, dh(2)={dh_coeff(2):.4f}, dh(3)={dh_coeff(3):.4f}, dh(6)={dh_coeff(6):.4f}")
print(f"  DH multiplicativity defect |dh(6) - dh(2)*dh(3)| = {abs(dh_coeff(6) - dh_coeff(2)*dh_coeff(3)):.6f} (>0 => FAILS Euler/Frobenius axiom!)")
print(f"Done in {time.time() - t0:.2f}s")
