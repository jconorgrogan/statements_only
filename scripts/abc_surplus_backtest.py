#!/usr/bin/env python3
"""
architect-dioph round-2 backtest.  Honest accounting of "surplus" (finite gain - archimedean cost)
for the candidate mechanisms on real abc triples.

Parts
 A. Jets / confluent Vandermonde at the legs {0,1,x} of the lambda-line, nodes with multiplicity m,
    denominators cleared.  Exact integer arithmetic.  Prediction: surplus == 0 identically
    (Astra 6.2 phenomenon) -- legs + Hasse jets alone can never prove anything.
 B. p-curvature payback.  Payback at prime p for jets of order A is e_p(A) = sum_j floor(A/p^(2j+1))
    (remark.pdf item 2), available only at SUPERSINGULAR p.  Compare
      - CM base point  lambda = -1 (y^2 = x^3 - x, CM by Z[i]):  ss  <=>  p = 3 mod 4  (density 1/2)
      - Frey/Legendre point lambda = a/c of each abc triple (non-CM): ss density -> 0
    and report the payback fraction  Phi(A) = sum_{ss p<=A} e_p(A) log p / log(A!)  (Legendre ideal = 1).
 C. Kummer truncation: conductor of Q(zeta_m, x^(1/m), (1-x)^(1/m)) sees rad(abc), height sees abc.
    Report h(x), log rad, tame log-root-discriminant, and the implied slope (= abc quality).
"""
from math import gcd, log, lgamma, comb
from fractions import Fraction

class _Sym:
    """minimal sympy replacement (no external deps)"""
    @staticmethod
    def primefactors(n):
        n = abs(n); out = []; d = 2
        while d * d <= n:
            if n % d == 0:
                out.append(d)
                while n % d == 0: n //= d
            d += 1
        if n > 1: out.append(n)
        return out
    @staticmethod
    def multiplicity(p, n):
        n = abs(n); k = 0
        if n == 0: return 10**9
        while n % p == 0: n //= p; k += 1
        return k
    @staticmethod
    def primerange(lo, hi):
        sieve = bytearray([1]) * hi
        sieve[0:2] = b"\x00\x00"
        for i in range(2, int(hi ** 0.5) + 1):
            if sieve[i]: sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
        return [i for i in range(lo, hi) if sieve[i]]
    @staticmethod
    def prod(xs):
        r = 1
        for x in xs: r *= x
        return r
    class Matrix:
        def __init__(self, rows): self.rows = [list(r) for r in rows]
        def det(self):
            M = [r[:] for r in self.rows]; n = len(M); det = Fraction(1)
            for i in range(n):
                piv = next((r for r in range(i, n) if M[r][i] != 0), None)
                if piv is None: return Fraction(0)
                if piv != i: M[i], M[piv] = M[piv], M[i]; det = -det
                det *= M[i][i]
                for r in range(i + 1, n):
                    f = M[r][i] / M[i][i]
                    if f: M[r] = [M[r][k] - f * M[i][k] for k in range(n)]
            return det
sympy = _Sym()

TRIPLES = [(1, 8, 9), (5, 27, 32), (1, 2400, 2401), (2, 3**10 * 109, 23**5)]


def rad(n):
    return int(sympy.prod(sympy.primefactors(n))) if n > 1 else 1


# ---------------------------------------------------------------- A
def confluent_vandermonde(nodes, m):
    """Matrix of Hasse derivatives D^(k) T^i at each node, k<m, i < m*len(nodes)."""
    N = m * len(nodes)
    rows = []
    for t in nodes:
        for k in range(m):
            rows.append([Fraction(comb(i, k)) * (t ** (i - k) if i >= k else 0) for i in range(N)])
    return sympy.Matrix(rows).det()


def part_A():
    print("=== A. Hasse jets at the legs {0, 1, x}: surplus must be exactly 0 ===")
    for (a, b, c) in TRIPLES:
        x = Fraction(a, c)
        for m in (1, 2, 3):
            det = Fraction(confluent_vandermonde([Fraction(0), Fraction(1), x], m))
            # theory: det = prod_{i<j} (t_j - t_i)^(m^2) = (1-0)^(m^2) (x-0)^(m^2) (x-1)^(m^2)
            theory = (x * (x - 1)) ** (m * m)
            assert abs(det) == abs(theory), (det, theory)
            # clear denominators: integer Delta = c^(2m^2) * det = +- (a*b)^(m^2)
            Delta = abs(det) * c ** (2 * m * m)
            assert Delta.denominator == 1
            Delta = Delta.numerator
            arch = log(Delta)                                   # archimedean size
            gain_legs = sum(sympy.multiplicity(p, Delta) * log(p) for p in sympy.primefactors(a * b * c))
            trunc_gain = m * m * log(rad(a * b))                  # what a 'radical-only' count would see
            print(f"  {a}+{b}={c}  m={m}:  log|Delta|={arch:9.3f}  leg gain={gain_legs:9.3f}  "
                  f"surplus={gain_legs - arch:+.2e}   (truncated gain {trunc_gain:8.3f})")
    print("  -> identity: Delta = (ab)^(m^2); gain == size, surplus 0 for EVERY triple and m.\n")


# ---------------------------------------------------------------- B
def hasse_invariant_zero(lam_num, lam_den, p):
    """Legendre curve y^2=x(x-1)(x-lam) is supersingular at p (odd, p not | lam(1-lam)den)
    iff H_p(lam) = sum_{i<= (p-1)/2} C((p-1)/2, i)^2 lam^i == 0 mod p."""
    lam = lam_num * pow(lam_den, -1, p) % p
    n = (p - 1) // 2
    inv = [0, 1] + [0] * (n)
    for i in range(2, n + 2):
        inv[i] = (p - (p // i) * inv[p % i] % p) % p
    s, lp, binom = 0, 1, 1
    for i in range(n + 1):
        s = (s + binom * binom * lp) % p
        lp = lp * lam % p
        binom = binom * (n - i) % p * inv[i + 1] % p
    return s == 0


def e_p(A, p):
    e, q = 0, p
    while q <= A:
        e += A // q
        q *= p * p
    return e


def part_B(A=6000):
    print(f"=== B. p-curvature payback for jets of order A={A} (Legendre ideal Phi=1) ===")
    primes = list(sympy.primerange(3, A + 1))
    logAfact = lgamma(A + 1)
    cases = [("CM  lambda=-1 (Z[i])", -1, 1, 1)] + \
            [(f"Frey {a}+{b}={c}", a, c, a * b * c) for (a, b, c) in TRIPLES]
    for name, ln, ld, bad in cases:
        ss = [p for p in primes if bad % p and ld % p and hasse_invariant_zero(ln % p, ld, p)]
        dens = len(ss) / len(primes)
        Phi = sum(e_p(A, p) * log(p) for p in ss) / logAfact
        print(f"  {name:28s}: #ss p<=A = {len(ss):5d}  density = {dens:.4f}   payback Phi = {Phi:.4f}"
              f"   -> eta = {1 - Phi:.3f},  implied slope 1/(1-eta) = {1 / max(Phi, 1e-9):.2f}")
    print("  -> CM base: eta ~ 1/2 (slope-2 regime).  Non-CM Frey point: eta ~ 1, NO payback at x.\n")


# ---------------------------------------------------------------- C
def part_C(m=101):
    print(f"=== C. Kummer truncation, F = Q(zeta_m, x^(1/m), (1-x)^(1/m)), m = {m} (prime) ===")
    for (a, b, c) in TRIPLES:
        assert gcd(m, a * b * c) == 1
        h = log(c)
        r = log(rad(a * b * c))
        # tame primes p | abc: ramification index e = m / gcd(m, v_p) = m (m prime > all exponents)
        tame = 0.0
        for p in sympy.primefactors(a * b * c):
            v = max(sympy.multiplicity(p, a), sympy.multiplicity(p, b), sympy.multiplicity(p, c))
            e = m // gcd(m, v)
            tame += (1 - 1 / e) * log(p)
        mult = log(a * b * c)
        print(f"  {a}+{b}={c}: h(x)=log c={h:7.3f}  log abc={mult:7.3f}  log rad={r:7.3f}  "
              f"tame log-root-disc={tame:7.3f} (+O(log m)={log(m):.2f})   h/rad (quality)={h / r:.3f}")
    print("  -> the leg/conductor term is blind to exponents (p^k and p cost the same (1-1/m)log p);\n"
          "     the height sees them.  'Slope A abc' == 'height <= A * Kummer conductor'.\n")


# ---------------------------------------------------------------- D
def part_D(P=(3, 5, 7, 11, 13)):
    print("=== D. scholze-lit's G_m alternative: Witt carry W_p = (c^p - a^p - b^p)/p (integer) ===")
    for (a, b, c) in TRIPLES:
        for p in P:
            W = (c ** p - a ** p - b ** p)
            assert W % p == 0
            W //= p
            size = log(abs(W))
            legs = sympy.primefactors(a * b * c)
            gain_legs = sum(sympy.multiplicity(q, W) * log(q) for q in legs)
            gain_p = (sympy.multiplicity(p, W) * log(p)) if p not in legs else 0.0
            print(f"  {a}+{b}={c}  p={p:2d}: log|W_p|={size:9.2f}  leg gain={gain_legs:8.2f}  "
                  f"extra p-gain={gain_p:6.2f}  surplus={gain_legs + gain_p - size:+9.2f}"
                  f"   (p*h(x)={p * log(c):8.2f})")
    print("  -> leg gain = log(ab) (+ c-part) once per p, archimedean cost ~ p*log c: the carry has\n"
          "     the Fermat-quotient blow-up; surplus is hugely negative.  Witt carry alone is not the source.\n")


if __name__ == "__main__":
    part_A()
    part_B()
    part_C()
    part_D()
