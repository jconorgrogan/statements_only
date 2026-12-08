#!/usr/bin/env python3
"""
Probe 1: Complete numerical & exact checks for Arithmetic.MilnorWood duality:
1. IsDisc / HeightLe on Frey curve E_{a,b,c}: Y^2 = T(T-a)(T+b) (unshifted & depressed, plus Tate p=2 minimal)
2. HasUnitMass (m=1) & IsIntegralForm on E_{a,b,c}
3. MarkedHeightLe on E_{a,b,c} with 2-torsion marks {(0,0), (a,0), (-b,0)}
4. IsDisc on E_lambda: y^2 = t(t-1)(t - a/c) showing product-formula invariance
5. P^1 marked at {0, 1, infty, a/c} under CanonicalLe & IsIntegralForm pole-order cutoff
"""
from fractions import Fraction
import math

TRIPLES = [
    (1, 8, 9),
    (3, 125, 128),
    (2, 3**10 * 109, 23**5),
]

def prime_factors(n: int):
    n = abs(n)
    res = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res

def rad(n: int) -> int:
    r = 1
    for p in prime_factors(n):
        r *= p
    return r

def v_p_frac(q: Fraction, p: int) -> int:
    if q == 0:
        return 10**9
    num, den = abs(q.numerator), q.denominator
    v = 0
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v

def agm(x: float, y: float) -> float:
    for _ in range(60):
        nx = 0.5 * (x + y)
        ny = math.sqrt(x * y)
        if abs(nx - ny) < 1e-15 * nx:
            return nx
        x, y = nx, ny
    return x

def weierstrass_laurent(a1: Fraction, a2: Fraction, a3: Fraction, a4: Fraction, a6: Fraction, terms: int = 18):
    """
    Formal group expansion at O = infty for y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6.
    With z = -x/y, w = -1/y (so x = z/w, y = -1/w):
      w = z^3 + a1*z*w + a2*z^2*w + a3*w^2 + a4*z*w^2 + a6*w^3
    Returns f2 = x(z), f3 = -y(z), f4 = x(z)^2.
    """
    max_k = terms + 6
    w = [Fraction(0)] * max_k
    w[3] = Fraction(1)
    for _ in range(max_k):
        w2 = [Fraction(0)] * max_k
        for i in range(max_k):
            if w[i] == 0:
                continue
            for j in range(max_k - i):
                if w[j] != 0:
                    w2[i + j] += w[i] * w[j]
        w3 = [Fraction(0)] * max_k
        for i in range(max_k):
            if w[i] == 0:
                continue
            for j in range(max_k - i):
                if w2[j] != 0:
                    w3[i + j] += w[i] * w2[j]
        nw = [Fraction(0)] * max_k
        nw[3] = Fraction(1)
        for k in range(max_k):
            if k >= 1:
                nw[k] += a1 * w[k - 1]
            if k >= 2:
                nw[k] += a2 * w[k - 2]
            nw[k] += a3 * w2[k]
            if k >= 1:
                nw[k] += a4 * w2[k - 1]
            nw[k] += a6 * w3[k]
        w = nw

    u = [w[3 + i] for i in range(terms)]
    inv_u = [Fraction(0)] * terms
    inv_u[0] = Fraction(1)
    for m in range(1, terms):
        inv_u[m] = -sum(u[i] * inv_u[m - i] for i in range(1, m + 1))

    f3 = {m - 3: inv_u[m] for m in range(terms)}
    f2 = {m - 2: inv_u[m] for m in range(terms)}
    f4 = {}
    for i in range(terms):
        for j in range(terms - i):
            p = (i - 2) + (j - 2)
            if p <= terms - 5:
                f4[p] = f4.get(p, Fraction(0)) + inv_u[i] * inv_u[j]
    return f2, f3, f4

def isdisc_bounds(f2, f3, f4, bad_primes):
    req_inf = []
    for k, fk in [(2, f2), (3, f3), (4, f4)]:
        for n, coeff in fk.items():
            if n > -k and coeff != 0:
                req_inf.append((math.log(abs(float(coeff))) / (n + k), k, n, coeff))
    neg_log_mu, bk, bn, bc = max(req_inf, key=lambda x: x[0])

    nu_sum = 0.0
    nu_nonzero = {}
    for p in bad_primes:
        min_vp = 0.0
        for k, fk in [(2, f2), (3, f3), (4, f4)]:
            for n, coeff in fk.items():
                if n > -k and coeff != 0:
                    vp_c = v_p_frac(coeff, p)
                    min_vp = max(min_vp, -vp_c / (n + k))
        if abs(min_vp) > 1e-12:
            nu_nonzero[p] = min_vp
            nu_sum += min_vp * math.log(p)
    return neg_log_mu, bk, bn, bc, nu_sum, nu_nonzero

print("=== PART 1: MilnorWood.IsDisc & HeightLe on Y^2 = T(T-a)(T+b) (g=1) ===")
for a, b, c in TRIPLES:
    bad_primes = sorted(prime_factors(2 * 3 * a * b * c).keys())
    # 1A: Integral Frey model: a2 = b - a, a4 = -a*b
    f2, f3, f4 = weierstrass_laurent(Fraction(0), Fraction(b - a), Fraction(0), Fraction(-a * b), Fraction(0), terms=16)
    neg_log_mu, bk, bn, bc, nu_sum, nu_nz = isdisc_bounds(f2, f3, f4, bad_primes)

    # 1B: Depressed Weierstrass at infinity (shift T -> T - (b-a)/3 so a2' = 0; leaves c4, c6)
    b2 = Fraction(4 * (b - a))
    b4 = Fraction(-2 * a * b)
    c4 = b2**2 - 24 * b4
    c6 = -b2**3 + 36 * b2 * b4
    a4_dep = -c4 / 48
    a6_dep = -c6 / 864
    g2, g3, g4 = weierstrass_laurent(Fraction(0), Fraction(0), Fraction(0), a4_dep, a6_dep, terms=16)
    # Note: g4 = g2^2 has zero z^-2 term! Let's check depressed -log|mu_inf|!
    dep_neg_log_mu, dbk, dbn, dbc, _, _ = isdisc_bounds(g2, g3, g4, bad_primes)

    # 1C: Check p=2 minimal model reduction (for 3+125=128, check if u=2, r=1, s=1, t=0 makes coeffs 2-integral!)
    # Variable change x = u^2 x' + r, y = u^3 y' + s*u^2*x' + t:
    # For Y^2 = T^3 + (b-a)T^2 - ab*T: test r in {0,1,2,3}, s in {0,1}, t in {0,1,2,3} with u=2
    min_u2 = False
    for r in range(4):
        for s in range(2):
            for t in range(4):
                # a1' = 2s / u
                # a2' = (a2 - s^2 + 3r) / u^2
                # a3' = (2t + a1*r) / u^3 = t / 4
                # a4' = (a4 + 2*a2*r + 3*r^2 - 2*s*t) / u^4
                # a6' = (r^3 + a2*r^2 + a4*r - t^2) / u^6
                A2 = b - a
                A4 = -a * b
                a1p = Fraction(2 * s, 2)
                a2p = Fraction(A2 - s * s + 3 * r, 4)
                a3p = Fraction(2 * t, 8)
                a4p = Fraction(A4 + 2 * A2 * r + 3 * r * r - 2 * s * t, 16)
                a6p = Fraction(r**3 + A2 * r * r + A4 * r - t * t, 64)
                if all(v_p_frac(x, 2) >= 0 for x in (a1p, a2p, a3p, a4p, a6p)):
                    min_u2 = (r, s, t, a1p, a2p, a3p, a4p, a6p)
                    break
            if min_u2:
                break
        if min_u2:
            break

    h_naive_W = (1.0 / 12.0) * math.log(max(abs(float(c4))**3, float(c6)**2))
    omega1 = math.pi / agm(math.sqrt(c), math.sqrt(a))
    omega2 = math.pi / agm(math.sqrt(c), math.sqrt(b))
    area_E = omega1 * omega2
    bergman_log_eta = -0.5 * math.log(area_E)
    log_c = math.log(c)
    log_rad = math.log(rad(2 * a * b * c))

    # Also check E_lambda: y^2 = t(t-1)(t - a/c) over Q(sqrt(c))
    lam = Fraction(a, c)
    l2, l3, l4 = weierstrass_laurent(Fraction(0), -(1 + lam), Fraction(0), lam, Fraction(0), terms=12)
    lam_neg_log_mu, _, _, _, lam_nu_sum, lam_nu_nz = isdisc_bounds(l2, l3, l4, bad_primes)

    # Also check MarkedHeightLe with 2-torsion marks {0, a, -b} on E_{a,b,c}:
    # Marked constraint adds |mu_inf^2 * a| <= 1 and |mu_inf^2 * b| <= 1 -> -log|mu_inf| >= 0.5*log(max(a,b))
    marked_req = max(dep_neg_log_mu, 0.5 * math.log(max(a, b)))

    print(f"\nTriple {a} + {b} = {c} (log c = {log_c:.5f}, log rad(2abc) = {log_rad:.5f}):")
    print(f"  [Frey integral] IsDisc -log|mu_inf| = {neg_log_mu:.5f} (k={bk}, n={bn}, coeff={float(bc):.3e}), sum(-log|nu_p|) = {nu_sum:.5f}")
    print(f"  [Frey depressed] IsDisc -log|mu_inf| = {dep_neg_log_mu:.5f} (k={dbk}, n={dbn}, coeff={float(dbc):.3e}), ratio/log(c) = {dep_neg_log_mu/log_c:.5f}")
    print(f"  [p=2 u=2 minimal model exists?] {bool(min_u2)}" + (f" (saves log 2 = {math.log(2):.5f})" if min_u2 else ""))
    print(f"  [E_lambda over Q(sqrt(c))] -log|mu_inf|={lam_neg_log_mu:.5f} + sum(-log|nu_p|)={lam_nu_sum:.5f} => total={lam_neg_log_mu+lam_nu_sum:.5f} (v_p(nu_p)={lam_nu_nz})")
    print(f"  [Marked 2-torsion] -log|mu_inf| >= {marked_req:.5f} (ratio/log(c) = {marked_req/log_c:.5f})")
    print(f"  [1/12 log max(|c4|^3, c6^2)] = {h_naive_W:.5f} (ratio/log(c) = {h_naive_W/log_c:.5f})")
    print(f"  [HasUnitMass m=1] -1/2 log Area(E) = {bergman_log_eta:.5f} (ratio/log(c) = {bergman_log_eta/log_c:.5f})")

print("\n=== PART 2: IsIntegralForm pole-order cutoff N <= m on P^1 at p | c (23^5) ===")
a, b, c = 2, 3**10 * 109, 23**5
p = 23
vp_c = 5
# Test theta_p = (-lam)^m (dX)^m / (1 - lam*X)^N on valuation O_k where 1 - lam*X = p^k * w (k >= 0).
# At O_k: |d(1 - lam*X)/(1 - lam*X) / dX|_{O_k} = |lam|_p / |1 - lam*X|_{O_k} = p^(vp_c + k).
# And |theta_p / (dX)^m|_{O_k} = |(-lam)^m|_p / |1 - lam*X|_{O_k}^N = p^(m*vp_c + N*k).
# Ratio log_p(|theta_p|_{O_k} / |(du/u)/dX|_{O_k}^m) = (N - m) * k!
for m_val in [3]:
    for N_val in [2, 3, 4]:
        excess_at_k = [(N_val - m_val) * k for k in [0, 1, 5, 20]]
        print(f"  m={m_val}, pole order N={N_val} at X=lam^-1: excess log_23(|theta|_{{O_k}} / |(du/u)/dX|_{{O_k}}^m) for k=0,1,5,20 = {excess_at_k}")
