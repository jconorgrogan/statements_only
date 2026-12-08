import math
from fractions import Fraction

def bareiss_det(mat):
    n = len(mat)
    M = [[int(mat[i][j]) for j in range(n)] for i in range(n)]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            swap = next((r for r in range(k + 1, n) if M[r][k] != 0), None)
            if swap is None:
                return 0
            M[k], M[swap] = M[swap], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * piv - M[i][k] * M[k][j]) // prev
        prev = piv
    return sign * M[n - 1][n - 1]

def poly_deriv(p):
    # p is dict {deg: coeff}
    return {d - 1: c * d for d, c in p.items() if d > 0}

def poly_mul_t_one_minus_t(p):
    # multiply by (T - T^2)
    out = {}
    for d, c in p.items():
        out[d + 1] = out.get(d + 1, 0) + c
        out[d + 2] = out.get(d + 2, 0) - c
    return {d: c for d, c in out.items() if c != 0}

def D_op(p):
    return poly_mul_t_one_minus_t(poly_deriv(p))

def eval_poly_cleared(p, a, c, pow_c):
    # returns c^pow_c * p(a/c)
    total = 0
    for d, coeff in p.items():
        assert d <= pow_c
        total += coeff * (a ** d) * (c ** (pow_c - d))
    return total

print("=== 1. Cleared Integer Log-Wronskian det(c^(i+j) * (D^i(T^j))(a/c)) for m=4 ===")
polys = []
curr = [{j: 1} for j in range(4)]
for i in range(4):
    polys.append(curr)
    curr = [D_op(f) for f in curr]

for name, a, b, c in [("1+8=9", 1, 8, 9), ("3+125=128", 3, 125, 128), ("2+3^10*109=23^5", 2, 3**10 * 109, 23**5)]:
    rows = [[eval_poly_cleared(polys[i][j], a, c, i + j) for j in range(4)] for i in range(4)]
    det_val = bareiss_det(rows)
    expected = 12 * (a * b) ** 6
    assert det_val == expected, (det_val, expected)
    log_det = math.log(abs(det_val))
    hadamard = sum(0.5 * math.log(sum(x * x for x in row)) for row in rows)
    print(f"{name}: det == 12*(ab)^6 (exact={det_val}), log|det|={log_det:.4f}, Hadamard={hadamard:.4f}, G_S - H = {log_det - hadamard:.4f}")

print("\n=== 2. S_3 Artin Frobenius traces for T^3 - 2 vs T^3 - 6 (d_rho = 2) ===")
def s3_frob_trace(c0, p):
    if (3 * c0) % p == 0:
        return None
    roots = sum(1 for x in range(p) if (x**3 + c0) % p == 0)
    return roots - 1  # chi_std(g) = #Fix(g) - 1

primes = [p for p in range(5, 60) if all(p % d != 0 for d in range(2, p))]
for label, c0 in [("T^3 - 2", -2), ("T^3 - 6", -6)]:
    traces = {p: s3_frob_trace(c0, p) for p in primes}
    nonneg_minus = {p: 2 - tr for p, tr in traces.items() if tr is not None}
    nonneg_plus = {p: 2 + tr for p, tr in traces.items() if tr is not None}
    print(f"{label}: tr(p=7)={traces[7]}, 2-tr(7)={nonneg_minus[7]}, 2+tr(7)={nonneg_plus[7]}")
    assert all(v >= 0 for v in nonneg_minus.values()) and all(v >= 0 for v in nonneg_plus.values())
    print(f"  unramified traces (p<60): { {p: tr for p, tr in traces.items() if tr is not None} }")
