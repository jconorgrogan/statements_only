# architect-dioph: what `AbsoluteShtuka` has to do for abc, Roth and Vojta

> [!IMPORTANT]
> Status of this document. Sections 1–2 are **proved** here: they are short, standard computations. Section 3 is **forced by the clues** (remark.pdf p.3, the HeightTransfer/LogCotangent namespaces and the constants). Sections 4–6 are **hypotheses**. They fit every number in the tarball, but nobody outside Alpöge's group can check them against the withheld file. Nothing here proves abc.

---

## 0. Bottom line

1. **Kummer/Belyi/Fermat base change cannot turn slope 2 into slope 1.** An inequality `h ≤ A·(r + δ) + small` with equal coefficients on radical and root discriminant is invariant under log-étale covers of P¹∖{0,1,∞}. This is the log Riemann–Hurwitz identity `K_C + D_C = f^*(K + D)`. The Kummer field test gives `δ(Q(ζ_m, x^{1/m}, (1−x)^{1/m})) ≤ log rad(abc) + 3 log m`, so going up in the tower only makes things worse (§1). **The slope gain has to come from the core multiplicity, not from formal reductions.** That agrees with SlopeOne having a *huge* B: the δ-coefficient is sacrificed.
2. **Slope means multiplicity.** In a Stepanov count, an auxiliary section with multiplicity M at the "legs" gives slope `(M+1)/M`. So **slope 2 is Stepanov with multiplicity one**, which is remark.pdf item 4 verbatim: "W(1_S) ≥ 0 via a determinant, interpret as Stepanov with multiplicity one again; bootstrap!!". Multiplicity one needs no derivative at all, so it costs nothing at small residue fields or ramified primes. That is why it holds **uniformly in [F:Q]** with single-exponential constants. Slope `1 + 1/(t+1)` needs higher multiplicity, i.e. "absolute derivatives" `D^a` whose factorial cost `a log a` is paid back p-adically. The slope excess equals the fraction of that payback that is missing (§3).
3. **How D(1)=0 and the archimedean blow-up are avoided.** The shtuka never differentiates integers. The derivative lives on the **λ-line Y(2) = P¹∖{0,1,∞}** (the Legendre/Frey family, the level-2 modular curve), where:
   - Jacobi's identity `θ₃⁴ = θ₂⁴ + θ₄⁴` *is* `a + b = c`;
   - Kodaira–Spencer gives `ω^{⊗2} ≅ Ω¹(log{0,1,∞})`;
   - the invariant (Ramanujan–Serre–Maass) derivation D is a genuine derivation with divided powers.

   At a point, the archimedean size of `D^a/Ω^a` is about `a!·C^a`. That factorial cost is paid back p-adically **across all primes at once**, never as `|x|^p`. The payback comes from p-curvature: `D^p ≡ 0` at the primes inert in a CM field K gives `p^{a/p + a/p³ + …}` (remark.pdf item 2). The bookkeeping is done by the Bost slope inequality (item 13).
   - **Surplus (answering the #7 red-team).** If every prime gave the full Legendre amount `v_p(a!)`, the balance would be exactly **zero** (`Σ_p v_p(a!) log p = log a!`). That is the `3^{m²}` zero-surplus phenomenon.
   - The inert primes recover only about `Σ_{inert p ≤ a} (a/p) log p ≈ ½·a log a`. Split primes give `θ^p ≡ θ` (periodic), so they recover nothing.
   - **The deficit fraction (½) is the slope excess (2 = 1/½).** Shrinking the deficit to `2^{-s}` with s CM fields gives slope `1/(1 − 2^{-s})`. The Stepanov surplus itself comes from the global degree-versus-zeros count, not from any single Vandermonde.
4. **Forensics of the constants in SlopeOne** (§5). Put `s = 2¹³(t+2)`. Then `B = E = 2^s` and `C = 2^{(2^s)^8} = 2^{B⁸}`. This matches **base change to a compositum L of s quadratic CM fields** of degree `2^s`:
   - a prime p ≤ a fails to be inert in all of them with density `2^{-s}`;
   - `C = exp(poly([L:Q]))` is exactly the Lagarias–Odlyzko threshold for unconditional effective Chebotarev in L.

   The ℚ-route has `s' = 12n + 90`.

---

## 1. Proved: the Kummer test, and why A = B cannot self-improve

Notation: `h` is the absolute log height, `r = logarithmicRadical`, `δ_F = log|disc F|/[F:Q]`. Take `x = a/c` with `a + b = c` coprime.

**Kummer field.** Let `F_m = Q(ζ_m, x^{1/m}, (1−x)^{1/m})`, so `n = [F_m:Q] ≤ m³`. F_m is ramified only at `p | m·abc`. Serre's (Hensel's) bound `δ_F ≤ Σ_{p ram} log p + log n` gives

  `δ_{F_m} ≤ log rad(abc) + 3 log m`.

At tame primes `p ∤ m` the contribution is exactly `(1 − 1/e_p) log p`. Hence:

| Point used | h | r | δ | Net effect on `h ≤ A(r+δ)` |
|---|---|---|---|---|
| x itself, over F_m | log c | tame part `Σ(1/e_p) log p` | `+Σ(1−1/e_p) log p + O(log m)` | **Invariant** (corrected per Astra wave 2): r + δ = log rad + O(log m), so no gain |
| y = x^{1/m} | (log c)/m | ≤ log rad + O(log m) | ≤ log rad + 3log m | LHS divided by m: **worse** |
| φ(P) for P = (x^{1/m}, (1−x)^{1/m}) on the Fermat curve C_m | ≤ (deg φ/m²)·log c | ≤ log rad | as above | **no gain** (next paragraph) |

**Fermat/Belyi no-go.** Let `φ: C_m → P¹` have `φ^{-1}{0,1,∞} ⊆ cusps` (3m points). Riemann–Hurwitz gives
`m² − 3m = 2g − 2 = −2k + Σ(e−1) ≥ −2k + (3k − 3m)`, so `k ≤ m²`,
with equality only for étale-outside-3-points maps such as `u^m`. So no function on any such cover has a larger height-to-radical ratio than x. Conceptually, `K_C + D_C = f^*(K_{P¹} + D)`: the log-canonical inequality `h ≤ A(N^{(1)} + δ)` is cover-invariant.

**Corollary.** Vojta's Fermat trick turns a *δ-coefficient* B on curves of general type with `D = ∅` (`h_K ≤ B·d(P)`) into abc slope B. It turns radical into discriminant, not the other way round. So SlopeOne (`A = 1+ε`, `B = 2^{2¹³(t+2)}`) **cannot** be a formal consequence of SlopeTwo (`A = B = 2+ε`). Both must come from the core with different multiplicities. The coordinator's hoped-for "take m-th roots" route fails for this structural reason.

## 2. Proved: three equivalent forms of "slope A"

1. **Roth with a moving S.** Suppose the core gives `m_S(D, x) ≤ (2+ε)h(x) + κ·Σ_{v∈S} log Nv/[F:Q] + κ·δ_F + C` with D = [0]+[1]+[∞] (degree 3). Take S to be the bad places plus ∞. Then `m_S = h_D = 3h` by the product formula, so `h ≤ κ/(1−ε)·(r + δ) + C'`. **abc slope = κ, the per-place cost in Roth/Ridout.** (Note the `2·Σ_{v∈S} logNorm` in Vojta's `weilTerm`.)
2. **Frey/Szpiro.** For `E_x: y² = X(X−a)(X+b)` we have `12 h_Fal(E) = log max(|c₄|³, c₆²) + O(log log) = 6 log c + O(…)`. So
   **slope A ⇔ h_Fal(E_x) ≤ (A/2)(log N_E + δ) + …**
   Slope 2 is `h_Fal ≤ (1+ε) log N`. Slope 1 is Frey's sharp `h_Fal ≤ (1/2+ε) log N`.
3. **Kodaira–Spencer / tautological.** On Y(2) we have `x^*Ω¹(log D) ≅ x^*ω^{⊗2}`, and its Arakelov degree is h(x) up to O(1). Slope 1 says `deg x^*Ω¹(log D) ≤ (1+ε)·deg ω_{O_F}(log S)`, where `deg ω_{O_F}(log S)` normalizes to `δ_F + r`. That is the arithmetic tautological inequality, and the function-field proof (Mason/Vojta) is exactly "the KS map is nonzero". **The AbsoluteShtuka must stand in for the missing map `x^*Ω¹(log D) → ω_{O_F/"F₁"}(log S)`.** Namespace evidence:
   - `Corollaries.LogCotangent`;
   - `HeightTransfer.Site.volume = det(D_j u_i / u_i)`, which is a log-Wronskian;
   - `Site.IsSection` uses sections of `(x_b)^k·volume^m`, which are pluri-log-canonical.

## 3. Forced by the clues: how multiplicity exists over Z

- **The derivative lives on the base family, not on Z.** The point x ∈ F is a section `x: Spec O_F → P¹_{O_F}` of the λ-line. On Y(2) = λ-line (moduli of Legendre curves = level-2 modular curve) there is a genuine invariant derivation D (Maass–Shimura/Serre on modular forms; Gauss–Manin plus KS on the base). So "vanishing to order M at x" is defined for sections of `ω^k` on the arithmetic surface. Nothing is additive on Z, so D(1) = 0 is irrelevant.
- **Archimedean control.** Cauchy estimates on the period lattice give `‖D^a f(τ_x)/Ω^a‖_∞ ≤ a!·C^a`. That is the *only* archimedean cost: superlinear `a log a`, never `(p−1)h(x)` as for a Fermat quotient.
- **p-adic payback.** At p inert in a CM field K (supersingular), `D^p ≡ 0` (p-curvature vanishes), and `D^a θ(0)/Ω^a ∈ p^{a/p + a/p³ + … − O(log a)}` (remark item 2). That exponent is `a·p/(p² − 1) ≈ a/p`. At split (ordinary) p, `θ^p ≡ θ`, so there is no growth. The total payback is `Σ_{inert p ≤ a} (a/p) log p ≈ δ_inert · a log a` by Mertens + Chebotarev. Full payback (`δ_inert = 1`) would be the Hasse/Legendre ideal `log a!`, which is exactly what `F_q(t)` has and why Mason gives slope 1 there. This is the Grothendieck–Katz / Chudnovsky–André–**Bost** setting: vanishing p-curvature plus Hermitian norms plus the slope inequality.
- **Truncation, i.e. why rad and not abc.** At `p | abc` the Frey curve is multiplicative, and the point lies in the p-adic disc of a cusp. D is a **log** derivation there (`q d/dq`), so each boundary prime contributes `min(k, M)` rather than k. With a log structure at multiplicity one, every leg costs log p **once**. This is scholze-lit's "legs of bounded type" (#5).

## 4. Hypothesis: why exactly 2, uniformly in the degree

Stepanov count, schematically: the auxiliary section has degree ≈ `(M+1)·(r+δ)`-many units and vanishes to order M at the point, contributing `M·h`. The Bost slope inequality gives `M·h ≤ (M+1)(r+δ) + C(M)`, i.e. slope `(M+1)/M`. (This is the shape of the count, not a derivation of the constants.)

- **M = 1 requires no derivative.** It is the positivity of a determinant (remark items 1 and 4, `W(1_S) ≥ 0`). The only costs are Siegel's lemma over O_F (Bombieri–Vaaler, cost `½δ_F` per unit of the ratio, giving the `(2+ε)δ` term) and Minkowski/Bost slope constants, which are `poly(log[F:Q])`. That explains **uniformity over all degrees** with `(1+log d)^E`. It also explains why forensics found a base lemma with `E ≤ 2^55` (EffectiveMordellSharp): SlopeTwo is a *packaged* corollary of a sharper base lemma.
- **Recurrence check.** `1/(A−1)` increasing by 1 per unit of multiplicity gives `A_M = 1 + 1/M`. Starting from 2 this gives 3/2, 4/3, …, `1 + 1/(t+1)` after t steps. This matches the `t+2` in every SlopeOne constant.

## 5. Hypothesis: SlopeOne is multiplicity M ≈ t+1 bought with s quadratic CM fields

| Constant | Value | Reading |
|---|---|---|
| s | 2¹³(t+2) | number of quadratic CM fields K_1, …, K_s |
| B = E | 2^s | `[L:Q]` for the compositum L. B arises from the crude bound `log|disc FL| ≤ [L:Q] log|disc F| + [F:Q] log|disc L|`; E from `(1+log(d·2^s))^{…}` |
| C | 2^{(2^s)^8} = 2^{B⁸} | Siegel-lemma/Chebotarev-type cost polynomial in `[L:Q]`, exponentiated |
| Rationals | tower 3(12n+90) = exp(2^{2^{s'}}), s' = 12n+90 | same mechanism over ℚ with s' fields (no δ_F or ramification), hence its own sharper route (#6) |
| SlopeTwo / Roth / Subspace | single exponential in poly(t) | no auxiliary field, i.e. multiplicity one / Roth index directly from the core |

**5a (preferred).** The density that matters is over the primes `p ≤ a` that pay back the derivative cost, **not** over the adversarial primes dividing abc. So a fixed choice of fields works, with no dependence on S.
- Primes inert in at least one `K_i` have density `1 − 2^{-s}`, so the slope is `1/(1 − 2^{-s})`.
- Making the density statement effective for `p ≤ a` needs `a ≥ exp(poly([L:Q]))` (Lagarias–Odlyzko). Hence `C = 2^{B⁸}`.
- Information-theoretically, `s ≈ log₂ t` would suffice. The generous `s ∝ t` presumably comes from the effective Chebotarev error and small-prime losses: `p/(p²−1)` versus `1/(p−1)`.

**5b.** If instead the multiplicity is needed at each prime dividing abc, the fields must depend on S, and only a weighted guarantee is possible. That would cost more δ, which fits the huge B.

Either way, this branch accounts for the **one extra exponential** (B and E single-exponential in t; C double), and one more exponential for ℚ (tower 3).

*Alternative reading* (forensics #6): `2^s` is the degree of a Yamanoi/McQuillan-style amplifying branched cover. The bookkeeping is identical. The two readings can be told apart only by whether Chebotarev/CM inputs appear in the proof graph.

## 6. Hypothetical Lean 4 candidates (sketch, not compiled)

```lean
import Mathlib
open NumberField IsDedekindDomain

/-- Hermitian O_F-lattice (Arakelov vector bundle): the H⁰-shadow scholze-lit (#5) predicts. -/
structure HermLattice (F : Type) [Field F] [NumberField F] where
  rank : ℕ
  L : Submodule (𝓞 F) (Fin rank → F)
  fg : L.FG
  spans : Submodule.span F (L : Set (Fin rank → F)) = ⊤
  norm : InfinitePlace F → (Fin rank → F) → ℝ          -- hermitian norms
  norm_hermitian : ∀ w, ∃ G : Matrix (Fin rank) (Fin rank) ℂ, G.PosDef ∧ True  -- ‖v‖_w² = v* G v

/-- Candidate A: jet-filtered Frobenius-crystal over O_F.  Grading a = order of "absolute derivative";
legs = finitely many places with bounded type (log structure); p-curvature/divided powers at every prime. -/
structure AbsoluteShtuka (F : Type) [Field F] [NumberField F] where
  E      : ℕ → HermLattice F                     -- E a = a-th jet piece (Sym^a Ω(log D)^∨ ⊗ ω^k pulled back by x)
  D      : ∀ a, (Fin (E 0).rank → F) →ₗ[F] (Fin (E a).rank → F)   -- Hasse–Schmidt operators D^{(a)} = D^a/a!
  D_zero : ∀ v, D 0 v = v
  legs   : Finset (HeightOneSpectrum (𝓞 F))       -- primes where x meets {0,1,∞}  (→ rad)
  /-- integrality away from legs, and *log*-integrality (order drops ≤ 1 per leg) at legs: truncation -/
  integral : ∀ a v, v ∈ (E 0).L → D a v ∈ (E a).L
  /-- divided-power / p-curvature divisibility: D^{(a)} gains p^{⌊a/p⌋+⌊a/p³⌋+…} at "inert" p -/
  inert  : Set (HeightOneSpectrum (𝓞 F))
  pcurv  : ∀ p ∈ inert, ∀ a, True   -- (D a) maps E 0 into p^{e_p(a)}·E a,  e_p(a) = Σ_j ⌊a/p^{2j+1}⌋
  /-- archimedean Cauchy bound: the only global loss is exponential -/
  cauchyR : ℝ
  cauchy : ∀ a w v, (E a).norm w (D a v) ≤ cauchyR ^ a * (E 0).norm w v
  /-- payback deficit η: denominators of D^{(a)} are ≤ C^(a+1)·(a!)^η  (η = density of non-inert primes).
      abc slope = 1/(1-η): η = 1/2 for one CM field (SlopeTwo), η = 2^{-s} for s fields (SlopeOne). -/
  η : ℝ
  den_bound : ∃ C : ℝ, 0 < C ∧ ∀ a, True   -- denominator of D a ≤ C^(a+1) * (a.factorial : ℝ)^η

/-- The arithmetic content (a theorem, not a field of the structure): Bost slope + Stepanov multiplicity M
    ⇒ h(x) ≤ (1 + 1/M)·(r(x) + δ_F) + C(M)·(1 + log[F:Q])^E.  M = 1 needs no `inert` primes (SlopeTwo). -/
```

```lean
/-- Candidate B (scholze-lit's λ-ring/flow form, coordinates for the same object):
free module over a Borger λ-ring A (A^ψ = ℤ) with ψ_p-semilinear F_p for ALL p, legs = {p | F_p not iso}. -/
structure ArithFrobShtuka (A : Type) [CommRing A] (ψ : ℕ → A →+* A) where
  M : Type
  [acg : AddCommGroup M] [mod : Module A M] [free : Module.Free A M] [fin : Module.Finite A M]
  Frob : ∀ p : ℕ, p.Prime → M →+ M          -- ψ_p-semilinear, isomorphism after inverting p
  semilinear : ∀ p hp (a : A) (m : M), True  -- Frob p hp (a • m) = ψ p a • Frob p hp m
  legs : Finset ℕ                             -- primes where Frob p is not an isomorphism
  legType : ℕ → ℤ                             -- bounded relative position μ_p  ⇒ rad, not abc
  archNorm : M → ℝ                            -- Arakelov metric: deg = Σ μ_p log p + a_∞
  flowDeriv : M →+ M                          -- T·d/dT = generator of R_{≥1}-flow: Stepanov's multiplicity
```

**Instantiation for abc.** `E a := x^* J^a(ω^{⊗k}(log D))` on `P¹_{O_F} ⊇ Y(2)`, with `legs := {v : v(x) ≠ 0 ∨ v(1−x) ≠ 0}` (exactly the support in `logarithmicRadical`), `inert := primes inert in K_1⋯K_s`, and `cauchyR` coming from Chowla–Selberg periods. **For architect-zeta:** the same structure with `x` replaced by a Hecke/Artin character (rank-one or rank-n Frobenius data, legs = ramified primes). The `D^a θ(0)/Ω^a` integrality is literally the GRH-v1 input, and `W(1_S) ≥ 0` is the multiplicity-one determinant. Our two theorem families share the **multiplicity-one positivity lemma** and the **Bost slope lemma**. Only the source of the M-th derivative differs (CM fields here, theta lifts in GRH v1).

## 7. Falsifiers and open checks

> [!WARNING]
> Superseded in part by §9. The reading "s CM fields give η = 2^{-s}" has no source support: the field-count interpretation of `2^{B^8}` is numerology, and `s = ⌈log₂(t+2)⌉` would already suffice. Payback at a non-CM x is falsified (§8 test B; Astra's p ≡ 1 mod 4 ordinarity).

0. **Interface change requested of architect-zeta's `AbsoluteShtukaZeta.lean`.** Its `den_bound : den j ≤ C^(j+1)` is full divided-power integrality, i.e. the Legendre/Hasse ideal. Two problems:
   - It is the zero-surplus regime of the #7 red-team.
   - Over ℤ it would give slope 1 directly, so the stated SlopeTwo layer would have no reason to exist.

   What CM data actually give is `den j ≤ C^(j+1) · (j!)^η`, where η is the density of primes with no p-curvature payback (`θ^p ≡ θ`, split). One quadratic CM field gives η = ½; a compositum of s of them gives η = 2^{-s}. Proposal: make η a field of the structure. Then
   - abc slope is `1/(1−η)`: SlopeTwo at η = ½, SlopeOne at η = 2^{-s};
   - ERH/Artin need only the multiplicity-one positivity, so η is irrelevant on the zeta side, which is consistent with the zeta side having no tower constants.

1. If the withheld file's base lemma has `A = B` and its log-degree exponent is > 2^55, §4's "packaged corollary" reading is wrong.
2. If SlopeOne's proof graph has no CM/Chebotarev input, §5 is wrong and the cover reading (forensics) wins.
3. Effective Roth (`2^{2^64(n+1)^6 log^5}`) must come from the core directly. By §2.1 and the Belyi computation, slope-2 abc gives no non-trivial Roth exponent (`m ≤ (n/2 + 2)h`).


---

## 8. Round 2: hostile-referee gap and numerical backtest

Script: [abc_surplus_backtest.py](). It has no dependencies and uses exact integer arithmetic. Output: [backtest_output.txt](). Triples tested: 1+8=9, 5+27=32, 1+2400=2401, 2+3¹⁰·109=23⁵.

| Test | Result | Verdict |
|---|---|---|
| **A.** Hasse-jet determinant at the legs {0,1,x} with multiplicity m (confluent Vandermonde), denominators cleared | Δ = (ab)^{m²} exactly; leg gain = log size, surplus **0.00** for all 4 triples and m = 1, 2, 3 | Legs plus jets alone give zero surplus, as an identity (Astra 6.2) |
| **B.** p-curvature payback `Φ(A) = Σ_{ss p≤A} e_p(A) log p / log A!`, with A = 6000 and `e_p = Σ⌊A/p^{2j+1}⌋` | CM λ = −1: supersingular density 0.510, **Φ = 0.471, η = 0.53, slope ≈ 2.1**. Frey points λ = a/c: supersingular density 0.017–0.040, Φ = 0.03–0.11 | Payback exists only on a **CM** base. At a non-CM x it is essentially zero (Lang–Trotter: ≈ √X/log X supersingular primes) |
| **C.** Kummer field `Q(ζ₁₀₁, x^{1/101}, (1−x)^{1/101})` | tame log root discriminant ≈ (1 − 1/m)·log rad: 1.77 / 3.37 / 5.29 / 9.52, against log rad 1.79 / 3.40 / 5.35 / 9.62. Heights 2.20 / 3.47 / 7.78 / 15.68 | The conductor is blind to exponents (p^k costs the same as p); the height is not. **This is the truncation mechanism** |
| **D.** scholze-lit's G_m Witt carry `W_p = (c^p − a^p − b^p)/p` | W₃ = abc exactly (surplus 0). For p ≥ 5 the leg gain stays log(abc) while the size grows like p·h: surplus −4 to −157 | Fermat-quotient blow-up confirmed. The carry alone is not the source |

### The critical gap (forensics #11, coordinator #9): how a non-CM x couples

Test B rules out differentiating at x: the Frey curve E_x has almost no supersingular primes. The consistent answer is to **keep the derivative and the payback on the fixed CM lattice** (grh-lean's `FrobeniusCongruence` and `Count`, at inert p ≤ a), and let **x enter as a twist**. This is how Hecke characters entered GRH v1:

- The twist is the Kummer character `χ_{x,m}` of `Gal(Q̄/Q(ζ_m))` (equivalently the Galois action on x^{1/m} and (1−x)^{1/m}), placed in `TwistedLattice` as "twists allowed at l".
- **Legs** are the primes where the twist ramifies, i.e. `p | m·abc`. The ramification is tame and of bounded type, and each leg costs `(1 − 1/m)log p ≤ log p` whatever the exponent k. That is rad (test C).
- **Height** enters through the single global multiplier H at ∞ in `HeightLe`: the Archimedean size of the Kummer generator, with `m·h(x^{1/m}) = h(x)`.
- **The slope inequality** then reads: height of the Kummer twist ≤ (1/Φ) × (conductor + root discriminant). This is GRH v1's `star_inequality` shape, where root discriminant `rd_E` already appears in the excess `a log(κ̄ M rd_E / 2π)`. With one CM field, Φ ≈ ½, which gives **SlopeTwo** (test B gives 2.12 at A = 6000). With s CM fields, Φ → 1 − 2^{-s}, which gives **SlopeOne**.
- **Degree uniformity is essential.** The Kummer field has degree about `m²φ(m)` with m → ∞. Only `poly(log[F:Q])` dependence makes this affordable, which explains why SlopeTwo is stated for all number fields with `(1 + log d)^E`.

**Honest status.** I have **not** demonstrated a strictly positive surplus for abc. What the tests establish:

1. Every x-local candidate has surplus 0 (tests A, D) or no payback (test B).
2. The only source of positive payback is CM p-curvature at inert primes, measured at Φ ≈ 0.47.
3. The required modification is therefore "fixed CM lattice twisted by the Kummer character of x". The legs have the right exponent-blind cost (test C).

Whether the twisted determinant keeps Φ ≈ ½ after twisting cannot be checked without the withheld auxiliary construction: the twist must not destroy the partner couplings `Γ_e = Σ z_τ^{p^e} z_{−p^e τ}`. This is the single most important open point.


---

## 9. Round 3: what survives every kill test, and the single black box

### (a) Survivors

1. **No formal self-improvement.** Under tame Kummer/Belyi base change, r loses exactly what δ gains (Astra's correction makes this exact: `(1/e)+(1−1/e) = 1`). This is log Riemann–Hurwitz. A = B inequalities are cover-invariant. The slope must be set by the core inequality, not by reductions.
2. **Dictionaries (proved).**
   - abc slope A ⇔ Roth with a moving S at per-place cost κ = A.
   - Slope A ⇔ `h_Fal(E_x) ≤ (A/2)(log N + δ)`.
   - Slope 1 ⇔ the arithmetic Kodaira–Spencer / tautological inequality.
3. **Zero surplus for any single construction (proved).** For a nonzero integer determinant, `Σ_S v_p log p − log‖rows‖ ≤ 0` by the product formula and Hadamard. My tests A and D (surplus exactly 0, or hugely negative) and Astra's three determinants all agree. **A surplus can only come from comparing two independently controlled constructions.**
4. **Truncation equals conductor (verified, §8 test C).** Legs of bounded type cost about log p each whatever the exponent k: the tame Kummer conductor, or the semistable Frey conductor. The height sees k.
5. **There is no payback at x itself (falsified twice).**
   - §8 test B: Frey supersingular density 0.02–0.04, Φ ≤ 0.11.
   - Astra: every good p ≡ 1 (mod 4) is ordinary on every rational Legendre fibre, since `4 | #E(F_p)` while `p+1 ≡ 2 (mod 4)`.
   - CM payback exists only on a fixed CM lattice (Φ = 0.47).
6. **The architecture is source-grounded on both sides.**
   - grh-lean `HeightLe` / `TwistedLattice` use one global multiplier at ∞ and an independently chosen twist at each prime.
   - statements_only `Arithmetic.MilnorWood.HeightLe`/`IsDisc` has the same design for pointed curves. A local Laurent-disc normalization μ_v at every place makes the functions of orders 2g…4g monic and v-integral. For g = 1 this is the minimal Weierstrass model, `x ↦ μ⁻²x, y ↦ μ⁻³y`. The height is the product-formula defect `−Σ log|μ_v|`.
   - `FormsLe` is a Bost evaluation of pluricanonical forms `∏ D(a_i)`: unit mass at ∞, integral at finite places, evaluated at the marked point (`coeff 0`).
   - `PointHeightAt` reads `height ≤ (1+ε)(Σ_{bad} log Nv + log|disc|) + B`, i.e. "height ≤ conductor + discriminant" for curves, an arithmetic Arakelov / Milnor–Wood inequality.
7. **New: the source of the 2 in SlopeTwo is a Hermitian square.** grh-lean's `TwistedLattice.covolume_add_index_nonneg` proves `0 ≤ c + 2δ + n'(b_short + b_denom) + b_volume`. The index δ enters **twice** because `volume = det(Θ*Θ)` is a Gram determinant: `heightLe_pow_mul_det_gram` uses integrality at both ι and ι.conj ("V bounds the log of the *squared* covolume", MainInequality.lean, l. 10 and l. 65). Transcribe this to the Diophantine side:
   - δ = leg index `Σ_{p|abc} log p` (bounded relPos) plus the index of `O_F` in its dual, `log|disc F|`;
   - main amount = `d·h(x)`;
   - this gives `h ≤ 2(r + δ_F) + errors`.

   That is **SlopeTwo with the same coefficient on radical and discriminant**, explaining why SlopeTwoExplicit is symmetric (A = B = 2+ε) while SlopeOne is not. Getting to slope 1 means counting the leg index once, not twice. That needs a self-duality/partner pairing at the legs: the analogue of Count.lean's partner couplings `Γ_e = Σ z_τ^{p^e} z_{−p^e τ}`, which pair ι with its conjugate partner. The discriminant part may be estimated crudely, hence the huge B in SlopeOne.

### (b) The single remaining black box

**The abc/curve analogue of `heightLe_chainDeterminant_one_div`.** For a twisted lattice built from the point's local discs (pluri-log-canonical forms evaluated at x, twisted at each prime by the local normalization ν_p, with one global μ_∞), one needs a **volume-ratio height bound with negative main term**:

  `HeightLe( d·(b_err − h(x)) ) (ι ↦ volume(1)/volume(θ_ι))`.

This must hold together with a matching short-forms bound on the covolume c (a Siegel-lemma analogue of Theorems A and B). Everything else is generic and Lean-provable, much of it already sorry-free in architect-zeta's file:
- index ≤ `Σ_legs log p + log|disc|`;
- the product-formula comparison;
- `stepanov_count`;
- Gram-determinant bookkeeping.

In GRH v1 this black box was paid for by the whole automorphic chain (`mainAmount` from Chowla–Selberg plus theta-lift norms). For an arbitrary x, nobody on this team, nor Astra, has a construction or a source for it. **This is the step `AbsoluteShtuka.lean` must supply. Its content is "a negative main term equal to the height."**

*Consistency check (normalization unverified).* If MilnorWood's g = 1 height equals `(1/12)log max(|c₄|³, c₆²)`, then `PointHeightAt` with `(1+ε)` is exactly abc slope 2 (`6 log c ≤ 12 log N`). That would fit "core = SlopeTwo-type, Hermitian-square loss".
