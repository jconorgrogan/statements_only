# architect-zeta: how one `AbsoluteShtuka` could give ERH, Artin holomorphy and Dedekind

> [!IMPORTANT]
> This is a reconstruction. We do not have `AbsoluteShtuka.lean`. Each claim is tagged:
> **[PROVED]** means proved here in Lean or by a standard argument; **[KNOWN]** means it is in the literature (citations below); **[RECON]** is our reconstruction of what the file must do. Read [RECON] as a set of constraints the file has to satisfy, not as a statement of what it contains.

Master Lean file (round 2; it compiles against Lean 4.36.0 + Mathlib, and `#print axioms` was checked): [AbsoluteShtuka.lean](). The round-1 file `AbsoluteShtukaZeta.lean` is superseded.

## 1. Item 7 is one theorem: Weil positivity for every Artin twist

Let `ArtinWeilPositivity` be the following statement. For every finite Galois extension `L/K`, every irreducible representation `ρ` of `Gal(L/K)`, and every test function `g ∈ C_c^∞(ℝ)`, the Weil explicit-formula functional satisfies `W_ρ(g * g̃) ≥ 0`.

- **[KNOWN]** Weil (1952, *Sur les « formules explicites »*) shows this is equivalent to the Artin conjecture plus RH for all Artin L-functions together.
- **The sign mechanism.** By Bochner–Schwartz, `W_ρ ≥ 0` on functions of the form `g * g̃` means the following: the divisor of `Λ(s,ρ)`, counting zeros as `+` and poles as `−`, and viewed as a measure in `γ = (s−½)/i`, is a *positive measure supported on ℝ*.
  - An off-line zero would be a non-real atom.
  - A pole of order `k` at `½+iγ₀` would be a *negative* atom, `−k|ĝ(γ₀)|²`.
  - **One sign therefore kills off-line zeros and poles at the same time.**

All three statements in item 7 then follow formally:

| Lean target | How it follows from `ArtinWeilPositivity` |
|---|---|
| `ExtendedRiemannHypothesis` | `ζ_F = L(Ind_{G_F}^{G_ℚ} 1)`, so it is the case `ρ ⊂ Ind 1`. Only zeros with `Re s > 0` are claimed, which skips the trivial zero at `s = 0`. |
| `ArtinHolomorphy` (finite Euler product; dividing by Γ-factors cannot create poles) | No negative atoms means no poles. |
| `DedekindConjecture.Quotient` | The exponent of `L(π)` in `ζ_K/ζ_k` is `dim π^{H_K} − dim π^{H_k} ≥ 0`. **[PROVED]** in Lean as `quotient_exponent_nonneg`. |
| `DedekindConjecture.Compositum` | The exponent of `L(π)` in `ζ_{KM}ζ_{K∩M}/(ζ_Kζ_M)` is `m_π = dim π^{H_K∩H_M} + dim π^{⟨H_K,H_M⟩} − dim π^{H_K} − dim π^{H_M} ≥ 0`. **[PROVED]** in Lean as `compositum_exponent_nonneg`. The proof uses `π^{⟨H,H'⟩} = π^H ∩ π^{H'}`, `π^H + π^{H'} ⊆ π^{H∩H'}`, and `dim(A+B) + dim(A∩B) = dim A + dim B`. |

In both Dedekind rows the exponent of the trivial representation is 0, so there is no leftover pole at `s = 1`.

Without Artin, the Quotient statement is known only when `K/k` is Galois (Aramata–Brauer) or has solvable closure (Uchida, van der Waall). This explains why item 7 bundles exactly "erh, artin, dedekind". It also explains why the Lean files state ERH rather than GRH, and holomorphy rather than automorphy.

## 2. Why GRH v1 could not do this, and what v2 has to replace

GRH v1 (remark.pdf) obtained positivity (`W(1_S) ≥ 0` via a determinant, then a bootstrap) through **automorphic** carriers:
- Hecke characters, and `μ` coming from θ on the 6-fold cover of GL₅;
- iterated theta lifts `U(X₀)→…→U(X_m)`, where each lift contributes one order of multiplicity, so `m ~ √X`.

Theta lifts only accept automorphic inputs, so v1 can only reach GL₁, i.e. Dirichlet/Hecke L-functions. Non-abelian Artin L-functions are not known to be automorphic. This matches v1's own wording ("I expect, with more time, the Extended RH too"). It also matches forensics' observation that `ArtinHolomorphy.lean` alone uses the newer `module`/`public import` style, which suggests it was added later.

**[RECON]** v2 has to be *Galois-native*, as Drinfeld shtukas are. The candidate keeps the following ingredients:

1. **Stepanov multiplicity, made absolute.** Use a Hasse–Schmidt system `D_j` on a coefficient λ-ring whose ψ-constants are `ℤ`, with the axiom `D_j(ψ_p a) ≡ 0 (mod p)` for `0<j<p`, *for all p at once*.
   - This is the shape of remark item 2: `D^p ≡ 0` at inert/supersingular `p`, and divided powers losing only `p^{O(log a)}`.
   - It removes `D(1)=0` as an obstruction, because `D` acts on `A ⊋ ℤ`, not on `ℤ`.
   - It replaces the `m ~ √X` iterated lifts: order-`j` vanishing comes from `D_j` directly, not from `j` theta lifts.
2. **Archimedean control.** Use a Cauchy bound `|D_j a| ≤ R^j |a|` (Taylor coefficients at an interior point grow geometrically) together with divided-power denominators `≤ C^{j+1}`. Both are single-exponential in `j`, which is exactly the input Bost's slope inequality needs. This keeps v1 item 13 and drops items 8–10 and 14–18.
3. **Frobenius at every place simultaneously, equal to the Artin symbol off the legs.** This plays the role of the "Iwasawa tower ≈ `F_{q^n}/F_q`". There is no Behrend tower and no Vandiver fight, because the cyclotomic/Iwasawa module was only needed to manufacture a Frobenius that ψ now provides.
4. **Galois acts by isometries of the Arakelov Hermitian form.**

### The step that gives Artin
The ρ-isotypic idempotent `e_ρ = (dim ρ/|G|) Σ χ̄_ρ(g) g` is an *orthogonal projection* on a `G`-invariant Hermitian space. Hence `⟨e_ρ x, x⟩ = ‖e_ρ x‖² ≥ 0`.

When Stepanov and the slope inequality are run on the ρ-isotypic piece of the auxiliary sections, the Gram positivity they produce is `W_ρ ≥ 0` for each ρ separately.

This answers "why not Brauer?":
- Brauer writes `ρ = Σ n_i Ind χ_i` with some `n_i < 0`, and analytic information about individual Hecke L-functions can never stop zeros of the `n_i<0` factors from appearing as poles. GRH for Hecke L-functions plus Brauer leaves possible poles *on* `Re s = ½`.
- The isotypic projection never introduces a negative coefficient.

**This is "continuing over the line":**
- Square-root cancellation from Stepanov gives holomorphy in `Re s > ½`, and the functional equation then gives `Re s < ½`.
- Square-root cancellation cannot see the line itself, because a pole there contributes `≍ √X`, the same size as a zero.
- Only the *sign* continues holomorphy across the line.

The function-field analogue fits this. Bombieri–Stepanov with twists gives RH for every `L(T,ρ)`, but bounds alone do not exclude poles with `|α| = q^{1/2}`; Weil needed extra structure (the Jacobian) for polynomiality. Here, positivity is that extra structure.

## 3. The converse-theorem clue

"like with artin i expect automorphy via a particular converse theorem and continuing over the line"

- **[KNOWN]** Booker, *Poles of Artin L-functions and the strong Artin conjecture*, Annals 158 (2003): if a 2-dimensional irreducible ρ over ℚ is not automorphic, then `L(s,ρ)` (with its Dirichlet twists) has *infinitely many poles*. The proof uses Weil's GL₂ converse theorem in a form that tolerates poles. So holomorphy implies automorphy for 2-dimensional ρ, including **even icosahedral** ρ (Maass forms with λ = ¼), which are open today. This is our best match for "a particular converse theorem".
- **[KNOWN]** Neururer–Oliver, *Weil's converse theorem for Maass forms and cancellation of zeros* (Acta Arith. 196, 2020), allows **meromorphic** twists. We think this is the likely tool for motives of GL₂ type (search summaries only; the exact hypotheses need checking).
- **Reading for motives [RECON]:**
  1. Stepanov positivity uses only the Euler product (Frobenius data) and gives continuation and no zeros in `Re s > ½` for all twists.
  2. Continuing over the line then needs a functional equation, which comes from a converse theorem giving automorphy.
  3. For `E/ℚ`, modularity is already known (Wiles, BCDT), so only the RH step was needed: "has worked for E/ℚ".
  4. In rank `n ≥ 3`, Cogdell–Piatetski-Shapiro needs twists by `GL_{≤ n−2}`, not just GL₁. That would explain why he writes "expect".

## 4. Guardrails

- **Davenport–Heilbronn.** It has a functional equation and zeros off the line, but no Euler product. The mechanism requires, at every prime, a Frobenius whose Euler factor is `det(1 − frob_v Nv^{-s})`. The prime side of `W_ρ` is built from these factors, and the coefficients of DH's `−f'/f` are not supported on prime powers. DH is also not an isotypic projection: it is a complex combination of `L(χ)` and `L(χ̄)` with no positive-operator structure, so no Hermitian Gram form exists for it.
- **Beurling primes.** These are multiplicative only. Diamond–Montgomery–Vorhauer (2006) build systems with `N(x) = cx + O(x^θ)` whose zeta function violates RH. The mechanism uses *additive* structure in three places:
  - the congruence `ψ_p a ≡ a^p (mod p)`, which needs an ideal `pA`;
  - the Leibniz rule for `D_j`;
  - residue fields `𝓞/𝔭`, for the Artin symbol.

  A Beurling system has none of these.
- **Effectivity.** The positivity must fail for virtual representations (for example `−1`). It does here: positivity comes from a Hermitian form on a genuine `G`-module.

## 5. Interface for architect-dioph (one structure)

The shared fields are the lattice, the legs, the bounded relative position `relPos` (each leg costs `log Nv` once, which is what produces `rad`), the archimedean Hermitian form (Arakelov degree and Bost slope), and the λ-ring with its Hasse–Schmidt system (multiplicity).

The analytic side additionally needs only two fields:
- `act` with `herm_inv`: a Galois action by isometries;
- `frob_artin`: Frobenius equals the Artin symbol mod `Q` off the legs.

For abc these can be taken trivial (`L = K`).

## 6. Lean build status (v4: `Zetacheck/AbsoluteShtuka.lean`, namespace `AlpogeRecon`, 785 lines)

The root `Zetacheck.lean` now imports `Zetacheck.AbsoluteShtuka`, so a plain `lake build` checks the file. The build reports **0 errors, 0 `sorry`, and no warnings other than Lean's advisory that Mathlib is designed for the `module` system.**

`#print axioms` on all 32 audited declarations gives only `propext`, `Classical.choice` and `Quot.sound`.

- **§7 is now an explicit hypothesis structure.** `ConjecturalBridges : Prop` has two fields, `zeta` and `dioph`, and `zetaPackage_of_bridges` / `diophPackage_of_bridges` take it as an argument. Because `Nonempty (AbsoluteShtuka …)` is proved, the bridge is exactly as strong as the target. It records the claimed route; it is not evidence for it.
- **Released target theorems.** The local copies of `statements_only` drop the released `theorem statement : Statement := sorry` lines (each is replaced by a comment). The `Statement` definitions are byte-identical.
- **New in v4:**
  - **Divided-power iteration.** A `D_iter` field enforces `D_i D_j = C(i+j,i) D_{i+j}`, and `polyHS` proves it from `hasseDeriv_comp`. `polyHS_D_one_X` shows `D₁X = 1`.
  - **Derived denominator.** An integral subring `A₀` comes with `Clears` and `clears_exists`. The denominator `derivedDen` is defined by `Nat.find`, with `derivedDen_pos`, `derivedDen_clears` and `derivedDen_min` proved, and `den_bound` stated on it.
  - **Regression `den 1 = 2`.** `integralOrder_den_one` proves it on `{f : f(0) ≡ f(1) mod 2}`. On `⊤` the value is 1.
  - **Gram cost.** `gram_change_log` and `quotient_gram_slope` (Astra's checked prototypes) prove the Hermitian cost is `2·log index`.
  - **Other regressions.** `negGram_not_posDef` rules out the `((1,4),(4,4))` foil, and `mulPrime_index` shows multiplication by `p` on `ℤ` has image index `p`.
- **Not done (honest scope).**
  - Requested blocks B/C: the full `EffectiveShtuka`, with Frobenius-derived `legIndex`, coupled twist evaluations, `RatHeightLe`, and the end-to-end single-shtuka comparison.
  - The one-prime leg inhabitant.
  - In consequence, `legs`, `relPos` and the twist fields in `AbsoluteShtuka` are still uncoupled, as the cold referee found.

**Caveat on `polyFlowShtuka`.** It has no legs, a trivial Galois group, and `η = 0`, so it is the zero-surplus Hasse ideal. The black box (#15(b)) remains: a negative volume-ratio main term equal to the height.

`#print axioms` on every proved declaration gives only `propext`, `Classical.choice` and `Quot.sound`. The proved declarations are:

- **Stepanov count:** `stepanov_count`.
- **Product-formula and slope inequalities:** `product_formula_slope`, `det_slope_inequality`, `det_slope_inequality_log`, `log_prod_nat`, `twisted_product_formula_comparison`, `eq_zero_of_negative_budget`.
- **Flow on filtrations:** `flowRescale_isRealFiltration`, `flowRescale_comp`, `flowRescale_one`.
- **The `polyFlowShtuka` construction and its ingredients:**
  - `sub_pow_card_mem`;
  - `poly_frob_lift`: `ψ_p P ≡ P^p (mod p)` on ℤ[X] for all primes p;
  - `prime_dvd_choose_of_dvd`;
  - `poly_frob_const`: `p ∣ hasseDeriv j (P(X^p))` for `0<j<p`;
  - `polyLifts`, `polyHS`;
  - `polySize_cauchy`: the two-radius Cauchy bound;
  - `polyFlowShtuka` and its `Nonempty` instance.
- **Dedekind character lemmas:** `quotient_exponent_nonneg`, `compositum_exponent_nonneg`.

The v3 structure removes the zero-witness fields:
- `herm_pos_def` makes the metric positive definite.
- `size_nonneg`, `size_one : 1 ≤ size r 1`, and a two-radius `cauchy` make the size non-degenerate.
- An `expansion : E →+ Aux` map, required to be injective, to land in ψ-constants, and to satisfy `herm ≤ size²`, couples `Aux` to the lattice.

Only three declarations use `sorry`, all in §7: the reconstruction claims `artinWeilPositivity_of_shtuka`, `zetaPackage_of_positivity` and `diophPackage_of_shtuka`.

**Caveat on `polyFlowShtuka`.** It has no legs, a trivial Galois group, and `η = 0`. That last point means it is exactly the zero-surplus Hasse ideal (Astra 6.2 / #12 / #15). So it shows the axioms are consistent and non-degenerate. It does not supply the missing negative volume-ratio main term.
