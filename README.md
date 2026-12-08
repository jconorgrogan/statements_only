# `AbsoluteShtuka.lean`: Lean 4.36 Reconstruction & Hostile Backtest

A compiled, `sorry`-free **Lean 4.36.0 + Mathlib** candidate reconstruction and forensic/numerical backtest of Levent Alpoge's withheld `AbsoluteShtuka.lean` (item 6 of his December 7, 2026 announcement and 41-file [`statements_only.tar.gz`](https://alpo.ge/statements_only.tar.gz) release), cross-examined against his November 20, 2026 GRH note ([`remark.pdf`](https://alpo.ge/remark.pdf)), Luke Sernau's [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean), and Peter Scholze's Winter 2025/26 Bonn *Gestalten* Lecture IX notes.

> **Epistemic scope:** This repository is an independent reverse-engineering and backtesting study, **not** Alpoge's unpublished file and **not** a proof of `abc`, `Vojta`, `ERH`, or `Artin`. Open bridges to the released statement propositions are packaged explicitly as hypotheses in `ConjecturalBridges : Prop` (`Zetacheck/AbsoluteShtuka.lean` lines 1444-1452) and documented in [`BLOCKERS.md`](./BLOCKERS.md), so **zero declarations in this repository use `sorry` or non-standard axioms**.

---

## 1. Quick Verification

Toolchain: `leanprover/lean4:v4.36.0` + `Mathlib v4.36.0`.

```bash
lake exe cache get
lake build
lake env lean -DwarningAsError=true Zetacheck/Tmp/Axioms.lean
python3 scripts/abc_surplus_backtest.py
python3 scripts/colab_shtuka_sweep.py
python3 scripts/milnorwood_probe1.py
```

- `Zetacheck/AbsoluteShtuka.lean` (`1,454` lines): `0` `sorry`, `0` warnings, replayed through `leanchecker`.
- `Zetacheck/Tmp/Axioms.lean`: runs a metaprogrammed transitive whitelist across **every** declaration in `Zetacheck.AbsoluteShtuka` (`[propext, Classical.choice, Quot.sound]` only) and prints `130` explicit `#print axioms` reports.

---

## 2. Executive Summary of Findings

### A. Forensic Lineage (`grh-lean` -> `statements_only`)

1. **Compiler fingerprint:** `38` of the `41` released `statements_only` files (the entire Diophantine hierarchy) carry the exact three compiler options of `grh-lean/grh/lakefile.toml`: `autoImplicit = false`, `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`. The `3` exceptions (`ExtendedRiemannHypothesis.lean`, `DedekindConjecture.lean`, `ArtinHolomorphy.lean`, with `ArtinHolomorphy` using `module` / `public import`) came from a separate `L`-function project.
2. **Dropping 90% of November's scaffolding:** Roughly `440,000` of `477,000` lines in `grh-lean` (`U(X_0) -> ... -> U(X_m)` iterated theta lifts, Rallis seesaw, relative trace formula, Selmer/crystalline lifting, Behrend Iwasawa towers) existed only to manufacture multiplicity automorphically. What survives into `statements_only` is the `~30,000`-line arithmetic-geometric core:
   - `IsRealFiltration` + `flowRescale` (`F_t |-> F_{t/s}`) + `gaussFiltration` <-> Scholze WS25/26 Lecture IX `[M(Z)]_Berk` `R_{>= 1}` norm-rescaling flow.
   - `FrobeniusCycle` (`TwistingData.lean:76`, alternating `g` and `(g^{-1})^T` letters with `embedding(s+1) = embedding(s)^P mod p`) + `stepanov_count` (`RootLemma.lean:61`) + `powerPacking` (`DefectCount.lean:235`).
   - `HeightLe` (`Heights.lean:41`, one global multiplier `H` at infinity, independent twist per prime) + `TwistedLattice` (`TwistedLattice.lean:109`, citing Bost 2001 and Laurent 1994) <-> `Arithmetic.MilnorWood.HeightLe` / `FormsLe` (`SharpMordellConjecture.lean:47-106`) and `Arithmetic.HeightTransfer.Site` (`BombieriLangHeights.lean:176-210`).
3. **Complete 41-file constant ladder decoded** ([`reports/forensics_report.md`](./reports/forensics_report.md)):
   - **Class E1 (single-exponential base):** `SlopeTwoExplicit` (`A = B = 2 + eps`, `C = 2^((4096(t+1))^864)`, `E = 2^60`), `EffectiveRoth`, `EffectiveSubspace`, `EffectiveMordell` (`log d` exponent `2^55`).
   - **Class E2 (double-exponential):** `SlopeOneExplicit` (`A = 1 + eps`, `B = E = 2^(2^13(t+2))`, `C = 2^2^(2^16(t+2))`), `FixedDegree abc`, `SzpiroSharp` (visible substitution `n = 36m + 40`).
   - **Class E3+ (elementary towers):** `AbcRationals` (`tower 3 (12n + 90)`), full `Vojta` (`tower 5`), `ClassGroups` (`tower 5` / `tower 6`), `Skolem` (`7` exponentials), `Erdos-Szemeredi` (`tower 9`).
   - **Class A (Noetherian Ackermann induction `jump G b = G^[G^[99] b] b`):** `vojtaConst` (`ack 12`) -> `FourTermEquation` (`ack 13`) -> `EffectiveFaltings` / `Bombieri-Lang` (`ack 17..23`) -> pure & mixed `Zilber-Pink` (`ack 22`, `ack 26`) -> `Shafarevich` (`ack 28`) -> `Lang-Silverman` (`ack 32`).

### B. Machine-Proved Core in `Zetacheck/AbsoluteShtuka.lean`

| Declaration | Lines | Mathematical Content (Lean 4.36 Verified, `0` `sorry`) |
| :--- | :--- | :--- |
| `FrobeniusLifts`, `HasseSchmidt`, `derivedDen` | `34-78` | All-prime commuting lifts `psi_p a = a^p (mod p)`, non-stationary divided derivatives `D_j` (`D_i D_j = C(i+j,i) D_{i+j}`) with `p | D_j(psi_p a)` for `0 < j < p`, and least clearer `den j := Nat.find`. |
| `AbsoluteShtuka (n : Nat)` | `90-145` | Coupled rank-`n` rational effective-modification shtuka: `PosDef` Gram matrix `G`, invertible prime-local twists `eval`, `p`-power Frobenius modifications `frobLin p` with true subgroup index `legIndex p`, `p in legs <-> legIndex p != 1`, local carrying `frob_carries`, two-radius Cauchy seminorm `size`, lattice `expansion`, and integer `jetEval`. |
| `stepanov_count` & `flowRescale_comp` | `153-285` | Stepanov root-multiplicity bound `E * q <= deg Phi` over local rings and positive-real norm-rescaling monoid action `flow_{s'} o flow_s = flow_{s' s}` preserving `IsRealFiltration`. |
| `quotient_exponent_nonneg`, `compositum_exponent_nonneg` | `524-538` | Representation-theoretic nonnegativity of all non-trivial Artin factor exponents in `zeta_K / zeta_k` and `zeta_{KM} zeta_{K cap M} / (zeta_K zeta_M)`. |
| `quotient_gram_slope` & `frob_gram_slope` | `563-581`, `814-829` | Linear determinant shift `1 * log [E : N]` vs Hermitian squared-volume Gram shift `2 * log [E : N]`, explaining the symmetric `2 + eps` coefficient in `SlopeTwoExplicit`. |
| `shtuka_jet_slope_comparison` & `polyFlow_jet_slope_two` | `910-951`, `1258-1290` | End-to-end jet determinant divisibility + Cauchy/denominator slope bound derived from `S` alone, instantiated nonvacuously at `P = {2}` on `X^2 = psi_2(X)` (`det = 2`, `log 2 <= log 9`). |
| `shtuka_twist_slope_comparison` & `onePrimeLeg_tight` | `992-1033`, `1418-1431` | End-to-end adelic twist comparison `0 <= 2 * sum_{p in legs} log(legIndex p) + bvol` via `rational_product_formula`, achieving exact tightness `2 log p - 2 log p = 0` on `onePrimeLegShtuka`. |
| `leg_cost_le_of_local_dvd` & `short_columns_sandwich` | `1036-1103` | Rank-`N` two-sided covolume sandwich cancelling `s.card * A` between `s.card` short columns (`2 w_j <= A - R`) and an ambient negative twist-volume height `E - N * A`. |

### C. What Hostile Numerical Backtesting Killed (`0%`)

1. **Confluent Hasse-jet determinants on `Z[X]` at `{0, 1, a/c}`:** Exact integer determinant equals `(a b)^(m^2)`, yielding `0.00` net surplus for every `abc` triple and every `m`.
2. **Transferring CM `D^p = 0` divisibility onto moving Frey curves `E_{a/c}`:** Every rational Legendre curve has `4 | #E(F_p)`, so **`0 / 548` good primes `p = 1 mod 4` are supersingular** (GPU sweep up to `p <= 50,000`). On `1 + 8 = 9` at `p = 5`, jet determinants cycle through `2, 1, 3, 4 mod 5` forever; Frey payback is `Phi = 0.035..0.115` vs `0.437..0.745` on fixed CM curves.
3. **Single Fermat carries `(c^p - a^p - b^p)/p` or fixed-curve resultants:** Any single nonzero integer determinant scores `G_S - H <= 0` by the product formula (`W_3 = abc` nets `0`; `p >= 5` nets `-4` to `-157`; CM resultant, `Phi_5` resultant, and single-chart log-Wronskian `12(ab)^6` on Reyssat `2 + 3^10 * 109 = 23^5` net `-101.99`, `-63.51`, and `-8.50`).
4. **Cubic cyclic cover `y^3 = X(X - a)(X + b)`:** Exact invariants `c_4 = 0`, `Delta = -6912 a^4 b^4 c^4` force additive Kodaira `IV`/`IV*` reduction (conductor exponent `2` at odd `p | abc`), erasing the degree-`3` gain.

### D. What Our Black-Box Swarm Uncovered

- **Analytic side (`OneSidedBound` + `Landau` + converse continuation):** In `grh-lean`, the two-sided sandwich outputs a **one-sided prime-sum bound** `R(y) <= y^{-1/2 + eps}` for nonnegative prime weights `lambda(n) >= 0` into `IsPolar.landau`. For `ERH`, `(s - 1) zeta_F(s)` is already entire, killing off-line zeros outright. For `Artin`, shifted trace weights `Lambda_K(n)(2 d_rho +- 2 Re tr(rho(Frob_v^k))) >= 0` give two-sided `y^{-1/2 + eps}` cancellation, proving holomorphy and non-vanishing on `Re(s) > 1/2`. Because `O(y^{-1/2 + eps})` alone cannot exclude a pole sitting **on** `Re(s) = 1/2`, a converse theorem (Booker 2003 for `GL_2`) supplies automorphy to continue across the critical line, while rational elliptic curves `E/Q` already have modularity via Wiles/BCDT.
- **Diophantine side (`MilnorWood.IsDisc` + `forall O, exists u` log-differential absorption + `short_columns_sandwich`):**
  - On the Frey curve `Y^2 = T(T - a)(T + b)` pointed at infinity (`t = -T/Y`), `MilnorWood.IsDisc` with `mu_infty = 1 / sqrt(c)` and `nu_p = 1` for **all** primes `p` gives exact witness height `(1/2) log c`, while `GoodReduction` fails only on `S = {p | 2abc}`. Thus `PointHeightAt` at `g = 1` is literally `(1/2) log c <= (1 + eps) log rad(2abc)` (`abc` Slope `2 + 2 eps`).
  - Under the quantifier order `forall O, exists u` in `IsIntegralForm` and `HeightTransfer.Site.IsSection`, switching at `p = 3` on Reyssat (`2 + 3^10 * 109 = 23^5`) from unit coordinate `u = T` (`v_3 = -10`) to local boundary coordinate `u_3 = 1 - T` absorbs all `10` powers of `3` into `d log(1 - T)` (`v_3 = 0`).
  - See [`BLOCKERS.md`](./BLOCKERS.md) for the exact remaining arithmetic bridge connecting these pieces for arbitrary non-CM points.

---

## 3. Repository Layout

- `Zetacheck/AbsoluteShtuka.lean`: `1,454`-line Lean 4.36.0 reconstruction and proved theorems.
- `Zetacheck/Tmp/Axioms.lean`: automated module-wide axiom whitelist and `130` `#print axioms` checks.
- `Zetacheck/Statements/`: local copies of five released `statements_only` target `Statement` definitions (`sorry` admissions removed).
- `BLOCKERS.md`: exact boundary between proved theorems in this repo and the withheld arithmetic/analytic bridge.
- `scripts/`: reproducible exact-integer Python & GPU sweep scripts (`abc_surplus_backtest.py`, `colab_shtuka_sweep.py`, `milnorwood_probe1.py`, `probe3_check.py`).
- `reports/`: detailed forensic, literature, cold-referee, and black-box probe notes.
