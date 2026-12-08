# Open Blockers (`ConjecturalBridges`)

`Zetacheck/AbsoluteShtuka.lean` (`1,454` lines on Lean `4.36.0` + `Mathlib`) compiles with **zero `sorry`**, **zero warnings**, and **standard axioms only** (`[propext, Classical.choice, Quot.sound]` across all `130` explicit `#print axioms` checks and the full module whitelist in `Zetacheck/Tmp/Axioms.lean`).

This file states honestly what is **not** proved in this repository.

## 1. Non-CM Arithmetic Twist & Short-Family Bridge (`DiophPackage`)

Our proved theorems `shtuka_twist_slope_comparison` and `short_columns_sandwich` show that **if** a rank-`N` `AbsoluteShtuka N` comes equipped with:

1. an allowed prime-local twist selector `theta` whose volume-ratio family `p |-> vol(1) / vol(theta p)` satisfies `RatHeightLe (E - N * A)` (negative main term `-N * A` proportional to the point height `h(x)`), and
2. `n = s.card` (`n >= (1 - eps) N`) linearly independent short columns (`2 w_j <= A - R`) completed to a nonsingular basis `B` whose local leg modification loss `d` (`legIndex p | d * |det B|`) is bounded by `rad(abc)` plus controlled error,

**then** `n * A` cancels between the upper and lower covolume estimates, yielding the target Diophantine bound.

What remains withheld in Alpoge's unpublished proof is the explicit higher-rank multi-section construction attaching both ingredients simultaneously to an arbitrary non-CM rational point `x = a / c` (`a + b = c`):

- **Rank-1 cancellation barrier:** In rank `1` on `c = 23^5`, allowing `x |-> x / p^{v_p(c)}` achieves `bvol = -2 log c = -31.35494`, and local integrality charges `+2 log c = +31.35494`, summing to `0.00000` (`onePrimeLeg_tight`).
- **What our probes verified separately:**
  - On the Frey curve `Y^2 = T(T - a)(T + b)` pointed at infinity (`t = -T/Y`), `MilnorWood.IsDisc` with `mu_infty = 1 / sqrt(c)` and `nu_p = 1` for all finite `p` produces exact witness height `(1/2) log c`, while smoothness (`GoodReduction`) fails only on the exponent-blind set `S = {p | 2abc}`.
  - Under the quantifier order `forall O, exists u` in `MilnorWood.IsIntegralForm` and `HeightTransfer.Site.IsSection`, choosing the prime-adapted boundary coordinate `u_3 = 1 - T` at `p = 3` on Reyssat's triple `2 + 3^10 * 109 = 23^5` absorbs all `10` powers of `3` into `d log(1 - T)` (`v_3(omega / d log(1 - T)) = 0` versus `-10` for `u = T`).
- **Missing bridge:** Combining the local `d log u_p` coordinate normalization and Stepanov/Frobenius multiplicity into a single rank-`N` shtuka whose carrying colength `log d` stays bounded by `O(log rad(abc))` while retaining `-N * A ~ -N * h(x)`.

## 2. Analytic Prime-Sum Realization & Converse Continuation (`ZetaPackage`)

- **Proved here:** Representation-dimension inequalities (`quotient_exponent_nonneg`, `compositum_exponent_nonneg`) reducing `DedekindConjecture` (`Quotient` and `Compositum`) to `ArtinHolomorphy`, plus `stepanov_count` and the positive-real norm-rescaling action `flowRescale_comp`.
- **Missing bridge:** Constructing the Galois-realized shtuka family whose `short_columns_sandwich` outputs the one-sided prime-sum bound `R(y) <= y^{-1/2 + eps}` for shifted nonnegative Artin trace weights `Lambda_K(n)(2 d_rho +- 2 Re tr(rho(Frob_v^k))) >= 0` (`Re(s) > 1/2` zero- and pole-freeness via Landau's polar lemma), followed by `GL_n` converse-theorem continuation across `Re(s) = 1/2`.
