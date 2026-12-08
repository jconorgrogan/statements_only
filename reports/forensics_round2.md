# Forensics round 2: `grh-lean` (Sernau rewrite) compared with `statements_only`

> [!WARNING]
> `grh-lean` is **not** Alpöge's original code. Its README says the Lean text was written by Claude, and the project is "a shorter rewriting… many steps are proved by other arguments… parts ported then rewritten". Everything sits in a flat `New`/`Lib` namespace. Any name-level match below is evidence about the *shared house style and the mathematics*. It does not show that Alpöge's own namespaces looked like this.

## A. Shared provenance (hard evidence)
- **The build options match exactly.** grh `lakefile.toml` `[leanOptions]` has `autoImplicit=false`, `relaxedAutoImplicit=false`, `maxSynthPendingDepth=3`. These are precisely the three `set_option` lines in 38 of the 41 statements files. The extractor turned the project's lakefile options into per-file `set_option` lines, so the statements tarball comes from a project built the same way.
- The 3 files **without** these options are `ArtinHolomorphy`, `DedekindConjecture` and `ExtendedRiemannHypothesis`, i.e. the whole L-function block. Artin also uses the Lean module system (`module`/`public import`). The analytic block therefore came from a *different* project or pipeline from the 38 Diophantine files.
- **No cross-links in the code.** grh-lean has no Vojta, Szpiro, Roth, Belyi, shtuka, Borger or abc in `src`. The single exception is a citation in `MainInequality.lean`: Granville–Stark, "ABC implies no Siegel zeros", together with Pritsker (Gelfond–Schnirelman), Bombieri (Bourbaki 430, Stepanov) and van Frankenhuijsen (RH for function fields). That file describes its own principle as "sums over primes by size against divisibility". This is the bridge the team is looking for: the same size-versus-divisibility engine drives both abc ⇒ no Siegel zeros and the GRH proof.

## B. The automorphic crutch (what v2 drops)
Line counts in grh/src total 477k lines with comments. The remark.pdf timeline maps onto folders as follows:

| remark item | grh folder | lines |
|---|---|---|
| 8, 14 iterated theta lifts U(X0) → … → U(Xm), cost per lift | `New/UpperBound/{Kernels,Objects(RowChain),Size}`, `New/Determinant/Chain` | |
| 12 seesaw/Rallis | `New/UpperBound/Seesaw` | |
| 16 relative trace formula, Poincaré series, second moment | `New/Spanning/*` | **59k** |
| 7 GGP/Bessel periods, false lifts | `New/OneLift/*`, `Spanning/Bessel`, `Frames` | 17k + |
| 9 norms of lifts (Chowla–Selberg, Weyl, Siegel mass) | `New/Determinant/{Norms,Exchange}`, `Lib/SiegelWeil`, `Lib/CM/ChowlaSelberg` | 22k + 15k |
| 17, 18 weak Vandiver, Selmer, congruences, crystalline lifting | `New/Congruences/{Selmer,Lifting,LocalLoss,GaloisRepresentations,FirstOrder}`, `Lib/{GaloisRep,PadicHodge,PadicComparison,Cohomology,Cyclotomic}` | 35k + ~70k |
| 11, 19 Iwasawa tower and Behrend | `New/Reduction/Data` (`towerExp`, b-places `Parameters.IsSparse` "built after Behrend"), `Floors` | |
| unitary groups, discrete series, Shimura | `Lib/{Weil,DiscreteSeries,Shimura,Adelic,LocalGL,GLn}`, `New/Appendix` | ~130k |

So **roughly 90% of the code is crutch.** The baroque parameters belong to it too: q₀ a multiple of 18480, d ≡ q₀/2−1, d ≡ 7 mod 8, μ_5040, scales x^{10⁶} ≤ x₁, x₁^{10⁶} ≤ b, and log log b ≥ 10¹²·C.

## C. The core (~30k lines, about 6%) and how it plausibly became AbsoluteShtuka / statements_only
1. **`Reduction/Lattices/Heights.HeightLe`** is an adelic height of a family indexed by ι = (ℓ, ℂ ≃ ℚ̄_ℓ). It uses one global multiplier H at ∞, and each prime may choose its own twist y_ι, with α + Σ h_ℓ log ℓ ≤ c. The product formula gives `nonneg_of_one`, and Gaudron's adelic slopes are cited.
   - Its counterpart in statements_only is `Arithmetic.MilnorWood.HeightLe` (SharpMordell). That has the **same design**: ∃ a number field E, a local datum μ_v at each infinite place and ν_v at each finite place, finitely many nontrivial, and −(Σ_∞ mult·log v(μ_v) + Σ_fin log v(ν_v)) ≤ [E:F]·h. `TowerBounds.HasModulus` likewise uses per-place local bounds `|l F P w + log‖f_i(P)‖_w| ≤ log w.bound N`. The pattern "global object with an independent local modification at every place, summed by the product formula" survives into statements_only.
2. **`Reduction/Lattices/TwistedLattice`** has a lift Θ_ξ for each twist, an integral lattice for each (ξ, ι), a rational Gram matrix, `volume ξ = det(Θ_ξ*Θ_ξ)`, `IndexLe` (Σ δ_ℓ log ℓ, the divisibility side) and `CovolumeLe` (the Hadamard/archimedean side). `covolume_add_index_nonneg` is the product-formula slope inequality, citing **Bost 2001** and **Laurent 1994**. This is remark item 13.
   - In statements_only this becomes the "volume plus integrality at all places" pattern of `HeightTransfer.Site`. There `volume u = det(D_j u_i / u_i)` is a log-Wronskian, and `IsSection` requires f/(x_b^k·volume^m) to be integral at **every** divisorial valuation. That is the jet/differential version of IndexLe.
   - Prediction: AbsoluteShtuka carries a TwistedLattice-type Hermitian lattice whose "twists" are the Frobenius/flow translates.
3. **`Derivatives/*`** (CM theta jets). `FrobeniusCongruence` proves θ(π_p z)/θ(z)^{q_p} ≡ 1 mod π_p at non-split p, q_p g(z) − g(π_p z) ∈ π_p𝒪[[y]] for g = −log θ, and that at inert p the coefficient of z^{p−1} in x is a unit.
   - This is remark item 2 ("D^p ≡ 0 on a CM curve"), i.e. a Frobenius lift on the formal group: a δ-structure à la Buium/Borger at all non-split p at once.
   - `Count.lean`: Legendre's bound v_p(∏ d_x!) ≥ l/(p−1) − |σ|(1 + log_p l) is the divided-power tax, which ties to the red-team's 3^{m²} zero surplus. The gain comes from partner places τ ↔ −p^e τ (couplings Γ_e = Σ z_τ^{p^e} z_{pr(τ)}) in K(ζ_{q₁}), worth γ_p = 1/(p−1) − ρ_p per box.
   - The archimedean charge s_∞(j) = log j! + j log(M/Ω) for a derivative of order j appears in the GUIDE glossary under "size".
   - These are exactly the "differentiate integers" mechanics. The statements_only Diophantine stack must reuse them on a moving point, not a fixed CM point. That is the open gap for architect-dioph.
4. **`UpperBound/ElementaryDivisors/RootLemma`**:
   - `stepanov_count`: X^E | taylor(ι x) Φ for every x in local W ⇒ E·q ≤ deg Φ.
   - `IsRealFiltration`: ℝ-indexed multiplicative filtrations. `adicFiltration` is w-adic; `gaussFiltration` is a weighted Gauss norm on polynomials.
   - **`FrobeniusCycle`** (TwistingData.lean:76): ring maps ι_s : W → R for s ∈ ℤ/N, with `embedding (s+1) ≡ embedding s ^ P mod p`, alternating even/odd letters (odd ones act by inverse transpose), `sqrtPrime² = p`, and |residue field| = P^N.
   - **This is the most shtuka-like object in the whole GRH code.** It is a cyclic chain of Frobenius-twisted copies with a duality twist and a half Tate twist √p. It cites Imai–Koskivirta's *G-zips* (the mod-p shadow of F-crystals/shtukas) and Ghate–Jana.
   - Prediction: "absolute shtuka" = FrobeniusCycle-type data at **every** p, plus an ℝ-filtration/Hermitian norm at ∞ (Bost; Scholze's ℝ_{≥1} norm flow), glued by HeightLe/TwistedLattice product-formula bookkeeping. `stepanov_count` and `gaussFiltration` are the multiplicity engine.
5. `MainInequality.star_inequality`: m·rem ≤ f·a·log⁵b. It is upper bound (size) versus lower bound (index plus covolume), with the main amount cancelling. Read abstractly this is "deg ≥ 0 for an adelic object". It is the template for the E1-class height inequality (SlopeTwo) that I identified in round 1.

## D. What does NOT carry over
- No `jump`, `tower`, `ack`, `Arithmetic.*` or `AbcStatement` in grh-lean.
- The Ackermann/tower bookkeeping and the `Arithmetic.VojtaInequality.*` tree are new to the December project.
- grh-lean's `Exceptional`/`IsMarked` primes are unrelated to the statements' exceptional loci; only the name is shared.
