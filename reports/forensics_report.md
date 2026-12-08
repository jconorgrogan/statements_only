# Forensic report: Alpöge `statements_only` (41 files) and `remark.pdf`

Source dir: `bfcf62a5-.../scratch/unpacked/statements_only/`. All numbers below were copied from the files and checked with grep. Lean parsing note: `^` is right-associative, so `2 ^ (4096*(t+1)) ^ 864` means `2^((4096(t+1))^864)`. Throughout, `ack` is Mathlib's Ackermann function and `tower h x = 2^2^...^x` (h twos).

## 0. What the extractor leaked
- Each file is a self-contained dependency closure. The original namespaces are nested inside a per-file wrapper namespace, and shared definitions are copied verbatim. `tower` appears in 8 files, `SmoothCurve.*` in 6, `jump` in 3 (EffectiveFaltingsCosets, SharpMordell, UniformMordellCount), and `absoluteLogHeight` in 8. The Subspace-type constant block (`constantSizeC = 2^2^2^(k+4)`, `comparisonConstant`, `auxiliaryConstant = 2^2^(100000m+100000)`, `constantH`) is identical in EffectiveFaltingsCosets and FueterPolyaConjecture, so both draw on one shared module.
- 38 of the 41 files set `maxSynthPendingDepth 3`. The Mathlib used is recent: `logHeight₁`, the `Height` namespace and `MonObj` all appear.
- **ArtinHolomorphy.lean is the odd one out.** It uses the Lean module system (`module`, `public import Mathlib.…`, `@[expose] public section`) instead of `import Mathlib`. That points to a different or later pipeline. ERH and Dedekind are tiny files with no `Arithmetic.*` namespaces and look hand-written.

## 1. Reconstructed module tree and what it says about the pipeline
- `AbcStatement` is the core: `absoluteLogHeight`, `logarithmicRadical`, `naturalRadical`, `tower`, `Pair`/`IsLogForm`.
- `Arithmetic.ConstantSlope` holds SlopeTwo and SlopeOne. `Arithmetic.FixedDegree`, `Arithmetic.RelativeForm` and `Arithmetic.AllDegreesForm.BoundedDegree` are abc over number fields.
- `Arithmetic.Roth{,.Subspace,.Positivity}` and `ExplicitBounds.{RothTheorem,SubspaceTheorem}` cover effective Roth, Ridout, Subspace and Skolem.
- `Arithmetic.VojtaInequality.{SchemeSetting, EffectiveForm, SharpForm}`, `Arithmetic.CompleteVarieties` and `Arithmetic.TowerBounds` hold the full Vojta conjecture.
- `Arithmetic.HeightTransfer.Site` is a field with a ℚ-derivation basis `D` dual to a transcendence basis. Its `Site.volume u = det(D_j u_i / u_i)` is a **logarithmic Wronskian/Jacobian**. `IsSection` asks that `f / (x_b^k · volume^m)` be integral at divisorial valuations. This is jet/log-differential machinery: the function-field "tautological inequality" carried over to number fields.
- `Arithmetic.Brody` gives Brody-hyperbolic ⇒ height bounds (`NoEntireCurve`, `HyperbolicModulo`). `Arithmetic.ProjectiveHeights`, `LogarithmicHeights`, `DivisorialModels`, `Hyperbolic(.Log)` and `Special` build Bombieri–Lang and Lang–Vojta. `SearchHeights.HyperbolicAlgorithm` is a `Partrec` search procedure, the same style as Alpöge–Lawrence's "Conditional algorithmic Mordell".
- `AbelianSetting` (`OffCosetsWith`, `AdditionLawsExist`), `Corollaries.LogCotangent`, `Corollaries.GeneratedCotangent` and `Arithmetic.AmpleCotangent` cover effective Faltings (Mordell–Lang) and then Moriwaki/Noguchi-type corollaries for globally generated or ample cotangent bundles.
- `Arithmetic.MilnorWood` bounds the height of a *curve* (pointed curve given by Laurent series, genus = number of Weierstrass gaps) by `(1+ε)(Σ log N(bad primes) + log|disc F|) + B`. This is an arithmetic **Arakelov inequality** (Milnor–Wood is its topological twin), i.e. a higher-genus Szpiro. Its `FormsLe`/`HasUnitMass` uses L^{2/m} norms of m-canonical forms, ∫|a/b|^{2/m} ≤ 1, Narasimhan–Simha/Tsuji style. The same pluricanonical `IsFrame` objects occur in BogomolovMiyaokaYau.
- `Arithmetic.Parshin.SchemeSetting` is arithmetic BMY (Parshin's route to effective Mordell). `Arithmetic.CurveReduction` is Shafarevich: a plane model of degree 8g−8 whose height is at most `ack 28(g+[F:ℚ]+5) · conductorSize`.
- `Arithmetic.D` contains `Smooth` plane curves, `SuperellipticCondition`, `hP` and `hU`. It feeds EffectiveMordellSharp's `Special` (smooth plane and superelliptic curves). "D" is probably a chapter or folder label; nothing in the files decodes it.
- `Arithmetic.LevelSeven.NumberFieldForm` and `Arithmetic.PlaneOctic` (FourTermEquation) cover Σ_{i≤4} c_i x_i^N = 0 for N ≥ 7, N ≠ 8, away from lines. The height bound uses `ack 13`.
- `Arithmetic.Deduction.{RationalValues, BinaryValues, SectorPacking, AnySector}` covers Fueter–Pólya and polynomial values. The injectivity of x^n + 3y^n is Poonen's Bombieri–Lang consequence, here for odd n ≥ 2↑↑6(421).
- `PureShimura`, `MixedShimura`, `OptimalSubvarieties` and `*Bounds.Models` cover Zilber–Pink. These are stated via holomorphic modular forms on a Hermitian domain (`LieLattice`, `FrameMatrix`, `IsForm`, wt/inv/bdd) and projective models from theta functions with explicit heights. This is an automorphic/Baily–Borel route, not o-minimal: no "definable" or "Pfaffian" anywhere. `arithmeticAction` is shared with Torsion and Serre, which means Galois-orbit input.
- `ExplicitBounds.CountingFieldsBounds.TowerConstants` and `Arithmetic.Variants.ExplicitInequalities.Torsion` hold the ℓ-torsion bound ≪ D^ε, Malle-type upper bounds, the X^{1+ε} count and the unramified-outside-m count.

## 2. Every hard constant, grouped by growth class (ε = 1/(t+1) or 1/(n+1))
**Class E1, single exponential in 1/ε (closest to the base):**
- SlopeTwoExplicit: h ≤ (2+ε)·rad + (2+ε)·logdisc/deg + C·(1+log deg)^E with C = 2^((4096(t+1))^864) and E = 2^60, uniform over ALL number fields.
- EffectiveRoth threshold: 2^(2^64 (n+1)^6 (log₂(e(n+1))+2)^5) for exponent 2+1/(n+1).
- EffectiveSubspace: 2^((16(n+R+1))^(3n+70) · (d+1)^7 (t+1)^6 (log₂((d+1)(t+1))+1)^7).
- EffectiveMordell (plane curves, degree δ, field degree d): (15δd)^(2·10^9 d)(1+H+log|disc|) + (15δd)^(4·10^16 d). MordellPlaneCurves has the same constants. EffectiveMordellSharp uses 2·10^8 and 4·10^15 instead. Its AllDegrees Mordell and Siegel bounds are δ^(2^420)·(H + logdisc/deg + (1+log deg)^(2^55)).
- **Constraint:** the log-degree exponent 2^55 is smaller than SlopeTwo's E = 2^60. All-degrees Mordell therefore cannot have come from SlopeTwo. The base lemma's log-degree exponent should be ≤ 2^55.

**Class E2, double exponential:**
- SlopeOneExplicit: A = 1+ε, B = 2^(2^13(t+2)), C = 2^2^(2^16(t+2)) = tower 2(2^16(t+2)), E = 2^(2^13(t+2)). The discriminant coefficient B equals the exponent E. That fits slope-2 → slope-1 amplification through a cover of degree m ≈ 2^(2^13(t+2)), with C ≈ 2^{poly·m}. BoundedDegree.InequalityFixedDegree uses the same tower 2(2^16(t+2)) and 2^(2^13(t+2)).
- FixedDegree abc: C = 2^2^((d+3)!^160 (n+2)^2). Relative form: C = 2^2^((r+3)!^160 (n+2)^2), E = 2^((r+3)!^160 (n+2)^2).
- abc over ℚ: K = tower 3(12n+90), so log K ≈ 2^2^(12n+90). This is **sharper than SlopeOne at F = ℚ** (2^2^(65536(t+2))), so ℚ has its own route.
- Szpiro over ℚ: integerConstant(n+5) through sizeRoot = 6(K(36N)^(1+ε))^(1/(2(1−5ε))), the classical Frey-curve abc ⇒ Szpiro step. SzpiroSharp OverField: C(d,m) = 7·2^2^((d+3)!^160 (36m+42)^2) + 72, which is FixedDegree with n = 36m+40, a visible reduction.

**Class E3+, towers (elementary recursive, at most tower 9 except one case):**
- AllDegrees sharp abc: 2^2^2^((d+3)!^(80(d+1)) (n+2)^(d+1)).
- **Full Vojta** (all smooth V with K canonical, D normal crossings, A big, truncated counting, algebraic points with a discriminant term of coefficient 1): G(g) = fiveExponentials = tower 5(10^16 (g+1)^5) and B = threeFold(g, ⌊1/ε⌋) = tower 3((j+2)^2^(2·10^15 (g+1)^5)). The weil term is (8+ε)log N + 2(log 2 + Σ_S log‖v‖). The all-degrees variant has error 2^B (B + weil) log(2[F:ℚ])^B (1 + logRoot).
- ClassGroups: tower 5(2^(7(d+4)^4)(g+1)^6), named "FiveExponentials" to match Vojta's fiveExponentials, and tower 6((g+2)^27). So field counting is a corollary of TowerBounds Vojta.
- Szpiro OverField sharpConstant = tower(100(d+1))(d+n). The tower height grows with d, so this is non-elementary in d and comes from an older route.
- Erdős–Szemerédi: tower 9(10^9 (n+1)^2 + d) and tower 9(10^9 h^4 (n+1)^2 + d + 1).
- Skolem: 2^2^tower 4(2N + N! + 440) and signsExplicit = (2^·)^[7](k! + H + 490).
- Fueter–Pólya: 2↑↑6(421).
- Serre uniformity: p > 2^2^2^(360d^2+13); 2^2^(252500·2^d + 8)·(2+log₂|disc|)^120; LargeImage above 2^2^2^20; ℚ above 2^2^161.
- Ridout: 2^((d+t+2)^((2d+4)^(24(t+1)^2+2)) + 2)^16000, triple exponential in t, so derived.
- ZP heights: iteratedTower(n^2+99)(δ+e+κ).

**Class A, Ackermann.** `jump G b = G^[G^[99] b] b` raises the Ackermann index by one: Noetherian induction over exceptional loci. EffectiveFaltingsCosets states it outright: `vojtaConst = jump^[7](baseBound constantZero blockSize)` with `jump^[j] V b ≤ ack(12+j)(b+5)`. Here baseBound is built from the Subspace-style constants, primitiveElement 16(d+1)^3, normForm 16(d+2)^5, cRel 128(k+2)^2(d+2)^5 and blockSize. The index map:

| ack | jump from V | Result |
|---|---|---|
| 6 | below V | Torsion (ack 6(g+9)·d)^{ack 6(g+9)} |
| 11 | below V | Uniform Mordell count (g + [F:ℚ]) |
| 12 | V | vojtaConst |
| 13 | +1 | FourTermEquation (ack 13 28, ack 13([F:ℚ]+n)) |
| 16 | +4 | LogCotangent.CosetsUniform; SharpMordell line height |
| 17 | +5 | Effective Faltings OffCosets/CutOut (weight (g+2)^{2(g+2)^2}), Bombieri–Lang bound, LangVojta, hypersurface WithForms |
| 18 | +6 | CosetList; uniform-count model |
| 19 | +7 | SharpMordell heights (+4s), BL Level/General, hypersurfaces (g+6) |
| 20 | | ZP pure base (iterated 12 times) |
| 21 | | BL Special and Hyperbolic (Brody) |
| 22 | | ZP pure effective bound |
| 23 | | Uniform Bombieri–Lang |
| 26 | | ZP mixed |
| 28 | | Shafarevich small model; Faltings/stable height conjecture |
| 32 | | Lang–Silverman: (2[K:ℚ])^{ack 32(dim)} |
| ω+1 | | UniformMordellCount `jump^[16](ack(4b+21)(b+5))`; MilnorWood `nestedBound 22 = jump^[22](…)` |

## 3. Inferred induction graph
1. **Base, directly from AbsoluteShtuka:** an E1-class uniform height inequality over all number fields. The best visible proxy is ConstantSlope.SlopeTwoExplicit (A = B = 2+ε, single-exponential C, constant E = 2^60). It is the arithmetic analogue of Vojta's 1991 function-field theorem h_K ≤ (2+ε)d(P) + O(1). Its constant must also cover E ≤ 2^55 for Mordell AllDegrees, so the raw base probably has the HeightTransfer.Site shape (log-Wronskian/derivation "tautological inequality") and SlopeTwo is its P¹∖{0,1,∞} specialisation. Effective Roth and Subspace sit in the same E1 class, as siblings or immediate corollaries.
2. **Amplification** to SlopeOne/BoundedDegree (A = 1+ε), the analogue of Yamanoi/McQuillan, at the cost of one exponential. From there: FixedDegree abc, the relative form, AllDegrees, Szpiro and SzpiroSharp (visible n = 36m+40). Rational abc and rational Szpiro come from a separate, sharper ℚ-route (tower 3(12n+90)).
3. **Belyi/Elkies/Moret-Bailly** gives effective Mordell with polynomial-in-δ bounds. Then Parshin (BMY), MilnorWood/Arakelov, CurveReduction (Shafarevich) and Siegel follow.
4. **TowerBounds full Vojta** (tower 5 / tower 3) is a higher-dimensional output, probably via HeightTransfer/jets rather than via abc, since abc does not imply higher-dimensional Vojta. Class groups and field counts (tower 5/6) follow from it.
5. **EffectiveForm/jump pipeline** (V ≈ ack 12): Faltings cosets (ack 17), then cotangent corollaries, Bombieri–Lang (17–21, Brody 21), uniform BL (23), Zilber–Pink (20/22/26, using Galois-orbit input from Torsion/Serre via `arithmeticAction`), and Shafarevich/heights (28) and Lang–Silverman (32). Torsion (ack 6) and the uniform count (ack 11) sit *below* V, so they come off a lower branch, presumably TowerBounds plus one or more induction levels.
6. **L-function block** (ERH, Dedekind, Artin): separate, analogous to Lafforgue's shtukas ⇒ Artin in function fields. The Artin file's different Lean style suggests it was added later.

## 4. remark.pdf breadcrumbs relevant to AbsoluteShtuka
- Stepanov determinant (10/6).
- "D^p ≡ 0 on a CM curve for p inert in K, D the invariant derivation; D^a(Ω·θ(0)) divisible by p^{a/p + a/p² + … − O(log a)}". This is how they get multiplicity, i.e. "differentiate integers", via a CM-curve derivation and p-adic divisibility.
- Bost slope inequality (item 13). Iwasawa tower as the analogue of pigeonhole on F_{q^n}/F_q, with Behrend used for the choice of tower. Iterated theta lifts U(X0) → … → U(Xm) with m ~ √X.
- Footnote 5: "Sussman … Bałaban's induction … some sort of F1 à la e.g. Borger". Borger's λ-ring F₁ is the natural meaning of "absolute" for a Frobenius-twisted (shtuka-like) object over Spec ℤ.
- Named in the thanks: Bhargava, Radziwiłł, Sarnak, Dohan, Michel, Furman, Price, Vinther, and others.

## 5. Web check (search summaries only; I could not open the primary pages)
- RH and Dirichlet GRH were announced on 2026-11-20: about 17M lines and 175k files. Lean FRO/Mathlib Initiative statement on 11-21 that it compiles. Independent kernels (con-leche, lean4lean, nanoda) are mentioned.
- Luke Sernau's `lsernau/grh-lean`: a readable ~300k-line edition (`grh/`) and a compact ~76k-line one (`grh-compact/`). It reportedly removes the weak-Vandiver dependency.
- Gökhan Mergen wrote a 43-page "Reader's Guide" built by static scan. Its spine is theta/seesaw → covolume/lattice slopes → √X prime-sum bound → Landau exclusion.
- The 2026-12-07 X post: an "anonymous-for-now colleague", heavy use of Claude, statements only with `sorry`, and "the right definition" (absolute shtuka) was the turning point. Claimed list: abc (uniform, optimal to first order) and Szpiro, effective Roth/Subspace, effective Mordell/Shafarevich, Vojta ⇒ Bombieri–Lang, effective Zilber–Pink for mixed Shimura varieties, absolute shtuki, and ERH/Artin/Dedekind toward RH for motives.
- **Colleague: no source names them.** The weak evidence:
  - Brian Lawrence (Alpöge–Lawrence, "Conditional algorithmic Mordell", 2024) matches `SearchHeights.HyperbolicAlgorithm` (Partrec), CurveReduction/Shafarevich and Parshin. But this is also Alpöge's own style.
  - Ethan Sussman (Bałaban/Yang–Mills) does not match the Diophantine namespaces.
  - The ZP-via-modular-forms/theta models, CM/Colmez-style heights and Galois orbits fit an automorphic and special-points specialist (Tsimerman/Gao/Binyamini-type profile). This is speculation only.
