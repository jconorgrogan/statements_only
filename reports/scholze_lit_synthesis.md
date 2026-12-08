# scholze-lit: literature and structure synthesis on absolute shtukas (as of Dec 2026)

## 0. Primary sources (downloaded into this scratch dir)
- **Scholze, *Geometry and Higher Category Theory* (Gestalten notes, Bonn WS 2025/26, joint with Stefanich; preface Feb 2026)**
  `Gestalten.pdf` / `gest.txt`. Lecture IX, pp. 85–86 (gest.txt lines 3602–3685) is THE "Spec(Z)-shtuka" passage. Lecture XIII (lines 4930–5104) covers realizations, the Habiro ring, the Gestalt `Mon` of ultrametrized monoids, and Conjectures 13.3 and 13.7.
- **Chojecki, "Arithmetic shtukas with moving legs and arithmetic descent"** (ulam.ai, 26 Sep 2026)
  `ulam_shtukas.pdf` / `ulam.txt`. This is the most concrete public model and is very Lean-shaped. Its style suggests it may be AI-assisted, so treat it as a secondary source.
- Scholze, "What does Spec Z look like?", YOBO Bonn, Sep 2023 (MPIM archive 4956): Mazur's 3-manifold picture, Deninger's R-flow with orbits of length log p, and shtukas over Spec Z.
- Scholze, *Berkovich motives*, arXiv:2412.03382. Aoki, *Berkovich 2-motives and normed ring stacks*, arXiv:2603.01877. Anschütz–Bosco–Le Bras–Rodríguez Camargo–Scholze, *Analytic de Rham stacks of FF curves*, arXiv:2510.15196. Garoufalidis–Scholze–Wheeler–Zagier, *The Habiro ring of a number field*, arXiv:2412.04241.
- Alpöge's X post is mirrored verbatim at alphaxiv.org/abs/2612.abc-vojta-announced-results. It contains nothing beyond the quotes in the brief and gives no definition.

## 1. What Scholze actually wrote (Lecture IX, verbatim content)
- The dream (cf. [Sch18], ICM): for every S there should be a geometric object "S × Spec(Z)" extending the Scholze–Weinstein "S × Spa Z_p" (the Fargues–Fontaine curve).
- **Following Deninger: an R_{≥1}-action whose value at p ∈ R_{≥1} is the Frobenius lift φ_p.** At p the space becomes the mapping torus ("S × Spa Z_p" × R_{>0}) / (φ_p × p^{-1})^Z, and similar mapping tori arise in analytic syntomification.
- **"A Spec(Z)-shtuka should then be a vector bundle on 'S × Spec(Z)' suitably equivariant with respect to the R_{≥1}-action, possibly with some zeroes/poles."** Expectation: "the universal cohomology theory for algebraic varieties takes values in Spec(Z)-shtukas."
- His candidate is the Gestalt [M(Z)]_Berk. By Aoki's Thm 9.12 it is the moduli of ring-Gestalten R with
  - a **multiplicative norm N : R → R_{≥0} satisfying the triangle inequality**, with N^{-1}(0) = 0 and the unit disk N^{-1}([0,1]) cohomologically trivial;
  - surjective Kummer maps x ↦ x^p and Artin–Schreier maps x ↦ x − x^p, for every p.
- **The R_{≥1}-action is rescaling of the norm** (N ↦ N^t). On [M(F_p)] the Frobenius F : R → R is an isomorphism that rescales N by p, so the flow is periodic with period p, i.e. log p. Quote: "This still does not realize the dream of shtukas over Spec(Z), but it does seem like a step forward."
- Lecture XIII:
  - Conjecture 13.3: [M_arc(Z)]_mot has a 1-affine, 0-proper cover. Known realizations: Betti (archimedean, solved), analytic de Rham, Hyodo–Kato (FF curve), and **Habiro** (analytic Habiro ring H_an, with H_an/p ≠ 0, related to F_p((q−1))). Remark 13.5 says the descent datum must yield a "linear-algebraic description of global Galois representations".
  - **Mon**: ultrametrized multiplicative monoids with roots of unity Q/Z → M, satisfying **d(x^n, y^n) = ∏_{i<n} d(x, ζ_n^i y)**, d(1, ζ_n) = 1 when n is not a prime power, and p invertible where d(1, ζ_p) < 1. Conjecture 13.7 says the map [M_arc(Z^cycl)_na]_mot → Mon is surjective. The proof idea uses "Frobenius is both multiplication by a power of p and the identity".

**Reading of Alpöge's "Scholze and collaborators were there first":** the matching notion is an R_{≥1}-equivariant object, with the flow equal to φ_p at p and realized as norm rescaling, over a normed or ultrametric base. The collaborators are Stefanich, Aoki, Dauser, Anschütz, Le Bras and Rodríguez Camargo. It is NOT condensed AnSpec(Z) prismatization per se.

## 2. Chojecki's concrete model (Sep 2026)
- **Moving-leg principle (Prop 2.7):** if a divisible monoid like R_{≥1} preserves a divisor D, then any equivariant bundle has order 0 along D, because every homomorphism R_{≥1} → Z vanishes. So legs cannot sit on a fixed invariant divisor; they have to move with the flow.
- **Clock curve:** X_k = Spec k[Q^λ : λ ≥ 0][Y] with θ_t(Q^λ) = Q^{tλ}. The legs are Y = Q^a. For k = F_p, θ_p = id × Frob_S, so it restricts to a Drinfeld shtuka.
- **Coefficient ring A:** convergent real-exponent Novikov series Σ a_x T^x with a_x ∈ Z.
  - The flow is ψ_t(T^x) = T^{tx}. Each ψ_p is a Frobenius lift, with ψ_p f ≡ f^p (mod p), so these are commuting Frobenius lifts ⇒ **a Borger λ-ring**.
  - **A^{ψ_n} = Z.** A/p is a perfect field with value group R and residue field F_p, and the p-adic completion of A is W(A/p). So each (R_p, (p)) is a perfect prism.
- **Arithmetic Frobenius module (Def 5.2):** a finite free A-module E with isomorphisms F_p : ψ_p^* E[1/p] ≅ E[1/p] for all p, satisfying the commutation F_p ∘ ψ_p^* F_q = F_q ∘ ψ_q^* F_p.
  - The relative position μ_p(E) plays the role of the leg type at p.
  - Size classes: finite support, bounded, Hodge-finite (μ_p eventually constant).
- **Rank one (Thm 5.9):** classified by F_p = ε_p p^{m_p}.
- **Arakelov–Tate class group ≅ Z ⊕ R (Prop 5.11):**
  - The Z-part is the Tate index κ, which is the same at every prime. It cannot be folded into a degree because Σ κ log p diverges.
  - The R-part is the **Arakelov degree** Σ δ_p log p + a_∞, via the product formula.
- **Thm B(4):** if the F_p extend to a full R_{≥1}-cocycle over a fixed localization, then all leg types vanish. So no Tate twist extends to the full flow.
- Over Hahn fields Q((T^R)), Frobenius eigenvalues exist and satisfy Mazur's inequality: Weil-type integrality without RH.

## 3. Adjacent literature to bring in
- **Borger:** F_1 = λ-rings = commuting ψ_p. Z[T^{R≥0}] and Z[T^{Q≥0}] with ψ_n(T^x) = T^{nx} are the textbook λ-rings. This matches remark.pdf fn 5, "fighting for F_1 à la Borger".
- **Buium:** p-derivations δ_p x = (φ(x) − x^p)/p, which are nonzero on Z (δ_p p = 1 − p^{p−1}) but work only one prime at a time. This is the D(1) = 0 workaround that the flow is meant to globalize.
- **Bost:**
  - slope inequality μ_max(E) ≤ μ_max(F) + h(φ) for an injective evaluation map; this is the Arakelov replacement for a vanishing or multiplicity estimate.
  - **θ-invariants** h^0_θ(E) = log Σ_{v∈E} e^{−π|v|²}. Poisson summation gives Riemann–Roch. This is the "classical H^0 shadow" of a Hermitian bundle on Spec Z-bar, and it links to the θ / Poincaré-bundle / Fourier-analytic machinery in remark.pdf.
- **Connes–Consani:** Riemann–Roch for Spec Z over S (2023), the arithmetic/scaling site with its R_+^* "Frobenius" action, and Weil positivity at the archimedean place. Compare remark.pdf "W(1_S) ≥ 0", which is a Weil-functional sign.
- Item 2 of remark.pdf: D^p ≡ 0 on a CM curve for p inert. That is p-curvature / Hasse-invariant nilpotence at supersingular primes, i.e. a "char-p derivation behaviour" at infinitely many p at once. This is exactly the role an R_{≥1}-flow generator would play.

## 4. Possibility A vs B
**A — full condensed/analytic-stack or Gestalt AbsoluteShtuka in Lean: very unlikely.**
- Mathlib has Condensed/LightCondensed, some solid-module material, WittVector (p-typical), HahnSeries, AddMonoidAlgebra, NumberField.InfinitePlace, HeightOneSpectrum, adeles, ZLattice/Minkowski, and Height (logHeight₁).
- Mathlib has none of: analytic rings, (∞,2)-categories, Gestalten, six-functor formalisms, prismatization, or the FF curve.
- Even Scholze says his own construction "does not realize the dream". It is implausible that Claude rebuilt it and proved abc and ERH through it.
- The released statements import only Mathlib and phrase everything with Mathlib heights, HeightOneSpectrum and discr.

**B — a Mathlib-native shadow: strongly favoured.** "Plausible candidate notion" means it is not proved equivalent to anything of Scholze's, and "everything was ready once found" means it plugs straight into existing number theory. The minimal data that matches all the clues:
1. a lattice / finite free module over 𝓞_K, or over a λ-ring like A;
2. **Frobenius data at every finite place simultaneously** (F_p for all p, commuting), i.e. a discretized R_{≥1}-flow;
3. **archimedean norms/metrics** (Scholze's norm N; Bost's Hermitian metrics), so that the Arakelov degree satisfies the product formula;
4. **legs = finite set of places where F_p fails to be an isomorphism**, with bounded type μ_p, so each leg contributes log p ONCE. This is the rad(abc) mechanism, while degree/height counts multiplicity.
5. Possibly the flow generator (Euler derivation T d/dT = d/dt ψ_t at t = 1, or q d/dq on the Habiro side) as the "multiplicity" operator for Stepanov. In this model the constants are Z (A^ψ = Z) and the multiplicity lives in the T/q-direction, exactly as t does over F_q(t).

## 5. Lean skeletons (Mathlib-compatible)
```lean
import Mathlib
open NumberField IsDedekindDomain

-- (B1) Arakelov–Frobenius form over a number field K
structure AbsoluteShtuka (K : Type) [Field K] [NumberField K] where
  E : Type
  [acg : AddCommGroup E] [mod : Module (𝓞 K) E]
  [free : Module.Free (𝓞 K) E] [fin : Module.Finite (𝓞 K) E]
  /-- archimedean metrics (Scholze's norm N / Bost's Hermitian data) -/
  norm : InfinitePlace K → E → ℝ
  /-- Frobenius at every finite place: a lattice modification / relative position -/
  frobPos : HeightOneSpectrum (𝓞 K) → (Fin (Module.finrank (𝓞 K) E) → ℤ)
  /-- legs: finitely many places where Frobenius is not an iso -/
  legs : Set (HeightOneSpectrum (𝓞 K))
  legs_finite : legs.Finite
  frob_iso_off_legs : ∀ v ∉ legs, frobPos v = 0
  /-- bounded leg type ("Hodge-finite"): what makes rad, not multiplicity, appear -/
  leg_bound : ∃ h : ℕ, ∀ v i, |frobPos v i| ≤ h

-- (B2) Chojecki/Borger form: λ-ring coefficients with a real flow
-- A := convergent subring of HahnSeries ℝ ℤ (or AddMonoidAlgebra ℤ NNReal),
-- ψ t := HahnSeries.embDomain (x ↦ t • x)
structure ArithFrobModule (A : Type) [CommRing A] (ψ : ℕ → A →+* A) where
  r : ℕ
  F : ∀ p : Nat.Primes, Matrix (Fin r) (Fin r) (Localization.Away (p : A))
  F_unit : ∀ p, IsUnit (F p)
  F_comm : ∀ p q, F p * (ψ p).mapMatrix' (F q) = F q * (ψ q).mapMatrix' (F p) -- schematic
```

## 6. Open questions to send to the architects
- **architect-dioph:** the flow fixes Z, since A^{ψ_n} = Z. So how does an integer x feed in?
  - Most plausibly by tilting at every p simultaneously: A/p is perfect with value group R, and the p-adic completion is W(A/p).
  - Or through an object attached to x, e.g. the Kummer/Legendre/Frey family or the Kummer torsor of (x, 1−x), with legs at the primes dividing x(1−x).
  - Then deg ≤ slope · Σ_{legs} log p + disc would be exactly SlopeTwo. Moving legs are forced to be counted once each, by the divisible-flow lemma (Hom(R_{≥1}, Z) = 0).
- **architect-zeta:** a Weil-positivity / Connes–Consani-style sign plus Mazur-inequality Frobenius eigenvalues over Hahn fields suggests
  - ERH = "Frobenius-flow eigenvalues are unitary", proved via a Stepanov-type multiplicity in the flow direction;
  - Artin holomorphy = integrality of the flow's characteristic series.

  The Davenport–Heilbronn guardrail holds automatically: the object requires a multiplicative norm and Frobenius at every prime, so it carries an Euler product by construction.


## 7. Round 2: bridge from grh-lean to Scholze (read from code in grh-lean/grh/src/New)

**Correction to §4.** grh-lean contains `Lib/PadicComparison/*`: toric towers, crystalline and Hodge–Tate comparison, almost descent, all formalized from scratch and citing Scholze 2013 and Bhatt–Morrow–Scholze. So Claude does build heavy local p-adic Hodge theory when it needs it. "Mathlib lacks it" is therefore NOT decisive against A. What still is decisive: no (∞,2)-categories, no Gestalten, and Scholze himself says the dream is unrealized.

| grh-lean object | Scholze / literature counterpart |
|---|---|
| `IsRealFiltration F` (ℝ-indexed multiplicative decreasing filtration) | a norm: F_t = {N ≤ e^{-t}}. Rescaling N ↦ N^s is reindexing F_t ↦ F_{t/s}, i.e. the R_{≥1}-flow |
| `adicFiltration w`, w² = p | p-adic norm at half-integral resolution |
| `gaussFiltration F c` (weights c on variables) | Gauss norm / Bost's evaluation filtration |
| `FrobeniusCycle`: ι_s : W → R for s ∈ ℤ/N, with ι_{s+1} ≡ ι_s^P (mod p) and #residue field = P^N = q | a closed flow orbit of length log q (Deninger). On [M(F_p)] the flow is periodic and Frobenius rescales the norm by p |
| `defectWeight`: weight ±P^{(s−i) mod N}/(q−1) at letter s | flow-rescaled norm along the orbit. 1/(q−1) = Σ_{k≥1} q^{-k} is the averaging that makes the weights invariant under the mapping torus (φ × q^{-1})^Z. The leg at letter i is transported by Frobenius: **moving legs** (Chojecki, Prop 2.7) |
| `TwistedLattice`: maps Θ_ξ into inner-product spaces, local lattices at each ι∣l, integrality = ∩ over twists allowed at l, Z(ξ) = det Θ_ξ*Θ_ξ | Hermitian vector bundle on Spec Z̄ modified prime-by-prime (a lattice with legs). `covolume_add_index_nonneg` is a Bost-type slope inequality |
| `HeightLe`: one global H at ∞, own y_ι at each prime ("each prime may use its own twist"; cites Gaudron, adelic bundles) | Chojecki's Arakelov–Tate group (κ, δ_p, a_∞) with the product formula. This is the adelic version of "value of the flow at p is φ_p" |
| `FrobeniusCongruence.lean`: θ(π_p z)/θ(z)^{q_p} ≡ 1 (mod π_p) for ALL non-split p on a CM curve; q_p·g − g∘π_p ∈ π_p𝒪[[y]] for g = −log θ | **a global family of commuting Frobenius lifts** z ↦ π_p z (Lubin–Tate / CM) = an 𝒪_K-λ-structure in Borger's sense. g is a Buium δ-character. This is Borger's F₁ (remark fn 5) already present in GRH v1, but tied to ONE fixed CM curve |

**Reading:** GRH v1 already had every ingredient of Scholze's shtuka, in local form: a norm/filtration, a Frobenius orbit carrying flow-rescaled weights and moving legs, an adelic lattice in which each prime picks its own twist, and global Frobenius lifts. But the global Frobenius lifts came from a fixed CM curve, and the higher-rank multiplicity came from theta-lift chains. The natural "right definition" (B) bundles these into one object over Z: a TwistedLattice/HeightLe-type adelic Hermitian lattice whose twists are indexed by the flow/Frobenius (ξ ∈ p^ℕ, or R_{≥1}), with integrality measured by IsRealFiltration norms rescaled by the flow. That removes the need for a CM curve and for the U(X_j) chain.

## 8. How an arbitrary x ∈ F∖{0,1} can enter (the Mon / Kummer route)
- Scholze's Mon has axiom (iii): P¹(M) = M ⊔_{M^×} M is proper, so 0, 1, ∞ are canonical points of any metrized monoid with zero. A point x ∈ F∖{0,1} is a point of P¹(M) minus those three. Its local distances
  - d_v(x, 0) = |x|_v,
  - d_v(x, 1) = |x−1|_v,
  - d_v(x, ∞)

  are exactly the local terms of h(x). The places where any of them is < 1 are the primes dividing abc: these are the **legs**.
- The flow acts on the monoid by power maps ψ_n(x) = x^n. These are honest endomorphisms of G_m, and on Z[M] they are Borger's Adams operations, with ψ_p f ≡ f^p (mod p) at every p simultaneously. **This is the D(1) = 0 bypass:** there is no derivation on Z at all. Multiplicity is measured by distances to 0 and 1 under power maps.
- The archimedean blowup |x^p| = |x|^p is **not a loss** in this picture. The time-p flow is an isometry (R, N) → (R, N^p), and h(x^p) = p·h(x) rescales every place by the same factor, so the product formula is preserved. Any surplus must come from the Fermat/Kummer congruences at all primes at once. Their exact form is Scholze's axiom (v):
  d(x^n, 1) = ∏_{i<n} d(x, ζ_n^i), with d(1, ζ_p) < 1 only on the p-adic locus, and d(1, ζ_n) = 1 when n is not a prime power.
  The prime-power case is the Iwasawa/cyclotomic tower (remark item 11: "pigeonhole on F_{q^n}/F_q"). Compare Chojecki §9 ("p-th power map on principal units").
- **Warning, from Scholze's own Lecture XIII:**
  - monoid motives are mixed Tate, and "Frobenius = p^k = identity" kills all maps between distinct Tate twists. So G_m / Mon alone CANNOT see abc: it is toric, and the additive relation x + (1−x) = 1 is invisible to it.
  - The additive input is exactly Conjecture 13.7: metrized monoid stacks acquire a compatible addition, i.e. Mon is covered by normed rings.
  - So abc lives precisely in the gap Mon ↔ normed ring. Concretely, the additive defect of the Frobenius lift on the line x + y = 1 is the Witt carry (x^p + (1−x)^p − 1)/p, which equals q_p(x) + q_p(1−x) in Fermat quotients (Mirimanoff). It vanishes at x = 0 and x = 1, i.e. at the legs.
- **Habiro:** H = lim Z[q]/(q;q)_n and H_an inverts all 1−q^n. Specializing q = x needs control of (x;x)_n = ∏(1−x^i), which is the same cyclotomic bookkeeping as axiom (v). This route is plausible, but I found no evidence it is the one taken.
- **Non-CM x vs the CM payback:** in this picture the CM curve of GRH v1 is replaced by G_m, the canonical λ-scheme whose Frobenius lifts exist at ALL primes (not only inert ones). If so, architect-dioph's density-½ "η" from CM inert primes would come out as η → 0 for G_m. But the payback then has to be extracted from the additive Witt carry above, not from p-curvature. This is a testable alternative for the backtest.
