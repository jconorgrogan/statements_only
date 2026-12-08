module

public import Mathlib
public import Zetacheck.Statements.AbcInequalityRationals
public import Zetacheck.Statements.AbcInequalityRelative
public import Zetacheck.Statements.ExtendedRiemannHypothesis
public import Zetacheck.Statements.DedekindConjecture
public import Zetacheck.Statements.ArtinHolomorphy

/-!
# Rational Effective-Modification Absolute Shtuka

This rational reconstruction works over `Spec ℤ` with generic fiber over `ℚ`. An
`AbsoluteShtuka n` couples its rank-`n` integral lattice, positive Gram matrix, twists
and prime-supported Frobenius modifications to a ring of sections with iterative jets.
The comparisons below use the subgroup index at each leg and the actual evaluated jets.

The module also proves Stepanov root-counting, the positive-real rescaling action on real
filtrations, Gram slope doubling by twice the logarithm of the index, and the finite-dimensional
character exponent inequalities in the Artin-to-Dedekind argument. The released analytic and
Diophantine statements enter only through explicitly hypothesized bridges.
-/

@[expose] public section

open NumberField IsDedekindDomain Polynomial

namespace AlpogeRecon

/-! ## Coefficient ring: Borger λ-structure + absolute Hasse–Schmidt multiplicity -/

/-- Borger-style λ-structure: commuting Frobenius lifts `ψ n` with `ψ p a ≡ a^p (mod p)`
at every prime `p` simultaneously (F₁-descent datum). -/
structure FrobeniusLifts (A : Type) [CommRing A] where
  ψ : ℕ → A →+* A
  ψ_one : ψ 1 = RingHom.id A
  ψ_mul : ∀ m n, ψ (m * n) = (ψ m).comp (ψ n)
  frob_lift : ∀ p : ℕ, p.Prime → ∀ a : A, ψ p a - a ^ p ∈ Ideal.span {(p : A)}

/-- Absolute Hasse–Schmidt system (divided derivatives in the flow direction).
`frob_const`: Frobenius images are constants to order `< p` mod `p`, for every `p` at once
(Stepanov's `D(g^q) = 0`; remark.pdf item 2, `D^p ≡ 0` at inert primes). `D` acts on `A ⊋ ℤ`,
so `D(1) = 0` on `ℤ` is no obstruction. -/
structure HasseSchmidt (A : Type) [CommRing A] (F : FrobeniusLifts A) where
  D : ℕ → A →+ A
  D_zero : ∀ a, D 0 a = a
  leibniz : ∀ n a b, D n (a * b) = ∑ i ∈ Finset.range (n + 1), D i a * D (n - i) b
  frob_const : ∀ p : ℕ, p.Prime → ∀ j, 0 < j → j < p → ∀ a : A,
    D j (F.ψ p a) ∈ Ideal.span {(p : A)}
  /-- divided-power iteration `D_i D_j = C(i+j, i) D_{i+j}`. -/
  D_iter : ∀ i j a, D i (D j a) = (Nat.choose (i + j) i) • D (i + j) a
  D_nonstationary : ∃ a : A, D 1 a ≠ 0

/-- `d` clears the order-`j` jet on the integral subring `A₀`. -/
def Clears {A : Type} [CommRing A] (A₀ : Subring A) (D : ℕ → A →+ A) (j d : ℕ) : Prop :=
  0 < d ∧ ∀ a ∈ A₀, (d : A) * D j a ∈ A₀

open Classical in
/-- The DERIVED jet denominator: the least `d` clearing the order-`j` jet on `A₀`. -/
noncomputable def derivedDen {A : Type} [CommRing A] (A₀ : Subring A) (D : ℕ → A →+ A)
    (h : ∀ j, ∃ d, Clears A₀ D j d) (j : ℕ) : ℕ :=
  Nat.find (h j)

theorem derivedDen_clears {A : Type} [CommRing A] (A₀ : Subring A) (D : ℕ → A →+ A)
    (h : ∀ j, ∃ d, Clears A₀ D j d) (j : ℕ) : Clears A₀ D j (derivedDen A₀ D h j) := by
  classical
  unfold derivedDen
  convert Nat.find_spec (h j)

theorem derivedDen_pos {A : Type} [CommRing A] (A₀ : Subring A) (D : ℕ → A →+ A)
    (h : ∀ j, ∃ d, Clears A₀ D j d) (j : ℕ) : 0 < derivedDen A₀ D h j :=
  (derivedDen_clears A₀ D h j).1

theorem derivedDen_min {A : Type} [CommRing A] (A₀ : Subring A) (D : ℕ → A →+ A)
    (h : ∀ j, ∃ d, Clears A₀ D j d) (j d : ℕ) (hd : Clears A₀ D j d) :
    derivedDen A₀ D h j ≤ d := by
  classical
  unfold derivedDen
  convert Nat.find_min' (h j) hd

/-! ## The rational integral lattice and its sections -/

open Matrix

/-- Pullback of the rational Gram form by an evaluation matrix. -/
def gramMetric {n : ℕ} (G T : Matrix (Fin n) (Fin n) ℚ) (e f : Fin n → ℚ) : ℚ :=
  (T *ᵥ e) ⬝ᵥ (G *ᵥ (T *ᵥ f))

open ComplexOrder in
/-- A rank-positive rational effective modification with integral section jets. -/
structure AbsoluteShtuka (n : ℕ) where
  rank_pos : 0 < n
  G : Matrix (Fin n) (Fin n) ℚ
  G_posDef : (G.map (Rat.castHom ℂ)).PosDef
  Twist : Type
  [twistOne : One Twist]
  allowed : ℕ → Set Twist
  one_mem_allowed : ∀ p, (1 : Twist) ∈ allowed p
  /-- evaluation (lift) matrix of each twist on `ℚ^n`; the trivial twist is the identity. -/
  eval : Twist → Matrix (Fin n) (Fin n) ℚ
  eval_one : eval 1 = 1
  eval_det_ne_zero : ∀ ξ, (eval ξ).det ≠ 0
  /-- integral linearisation of Frobenius at `p` on the lattice `ℤ^n`. -/
  frobLin : ℕ → Matrix (Fin n) (Fin n) ℤ
  frob_p_power : ∀ p, p.Prime → ∃ k : ℕ, (frobLin p).det.natAbs = p ^ k
  /-- legs are DERIVED: exactly the primes where the Frobenius image has index `≠ 1`. -/
  legs : Finset ℕ
  legs_prime : ∀ p ∈ legs, p.Prime
  mem_legs_iff : ∀ p, p.Prime →
    (p ∈ legs ↔ (LinearMap.range (frobLin p).mulVecLin).toAddSubgroup.index ≠ 1)
  /-- local carrying: the Frobenius image is integral under every twist allowed at `p`. -/
  frob_carries : ∀ p, p.Prime → ∀ ξ ∈ allowed p, ∀ i j,
    padicNorm p ((eval ξ * (frobLin p).map (Int.castRingHom ℚ)) i j) ≤ 1
  Aux : Type
  [auxRing : CommRing Aux]
  lifts : FrobeniusLifts Aux
  hs : HasseSchmidt Aux lifts
  η : ℝ
  η_nonneg : 0 ≤ η
  η_lt_one : η < 1
  /-- integral subring of the coefficient ring, containing the lattice expansions. -/
  A₀ : Subring Aux
  clears_exists : ∀ j, ∃ d, Clears A₀ hs.D j d
  /-- growth bound on the DERIVED denominator `derivedDen A₀ hs.D clears_exists`. -/
  den_bound : ∃ C : ℝ, 0 < C ∧ ∀ j,
    (derivedDen A₀ hs.D clears_exists j : ℝ) ≤ C ^ (j + 1) * (j.factorial : ℝ) ^ η
  /-- archimedean size on the disc of radius `r` (ℓ¹-Gauss norm in the model). -/
  size : ℝ → Aux → ℝ
  size_nonneg : ∀ r a, 0 ≤ r → 0 ≤ size r a
  size_zero : ∀ r, 0 ≤ r → size r 0 = 0
  size_one_eq : ∀ r, 0 ≤ r → size r 1 = 1
  size_add : ∀ r a b, 0 ≤ r → size r (a + b) ≤ size r a + size r b
  size_zsmul : ∀ r (m : ℤ) a, 0 ≤ r → size r (m • a) = |(m : ℝ)| * size r a
  cauchy : ∀ j a r r', 0 < r → r < r' → size r (hs.D j a) * (r' - r) ^ j ≤ size r' a
  expansion : (Fin n → ℤ) →+ Aux
  expansion_injective : Function.Injective expansion
  expansion_mem : ∀ e, expansion e ∈ A₀
  herm_le_size : ∀ r (e : Fin n → ℤ), 0 < r →
    (gramMetric G (eval 1) (fun i => e i) (fun i => e i) : ℂ).re ≤ size r (expansion e) ^ 2
  expansion_frob_off_legs : ∀ p, p.Prime → p ∉ legs → ∀ e,
    expansion (frobLin p *ᵥ e) = lifts.ψ p (expansion e)
  jetEval : A₀ →+* ℤ
  jetEval_le_size : ∀ a (ha : a ∈ A₀) r, 0 ≤ r → |(jetEval ⟨a, ha⟩ : ℝ)| ≤ size r a
  jetEval_mod_p : ∀ (p : ℕ) b (hb : b ∈ A₀), b ∈ Ideal.span {(p : Aux)} →
    (p : ℤ) ∣ jetEval ⟨b, hb⟩

attribute [instance] AbsoluteShtuka.twistOne AbsoluteShtuka.auxRing

/-! ## Stepanov's count (proved; adapted from grh-lean `RootLemma.lean`) -/

open IsLocalRing Function in
/-- Stepanov's count. `W` local with `q` residue classes, `ι : W → R`. If `Φ ≠ 0` vanishes to
order `E` at `ι x` for every `x ∈ W`, then `E * q ≤ deg Φ`. -/
theorem stepanov_count {R W : Type} [CommRing R] [CommRing W] [IsLocalRing W] (ι : W →+* R)
    {Φ : R[X]} (E : ℕ) (hΦ : Φ ≠ 0) (h_zero : ∀ x : W, X ^ E ∣ taylor (ι x) Φ) :
    E * Nat.card (ResidueField W) ≤ Φ.natDegree := by
  cases fintypeOrInfinite (ResidueField W) with
  | inr _ => simp
  | inl _ =>
  have : Nontrivial R := Nontrivial.of_polynomial_ne hΦ
  let a (x : ResidueField W) : R := ι (surjInv residue_surjective x)
  have h_unit (x y : ResidueField W) (hxy : x ≠ y) : IsUnit (a x - a y) := by
    rw [← map_sub]
    exact .map ι (by simpa [sub_eq_zero, ← residue_ne_zero_iff_isUnit, surjInv_eq] using hxy)
  have h_dvd : ∏ x : ResidueField W, (X - C (a x)) ^ E ∣ Φ := Fintype.prod_dvd_of_coprime
    (fun x y hxy ↦ (isCoprime_X_sub_C_of_isUnit_sub (h_unit x y hxy)).pow)
    fun x ↦ X_sub_C_pow_dvd_iff.2 (h_zero _)
  have h_monic : (∏ x : ResidueField W, (X - C (a x))).Monic := monic_prod_X_sub_C a _
  by_contra! h_lt
  exact (h_monic.pow E).not_dvd_of_natDegree_lt hΦ (by simpa [h_monic.natDegree_pow] using h_lt)
    (by rwa [← Finset.prod_pow])

/-! ## Product-formula slope inequality (proved)

The arithmetic heart of every Bost / Laurent interpolation-determinant argument: a NONZERO
integer `Δ` (the interpolation determinant) satisfies `∏_p p^{v_p(Δ)} = |Δ|`, so the finite
(leg / jet) divisibility it carries is bounded by its archimedean size. With a Hadamard-type
bound this reads: `log(finite gain) ≤ log n! + n·log(δ·x)` (denominator tax `δ`). Surplus
(Astra 6.2) means the left side must be forced to exceed the right, contradiction ⇒ `Δ = 0`. -/

/-- Liouville / product formula for a nonzero integer. -/
theorem product_formula_slope {N : ℤ} (hN : N ≠ 0) {d : ℕ} (hd : (d : ℤ) ∣ N) :
    (d : ℤ) ≤ |N| :=
  Int.le_of_dvd (abs_pos.mpr hN) ((dvd_abs _ _).mpr hd)

/-- Interpolation-determinant slope inequality: finite divisibility of a nonzero integer
determinant ≤ Hadamard-type archimedean bound. -/
theorem det_slope_inequality {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (hA : A.det ≠ 0) {d : ℕ} (hd : (d : ℤ) ∣ A.det) {x : ℤ} (hx : ∀ i j, |A i j| ≤ x) :
    (d : ℤ) ≤ (Fintype.card n).factorial • x ^ Fintype.card n := by
  have h1 := product_formula_slope hA hd
  have h2 := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := x) (fun i j => by
    simpa using hx i j)
  simp only [AbsoluteValue.abs_apply] at h2
  exact h1.trans h2

/-- Logarithmic (Arakelov) form with legs: if `∏_{p ∈ S} p^{e p}` divides a nonzero integer
determinant whose entries are bounded by `δ * x` (`δ` = denominator tax), then
`∑_{p∈S} e_p log p ≤ log n! + n log (δ x)`. -/
theorem det_slope_inequality_log {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (hA : A.det ≠ 0) (S : Finset ℕ) (e : ℕ → ℕ) (hS : ∀ p ∈ S, 0 < p)
    (hd : ((∏ p ∈ S, p ^ e p : ℕ) : ℤ) ∣ A.det) {δ x : ℤ} (hx : ∀ i j, |A i j| ≤ δ * x) :
    ∑ p ∈ S, (e p : ℝ) * Real.log p ≤
      Real.log (Fintype.card n).factorial + Fintype.card n * Real.log ((δ * x : ℤ) : ℝ) := by
  have h := det_slope_inequality A hA hd hx
  have hpos : (0 : ℝ) < ((∏ p ∈ S, p ^ e p : ℕ) : ℝ) := by
    have : 0 < (∏ p ∈ S, p ^ e p : ℕ) :=
      Finset.prod_pos fun p hp => pow_pos (hS p hp) _
    exact_mod_cast this
  have hR : ((∏ p ∈ S, p ^ e p : ℕ) : ℝ) ≤
      ((Fintype.card n).factorial : ℝ) * ((δ * x : ℤ) : ℝ) ^ Fintype.card n := by
    have := h
    rw [nsmul_eq_mul] at this
    exact_mod_cast this
  have hlog := Real.log_le_log hpos hR
  have hfac : (0 : ℝ) < ((Fintype.card n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hrhs_pos : 0 < ((Fintype.card n).factorial : ℝ) * ((δ * x : ℤ) : ℝ) ^ Fintype.card n :=
    lt_of_lt_of_le hpos hR
  have hpow_pos : 0 < ((δ * x : ℤ) : ℝ) ^ Fintype.card n := by
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos hfac.le hc
    linarith
  rw [Real.log_mul hfac.ne' hpow_pos.ne', Real.log_pow] at hlog
  have hprod : Real.log ((∏ p ∈ S, p ^ e p : ℕ) : ℝ) = ∑ p ∈ S, (e p : ℝ) * Real.log p := by
    push_cast
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
    · intro p hp
      exact pow_ne_zero _ (by exact_mod_cast (hS p hp).ne')
  rw [hprod] at hlog
  exact hlog

/-! ### Real filtrations, the `ℝ_{>0}` norm-rescaling flow, twisted product formula
(`IsRealFiltration`, `adicFiltration`, `gaussFiltration` adapted from grh-lean `RootLemma.lean`). -/

/-- A decreasing multiplicative `ℝ`-filtration (= a norm `F_t = {N ≤ e^{-t}}`). -/
class IsRealFiltration {R : Type} [CommRing R] (F : ℝ → AddSubgroup R) extends
    SetLike.GradedMonoid F where
  antitone : Antitone F

/-- The `w`-adic filtration: `w^{⌈t⌉₊} ∣ x`. -/
def adicFiltration {R : Type} [CommRing R] (w : R) (t : ℝ) : AddSubgroup R where
  carrier := {x : R | w ^ ⌈t⌉₊ ∣ x}
  add_mem' := Dvd.dvd.add
  zero_mem' := by simp
  neg_mem' := by simp

instance instAdicRealFiltration {R : Type} [CommRing R] (w : R) : IsRealFiltration (adicFiltration w) where
  one_mem := by simp [adicFiltration]
  mul_mem s t x y hx hy :=
    calc w ^ ⌈s + t⌉₊ ∣ w ^ (⌈s⌉₊ + ⌈t⌉₊) := pow_dvd_pow w (Nat.ceil_add_le s t)
      _ ∣ x * y := by simpa [pow_add] using mul_dvd_mul hx hy
  antitone s t hst x hx := (pow_dvd_pow w (Nat.ceil_mono hst)).trans hx

/-- Gauss filtration on polynomials with weighted variables (Bost evaluation filtration). -/
def gaussFiltration {σ R : Type} [CommRing R] (F : ℝ → AddSubgroup R) (c : σ → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ R) where
  carrier := {f | ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - Finsupp.weight c α)}
  add_mem' hf hg α := by simpa using add_mem (hf α) (hg α)
  zero_mem' := by simp
  neg_mem' := by simp

/-- Scholze's `ℝ_{>0}` flow on norms, `N ↦ N^s`, i.e. `F_t ↦ F_{t/s}`. -/
noncomputable def flowRescale {R : Type} [CommRing R] (F : ℝ → AddSubgroup R) (s : ℝ) : ℝ → AddSubgroup R :=
  fun t => F (t / s)

theorem flowRescale_isRealFiltration {R : Type} [CommRing R] (F : ℝ → AddSubgroup R)
    [hF : IsRealFiltration F] {s : ℝ} (hs : 0 < s) : IsRealFiltration (flowRescale F s) where
  one_mem := by simpa [flowRescale] using hF.one_mem
  mul_mem a b x y hx hy := by
    have := SetLike.mul_mem_graded (A := F) hx hy
    simpa [flowRescale, add_div] using this
  antitone a b hab := hF.antitone (div_le_div_of_nonneg_right hab hs.le)

/-- The flow is a monoid action: `flow_{s'} ∘ flow_s = flow_{s' s}`, `flow_1 = id`. -/
theorem flowRescale_comp {R : Type} [CommRing R] (F : ℝ → AddSubgroup R) (s s' : ℝ) :
    flowRescale (flowRescale F s) s' = flowRescale F (s' * s) := by
  funext t
  simp [flowRescale, div_div]

theorem flowRescale_one {R : Type} [CommRing R] (F : ℝ → AddSubgroup R) :
    flowRescale F 1 = F := by
  funext t
  simp [flowRescale]

/-- `log ∏ p^{e_p} = ∑ e_p log p`. -/
theorem log_prod_nat (S : Finset ℕ) (e : ℕ → ℕ) (hS : ∀ p ∈ S, 0 < p) :
    Real.log ((∏ p ∈ S, p ^ e p : ℕ) : ℝ) = ∑ p ∈ S, (e p : ℝ) * Real.log p := by
  push_cast
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_pow]
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (hS p hp).ne')

/-- **Twisted product-formula comparison** (abstract form of grh-lean
`TwistedLattice.covolume_add_index_nonneg`). `G` is a nonzero integer Gram/interpolation
determinant; `c + bvol` bounds its archimedean log-size (covolume bound `c` plus the height
`bvol` of the twist volume ratio); the legs contribute index `∏ p^{e_p} ∣ G`. Then
`0 ≤ c + bvol − ∑ e_p log p`. -/
theorem twisted_product_formula_comparison {G : ℤ} (hG : G ≠ 0) (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : ∀ p ∈ S, 0 < p) (hidx : ((∏ p ∈ S, p ^ e p : ℕ) : ℤ) ∣ G) {c bvol : ℝ}
    (harch : Real.log |(G : ℝ)| ≤ c + bvol) :
    0 ≤ c + bvol - ∑ p ∈ S, (e p : ℝ) * Real.log p := by
  have h := product_formula_slope hG hidx
  have hpos : (0 : ℝ) < ((∏ p ∈ S, p ^ e p : ℕ) : ℝ) := by
    have : 0 < (∏ p ∈ S, p ^ e p : ℕ) := Finset.prod_pos fun p hp => pow_pos (hS p hp) _
    exact_mod_cast this
  have hle : ((∏ p ∈ S, p ^ e p : ℕ) : ℝ) ≤ |(G : ℝ)| := by
    have : (((∏ p ∈ S, p ^ e p : ℕ) : ℤ) : ℝ) ≤ ((|G| : ℤ) : ℝ) := by exact_mod_cast h
    simpa [Int.cast_abs] using this
  have hlog := Real.log_le_log hpos hle
  rw [log_prod_nat S e hS] at hlog
  linarith

/-- The vanishing step: a NEGATIVE budget (e.g. a negative volume-ratio height `bvol`) forces
the determinant to vanish. This is how a `b_volume < 0` from prime-adapted twists, against a
bounded leg index, yields the main inequality. -/
theorem eq_zero_of_negative_budget {G : ℤ} (S : Finset ℕ) (e : ℕ → ℕ) (hS : ∀ p ∈ S, 0 < p)
    (hidx : ((∏ p ∈ S, p ^ e p : ℕ) : ℤ) ∣ G) {c bvol : ℝ}
    (harch : Real.log |(G : ℝ)| ≤ c + bvol)
    (hneg : c + bvol < ∑ p ∈ S, (e p : ℝ) * Real.log p) : G = 0 := by
  by_contra hG
  have := twisted_product_formula_comparison hG S e hS hidx harch
  linarith

/-! ## Polynomial Frobenius, divided derivatives and Gauss size -/

/-- Fermat at a maximal ideal with finite residue field: `x ≡ x^{N𝔭} (mod 𝔭)`. -/
theorem sub_pow_card_mem {R : Type*} [CommRing R] (I : Ideal R) [hI : I.IsMaximal]
    [Finite (R ⧸ I)] (x : R) : x - x ^ Nat.card (R ⧸ I) ∈ I := by
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  let : Fintype (R ⧸ I) := Fintype.ofFinite _
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Nat.card_eq_fintype_card,
    FiniteField.pow_card, sub_self]

theorem natCast_dvd_of_map_zmod {p : ℕ} [Fact p.Prime] (f : ℤ[X])
    (h : f.map (Int.castRingHom (ZMod p)) = 0) : (p : ℤ[X]) ∣ f := by
  rw [← map_natCast C p, C_dvd_iff_dvd_coeff]
  intro i
  have := congrArg (fun g => g.coeff i) h
  simp only [coeff_map, coeff_zero, eq_intCast] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this

/-- `ψ_p P ≡ P^p (mod p)` on `ℤ[X]`, for every prime `p` simultaneously. -/
theorem poly_frob_lift (p : ℕ) (hp : p.Prime) (a : ℤ[X]) :
    expand ℤ p a - a ^ p ∈ Ideal.span {(p : ℤ[X])} := by
  have := Fact.mk hp
  rw [Ideal.mem_span_singleton]
  apply natCast_dvd_of_map_zmod
  rw [Polynomial.map_sub, Polynomial.map_pow, map_expand, ZMod.expand_card, sub_self]

/-- `p ∣ C(N, j)` when `p ∣ N` and `0 < j < p`. -/
theorem prime_dvd_choose_of_dvd {p N j : ℕ} (hp : p.Prime) (hN : p ∣ N) (hj0 : 0 < j)
    (hjp : j < p) : p ∣ N.choose j := by
  rcases N with _ | M
  · simp [Nat.choose_eq_zero_of_lt hj0]
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h : (M + 1) * M.choose i = (M + 1).choose (i + 1) * (i + 1) := by
      exact Nat.add_one_mul_choose_eq M i
    have hdiv : p ∣ (M + 1).choose (i + 1) * (i + 1) := by
      rw [← h]; exact Dvd.dvd.mul_right hN _
    rcases (Nat.Prime.dvd_mul hp).mp hdiv with h1 | h1
    · exact h1
    · exact absurd (Nat.le_of_dvd (Nat.succ_pos i) h1) (by omega)

/-- **Stepanov's engine on `ℤ[X]`**: `D_j(ψ_p P) ≡ 0 (mod p)` for `0 < j < p`, all `p`. -/
theorem poly_frob_const (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : 0 < j) (hjp : j < p)
    (a : ℤ[X]) : hasseDeriv j (expand ℤ p a) ∈ Ideal.span {(p : ℤ[X])} := by
  rw [Ideal.mem_span_singleton, ← map_natCast C p, C_dvd_iff_dvd_coeff]
  intro n
  rw [hasseDeriv_coeff, coeff_expand hp.pos]
  split_ifs with h
  · apply Dvd.dvd.mul_right
    exact_mod_cast prime_dvd_choose_of_dvd hp h hj hjp
  · simp

/-- Borger λ-structure on `ℤ[X]`: `ψ_n(X) = X^n`. -/
noncomputable def polyLifts : FrobeniusLifts ℤ[X] where
  ψ := fun n => (expand ℤ n).toRingHom
  ψ_one := RingHom.ext fun f => by simp
  ψ_mul := fun m n => RingHom.ext fun f => by simp [expand_mul]
  frob_lift := fun p hp a => poly_frob_lift p hp a

/-- Genuine Hasse–Schmidt system: the Hasse derivatives. -/
noncomputable def polyHS : HasseSchmidt ℤ[X] polyLifts where
  D := fun j => (hasseDeriv j).toAddMonoidHom
  D_zero := fun a => by simp [hasseDeriv_zero]
  leibniz := by
    intro n a b
    simp only [LinearMap.toAddMonoidHom_coe, hasseDeriv_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij => hasseDeriv ij.1 a * hasseDeriv ij.2 b) n
  frob_const := fun p hp j hj hjp a => poly_frob_const p hp j hj hjp a
  D_nonstationary := ⟨X, by simp [hasseDeriv_one]⟩
  D_iter := by
    intro i j a
    have := LinearMap.congr_fun (hasseDeriv_comp (R := ℤ) i j) a
    simpa [LinearMap.smul_apply] using this

/-- nonzero jet test: `D₁ X = 1`. -/
theorem polyHS_D_one_X : polyHS.D 1 X = 1 := by
  simp [polyHS, hasseDeriv_one]

/-- `ℓ¹` Gauss size on the disc of radius `r`. -/
noncomputable def polySize (r : ℝ) (P : ℤ[X]) : ℝ :=
  ∑ m ∈ Finset.range (P.natDegree + 1), |(P.coeff m : ℝ)| * r ^ m

theorem polySize_eq (r : ℝ) (P : ℤ[X]) (K : ℕ) (hK : P.natDegree < K) :
    polySize r P = ∑ m ∈ Finset.range K, |(P.coeff m : ℝ)| * r ^ m := by
  unfold polySize
  apply Finset.sum_subset
  · intro m hm
    simp only [Finset.mem_range] at hm ⊢
    omega
  · intro m hm hm'
    simp only [Finset.mem_range] at hm hm'
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem binom_term_le {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (n j : ℕ) :
    ((n + j).choose j : ℝ) * r ^ n * d ^ j ≤ (r + d) ^ (n + j) := by
  rw [add_pow]
  have hmem : n ∈ Finset.range (n + j + 1) := Finset.mem_range.mpr (by omega)
  have := Finset.single_le_sum
    (f := fun k => r ^ k * d ^ (n + j - k) * ((n + j).choose k : ℝ))
    (fun k _ => mul_nonneg (mul_nonneg (pow_nonneg hr _) (pow_nonneg hd _)) (Nat.cast_nonneg _))
    hmem
  simp only [Nat.add_sub_cancel_left] at this
  calc ((n + j).choose j : ℝ) * r ^ n * d ^ j
      = r ^ n * d ^ j * ((n + j).choose n : ℝ) := by rw [Nat.choose_symm_add]; ring
    _ ≤ _ := this

/-- Two-radius Cauchy estimate for Hasse derivatives on `ℤ[X]`. -/
theorem polySize_cauchy (j : ℕ) (P : ℤ[X]) {r r' : ℝ} (hr : 0 < r) (hrr : r < r') :
    polySize r (hasseDeriv j P) * (r' - r) ^ j ≤ polySize r' P := by
  have hd : 0 ≤ r' - r := by linarith
  have hdeg := natDegree_hasseDeriv_le P j
  rw [polySize_eq r (hasseDeriv j P) (P.natDegree + 1) (by omega),
    polySize_eq r' P (j + (P.natDegree + 1)) (by omega), Finset.sum_mul,
    Finset.sum_range_add (fun m => |(P.coeff m : ℝ)| * r' ^ m) j (P.natDegree + 1)]
  have hnonneg : 0 ≤ ∑ m ∈ Finset.range j, |(P.coeff m : ℝ)| * r' ^ m :=
    Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _)
  have key : ∀ n ∈ Finset.range (P.natDegree + 1),
      |((hasseDeriv j P).coeff n : ℝ)| * r ^ n * (r' - r) ^ j ≤
        |(P.coeff (j + n) : ℝ)| * r' ^ (j + n) := by
    intro n _
    have hb := binom_term_le hr.le hd n j
    have hr' : r + (r' - r) = r' := by ring
    rw [hr'] at hb
    rw [hasseDeriv_coeff]
    push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + j).choose j : ℝ)),
      add_comm j n]
    have ha := abs_nonneg ((P.coeff (n + j) : ℤ) : ℝ)
    nlinarith [mul_le_mul_of_nonneg_left hb ha]
  linarith [Finset.sum_le_sum key]

/-! ## Character exponents in the Artin-to-Dedekind argument

For a finite-dimensional representation, subgroup inclusion gives the quotient exponent
inequality. The dimension formula for the sum and intersection of fixed spaces gives the
compositum exponent inequality.
-/

section Characters

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

def fixedBy (ρ : Representation k G V) (H : Subgroup G) : Submodule k V where
  carrier := {v | ∀ h ∈ H, ρ h v = v}
  add_mem' := by
    intro a b ha hb h hh
    simp [map_add, ha h hh, hb h hh]
  zero_mem' := by
    intro h _
    simp
  smul_mem' := by
    intro c a ha h hh
    simp [ha h hh]

def stab (ρ : Representation k G V) (v : V) : Subgroup G where
  carrier := {g | ρ g v = v}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, mul_apply_eq_comp, hb, ha]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    have h1 : ρ a⁻¹ (ρ a v) = v := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [ha] at h1
    exact h1

theorem mem_fixedBy_iff (ρ : Representation k G V) (H : Subgroup G) (v : V) :
    v ∈ fixedBy ρ H ↔ H ≤ stab ρ v :=
  ⟨fun h g hg => h g hg, fun h _ hg => h hg⟩

theorem fixedBy_sup (ρ : Representation k G V) (H₁ H₂ : Subgroup G) :
    fixedBy ρ (H₁ ⊔ H₂) = fixedBy ρ H₁ ⊓ fixedBy ρ H₂ := by
  ext v
  simp only [Submodule.mem_inf, mem_fixedBy_iff, sup_le_iff]

theorem fixedBy_antitone (ρ : Representation k G V) {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    fixedBy ρ H₂ ≤ fixedBy ρ H₁ :=
  fun _ hv g hg => hv g (h hg)

variable [FiniteDimensional k V]

theorem quotient_exponent_nonneg (ρ : Representation k G V) {HK Hk : Subgroup G}
    (h : HK ≤ Hk) :
    Module.finrank k (fixedBy ρ Hk) ≤ Module.finrank k (fixedBy ρ HK) :=
  Submodule.finrank_mono (fixedBy_antitone ρ h)

theorem compositum_exponent_nonneg (ρ : Representation k G V) (HK HM : Subgroup G) :
    Module.finrank k (fixedBy ρ HK) + Module.finrank k (fixedBy ρ HM) ≤
      Module.finrank k (fixedBy ρ (HK ⊓ HM)) + Module.finrank k (fixedBy ρ (HK ⊔ HM)) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (fixedBy ρ HK) (fixedBy ρ HM)
  have hle : fixedBy ρ HK ⊔ fixedBy ρ HM ≤ fixedBy ρ (HK ⊓ HM) :=
    sup_le (fixedBy_antitone ρ inf_le_left) (fixedBy_antitone ρ inf_le_right)
  have h2 := Submodule.finrank_mono hle
  rw [fixedBy_sup]
  omega

end Characters

/-! ## Gram cost `2·δ` and regression tests (proved)
`gram_change_log` / `quotient_gram_slope` are Astra 6.2's checked prototypes (cold referee §5):
the Hermitian Gram determinant of a sublattice of index `N.index` changes by exactly
`2 · log N.index` — the source of the `2` in SlopeTwo. -/

section Gram

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem gram_change_log (M G : Matrix n n ℂ)
    (hm : M.det ≠ 0) (hg : G.det ≠ 0) :
    Real.log ‖(M.conjTranspose * G * M).det‖ - Real.log ‖G.det‖ =
      2 * Real.log ‖M.det‖ := by
  simp only [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star]
  rw [Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hm)
      (norm_ne_zero_iff.mpr hg)) (norm_ne_zero_iff.mpr hm),
    Real.log_mul (norm_ne_zero_iff.mpr hm) (norm_ne_zero_iff.mpr hg)]
  ring

theorem quotient_gram_slope {E : Type*} [AddCommGroup E]
    (b : Module.Basis n ℤ E) (N : AddSubgroup E)
    (c : Module.Basis n ℤ N) (G : Matrix n n ℂ) (hg : G.det ≠ 0)
    (hi : N.index ≠ 0) :
    let M := (b.toMatrix (fun i => (c i : E))).map (Int.castRingHom ℂ)
    Real.log ‖M.det‖ = Real.log (N.index : ℝ) ∧
      Real.log ‖(M.conjTranspose * G * M).det‖ - Real.log ‖G.det‖ =
        2 * Real.log (N.index : ℝ) := by
  dsimp only
  let A := b.toMatrix (fun i => (c i : E))
  let M := A.map (Int.castRingHom ℂ)
  have hidx : N.index = A.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det b N c, Module.Basis.det_apply]
  have hd : M.det = (A.det : ℂ) := ((Int.castRingHom ℂ).map_det A).symm
  have hn : ‖M.det‖ = (N.index : ℝ) := by
    rw [hd, hidx]
    simp
  have hM : M.det ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact_mod_cast hi)
  exact ⟨congrArg Real.log hn, (gram_change_log M G hM hg).trans (by rw [hn])⟩

end Gram

open ComplexOrder in
/-- Regression: the doubled-off-diagonal pairing `((1,4),(4,4))` (det `-12`) is NOT positive
definite, so it cannot be certified by a `PosDef` Gram field. -/
theorem negGram_not_posDef : ¬ (!![(1 : ℂ), 4; 4, 4]).PosDef := by
  intro h
  have := h.det_pos
  rw [Matrix.det_fin_two_of, Complex.lt_def] at this
  norm_num at this

/-- Regression: multiplication by `p` on `ℤ` has image index exactly `p` (≠ 1 for `p` prime),
so a leg is DETECTED by the modification itself. -/
theorem mulPrime_index (p : ℕ) :
    (LinearMap.range ((p : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ)).toAddSubgroup.index = p := by
  have h : (LinearMap.range ((p : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ)).toAddSubgroup =
      AddSubgroup.zmultiples (p : ℤ) := by
    ext x
    simp [AddSubgroup.mem_zmultiples_iff, eq_comm, mul_comm]
  rw [h, Int.index_zmultiples]
  simp

theorem mulPrime_index_ne_one {p : ℕ} (hp : p.Prime) :
    (LinearMap.range ((p : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ)).toAddSubgroup.index ≠ 1 := by
  rw [mulPrime_index]
  exact hp.one_lt.ne'

/-- Regression subring for the derived denominator: `{f ∈ ℤ[X] : f(0) ≡ f(1) mod 2}`. -/
noncomputable def integralOrder : Subring ℤ[X] :=
  (eval₂RingHom (Int.castRingHom (ZMod 2)) 0).eqLocus (eval₂RingHom (Int.castRingHom (ZMod 2)) 1)

theorem two_mul_mem_integralOrder (b : ℤ[X]) : (2 : ℤ[X]) * b ∈ integralOrder := by
  rw [integralOrder, RingHom.mem_eqLocus, map_mul, map_mul, map_ofNat, map_ofNat]
  have : (2 : ZMod 2) = 0 := rfl
  rw [this, zero_mul, zero_mul]

theorem cubic_mem_integralOrder : (X ^ 3 - X : ℤ[X]) ∈ integralOrder := by
  rw [integralOrder, RingHom.mem_eqLocus]
  simp

theorem cubic_jet_not_mem : hasseDeriv 1 (X ^ 3 - X : ℤ[X]) ∉ integralOrder := by
  rw [integralOrder, RingHom.mem_eqLocus, hasseDeriv_one]
  simp
  decide

theorem integralOrder_clears : ∀ j, ∃ d, Clears integralOrder polyHS.D j d :=
  fun _ => ⟨2, two_pos, fun a _ => by exact_mod_cast two_mul_mem_integralOrder _⟩

/-- **Regression `den 1 = 2`**: on `integralOrder` the derived denominator of `D₁` is `2`
(on `⊤` it is `1`), so a hard-coded denominator is detected. -/
theorem integralOrder_den_one :
    derivedDen integralOrder polyHS.D integralOrder_clears 1 = 2 := by
  apply le_antisymm
  · exact derivedDen_min _ _ _ 1 2 ⟨two_pos, fun a _ => by
      exact_mod_cast two_mul_mem_integralOrder _⟩
  · have hpos := derivedDen_pos integralOrder polyHS.D integralOrder_clears 1
    have hcl := derivedDen_clears integralOrder polyHS.D integralOrder_clears 1
    by_contra hlt
    push Not at hlt
    have h1 : derivedDen integralOrder polyHS.D integralOrder_clears 1 = 1 := by omega
    rw [h1] at hcl
    have := hcl.2 _ cubic_mem_integralOrder
    simp only [Nat.cast_one, one_mul] at this
    exact cubic_jet_not_mem this

/-! ## Local carrying and the subgroup index -/

open ComplexOrder

/-- `p`-integral rationals as a subring. -/
def pIntegral (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {q | padicNorm p q ≤ 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, padicNorm.mul] at *
    nlinarith [padicNorm.nonneg (p := p) a, padicNorm.nonneg (p := p) b]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact (padicNorm.nonarchimedean (p := p)).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simpa [padicNorm.neg] using ha

/-- A `p`-integral matrix has `p`-integral determinant. -/
theorem padicNorm_det_le_one {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    (M : Matrix n n ℚ) (hM : ∀ i j, padicNorm p (M i j) ≤ 1) : padicNorm p M.det ≤ 1 := by
  let M' : Matrix n n (pIntegral p) := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hmap : (pIntegral p).subtype.mapMatrix M' = M := by
    ext i j; rfl
  have h := RingHom.map_det (pIntegral p).subtype M'
  rw [hmap] at h
  rw [← h]
  exact (M'.det).2

namespace AbsoluteShtuka

variable {n : ℕ} (S : AbsoluteShtuka n)

noncomputable def legIndex (p : ℕ) : ℕ :=
  (LinearMap.range (S.frobLin p).mulVecLin).toAddSubgroup.index

def metric := gramMetric S.G (S.eval 1)

def herm (e f : Fin n → ℤ) : ℂ := (S.metric (fun i => e i) (fun i => f i) : ℚ)

noncomputable def den := derivedDen S.A₀ S.hs.D S.clears_exists

theorem den_clears (j : ℕ) : Clears S.A₀ S.hs.D j (S.den j) :=
  derivedDen_clears _ _ S.clears_exists j

theorem den_pos (j : ℕ) : 0 < S.den j := (S.den_clears j).1

theorem den_min (j d : ℕ) (hd : Clears S.A₀ S.hs.D j d) : S.den j ≤ d :=
  derivedDen_min _ _ S.clears_exists j d hd

/-- Derived twist volume `det(Θ_ξᵀ G Θ_ξ)`. -/
def vol (ξ : S.Twist) : ℚ := ((S.eval ξ).transpose * S.G * S.eval ξ).det

theorem vol_eq (ξ : S.Twist) : S.vol ξ = S.G.det * (S.eval ξ).det ^ 2 := by
  simp only [vol, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem vol_one : S.vol 1 = S.G.det := by
  simp [vol, S.eval_one]

theorem G_det_ne_zero : S.G.det ≠ 0 := by
  intro h0
  have h := S.G_posDef.det_pos
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero] at h
  exact lt_irrefl _ h

theorem vol_ratio (ξ : S.Twist) : S.vol 1 / S.vol ξ = ((S.eval ξ).det ^ 2)⁻¹ := by
  rw [vol_one, vol_eq]
  have h1 := S.G_det_ne_zero
  have h2 := pow_ne_zero 2 (S.eval_det_ne_zero ξ)
  field_simp

theorem mem_legs_iff_legIndex (p : ℕ) (hp : p.Prime) : p ∈ S.legs ↔ S.legIndex p ≠ 1 :=
  S.mem_legs_iff p hp

/-- **Local single-shtuka carrying bound** (derived from `S` alone): for every twist allowed
at `p`, `|det Θ_ξ|_p · |legIndex p|_p ≤ 1`. -/
theorem local_carrying (p : ℕ) (hp : p.Prime) (ξ : S.Twist) (hξ : ξ ∈ S.allowed p) :
    padicNorm p (S.eval ξ).det * padicNorm p ((S.frobLin p).det : ℚ) ≤ 1 := by
  have := Fact.mk hp
  have h := padicNorm_det_le_one p _ (S.frob_carries p hp ξ hξ)
  rw [Matrix.det_mul, padicNorm.mul] at h
  have hd : ((S.frobLin p).map (Int.castRingHom ℚ)).det = ((S.frobLin p).det : ℚ) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp
  rwa [hd] at h

/-- Volume-ratio form: `|det F_p|_p^2 ≤ |vol 1 / vol ξ|_p` for every twist allowed at `p`. -/
theorem local_vol_ratio (p : ℕ) (hp : p.Prime) (ξ : S.Twist) (hξ : ξ ∈ S.allowed p) :
    padicNorm p ((S.frobLin p).det : ℚ) ^ 2 ≤ padicNorm p (S.vol 1 / S.vol ξ) := by
  have := Fact.mk hp
  have h := S.local_carrying p hp ξ hξ
  have hne := S.eval_det_ne_zero ξ
  have hpos : 0 < padicNorm p (S.eval ξ).det :=
    lt_of_le_of_ne (padicNorm.nonneg _) (fun h0 => hne (padicNorm.zero_of_padicNorm_eq_zero h0.symm))
  have hb := padicNorm.nonneg (p := p) ((S.frobLin p).det : ℚ)
  have hab : 0 ≤ padicNorm p (S.eval ξ).det * padicNorm p ((S.frobLin p).det : ℚ) :=
    mul_nonneg hpos.le hb
  rw [vol_ratio, inv_eq_one_div, padicNorm.div, padicNorm.one, sq ((S.eval ξ).det),
    padicNorm.mul, le_div_iff₀ (mul_pos hpos hpos)]
  nlinarith [h, hab]

theorem frob_det_ne_zero (p : ℕ) (hp : p.Prime) : (S.frobLin p).det ≠ 0 := by
  obtain ⟨k, hk⟩ := S.frob_p_power p hp
  intro h
  exact (pow_ne_zero k hp.ne_zero) (by simpa [h] using hk.symm)

/-- Transport the coordinate basis through the injective modification to a basis of its range. -/
theorem range_index_eq {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) :
    (LinearMap.range M.mulVecLin).toAddSubgroup.index = M.det.natAbs := by
  let b := Pi.basisFun ℤ (Fin n)
  let c := b.map (LinearEquiv.ofInjective M.mulVecLin (mulVec_injective_of_det_ne_zero hM))
  rw [AddSubgroup.index_eq_natAbs_det b _ c, Module.Basis.det_apply]
  congr 2
  ext i j
  change (M *ᵥ (Pi.basisFun ℤ (Fin n) j)) i = M i j
  simp [Pi.basisFun_apply]

theorem legIndex_eq_natAbs_det (p : ℕ) (hp : p.Prime) :
    S.legIndex p = (S.frobLin p).det.natAbs := range_index_eq (S.frob_det_ne_zero p hp)

theorem legIndex_pos (p : ℕ) (hp : p.Prime) : 0 < S.legIndex p := by
  rw [S.legIndex_eq_natAbs_det p hp]
  exact Int.natAbs_pos.mpr (S.frob_det_ne_zero p hp)

theorem padicNorm_natAbs (p : ℕ) (z : ℤ) : padicNorm p (z.natAbs : ℚ) = padicNorm p z := by
  cases z with
  | ofNat n => rfl
  | negSucc n => simpa only [Int.natAbs_negSucc, Int.cast_negSucc, Nat.cast_add_one] using
      (padicNorm.neg (p := p) ((n : ℚ) + 1)).symm

theorem padicNorm_pow (p : ℕ) [Fact p.Prime] (a : ℚ) (k : ℕ) :
    padicNorm p (a ^ k) = padicNorm p a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

theorem padicNorm_frob_det (p : ℕ) (hp : p.Prime) :
    padicNorm p ((S.frobLin p).det : ℚ) = (S.legIndex p : ℚ)⁻¹ := by
  let := Fact.mk hp
  obtain ⟨k, hk⟩ := S.frob_p_power p hp
  rw [← padicNorm_natAbs, S.legIndex_eq_natAbs_det p hp, hk, Nat.cast_pow, padicNorm_pow,
    padicNorm.padicNorm_p hp.one_lt, inv_pow]

theorem gram_posDef :
    (Matrix.of fun i j => S.herm (Pi.single i 1) (Pi.single j 1)).PosDef := by
  convert S.G_posDef using 1
  ext i j
  have hc (k : Fin n) : (fun l => (((Pi.single k 1 : Fin n → ℤ) l : ℤ) : ℚ)) = Pi.single k 1 := by
    ext l
    simp [Pi.single_apply]
  simp only [Matrix.of_apply, herm, metric, gramMetric, S.eval_one, one_mulVec]
  simp only [hc, single_dotProduct, one_mul, mulVec_single_one, col_apply, Matrix.map_apply,
    Rat.coe_castHom]

theorem herm_pos_def (e : Fin n → ℤ) (he : e ≠ 0) : 0 < (S.herm e e).re := by
  have hn : (fun i => (e i : ℂ)) ≠ 0 := by
    intro h
    apply he
    ext i
    have hi : (e i : ℂ) = 0 := congrFun h i
    exact_mod_cast hi
  have h := S.G_posDef.dotProduct_mulVec_pos hn
  have h' := (Complex.lt_def.mp h).1
  simp only [herm, metric, gramMetric, S.eval_one, one_mulVec]
  simpa [dotProduct, mulVec, Complex.ratCast_re,
    Complex.add_re, Complex.mul_re, Pi.star_apply] using h'

/-- Linearity gives the Fermat congruence at every prime, including all primes off the legs. -/
theorem frob_fermat (p : ℕ) (hp : p.Prime) (x : ℤ) (e : Fin n → ℤ) (i : Fin n) :
    (p : ℤ) ∣ (S.frobLin p *ᵥ (x • e) - (x ^ p) • (S.frobLin p *ᵥ e)) i := by
  let := Fact.mk hp
  have hx : (p : ℤ) ∣ x - x ^ p := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp)
  rw [mulVec_smul]
  simpa [← sub_mul] using hx.mul_right ((S.frobLin p *ᵥ e) i)

/-- Linear and Gram costs of this very Frobenius image, measured against its subgroup index. -/
theorem frob_gram_slope (p : ℕ) (hp : p.Prime) :
    let M := (S.frobLin p).map (Int.castRingHom ℂ)
    let G := S.G.map (Rat.castHom ℂ)
    Real.log ‖M.det‖ = Real.log (S.legIndex p : ℝ) ∧
      Real.log ‖(M.conjTranspose * G * M).det‖ - Real.log ‖G.det‖ =
        2 * Real.log (S.legIndex p : ℝ) := by
  dsimp only
  have hm : ((S.frobLin p).map (Int.castRingHom ℂ)).det = ((S.frobLin p).det : ℂ) :=
    ((Int.castRingHom ℂ).map_det _).symm
  have hn : ‖((S.frobLin p).map (Int.castRingHom ℂ)).det‖ = (S.legIndex p : ℝ) := by
    rw [hm, S.legIndex_eq_natAbs_det p hp]
    simp
  refine ⟨congrArg Real.log hn, ?_⟩
  rw [gram_change_log _ _ (by rw [hm]; exact_mod_cast S.frob_det_ne_zero p hp)
    S.G_posDef.det_pos.ne', hn]

/-- Off the support the modification is an integral lattice automorphism. -/
theorem frob_isUnit_off_legs (p : ℕ) (hp : p.Prime) (hoff : p ∉ S.legs) :
    IsUnit (S.frobLin p) := by
  rw [isUnit_iff_isUnit_det, Int.isUnit_iff_natAbs_eq, ← S.legIndex_eq_natAbs_det p hp]
  simpa using mt (S.mem_legs_iff_legIndex p hp).mpr hoff

def expandedSection (e : Fin n → ℤ) : S.A₀ := ⟨S.expansion e, S.expansion_mem e⟩

theorem expandedSection_injective : Function.Injective S.expandedSection :=
  fun _ _ he => S.expansion_injective (congrArg Subtype.val he)

/-! ## Evaluated section jets -/

/-- Each row clears its own derivative before evaluation in the integral subring. -/
noncomputable def jetMatrix {m : ℕ} (sec : Fin m → S.A₀) (ord : Fin m → ℕ) :
    Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i k =>
  S.jetEval ⟨(S.den (ord i) : S.Aux) * S.hs.D (ord i) (sec k).1,
    (derivedDen_clears _ _ S.clears_exists (ord i)).2 _ (sec k).2⟩

theorem jetMatrix_entry_le {m : ℕ} (sec : Fin m → S.A₀) (ord : Fin m → ℕ)
    (i k : Fin m) {r r' : ℝ} (hr : 0 < r) (hrr : r < r') :
    |(S.jetMatrix sec ord i k : ℝ)| * (r' - r) ^ ord i ≤
      (S.den (ord i) : ℝ) * S.size r' (sec k).1 := by
  let j := ord i
  let a := (sec k).1
  have hmem := (derivedDen_clears _ _ S.clears_exists j).2 a (sec k).2
  have h := S.jetEval_le_size _ hmem r hr.le
  change |(S.jetMatrix sec ord i k : ℝ)| ≤ S.size r ((S.den j : S.Aux) * S.hs.D j a) at h
  have he : (S.den j : S.Aux) * S.hs.D j a = (S.den j : ℤ) • S.hs.D j a := by
    simp [zsmul_eq_mul]
  rw [he, S.size_zsmul _ _ _ hr.le, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (S.den j) : (0 : ℝ) ≤ _)] at h
  calc
    _ ≤ ((S.den j : ℝ) * S.size r (S.hs.D j a)) * (r' - r) ^ j :=
      mul_le_mul_of_nonneg_right h (pow_nonneg (sub_nonneg.mpr hrr.le) j)
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact S.cauchy j a r r' hr hrr

/-- A single growth constant bounds every evaluated jet at every pair of positive radii. -/
theorem jetMatrix_entry_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (sec : Fin m → S.A₀) (ord : Fin m → ℕ)
      (i k : Fin m) {r r' : ℝ}, 0 < r → r < r' →
        |(S.jetMatrix sec ord i k : ℝ)| * (r' - r) ^ ord i ≤
          C ^ (ord i + 1) * ((ord i).factorial : ℝ) ^ S.η * S.size r' (sec k).1 := by
  obtain ⟨C, hC, hden⟩ := S.den_bound
  refine ⟨C, hC, fun {_} sec ord i k {_ _} hr hrr => ?_⟩
  exact (S.jetMatrix_entry_le sec ord i k hr hrr).trans
    (mul_le_mul_of_nonneg_right (hden _) (S.size_nonneg _ _ (hr.trans hrr).le))

theorem jetMatrix_dvd_det_of_frob {m : ℕ} (sec : Fin m → S.A₀) (ord : Fin m → ℕ)
    (p : ℕ) (hp : p.Prime) (i₀ : Fin m) (hi : 0 < ord i₀) (hip : ord i₀ < p)
    (hsec : ∀ k, ∃ u, (sec k).1 = S.lifts.ψ p u) : (p : ℤ) ∣ (S.jetMatrix sec ord).det := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (Int.castRingHom (ZMod p)) _ = 0
  rw [RingHom.map_det]
  apply det_eq_zero_of_row_eq_zero i₀
  intro k
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  apply S.jetEval_mod_p
  apply Ideal.mul_mem_left
  obtain ⟨u, hu⟩ := hsec k
  rw [hu]
  exact S.hs.frob_const p hp _ hi hip u

/-- For lattice-expanded sections every prime above a positive row order outside the
finite leg set divides the determinant. Choosing such a prime larger than its absolute
value forces the determinant to vanish. The nonzero comparison in `polyFlow_jet_slope_two`
uses an auxiliary section in the integral order. -/
theorem jetMatrix_dvd_det_off_legs {m : ℕ} (e : Fin m → Fin n → ℤ) (ord : Fin m → ℕ)
    (p : ℕ) (hp : p.Prime) (hoff : p ∉ S.legs) (i : Fin m) (hi : 0 < ord i) (hip : ord i < p) :
    (p : ℤ) ∣ (S.jetMatrix (fun k => S.expandedSection (e k)) ord).det := by
  apply S.jetMatrix_dvd_det_of_frob _ _ p hp i hi hip
  intro k
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.mpr (S.frob_isUnit_off_legs p hp hoff) (e k)
  exact ⟨S.expansion v, hv ▸ S.expansion_frob_off_legs p hp hoff v⟩

end AbsoluteShtuka

/-- The logarithmic cost of distinct Frobenius primes is bounded by the Cauchy
envelope of the supplied sections. Each prime may use a different positive-order row. -/
theorem shtuka_jet_slope_comparison {n m : ℕ} (S : AbsoluteShtuka n)
    (sec : Fin m → S.A₀) (ord : Fin m → ℕ)
    (hdet : (S.jetMatrix sec ord).det ≠ 0) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hrow : ∀ p ∈ P, ∃ i, 0 < ord i ∧ ord i < p)
    (hsec : ∀ p ∈ P, ∀ k, ∃ u, (sec k).1 = S.lifts.ψ p u)
    {r r' : ℝ} (hr : 0 < r) (hrr : r < r') :
    ∑ p ∈ P, Real.log p ≤ Real.log (m.factorial : ℝ) +
      m * Real.log (∑ i, ∑ k, (S.den (ord i) : ℝ) * S.size r' (sec k).1 / (r' - r) ^ ord i) := by
  let A := S.jetMatrix sec ord
  let B (i k : Fin m) := (S.den (ord i) : ℝ) * S.size r' (sec k).1 / (r' - r) ^ ord i
  have hB (i k) : 0 ≤ B i k := by
    dsimp [B]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (S.size_nonneg _ _ (hr.trans hrr).le))
      (pow_nonneg (sub_nonneg.mpr hrr.le) _)
  have hentry (i k) : |(A i k : ℝ)| ≤ ∑ i, ∑ k, B i k :=
    ((le_div_iff₀ (pow_pos (sub_pos.mpr hrr) _)).2 (S.jetMatrix_entry_le sec ord i k hr hrr)).trans
      ((Finset.single_le_sum (fun k _ => hB i k) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun k _ => hB i k) (Finset.mem_univ i)))
  have hd : (∏ p ∈ P, p) ∣ A.det.natAbs := by
    apply Finset.prod_primes_dvd
    · exact fun p hp => (hP p hp).prime
    · intro p hp
      obtain ⟨i, hi, hip⟩ := hrow p hp
      exact_mod_cast Int.natAbs_dvd_natAbs.mpr
        (S.jetMatrix_dvd_det_of_frob sec ord p (hP p hp) i hi hip (hsec p hp))
  have hZ : ((∏ p ∈ P, p : ℕ) : ℤ) ∣ A.det :=
    Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  have h₁ : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ |(A.det : ℝ)| := by
    exact_mod_cast product_formula_slope hdet hZ
  have h₂ := Matrix.det_le (abv := AbsoluteValue.abs) (A := A.map (Int.castRingHom ℝ))
    (x := ∑ i, ∑ k, B i k) (fun i k => hentry i k)
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h₂
  have hle : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ (m.factorial : ℝ) * (∑ i, ∑ k, B i k) ^ m :=
    h₁.trans (by simpa [nsmul_eq_mul] using h₂)
  have hpos : (0 : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hn := (hpos.trans_le hle).ne'
  have hl := Real.log_le_log hpos hle
  rw [Real.log_mul (by positivity) (right_ne_zero_of_mul hn), Real.log_pow] at hl
  have heq : Real.log ((∏ p ∈ P, p : ℕ) : ℝ) = ∑ p ∈ P, Real.log p := by
    simpa using log_prod_nat P (fun _ => 1) (fun p hp => (hP p hp).pos)
  rwa [heq] at hl

/-! ## The rational product formula and twist heights -/

/-- A single rational multiplier bounds the selected volume ratios at all places. -/
def RatHeightLe (b : ℝ) (y : ℕ → ℚ) : Prop :=
  ∃ (H : ℚ) (α : ℝ) (h : ℕ → ℝ), H ≠ 0 ∧ |(H : ℝ)| ≤ Real.exp α ∧
    (∀ p, 0 ≤ h p) ∧ (∀ p, p.Prime → (padicNorm p (H * y p) : ℝ) ≤ (p : ℝ) ^ (h p)) ∧
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → α + ∑ p ∈ P, h p * Real.log p ≤ b

theorem log_nat_factorization {a : ℕ} (ha : a ≠ 0) (P : Finset ℕ) (hP : a.primeFactors ⊆ P) :
    Real.log a = ∑ p ∈ P, (a.factorization p : ℝ) * Real.log p := by
  calc
    Real.log a = Real.log ((∏ p ∈ a.primeFactors, p ^ a.factorization p : ℕ) : ℝ) :=
      congrArg (fun x : ℕ => Real.log x) (Nat.prod_primeFactors_pow_factorization ha)
    _ = _ := (log_prod_nat _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)).trans
      (Finset.sum_subset hP (by
        intro p _ hp
        have hz : a.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        simp [hz]))

/-- Logarithmic rational product formula on any finite prime set containing the support. -/
theorem rational_product_formula {H : ℚ} (hH : H ≠ 0) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hnum : H.num.natAbs.primeFactors ⊆ P)
    (hden : H.den.primeFactors ⊆ P) :
    Real.log |(H : ℝ)| + ∑ p ∈ P, Real.log (padicNorm p H : ℝ) = 0 := by
  have hn : H.num.natAbs ≠ 0 := by simpa using hH
  have harch : |(H : ℝ)| = (H.num.natAbs : ℝ) / (H.den : ℝ) := by
    rw [Rat.cast_def, abs_div]
    simp
  rw [harch, Real.log_div (by exact_mod_cast hn) (by exact_mod_cast H.den_ne_zero),
    log_nat_factorization hn P hnum, log_nat_factorization H.den_ne_zero P hden]
  have hl (p) (hp : p ∈ P) : Real.log (padicNorm p H : ℝ) =
      (H.den.factorization p : ℝ) * Real.log p - (H.num.natAbs.factorization p : ℝ) * Real.log p := by
    rw [padicNorm.eq_zpow_of_ne_zero hH, Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow,
      padicValRat, padicValInt, Nat.factorization_def _ (hP p hp), Nat.factorization_def _ (hP p hp)]
    simp only [Int.cast_neg, Int.cast_sub, Int.cast_natCast]
    ring
  rw [Finset.sum_congr rfl hl, Finset.sum_sub_distrib]
  ring

theorem shtuka_twist_slope_comparison {n : ℕ} (S : AbsoluteShtuka n)
    (θ : ℕ → S.Twist) (hθ : ∀ p, p.Prime → θ p ∈ S.allowed p)
    {bvol : ℝ} (hvol : RatHeightLe bvol (fun p => S.vol 1 / S.vol (θ p))) :
    0 ≤ 2 * ∑ p ∈ S.legs, Real.log (S.legIndex p : ℝ) + bvol := by
  obtain ⟨H, α, h, hH, hα, _, hloc, hbudget⟩ := hvol
  let P := (H.num.natAbs.primeFactors ∪ H.den.primeFactors) ∪ S.legs
  have hlegs : S.legs ⊆ P := Finset.subset_union_right
  have hP (p) (hp : p ∈ P) : p.Prime := by
    rcases Finset.mem_union.mp hp with hnd | hleg
    · rcases Finset.mem_union.mp hnd with hnum | hden <;> exact Nat.prime_of_mem_primeFactors ‹_›
    · exact S.legs_prime _ hleg
  have hpf := rational_product_formula hH P hP
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (Finset.subset_union_right.trans Finset.subset_union_left)
  have hsum := Finset.sum_le_sum (s := P) (f := fun p => Real.log (padicNorm p H : ℝ))
    (g := fun p => h p * Real.log p + 2 * Real.log (S.legIndex p : ℝ)) (by
      intro p hp
      have hpr := hP p hp
      let := Fact.mk hpr
      have hi : 0 < (S.legIndex p : ℝ) := by exact_mod_cast S.legIndex_pos p hpr
      have hnorm : 0 < (padicNorm p H : ℝ) := by
        exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg H) (Ne.symm (padicNorm.ne_zero hH))
      have hv := S.local_vol_ratio p hpr _ (hθ p hpr)
      rw [S.padicNorm_frob_det p hpr] at hv
      have hc := hloc p hpr
      rw [padicNorm.mul, Rat.cast_mul] at hc
      have hvr : (S.legIndex p : ℝ)⁻¹ ^ 2 ≤ (padicNorm p (S.vol 1 / S.vol (θ p)) : ℝ) := by
        simpa only [Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hv
      have hl := Real.log_le_log (mul_pos hnorm (pow_pos (inv_pos.mpr hi) 2))
        ((mul_le_mul_of_nonneg_left hvr hnorm.le).trans hc)
      rw [Real.log_mul hnorm.ne' (by positivity), Real.log_pow, Real.log_inv,
        Real.log_rpow (by exact_mod_cast hpr.pos)] at hl
      norm_num at hl
      linarith)
  have heq : ∑ p ∈ S.legs, Real.log (S.legIndex p : ℝ) = ∑ p ∈ P, Real.log (S.legIndex p : ℝ) :=
    Finset.sum_subset hlegs fun p hp hoff => by
      have hi : S.legIndex p = 1 := by simpa using mt (S.mem_legs_iff_legIndex p (hP p hp)).mpr hoff
      simp [hi]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← heq] at hsum
  have ha := Real.log_le_log (abs_pos.mpr (by exact_mod_cast hH)) hα
  rw [Real.log_exp] at ha
  linarith [hbudget P hP]

/-- Distinct prime-power leg indices combine multiplicatively into a single divisibility bound. -/
theorem leg_cost_le_of_local_dvd {N : ℕ} (S : AbsoluteShtuka N)
    {z : ℕ} (hz : 0 < z) (h : ∀ p ∈ S.legs, S.legIndex p ∣ z) :
    ∑ p ∈ S.legs, Real.log (S.legIndex p : ℝ) ≤ Real.log z := by
  have hd : (∏ p ∈ S.legs, S.legIndex p) ∣ z := by
    refine Finset.prod_dvd_of_isRelPrime ?_ h
    intro p hp q hq hpq
    have pp := S.legs_prime p hp
    have pq := S.legs_prime q hq
    obtain ⟨i, hi⟩ := S.frob_p_power p pp
    obtain ⟨j, hj⟩ := S.frob_p_power q pq
    rw [Function.onFun, S.legIndex_eq_natAbs_det p pp, hi,
      S.legIndex_eq_natAbs_det q pq, hj]
    exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes i j pp pq hpq)
  have pos := Finset.prod_pos (s := S.legs) (f := S.legIndex)
    (fun p hp => S.legIndex_pos p (S.legs_prime p hp))
  have hl := Real.log_le_log (Nat.cast_pos.mpr pos)
    (Nat.cast_le.mpr (Nat.le_of_dvd hz hd))
  push_cast at hl
  rwa [Real.log_prod (fun p hp => by
    exact_mod_cast (S.legIndex_pos p (S.legs_prime p hp)).ne')] at hl

/-- **Two-sided short-columns sandwich** (abstract cancellation core of `MainInequality.lean`):
comparing `s.card` short columns (`2 w_j ≤ A - R`) completed to a rank-`N` basis `B` whose
determinant carries the leg modifications up to colength `d` (`legIndex p ∣ d * |det B|`)
against an ambient twist volume-ratio height `E - N * A` cancels `s.card * A` between the upper
and lower covolume estimates. -/
theorem short_columns_sandwich {N : ℕ} (S : AbsoluteShtuka N)
    (θ : ℕ → S.Twist) (hθ : ∀ p, p.Prime → θ p ∈ S.allowed p)
    (B : Matrix (Fin N) (Fin N) ℤ) (hB : B.det ≠ 0)
    (s : Finset (Fin N)) {d : ℕ} (hd : 0 < d)
    (hlocal : ∀ p ∈ S.legs, S.legIndex p ∣ d * B.det.natAbs)
    {A R E : ℝ} (w : Fin N → ℝ)
    (hvol : RatHeightLe (E - N * A) (fun p => S.vol 1 / S.vol (θ p)))
    (hentry : ∀ i j, |(B i j : ℝ)| ≤ Real.exp (w j))
    (hshort : ∀ j ∈ s, 2 * w j ≤ A - R) :
    s.card * R + ((N : ℝ) - s.card) * A ≤
      E + 2 * Real.log d + 2 * Real.log N.factorial + ∑ j ∈ sᶜ, 2 * w j := by
  classical
  let M := B.map (Int.castRingHom ℝ)
  let U := Matrix.of fun i j => Real.exp (-w j) * M i j
  have hu : ∀ i j, |U i j| ≤ 1 := by
    intro i j
    change |Real.exp (-w j) * (B i j : ℝ)| ≤ 1
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg]
    simpa [ne_of_gt (Real.exp_pos (w j))] using
      mul_le_mul_of_nonneg_left (hentry i j) (inv_nonneg.mpr (Real.exp_pos (w j)).le)
  have huDet := Matrix.det_le (A := U) (abv := AbsoluteValue.abs) (x := (1 : ℝ)) hu
  have hdet : U.det = (Real.exp (∑ j, w j))⁻¹ * (B.det : ℝ) := by
    rw [show U.det = _ from Matrix.det_mul_row (fun j => Real.exp (-w j)) M,
      ← Real.exp_sum, Finset.sum_neg_distrib, Real.exp_neg]
    exact congrArg _ ((Int.castRingHom ℝ).map_det B).symm
  simp only [AbsoluteValue.abs_apply, hdet, abs_mul, abs_inv,
    abs_of_pos (Real.exp_pos _), Fintype.card_fin, one_pow, nsmul_eq_mul, mul_one] at huDet
  have hb := Int.natAbs_pos.mpr hB
  have hl := leg_cost_le_of_local_dvd S (Nat.mul_pos hd hb) hlocal
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at hl
  have hu' := Real.log_le_log (x := (Real.exp (∑ j, w j))⁻¹ * |(B.det : ℝ)|)
    (by have : (B.det : ℝ) ≠ 0 := by exact_mod_cast hB
        positivity) huDet
  rw [Real.log_mul (by positivity) (by exact abs_ne_zero.mpr (by exact_mod_cast hB)),
    Real.log_inv, Real.log_exp, ← Int.cast_abs, ← Int.natCast_natAbs] at hu'
  simp only [Int.cast_natCast] at hu'
  have hs := Finset.sum_le_sum hshort
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have ht := Finset.sum_add_sum_compl s (fun j => 2 * w j)
  rw [← Finset.mul_sum (s := Finset.univ)] at ht
  have ha := shtuka_twist_slope_comparison S θ hθ hvol
  linarith only [ha, hl, hu', hs, ht]

/-! ## Rank-one models and regression theorems -/

/-- Twist type for the one-prime example: `false` = trivial lift, `true` = `x ↦ x / p`. -/
def LegTwist : Type := Bool

instance instOneLegTwist : One LegTwist := ⟨(false : Bool)⟩

/-- whether the twist divides by `p`. -/
def LegTwist.isDiv (b : LegTwist) : Bool := b

/-- the dividing twist `x ↦ x / p`. -/
def LegTwist.div : LegTwist := (true : Bool)

@[simp] theorem LegTwist.one_isDiv : (1 : LegTwist).isDiv = false := rfl
@[simp] theorem LegTwist.div_isDiv : LegTwist.div.isDiv = true := rfl

theorem polySize_add (r : ℝ) (a b : ℤ[X]) (hr : 0 ≤ r) :
    polySize r (a + b) ≤ polySize r a + polySize r b := by
  let K := max a.natDegree b.natDegree + 1
  have ha : a.natDegree < K := Nat.lt_succ_of_le (le_max_left _ _)
  have hb : b.natDegree < K := Nat.lt_succ_of_le (le_max_right _ _)
  rw [polySize_eq r _ K (Nat.lt_succ_of_le (natDegree_add_le _ _)), polySize_eq r _ K ha,
    polySize_eq r _ K hb, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_add, Int.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hr _)

theorem polySize_zsmul (r : ℝ) (m : ℤ) (a : ℤ[X]) :
    polySize r (m • a) = |(m : ℝ)| * polySize r a := by
  rw [polySize_eq r _ (a.natDegree + 1) (Nat.lt_succ_of_le (natDegree_smul_le _ _))]
  simp [polySize, Finset.mul_sum, abs_mul, mul_assoc]

theorem polySize_eval_zero_le (r : ℝ) (a : ℤ[X]) (hr : 0 ≤ r) :
    |((a.eval 0 : ℤ) : ℝ)| ≤ polySize r a := by
  rw [← coeff_zero_eq_eval_zero]
  simpa [polySize] using (Finset.single_le_sum (f := fun i => |(a.coeff i : ℝ)| * r ^ i)
    (fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr _))
    (Finset.mem_range.mpr (Nat.zero_lt_succ a.natDegree)))

/-- Evaluation at one is bounded on every disc with shifted radius at least one. -/
theorem polySize_eval_one_le (r : ℝ) (a : ℤ[X]) (hr : 0 ≤ r) :
    |((a.eval 1 : ℤ) : ℝ)| ≤ polySize (r + 1) a := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ r + 1))

/-- Polynomial flow on the integral line with a specified order and uniform jet clearer. -/
noncomputable def polynomialOrderShtuka (A : Subring ℤ[X]) (d : ℕ)
    (hd : ∀ j, Clears A polyHS.D j d) : AbsoluteShtuka 1 where
  rank_pos := one_pos
  G := 1
  G_posDef := by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.PosDef.one
  Twist := Unit
  allowed := fun _ => Set.univ
  one_mem_allowed := fun _ => trivial
  eval := fun _ => 1
  eval_one := rfl
  eval_det_ne_zero := by simp
  frobLin := fun _ => 1
  frob_p_power := fun _ _ => ⟨0, by simp⟩
  legs := ∅
  legs_prime := by simp
  mem_legs_iff := by
    intro p _
    rw [AbsoluteShtuka.range_index_eq (by simp)]
    simp
  frob_carries := by
    intro p _ _ _ i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp
  Aux := ℤ[X]
  lifts := polyLifts
  hs := polyHS
  η := 0
  η_nonneg := le_rfl
  η_lt_one := one_pos
  A₀ := A
  clears_exists := fun j => ⟨d, hd j⟩
  den_bound := by
    have hpos := (hd 0).1
    refine ⟨d, by exact_mod_cast hpos, fun j => ?_⟩
    simp only [Real.rpow_zero, mul_one]
    have hmin := derivedDen_min A polyHS.D (fun j => ⟨d, hd j⟩) j d (hd j)
    exact (show (derivedDen A polyHS.D _ j : ℝ) ≤ d by exact_mod_cast hmin).trans
      (le_self_pow₀ (by exact_mod_cast hpos : (1 : ℝ) ≤ d) (by omega))
  size := fun r => polySize (r + 1)
  size_nonneg := fun r a hr => Finset.sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) i)
  size_zero := by simp [polySize]
  size_one_eq := by simp [polySize]
  size_add := fun r a b hr => polySize_add (r + 1) a b (by linarith)
  size_zsmul := fun r m a _ => polySize_zsmul (r + 1) m a
  cauchy := by
    intro j a r s hr hrs
    change polySize (r + 1) (hasseDeriv j a) * (s - r) ^ j ≤ polySize (s + 1) a
    simpa using polySize_cauchy j a (r := r + 1) (r' := s + 1) (by linarith) (by linarith)
  expansion := (C : ℤ →+* ℤ[X]).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ 0)
  expansion_injective := by
    intro e f h
    have he : C (e 0) = C (f 0) := h
    exact funext fun i => Fin.fin_one_eq_zero i ▸ C_injective he
  expansion_mem := fun e => by
    change C (e 0) ∈ A
    have hc : C (e 0) = (e 0 : ℤ[X]) := map_intCast C _
    rw [hc]
    exact intCast_mem A _
  herm_le_size := by
    intro r e _
    change ((gramMetric 1 1 (fun i => (e i : ℚ)) (fun i => (e i : ℚ)) : ℂ)).re ≤
      polySize (r + 1) (C (e 0)) ^ 2
    simp [gramMetric, dotProduct, polySize, sq]
  expansion_frob_off_legs := by
    intro p _ _ e
    change C ((1 *ᵥ e) 0) = expand ℤ p (C (e 0))
    simp
  jetEval := (evalRingHom 1).comp A.subtype
  jetEval_le_size := fun a _ r hr => polySize_eval_one_le r a hr
  jetEval_mod_p := by
    intro p b _ hb
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hb
    change (p : ℤ) ∣ b.eval 1
    rw [hu, eval_mul, eval_natCast]
    exact dvd_mul_right _ _

noncomputable def polyFlowShtuka : AbsoluteShtuka 1 :=
  polynomialOrderShtuka ⊤ 1 fun _ => ⟨one_pos, fun _ _ => trivial⟩

instance instNonemptyAbsoluteShtukaOne : Nonempty (AbsoluteShtuka 1) := ⟨polyFlowShtuka⟩

theorem polyFlow_legs : polyFlowShtuka.legs = ∅ := rfl

theorem polyFlow_legIndex (p : ℕ) : polyFlowShtuka.legIndex p = 1 := by
  change (LinearMap.range (1 : Matrix (Fin 1) (Fin 1) ℤ).mulVecLin).toAddSubgroup.index = 1
  rw [AbsoluteShtuka.range_index_eq (by simp)]
  simp

theorem polyFlow_den (j : ℕ) : polyFlowShtuka.den j = 1 := by
  have h := derivedDen_min _ _ polyFlowShtuka.clears_exists j 1 ⟨one_pos, fun _ _ => trivial⟩
  have hp := derivedDen_pos _ _ polyFlowShtuka.clears_exists j
  unfold AbsoluteShtuka.den
  omega

theorem polyFlow_jet_X :
    polyFlowShtuka.jetMatrix ![⟨X, trivial⟩] ![1] 0 0 = 1 := by
  change (((polyFlowShtuka.den 1 : ℤ[X]) * (polyHS.D 1 X)).eval 1) = 1
  rw [polyFlow_den, polyHS_D_one_X]
  simp

/-- The first cleared jet of the Frobenius image of `X` evaluates to two at one. -/
theorem polyFlow_jet_det_two :
    (polyFlowShtuka.jetMatrix ![⟨(X ^ 2 : ℤ[X]), trivial⟩] ![1]).det = 2 := by
  rw [Matrix.det_fin_one]
  change (((polyFlowShtuka.den 1 : ℤ[X]) * polyHS.D 1 (X ^ 2)).eval 1) = 2
  rw [polyFlow_den]
  simp [polyHS, hasseDeriv_one]

/-- The prime two contributes to the slope of a nonzero auxiliary-section determinant. -/
theorem polyFlow_jet_slope_two : Real.log 2 ≤ Real.log (polySize 3 (X ^ 2)) := by
  let sec : Fin 1 → polyFlowShtuka.A₀ := ![⟨(X ^ 2 : ℤ[X]), trivial⟩]
  have hdet : (polyFlowShtuka.jetMatrix sec ![1]).det ≠ 0 := polyFlow_jet_det_two.trans_ne (by decide)
  have h := shtuka_jet_slope_comparison polyFlowShtuka sec ![1] hdet {2}
    (by simp [Nat.prime_two])
    (by
      intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      exact ⟨0, by decide, by decide⟩)
    (by
      intro p hp k
      simp only [Finset.mem_singleton] at hp
      subst p
      refine ⟨X, ?_⟩
      change (sec k).1 = expand ℤ 2 X
      rw [Fin.fin_one_eq_zero k]
      change (X ^ 2 : ℤ[X]) = expand ℤ 2 X
      exact (expand_X (R := ℤ) 2).symm)
    (r := 1) (r' := 2) (by norm_num) (by norm_num)
  have hsize : polyFlowShtuka.size 2 (sec 0).1 = polySize 3 (X ^ 2) := by
    change polySize (2 + 1) (X ^ 2) = _
    norm_num
  simpa [polyFlow_den, hsize, show (2 : ℝ) - 1 = 1 by norm_num] using h

noncomputable def integralOrderShtuka : AbsoluteShtuka 1 :=
  polynomialOrderShtuka integralOrder 2 fun _ =>
    ⟨two_pos, fun _ _ => by exact_mod_cast two_mul_mem_integralOrder _⟩

theorem integralOrderShtuka_den_one : integralOrderShtuka.den 1 = 2 := integralOrder_den_one

/-- **One-prime leg inhabitant**: rank 1, `F_p = p`, `F_q = 1` (`q ≠ p`), twists `x ↦ x`,
`x ↦ x/p`, both allowed at `p`, only the trivial one elsewhere. -/
noncomputable def onePrimeLegShtuka (p : ℕ) (hp : p.Prime) : AbsoluteShtuka 1 where
  __ := polyFlowShtuka
  Twist := LegTwist
  twistOne := inferInstance
  allowed := fun q => if q = p then Set.univ else {1}
  one_mem_allowed := by
    intro q
    split_ifs <;> simp
  eval := fun ξ => bif ξ.isDiv then !![(p : ℚ)⁻¹] else !![(1 : ℚ)]
  eval_one := by
    simp only [LegTwist.one_isDiv, Bool.cond_false]
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp
  eval_det_ne_zero := by
    intro ξ
    change Bool at ξ
    cases ξ
    · simp [LegTwist.isDiv]
    · simp [LegTwist.isDiv, hp.ne_zero]
  frobLin := fun q => if q = p then !![(p : ℤ)] else !![(1 : ℤ)]
  frob_p_power := by
    intro q _
    split_ifs with h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp⟩
  legs := {p}
  legs_prime := by
    intro q hq
    rw [Finset.mem_singleton] at hq
    exact hq ▸ hp
  mem_legs_iff := by
    intro q _
    by_cases h : q = p
    · subst h
      simp only [ite_true, Finset.mem_singleton, true_iff]
      rw [AbsoluteShtuka.range_index_eq (by simp [hp.ne_zero])]
      simpa using hp.ne_one
    · simp only [h, ite_false, Finset.mem_singleton]
      rw [AbsoluteShtuka.range_index_eq (by simp)]
      simp
  frob_carries := by
    intro q hq ξ hξ i j
    have := Fact.mk hq
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    by_cases h : q = p
    · subst h
      change Bool at ξ
      cases ξ
      · convert padicNorm.of_nat (p := q) q using 2
        simp [LegTwist.isDiv, Matrix.mul_apply]
      · convert le_of_eq (padicNorm.one (p := q)) using 2
        simp [LegTwist.isDiv, Matrix.mul_apply, hp.ne_zero]
    · simp only [h, ite_false] at hξ ⊢
      rw [Set.mem_singleton_iff] at hξ
      subst hξ
      convert le_of_eq (padicNorm.one (p := q)) using 2
      simp [Matrix.mul_apply]

  herm_le_size := by
    intro r e hr
    change ((gramMetric 1 !![(1 : ℚ)] _ _ : ℂ)).re ≤ _
    have h : !![(1 : ℚ)] = (1 : Matrix (Fin 1) (Fin 1) ℚ) := by ext i j; fin_cases i; fin_cases j; rfl
    rw [h]
    exact polyFlowShtuka.herm_le_size r e hr
  expansion_frob_off_legs := by
    intro q _ hq e
    have h : q ≠ p := by simpa using hq
    simp only [h, ite_false]
    change C ((!![(1 : ℤ)] *ᵥ e) 0) = expand ℤ q (C (e 0))
    simp [mulVec, dotProduct]

theorem onePrimeLeg_legIndex (p : ℕ) (hp : p.Prime) :
    (onePrimeLegShtuka p hp).legIndex p = p := by
  rw [AbsoluteShtuka.legIndex_eq_natAbs_det _ _ hp]
  simp [onePrimeLegShtuka]

theorem onePrimeLeg_legs (p : ℕ) (hp : p.Prime) : (onePrimeLegShtuka p hp).legs = {p} := rfl

theorem onePrimeLeg_vol_ratio (p : ℕ) (hp : p.Prime) :
    (onePrimeLegShtuka p hp).vol 1 / (onePrimeLegShtuka p hp).vol LegTwist.div =
      (p : ℚ) ^ 2 := by
  have h := (onePrimeLegShtuka p hp).vol_ratio LegTwist.div
  rw [h]
  simp [onePrimeLegShtuka, LegTwist.isDiv, LegTwist.div]

theorem false_leg_impossible (S : AbsoluteShtuka 1) (p : ℕ) (hp : p.Prime)
    (h : S.frobLin p = !![(p : ℤ)]) : p ∈ S.legs := by
  apply (S.mem_legs_iff_legIndex p hp).mpr
  rw [S.legIndex_eq_natAbs_det p hp, h]
  simpa using hp.ne_one

theorem onePrimeLeg_height (p : ℕ) (hp : p.Prime) :
    RatHeightLe (-(2 * Real.log (p : ℝ))) (fun q => (onePrimeLegShtuka p hp).vol 1 /
      (onePrimeLegShtuka p hp).vol ((if q = p then LegTwist.div else 1) : LegTwist)) := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpow : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ⟨((p : ℚ) ^ 2)⁻¹, -(2 * Real.log p), fun _ => 0, inv_ne_zero hpow, ?_,
    fun _ => le_rfl, ?_, by simp⟩
  · have hlog : Real.log ((p : ℝ) ^ 2) = 2 * Real.log p := by simp [Real.log_pow]
    rw [Real.exp_neg, ← hlog, Real.exp_log (pow_pos hpos 2)]
    simp
  · intro q hq
    let := Fact.mk hp
    let := Fact.mk hq
    dsimp only
    by_cases he : q = p
    · subst q
      simp [onePrimeLeg_vol_ratio, hpow]
    · simp only [he, ite_false]
      let S := onePrimeLegShtuka p hp
      change (padicNorm q (((p : ℚ) ^ 2)⁻¹ * (S.vol 1 / S.vol 1)) : ℝ) ≤ (q : ℝ) ^ (0 : ℝ)
      rw [S.vol_ratio, S.eval_one]
      simp only [det_one, one_pow, inv_one, mul_one, Real.rpow_zero]
      rw [inv_eq_one_div, padicNorm.div, padicNorm.one, AbsoluteShtuka.padicNorm_pow,
        padicNorm.padicNorm_of_prime_of_ne he]
      norm_num

/-- The singleton selector realizes equality in the global slope comparison. -/
theorem onePrimeLeg_tight (p : ℕ) (hp : p.Prime) :
    let S := onePrimeLegShtuka p hp
    let cost := 2 * ∑ q ∈ S.legs, Real.log (S.legIndex q : ℝ)
    0 ≤ cost + -(2 * Real.log p) ∧ cost + -(2 * Real.log p) = 0 := by
  dsimp only
  constructor
  · refine shtuka_twist_slope_comparison (onePrimeLegShtuka p hp)
      (fun q => ((if q = p then LegTwist.div else 1) : LegTwist)) ?_ (onePrimeLeg_height p hp)
    intro q _
    change (if q = p then LegTwist.div else (1 : LegTwist)) ∈
      (if q = p then Set.univ else {(1 : LegTwist)})
    split <;> simp_all
  · simp [onePrimeLeg_legs, onePrimeLeg_legIndex]

/-! ## Conjectural bridges to the released statements -/

/-- The analytic package of item 7. -/
def ZetaPackage : Prop :=
  ExtendedRiemannHypothesis.Statement ∧ ArtinHolomorphy.Statement ∧ DedekindConjecture.Statement

/-- The Diophantine base package. -/
def DiophPackage : Prop :=
  AbcInequalityRationals.Statement ∧ AbcInequalityRelative.Statement

/-- Both implications record the claimed route to the released statements. Rank-one inhabitants
are proved above, so supplying these bridges entails the corresponding conclusions. -/
structure ConjecturalBridges : Prop where
  zeta : Nonempty (AbsoluteShtuka 1) → ZetaPackage
  dioph : Nonempty (AbsoluteShtuka 1) → DiophPackage

theorem zetaPackage_of_bridges (h : ConjecturalBridges) : ZetaPackage :=
  h.zeta ⟨polyFlowShtuka⟩

theorem diophPackage_of_bridges (h : ConjecturalBridges) : DiophPackage :=
  h.dioph ⟨polyFlowShtuka⟩

end AlpogeRecon
