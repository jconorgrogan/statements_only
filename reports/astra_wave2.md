**The proposed CM amplification fails on \(1+8=9\), at the good prime \(5\).** The prime is inert in \(\mathbb Q(\sqrt{-7})\). The fixed CM curve has the expected vanishing there. The Legendre curve at \(x=1/9\) has a jet determinant that is a 5-adic unit at arbitrarily high orders. There is also a positive-density obstruction to the proposed \(1-2^{-s}\) recovery on rational Legendre fibers.

**The clone does reveal a more credible mechanism.** `TwistedLattice` allows a *different twist at each prime*, while requiring the twists to act on one common space of global vectors. Its decisive input is a height bound for the ratios of their Gram determinants. In the readable GRH argument that bound contains an explicit **negative main term**. This is a much sharper reconstruction clue than the resemblance between \(2^s\) and a field degree. I found no corresponding comparison for arbitrary abc points or Artin representations in the supplied material. [Twisted lattice theorem](<(local-path)ni/antigravity/brain/bfcf62a5-f966-4e5a-a54c-da424fcfc7e9/scratch/grh-lean/grh/src/New/Reduction/Lattices/TwistedLattice.lean:477>) · [Its use with a negative main term](<(local-path)ni/antigravity/brain/bfcf62a5-f966-4e5a-a54c-da424fcfc7e9/scratch/grh-lean/grh/src/New/Determinant/Twist/LongForms.lean:214>)

## 1. A jet determinant that falsifies CM transfer

Take \(E_\lambda:Y^2=f(T)=T(T-1)(T-\lambda)\), with \(\lambda=1/9\). Its \(j\)-invariant is \(1556068/81\). This rational number is nonintegral, so \(E_\lambda\) has no CM. At \(p=5\), \(\lambda=4\), and \(P=(2,1)\) is on its smooth reduction. Use the invariant derivation
\[
D(T)=2Y,\qquad D(Y)=f'(T).
\]
The two columns \(1,T\), evaluated in orders \(0,n\), give an actual interpolation determinant
\[
\Delta_n(P)=
\det\begin{pmatrix}1&T(P)\\D^n1(P)&D^nT(P)\end{pmatrix}
=D^nT(P),\qquad n>0.
\]

I iterated \(D\) in Python over the rationals and reduced the coefficients modulo 5. On the abc fiber, \(D^5T=3DT\bmod 5\). Consequently \(\Delta_{1+4k}(P)=2\cdot3^k\bmod5\) for **every** \(k\ge0\). On the control curve \(Y^2=4T^3-3T^2-8T-4\), with CM \(j=-3375\), the same computation gives \(D^5T=0\bmod5\) identically.

| Jet order \(n\) | 1 | 5 | 9 | 13 | 17 | 21 | 25 | 29 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| \(\Delta_n(2,1)\bmod5\) on \(E_{1/9}\) | 2 | 1 | 3 | 4 | 2 | 1 | 3 | 4 |

This can be reproduced using just \(D(g)=2Yg'\) and \(D(Yg)=f'g+2fg'\). It also has an independent check. The Frobenius trace on \(E_{1/9}\) is \(-2\), and its Hasse invariant is \(3\bmod5\). The CM control has trace zero. The discrepancy persists after extending the ground number field because ordinarity is geometric. This falsifies transferring invariant-derivative divisibility to an arbitrary fiber. A specially constructed determinant involving an *auxiliary* CM curve could still work, but would need a comparison map with a quantitative estimate.

There is a stronger obstruction. At every good odd prime, a rational Legendre curve has full rational 2-torsion, so \(4\mid\#E_\lambda(\mathbb F_p)\). For \(p\ge5\), supersingularity would give \(a_p=0\), hence \(\#E_\lambda(\mathbb F_p)=p+1\). Therefore **every good prime \(p\equiv1\bmod4\) is ordinary on every rational Legendre fiber**. For the proposed independent discriminants \(-7,-23,-31\), the character of \(\mathbb Q(i)\) is independent of the three CM characters. Thus a set of primes of density \(7/16\) is simultaneously ordinary by this elementary test and inert in at least one of the three auxiliary fields. The density discrepancy cannot be repaired by increasing the jet order.

### Prime scan

I counted points by quadratic-character sums for all primes \(5\le p\le1000\), excluding primes dividing \(abc\cdot7\cdot23\cdot31\). “Assigned” means inert in at least one of the three auxiliary fields. The first row is a CM control with \(j=1728\).

| \(a+b=c\) | Good primes tested | Assigned | Assigned and supersingular on \(E_{a/c}\) | Assigned and ordinary |
|---|---:|---:|---:|---:|
| \(1+1=2\) | 163 | 150 | 76 | 74 |
| \(1+8=9\) | 163 | 150 | 4 | **146** |
| \(3+125=128\) | 162 | 149 | 12 | **137** |
| \(2+3^{10}\cdot109=23^5\) | 162 | 149 | 13 | **136** |

The factorial-weighted version gives the same verdict. For \(1+8=9\), I assigned each tested prime weight \(\log p\sum_{j\ge0}\lfloor1000/p^{2j+1}\rfloor\). The proposed inert union received **63.63% of \(\log(1000!)\)**. Its intersection with the genuinely supersingular primes received **2.22%**. The second number measures eligibility under this test. Even at those primes, higher theta-jet divisibility needs its own proof.

## 2. What survives hostile review

**The CM source has a precise hypothesis the report drops.** `exists_negLogTheta_frobenius_congruence` is a theorem about `C.negLogTheta` for a specified `CMLattice`, its formal parameter, and its CM endomorphism \(\pi_p\). `Count.lean` then requires `HasNormalForm` for the **particular series being differentiated**, the prescribed norm of \(\varpi\), and a specified product of minors. Its exponent deducts an error depending on the number of places, the rank cubed, and the logarithm of the box count. An abc specialization needs to construct that series and prove those hypotheses after evaluation. “Some auxiliary field is inert at \(p\)” supplies none of them. The restricted \(p\)-th power of a vertical invariant vector field, the \(p\)-curvature of a connection on \(Y(2)\), and a theta-series congruence are three different assertions. [CM congruence](<(local-path)ni/antigravity/brain/bfcf62a5-f966-4e5a-a54c-da424fcfc7e9/scratch/grh-lean/grh/src/New/Derivatives/FormalGroup/FrobeniusCongruence.lean:257>) · [Exact divisibility theorem](<(local-path)ni/antigravity/brain/bfcf62a5-f966-4e5a-a54c-da424fcfc7e9/scratch/grh-lean/grh/src/New/Derivatives/Divisibility/Count.lean:707>)

**The Kummer calculation rules out a shortcut. Its claimed no-go theorem is too broad.** For the original \(x\) in a Galois Kummer extension, at a tame ramified boundary prime with ramification index \(e\), the normalized radical contribution is \((1/e)\log p\), and the normalized discriminant contribution is \((1-1/e)\log p\). Their sum is exactly \(\log p\). Thus the report’s “roughly doubles” description misses the local cancellation. Its Riemann–Hurwitz degree bound for the specified class of cusp-supported Fermat maps is informative. Neither calculation excludes arguments with additional sections, selected twists, or an independent discriminant estimate. Likewise \(C=2^{B^8}\) is an exact identity in the published bound, but a field-count interpretation does not follow. Even under the report’s hypothetical formula \(1/(1-2^{-s})\), \(s=\lceil\log_2(t+2)\rceil\) already attains the requested radical coefficient. [Architect’s report](<(local-path)ni/antigravity/brain/1662a726-a6cc-46f0-9d4d-54a27c69b4ca/architect_dioph_report.md>) · [Published constants](<(local-path)ni/antigravity/brain/bfcf62a5-f966-4e5a-a54c-da424fcfc7e9/scratch/unpacked/statements_only/AbcInequalityRelative.lean:54>)

**The Scholze analogy supplies geometry, not a height estimate.** In the local Lecture IX text, rescaling the norm gives an \(\mathbb R_{\ge1}\)-action, and Frobenius accounts for periodicity on the characteristic-\(p\) subspace. Scholze explicitly distinguishes this construction from realizing the desired theory of shtukas over \(\operatorname{Spec}\mathbb Z\). Nothing in that passage bounds an evaluation map at a non-CM rational point. Even in the proposed monomial model \(T^\lambda\mapsto T^{t\lambda}\), differentiating in \(t\) at \(1\), when that operation makes sense, gives \(\lambda T^\lambda\log T\). Identifying this with the algebraic Euler operator requires additional structure. [Lecture IX, pp. 85–86](<(local-path)ni/antigravity/brain/a0ffaea1-6365-4f7f-9295-7b701882bb11/scratch/gest.txt:3602>) · [Swarm synthesis](<(local-path)ni/antigravity/brain/a0ffaea1-6365-4f7f-9295-7b701882bb11/scratch/scholze_lit_synthesis.md>)

### Where a surplus could actually enter

The repository proves
\[
0\le c+2\delta+n'(b_{\rm short}+b_{\rm denom})+b_{\rm volume}.
\]
Here \(c\) bounds the log Gram determinant at the trivial twist, \(\delta\) bounds the index needed to make rows integral, and \(n'\) counts vectors added to complete a basis. The volume term bounds the `HeightLe` of the family \(Z(1)/Z(\theta_\iota)\). In `integral_forms_long`, the authors obtain a bound containing
\[
\dim(\mathrm{target})\bigl(b+fa\log^4 b-\mathrm{mainAmount}\bigr).
\]
They then bound the completion cost and compare with a separately constructed family of short forms. **This is the concrete location of the favorable term.** Bost and Laurent are cited as related work on size versus divisibility. The repo’s reference audit lists both as “work found, no place given.” The working estimate comes from the twist comparison and its application-specific inputs. [Definition of `HeightLe`](<(local-path)ni/antigravity/brain/bfcf62a5-f966-4e5a-a54c-da424fcfc7e9/scratch/grh-lean/grh/src/New/Reduction/Lattices/Heights.lean:41>) · [Main cancellations](<(local-path)ni/antigravity/brain/bfcf62a5-f966-4e5a-a54c-da424fcfc7e9/scratch/grh-lean/grh/src/New/Reduction/MainInequality.lean>) · [Reference audit](<(local-path)ni/antigravity/brain/bfcf62a5-f966-4e5a-a54c-da424fcfc7e9/scratch/grh-lean/grh/REFERENCES.md>)

A rank-one experiment distinguishes this mechanism from a free gain. Take the common vector \(y=1\), trivial lift \(1\), and at \(p\mid c\) allow the lift given by multiplication by \(p^{-v_p(c)}\). Use the ordinary valuation lattices. The selected volume ratio is \(p^{2v_p(c)}\) at that prime. The common multiplier \(H=c^{-2}\) witnesses \(b_{\rm volume}=-2\log c\) in the repo’s `HeightLe`. But making \(y\) integral under the allowed lifts costs exactly \(\delta=\log c\). The sum is zero. For \(c=23^5\), the favorable term is \(-31.35494\), and the index charge is \(+31.35494\). Replacing the latter by \(2\log23=6.27099\) manufactures a fictitious surplus of **25.08395**. A successful abc construction must exhibit the rows that earn the smaller index while retaining the larger volume gain.

### Three explicit determinant experiments

For each triple I also computed three integer determinants by exact fraction-free elimination. With \(S=\{p:p\mid abc\}\), I measured
\[
G_S-H=\sum_{p\in S}v_p(\Delta)\log p-\sum_i\log\|\mathrm{row}_i\|_2.
\]

| Construction | \(1+8=9\) | \(3+125=128\) | \(2+3^{10}109=23^5\) |
|---|---:|---:|---:|
| CM interpolation resultant, \(j=-3375\) | −18.3731 | −32.8805 | −101.9904 |
| Cyclotomic interpolation resultant, \(\Phi_5\) | −9.6182 | −18.6045 | −63.5146 |
| Logarithmic Wronskian of \(1,T,T^2,T^3\) | −4.9569 | −10.7626 | −8.4987 |

The first two use the Sylvester matrix for \(cT-a\) against, respectively, \(256(1-T+T^2)^3+3375T^2(1-T)^2\) and \(1+T+\cdots+T^4\). The third uses \(D=T(1-T)\partial_T\) at \(T=a/c\), clearing entry \((i,j)\) by \(c^{i+j}\) with indices starting at zero. Its exact determinant is \(12(ab)^6\). It sees the boundary, but counts its **full multiplicity**. On \(1+8=9\), even replacing Hadamard’s bound by the exact archimedean log determinant leaves \(G_S=\log|\Delta|=14.9616\).

For a nonzero integer determinant this particular net score is always nonpositive by the product formula and Hadamard. The experiments identify *where* the cost lands and expose false savings. The abc-relevant surplus would have to arise from comparing two independently controlled constructions, as in the GRH argument. None of the tested constructions produced it.

## 3. The Artin report fails a separate test

An isotypic projector can be orthogonal without its squared norm representing the Weil functional. There is a small arithmetic test. The splitting fields of \(T^3-2\) and \(T^3-6\) both have group \(S_3\). Use the same two-dimensional standard representation with the same Hermitian form. At the unramified prime 7, Python found zero roots for the first polynomial and three for the second. The standard Frobenius traces are consequently **−1 and 2**. The Euler factors differ while the abstract isotypic projector is unchanged. A proposed Gram realization must reproduce these coefficients, the ramified inertia factors, and the archimedean terms in a proved identity for the test functions. The readable repo instead obtains a specific one-sided estimate on prime sums for Dirichlet characters. [One-sided bound](<(local-path)ni/antigravity/brain/bfcf62a5-f966-4e5a-a54c-da424fcfc7e9/scratch/grh-lean/grh/src/New/Reduction/OneSidedBound.lean:30>) · [Artin target](<(local-path)ni/antigravity/brain/bfcf62a5-f966-4e5a-a54c-da424fcfc7e9/scratch/unpacked/statements_only/ArtinHolomorphy.lean:34>)

I replayed the swarm’s current Lean file against its local Mathlib 4.36 cache, including its configured instance-search depth. The two Dedekind exponent lemmas passed the axiom audit with `propext`, `Classical.choice`, and `Quot.sound`. The current structure failed at line 67 on `MulOne (AddAut E)`. More importantly, `ArtinWeilPositivity` is opaque, and `#print axioms` on `stepanov_isotypic_positivity` returned **`[sorryAx]`**. That theorem takes no shtuka argument. Its proposed `den` is also unconnected to the jets, and `size := 0` satisfies its Cauchy condition. The finite-group lemmas survive review. The claimed analytic bridge does not. [Swarm Lean file](<(local-path)ni/antigravity/brain/eb19eec5-df38-444b-ae56-c349bca4f844/scratch/zetacheck/Zetacheck/AbsoluteShtukaZeta.lean:199>) · [Zeta report](<(local-path)ni/antigravity/brain/eb19eec5-df38-444b-ae56-c349bca4f844/zeta_report.md>)

## 4. Revised `AbsoluteShtuka.lean` candidate

I would revise the wave-one candidate substantially. The most source-faithful unit is **one finite family of global vectors with local filtered expansions and prime-dependent twists**. `FrobeniusCycle` belongs in a local realization. In the repo it consists of maps \(W\to R\) indexed by letters, a specified prime power, alternating parity, and a square root of the prime. `stepanov_count` requires an actual nonzero polynomial and actual Taylor vanishing at every residue class. `gaussFiltration` turns a coefficient valuation and variable weights into a filtration. Keeping these local avoids imposing a Frobenius endomorphism on every number field. [Frobenius cycle](<(local-path)ni/antigravity/brain/bfcf62a5-f966-4e5a-a54c-da424fcfc7e9/scratch/grh-lean/grh/src/New/UpperBound/ElementaryDivisors/TwistingData.lean:76>) · [Stepanov count and filtrations](<(local-path)ni/antigravity/brain/bfcf62a5-f966-4e5a-a54c-da424fcfc7e9/scratch/grh-lean/grh/src/New/UpperBound/ElementaryDivisors/RootLemma.lean:61>)

```lean
import New.Reduction.Lattices.TwistedLattice
import New.UpperBound.ElementaryDivisors.RootLemma

noncomputable section
namespace New

open Finset Module Real Polynomial

structure AbsoluteShtuka {n : ℕ} (V T : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    [One T] (y : Fin n → V) where
  L : TwistedLattice V T
  injective : ∀ ξ, Function.Injective (L.lift ξ)
  twist : PrimePadicIso → T
  allowed : ∀ ι, L.IsAllowed ι.prime (twist ι)
  A : PrimePadicIso → Type
  [ringA (ι : PrimePadicIso) : CommRing (A ι)]
  filt : ∀ ι, ℝ → AddSubgroup (A ι)
  [filtered (ι : PrimePadicIso) : IsRealFiltration (filt ι)]
  expansion : ∀ ι : PrimePadicIso, (Fin n → ι.integers) →+ A ι
  integral_of_level : ∀ (ι : PrimePadicIso) (u : Fin n → ι.integers),
    expansion ι u ∈ filt ι 0 →
    ∑ j, u j • y j ∈ L.integralVectors ι

namespace AbsoluteShtuka

variable {n : ℕ} {V T : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  {y : Fin n → V} (S : AbsoluteShtuka V T y)

def VolumeRatioLe (b : ℝ) : Prop :=
  HeightLe b fun ι => S.L.volume 1 / S.L.volume (S.twist ι)

theorem indexLe_of_rows (δ : ℝ) (e : ℕ → ℝ)
    (he : ∀ p, 0 ≤ e p)
    (hc : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) →
      ∑ p ∈ U, e p * log p ≤ δ)
    (u : ∀ ι : PrimePadicIso, Matrix (Fin n) (Fin n) ι.integers)
    (hd : ∀ ι : PrimePadicIso,
      ((ι.prime : ℕ) : ℝ) ^ (-e ι.prime) ≤ ‖ι.iso ((u ι).det : ℂ)‖)
    (hj : ∀ (ι : PrimePadicIso) (i : Fin n),
      S.expansion ι (u ι i) ∈ S.filt ι 0) : S.L.IndexLe y δ :=
  ⟨e, he, hc, fun ι => ⟨u ι, hd ι,
    fun i => S.integral_of_level ι (u ι i) (hj ι i)⟩⟩

def cycleFiltration {N : ℕ} {W R I : Type}
    [CommRing W] [IsLocalRing W] [CommRing R]
    (C : FrobeniusCycle N W R) (weight : I → ℝ) :
    ℝ → AddSubgroup (MvPolynomial I R) :=
  gaussFiltration (adicFiltration C.sqrtPrime) weight

theorem cycle_degree {N : ℕ} {W R : Type}
    [CommRing W] [IsLocalRing W] [CommRing R]
    (C : FrobeniusCycle N W R) (s : ZMod N) (m : ℕ)
    {f : Polynomial R} (hf : f ≠ 0)
    (hz : ∀ z : W, Polynomial.X ^ m ∣ Polynomial.taylor (C.embedding s z) f) :
    m * (C.p ^ C.frobExp) ^ N ≤ f.natDegree := by
  simpa only [C.card_residueField] using stepanov_count (C.embedding s) m hf hz

end AbsoluteShtuka
end New
end
```

The critical field is `integral_of_level`. Its conclusion requires the row to be integral for **every allowed twist at that place**, exactly as `TwistedLattice.integralVectors` requires. A proof for whichever CM curve happens to be favorable at \(p\) does not construct this field. `indexLe_of_rows` then charges the determinant loss of the actual row matrix. `VolumeRatioLe` keeps the other half of the comparison explicit. A candidate abc realization has to provide both estimates for the **same** \(F,x,y\), with enough uniformity to recover the published constants. An Artin realization additionally has to identify its analytic functional.

I checked this code body in Lean 4.36 against the relevant definitions and the Stepanov proof extracted from the clone, using the local Mathlib cache. The clone pins Lean 4.35 and has no local build, so this was a declaration-level replay, not a build of the complete imported project. The workspace is read-only, so the candidate is inline. The choice to package one finite evaluated family is my reconstruction. The evidence for the **prime-dependent twist and volume-ratio architecture** is considerably stronger than the evidence for any specific definition of the withheld object.