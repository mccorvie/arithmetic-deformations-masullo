module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Witnesses
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.DeltaRing.Quotient
import Masullo.PartII.Chapter1.Adams.DivisionsExact_Imports

/-! The equations for the prime-power Adams fractions of a flat finite-type λ-presentation
over a normalized global prism, before any completion. -/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.DivisionsExact

open CategoryTheory Limits TauCeti

universe u v w

variable {A : Type u} [CommRing A] {G : Prism A}
variable {P : Type v} [CommRing P] [Algebra A P]
variable {R : Type w} [CommRing R] [Algebra A R]

/-- Paper: Complete Definition II.1.3.2.1, p. 143. Test the ordered equations in each local
ring at a common zero on each residue-field fibre over V(p,I). -/
@[expose] def FibreRegular (G : Prism A) (xs : List P) : Prop :=
  ∀ (p : Nat.Primes) (a : PrimeSpectrum A), (p.val : A) ∈ a.asIdeal → G.I ≤ a.asIdeal →
    let fibre := a.asIdeal.Fiber P
    let inc : P →+* fibre := Algebra.TensorProduct.includeRight.toRingHom
    ∀ z : PrimeSpectrum fibre, (∀ x ∈ xs, inc x ∈ z.asIdeal) →
      RingTheory.Sequence.IsRegular (Localization.AtPrime z.asIdeal)
        (xs.map fun x => algebraMap fibre (Localization.AtPrime z.asIdeal) (inc x))

/-- Paper: Complete Definition II.1.3.2.1, p. 143. A flat finite-type λ-algebra P over the base
and an ordinary surjection P → R with an ordered list of fibrewise regular equations modulo IP. -/
structure Presentation (G : Prism A) (P : Type v) [CommRing P] [Algebra A P]
    (R : Type w) [CommRing R] [Algebra A R] where
  lambda : PreLambdaStructure P
  special : lambda.IsSpecial
  map_lambda (n : ℕ) (a : A) :
    lambda.lambda n (algebraMap A P a) = algebraMap A P (G.lambda.lambda n a)
  flat : Module.Flat A P
  finiteType : Algebra.FiniteType A P
  ε : P →ₐ[A] R
  onto : Function.Surjective ε
  equations : List P
  kernel : RingHom.ker ε.toRingHom = G.I.map (algebraMap A P) ⊔ Ideal.span {x | x ∈ equations}
  regular : FibreRegular G equations

namespace Presentation

variable (Q : Presentation G P R) (N : Normalized G)
local instance instFactPrimeDivisionsExact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
local notation "Sₚ[" p "]" => Algebra.algebraMapSubmonoid P (N.primeDenoms p)
local notation "Lₚ[" p "]" => Localization (Sₚ[p])
local notation "S₀" => Algebra.algebraMapSubmonoid P N.denoms
local notation "L" => Localization S₀
local notation "Vars" => Fin Q.equations.length × ℕ
local notation "Free" => MvPolynomial Vars P

/-- Paper: Complete Definition II.1.3.2.1, p. 143. The kernel K of the presentation. -/
def K : Ideal P := RingHom.ker Q.ε.toRingHom

theorem K_def : Q.K = RingHom.ker Q.ε.toRingHom := by rfl

/-- Paper: Complete Definition II.1.3.1.1, p. 142. The pth Adams map on P. -/
def phi (p : Nat.Primes) : P →+* P := Q.special.adamsRingHom p.property.ne_zero

theorem phi_apply (p : Nat.Primes) (x : P) : Q.phi p x = Q.lambda.adams p.val x :=
  congrFun (Q.special.coe_adamsRingHom p.property.ne_zero) x

section

private theorem sw328_45_phi_algebraMap (p : Nat.Primes) (a : A) :
    Q.phi p (algebraMap A P a) = algebraMap A P (G.psi p.val p.property.ne_zero a) := by
  rw [phi_apply, Prism.psi_apply]
  simp only [PreLambdaStructure.adams_eq_aeval_lambdaAdamsPoly]
  rw [← RingHom.toIntAlgHom_coe, MvPolynomial.comp_aeval_apply]
  simp only [RingHom.toIntAlgHom_coe, Q.map_lambda]

private theorem sw328_45_primePhi_isUnit (p : Nat.Primes) (s : Sₚ[p]) :
    IsUnit (((algebraMap P (Lₚ[p])).comp (Q.phi p)) s.val) := by
  have hm (a : A) (ha : a ∈ N.primeDenoms p) : IsUnit (algebraMap P (Lₚ[p]) (algebraMap A P a)) :=
    IsLocalization.map_units (Lₚ[p]) (⟨_, a, ha, rfl⟩ : Sₚ[p])
  have h : N.primeDenoms p ≤ (IsUnit.submonoid (Lₚ[p])).comap
      (((algebraMap P (Lₚ[p])).comp (algebraMap A P)).comp (G.psi p.val p.property.ne_zero)) := by
    refine Submonoid.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ rfl
      change IsUnit (algebraMap P (Lₚ[p]) (algebraMap A P (G.psi p.val p.property.ne_zero (p.val : A))))
      rw [map_natCast]
      exact hm _ (Submonoid.subset_closure (Or.inl rfl))
    · rintro _ ⟨a, rfl⟩
      obtain ⟨c, hc⟩ := psi_denom N p a
      have hu := hm _ (Submonoid.subset_closure (Or.inr ⟨a + 1, rfl⟩))
      dsimp only at hu
      rw [hc, map_mul, map_mul] at hu
      exact isUnit_of_mul_isUnit_left hu
  obtain ⟨_, a, ha, rfl⟩ := s
  rw [RingHom.comp_apply, sw328_45_phi_algebraMap]
  exact h ha

end

/-- Paper: Complete Definition II.1.3.1.1, p. 142. The extension of φₚ to the localization
inverting p and all of the prime-power generators at p. -/
def primePhi (p : Nat.Primes) : Lₚ[p] →+* Lₚ[p] :=
  IsLocalization.lift (M := Sₚ[p]) (sw328_45_primePhi_isUnit Q N p)

theorem primePhi_algebraMap (p : Nat.Primes) (x : P) :
    Q.primePhi N p (algebraMap P (Lₚ[p]) x) = algebraMap P (Lₚ[p]) (Q.phi p x) :=
  IsLocalization.lift_eq (sw328_45_primePhi_isUnit Q N p) x

/-- Paper: Complete Definition II.1.3.1.1, p. 142. The p-derivation (φₚ(z) − z^p)/p
on the localization in which p is a unit. -/
def primeDelta (p : Nat.Primes) (z : Lₚ[p]) : Lₚ[p] :=
  Ring.inverse (p.val : Lₚ[p]) * (Q.primePhi N p z - z ^ p.val)

theorem primeDelta_apply (p : Nat.Primes) (z : Lₚ[p]) :
    Q.primeDelta N p z = Ring.inverse (p.val : Lₚ[p]) * (Q.primePhi N p z - z ^ p.val) := by rfl

theorem primeDelta_mul (p : Nat.Primes) (z : Lₚ[p]) :
    (p.val : Lₚ[p]) * Q.primeDelta N p z = Q.primePhi N p z - z ^ p.val := by
  have hp : IsUnit (p.val : Lₚ[p]) := by
    have := IsLocalization.map_units (Lₚ[p]) (⟨_, (p.val : A),
      Submonoid.subset_closure (Or.inl rfl), rfl⟩ : Sₚ[p])
    simpa only [map_natCast] using this
  rw [primeDelta_apply, Ring.mul_inverse_cancel_left _ _ hp]

/-- Paper: Complete Definition II.1.3.1.1, p. 142. The fraction φₚ(x)/dₚ. -/
def primeFraction (p : Nat.Primes) (x : P) : Lₚ[p] :=
  IsLocalization.mk' (Lₚ[p]) (Q.phi p x)
    (⟨_, ⟨N.d p.val, Submonoid.subset_closure (Or.inr ⟨0, by simp⟩), rfl⟩⟩ : Sₚ[p])

theorem mul_primeFraction (p : Nat.Primes) (x : P) :
    algebraMap P (Lₚ[p]) (algebraMap A P (N.d p.val)) * Q.primeFraction N p x =
      algebraMap P (Lₚ[p]) (Q.phi p x) :=
  IsLocalization.mk'_spec' (Lₚ[p]) (Q.phi p x)
    (⟨_, ⟨N.d p.val, Submonoid.subset_closure (Or.inr ⟨0, by simp⟩), rfl⟩⟩ : Sₚ[p])

/-- Paper: Complete Definition II.1.3.1.1, p. 142. The δₚ-stable algebra Fₚ generated by
the fractions of the elements of K. -/
@[expose] def primeFractions (p : Nat.Primes) : Subalgebra P (Lₚ[p]) :=
  sInf {B | (∀ x ∈ Q.K, Q.primeFraction N p x ∈ B) ∧ ∀ z ∈ B, Q.primeDelta N p z ∈ B}

/-- Paper: Complete Definition II.1.3.1.1, p. 142. The canonical map from the primewise
localization to the common localization S⁻¹P. -/
def primeInclude (p : Nat.Primes) : Lₚ[p] →ₐ[P] L :=
  IsLocalization.liftAlgHom (M := Sₚ[p]) (f := Algebra.ofId P L) fun s =>
    IsLocalization.map_units L (⟨s.val, Submonoid.monotone_map (N.primeDenoms_le p) s.property⟩ : S₀)

theorem primeInclude_mk (p : Nat.Primes) (x : P) (s : Sₚ[p]) :
    primeInclude (P := P) N p (IsLocalization.mk' (Lₚ[p]) x s) =
      IsLocalization.mk' L x (⟨s.val, Submonoid.monotone_map (N.primeDenoms_le p) s.property⟩ : S₀) := by
  apply IsLocalization.eq_mk'_iff_mul_eq.mpr
  rw [← (primeInclude (P := P) N p).commutes s.val, ← map_mul, IsLocalization.mk'_spec,
    AlgHom.commutes]

/-- Paper: Complete Definition II.1.3.1.1, p. 142. The prime-power Adams algebra F generated
inside S⁻¹P by the images of all the primewise fraction algebras. -/
@[expose] def fractions : Subalgebra P L :=
  Algebra.adjoin P (⋃ p : Nat.Primes, primeInclude (P := P) N p '' (Q.primeFractions N p : Set _))

local notation "F" => Q.fractions N

section

open MvPolynomial

private theorem sw328_45_polynomial_closure {B : Type*} [CommRing B] (σ : Type*) :
    Subring.closure (Set.range (C : B → MvPolynomial σ B) ∪ Set.range X) = ⊤ := by
  have hmem (z : MvPolynomial σ B) :
      z ∈ Subring.closure (Set.range (C : B → MvPolynomial σ B) ∪ Set.range X) := by
    induction z using MvPolynomial.induction_on with
    | C x => exact Subring.subset_closure (Or.inl ⟨x, rfl⟩)
    | add _ _ hx hy => exact add_mem hx hy
    | mul_X _ i hx => exact mul_mem hx (Subring.subset_closure (Or.inr ⟨i, rfl⟩))
  exact top_unique fun z _ => hmem z

private theorem sw328_45_regular_polynomial_delta {q : ℕ} [Fact q.Prime]
    {B : Type*} [CommRing B] [DeltaRing q B] (hB : IsLeftRegular (q : B)) (σ : Type*) :
    ∃ d : DeltaRing q (MvPolynomial (σ × ℕ) B),
      (∀ x : B, d.delta (C x) = C (DeltaRing.delta q x)) ∧
      ∀ i : σ × ℕ, d.delta (X i) = X (i.1, i.2 + 1) := by
  let M := MvPolynomial (σ × ℕ) B
  let φ : M →+* M := eval₂Hom (C.comp (DeltaRing.frobenius q B)) fun i =>
    X i ^ q + (q : M) * X (i.1, i.2 + 1)
  have hC (x : B) : φ (C x) = C x ^ q + (q : M) * C (DeltaRing.delta q x) := by
    rw [eval₂Hom_C, RingHom.comp_apply, DeltaRing.frobenius_apply, map_add, map_pow,
      map_mul, map_natCast]
  have hX (i : σ × ℕ) : φ (X i) = X i ^ q + (q : M) * X (i.1, i.2 + 1) :=
    eval₂Hom_X' _ _ _
  have hφ : DeltaRing.IsFrobeniusLift q φ :=
    DeltaRing.isFrobeniusLift_of_closure_eq_top (sw328_45_polynomial_closure (B := B) (σ × ℕ)) φ (by
      rintro _ (⟨x, rfl⟩ | ⟨i, rfl⟩)
      · rw [hC, add_sub_cancel_left]
        exact dvd_mul_right _ _
      · rw [hX, add_sub_cancel_left]
        exact dvd_mul_right _ _)
  have hreg : IsRegular (q : M) := by
    apply (Commute.isRegular_iff (Commute.all (q : M))).mpr
    intro x y hxy
    apply MvPolynomial.ext
    intro i
    apply hB
    have hxy' : (C (q : B) * x : M) = C (q : B) * y := by
      simpa only [C_eq_natCast] using hxy
    exact (coeff_C_mul i (q : B) x).symm.trans
      ((congrArg (fun z : M => z.coeff i) hxy').trans (coeff_C_mul i (q : B) y))
  let δ := DeltaRing.ofFrobeniusLift hreg φ hφ
  have hδ (z y : M) (hy : φ z = z ^ q + (q : M) * y) : δ.delta z = y :=
    hreg.left ((DeltaRing.natCast_mul_delta_ofFrobeniusLift hreg φ hφ z).trans
      (by rw [hy, add_sub_cancel_left]))
  exact ⟨δ, fun x => hδ _ _ (hC x), fun i => hδ _ _ (hX i)⟩

end

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. The p-derivation on the free polynomial algebra
extends the p-derivation of P and shifts each formal variable to its next iterate. -/
theorem freeDelta_exists (N : Normalized G) (p : Nat.Primes) :
    ∃! δ : DeltaRing p.val Free,
      (∀ x : P, δ.delta (MvPolynomial.C x) = MvPolynomial.C (canonicalDelta Q.lambda p x)) ∧
      ∀ i : Vars, δ.delta (MvPolynomial.X i) = MvPolynomial.X (i.1, i.2 + 1) := by
  let : Module.Flat A P := Q.flat
  have hA : IsSMulRegular A (p.val : A) := by
    intro x y h
    exact N.torsionFree.eq_of_nsmul_eq_nsmul_of_addCommute p.property.ne_zero
      (AddCommute.all x y) (by simpa only [smul_eq_mul, nsmul_eq_mul] using h)
  have hP : IsLeftRegular (p.val : P) := by
    change Function.Injective (fun x : P => (p.val : P) * x)
    simpa only [map_natCast, IsSMulRegular, smul_eq_mul] using (hA.of_flat (S := P))
  obtain ⟨d, hd⟩ := canonicalDelta_isDeltaRing Q.lambda Q.special p
  let : DeltaRing p.val P := d
  obtain ⟨δ, hC, hX⟩ := sw328_45_regular_polynomial_delta hP (Fin Q.equations.length)
  have hC' (x : P) :
      δ.delta (MvPolynomial.C x) = MvPolynomial.C (canonicalDelta Q.lambda p x) := by
    rw [hC, hd]
  refine ⟨δ, ⟨hC', hX⟩, ?_⟩
  rintro δ' ⟨hC'', hX'⟩
  have he : @DeltaRing.IsDeltaMap p.val Free _ Free _ δ' δ (RingHom.id Free) := by
    let : DeltaRing p.val Free := δ'
    exact @DeltaRing.isDeltaMap_of_closure_eq_top p.val Free _ Free _ δ' δ _
      (sw328_45_polynomial_closure Vars) (RingHom.id Free) (by
        rintro _ (⟨x, rfl⟩ | ⟨i, rfl⟩)
        · exact (hC'' x).trans (hC' x).symm
        · exact (hX' i).trans (hX i).symm)
  apply DeltaRing.ext
  funext x
  exact @DeltaRing.IsDeltaMap.map_delta p.val Free _ Free _ δ' δ _ he x

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. The factor Uₚ is the free δₚ-algebra modulo the
δₚ-ideal generated by the equations dₚYᵢ − φₚ(fᵢ). -/
@[expose] def formalFactor (p : Nat.Primes) : CommAlgCat.{v} P :=
  letI := (Q.freeDelta_exists N p).exists.choose
  let relations : Ideal Free := Ideal.span (Set.range fun i : Fin Q.equations.length =>
    MvPolynomial.C (algebraMap A P (N.d p.val)) * MvPolynomial.X (i, 0) -
      MvPolynomial.C (Q.phi p (Q.equations.get i)))
  CommAlgCat.of P (Free ⧸ DeltaRing.deltaStabilization p.val relations)

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. The variable for the jth δₚ-iterate of Yᵢ in Uₚ. -/
@[expose] def formalVariable (p : Nat.Primes) (i : Fin Q.equations.length) (j : ℕ) :
    Q.formalFactor N p :=
  Ideal.Quotient.mk _ (MvPolynomial.X (i, j) : Free)

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. The ordinary tensor product U over P of the
primewise formal factors, expressed as their coproduct in commutative P-algebras. -/
@[expose] def formalTensor : CommAlgCat.{v} P := ∐ Q.formalFactor N

section

open MvPolynomial

private theorem de336_prime_isUnit (p : Nat.Primes) : IsUnit (p.val : Lₚ[p]) := by
  simpa only [map_natCast] using IsLocalization.map_units (Lₚ[p])
    (⟨_, (p.val : A), Submonoid.subset_closure (Or.inl rfl), rfl⟩ : Sₚ[p])

private theorem de336_phi_eq_pow_add_delta (p : Nat.Primes) (x : P) :
    Q.phi p x = x ^ p.val + p.val * canonicalDelta Q.lambda p x := by
  rw [phi_apply, adams_eq_pow_add_delta Q.lambda Q.special]

@[instance_reducible] private def de336_localDelta (p : Nat.Primes) : DeltaRing p.val (Lₚ[p]) :=
  DeltaRing.ofFrobeniusLift (de336_prime_isUnit N p).isRegular (Q.primePhi N p)
    ⟨fun _ => (isUnit_iff_dvd_one.mp (de336_prime_isUnit N p)).trans (one_dvd _)⟩

private theorem de336_localDelta_apply (p : Nat.Primes) (z : Lₚ[p]) :
    (de336_localDelta Q N p).delta z = Q.primeDelta N p z := by
  apply (de336_prime_isUnit N p).mul_left_cancel
  rw [Q.primeDelta_mul]
  exact DeltaRing.natCast_mul_delta_ofFrobeniusLift _ _ _ z

private theorem de336_primeDelta_algebraMap (p : Nat.Primes) (x : P) :
    Q.primeDelta N p (algebraMap P (Lₚ[p]) x) =
      algebraMap P (Lₚ[p]) (canonicalDelta Q.lambda p x) := by
  apply (de336_prime_isUnit N p).mul_left_cancel
  rw [Q.primeDelta_mul, Q.primePhi_algebraMap, de336_phi_eq_pow_add_delta,
    map_add, map_pow, map_mul, map_natCast, add_sub_cancel_left]

/-- The undifferentiated division equation indexed by one of the chosen generators. -/
private def de336_divisionRelation (p : Nat.Primes) (i : Fin Q.equations.length) : Free :=
  C (algebraMap A P (N.d p.val)) * X (i, 0) -
    C (Q.phi p (Q.equations.get i))

private def de336_relations (p : Nat.Primes) : Ideal Free :=
  Ideal.span (Set.range (de336_divisionRelation Q N p))

private def de336_factorMk (p : Nat.Primes) : Free →ₐ[P] Q.formalFactor N p :=
  let : DeltaRing p.val Free := (Q.freeDelta_exists N p).exists.choose
  Ideal.Quotient.mkₐ P (DeltaRing.deltaStabilization p.val (de336_relations Q N p))

private theorem de336_factorMk_surjective (p : Nat.Primes) :
    Function.Surjective (de336_factorMk Q N p) := by
  let : DeltaRing p.val Free := (Q.freeDelta_exists N p).exists.choose
  exact Ideal.Quotient.mkₐ_surjective P (DeltaRing.deltaStabilization p.val (de336_relations Q N p))

private def de336_variables (p : Nat.Primes) (i : Vars) : Lₚ[p] :=
  (Q.primeDelta N p)^[i.2] (Q.primeFraction N p (Q.equations.get i.1))

private theorem de336_variables_mem (p : Nat.Primes) (i : Vars) :
    de336_variables Q N p i ∈ Q.primeFractions N p := by
  rw [primeFractions, Algebra.mem_sInf]
  intro B hB
  obtain ⟨k, j⟩ := i
  have hk : Q.equations.get k ∈ Q.K := by
    rw [Q.K_def, Q.kernel]
    exact Ideal.mem_sup_right (Ideal.subset_span (List.get_mem _ _))
  show (Q.primeDelta N p)^[j] (Q.primeFraction N p (Q.equations.get k)) ∈ B
  induction j with
  | zero => exact hB.1 _ hk
  | succ j ih => rw [Function.iterate_succ_apply']; exact hB.2 _ ih

private theorem de336_factorEval_toLocalization (p : Nat.Primes) :
    ∃ g : Q.formalFactor N p →ₐ[P] Lₚ[p],
      g.comp (de336_factorMk Q N p) = aeval (de336_variables Q N p) := by
  let : DeltaRing p.val (Lₚ[p]) := de336_localDelta Q N p
  let : DeltaRing p.val Free := (Q.freeDelta_exists N p).exists.choose
  obtain ⟨hC, hX⟩ := (Q.freeDelta_exists N p).exists.choose_spec
  let g : Free →ₐ[P] Lₚ[p] := aeval (de336_variables Q N p)
  have gC (x : P) : g.toRingHom (C x) = algebraMap P (Lₚ[p]) x := aeval_C _ _
  have gX (i : Vars) : g.toRingHom (X i) = de336_variables Q N p i := aeval_X _ _
  have hg : DeltaRing.IsDeltaMap p.val g.toRingHom := by
    apply DeltaRing.isDeltaMap_of_closure_eq_top (sw328_45_polynomial_closure Vars)
    rintro _ (⟨x, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · rw [hC, gC, gC, de336_localDelta_apply, de336_primeDelta_algebraMap]
    · rw [hX, gX, gX, de336_localDelta_apply]
      exact Function.iterate_succ_apply' (Q.primeDelta N p) j _
  have hrel : de336_relations Q N p ≤ RingHom.ker g.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [de336_divisionRelation, map_sub, map_mul, gC, gC, gX]
    exact sub_eq_zero.mpr (Q.mul_primeFraction N p _)
  have hk : DeltaRing.deltaStabilization p.val (de336_relations Q N p) ≤ RingHom.ker g.toRingHom :=
    (ClosureOperator.IsClosed.closure_le_iff (DeltaRing.isClosed_deltaStabilization_iff.mpr
      hg.delta_mem_ker)).mpr hrel
  exact ⟨Ideal.Quotient.liftₐ _ g fun x hx => RingHom.mem_ker.mp (hk hx), rfl⟩

private theorem de336_factorEval_mem (p : Nat.Primes)
    (g : Q.formalFactor N p →ₐ[P] Lₚ[p])
    (hg : g.comp (de336_factorMk Q N p) = aeval (de336_variables Q N p))
    (x : Q.formalFactor N p) : primeInclude (P := P) N p (g x) ∈ F := by
  apply Algebra.subset_adjoin
  apply Set.mem_iUnion.mpr
  refine ⟨p, g x, ?_, rfl⟩
  obtain ⟨z, rfl⟩ := de336_factorMk_surjective Q N p x
  rw [← AlgHom.comp_apply, hg]
  have hle : (aeval (de336_variables Q N p)).range ≤ Q.primeFractions N p := by
    rw [aeval_range]
    exact Algebra.adjoin_le (Set.range_subset_iff.mpr (de336_variables_mem Q N p))
  exact hle ⟨z, rfl⟩

private theorem de336_factorAlgHom_ext {T : Type*} [CommRing T] [Algebra P T] (p : Nat.Primes)
    {f g : Q.formalFactor N p →ₐ[P] T}
    (h : ∀ i j, f (Q.formalVariable N p i j) = g (Q.formalVariable N p i j)) : f = g := by
  have he : f.comp (de336_factorMk Q N p) = g.comp (de336_factorMk Q N p) :=
    MvPolynomial.algHom_ext fun ⟨i, j⟩ => h i j
  apply AlgHom.ext
  intro x
  obtain ⟨z, rfl⟩ := de336_factorMk_surjective Q N p x
  exact DFunLike.congr_fun he z

end

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. Clause c1. The unique P-algebra map from U to F
sends every formal iterate to the corresponding iterate of the actual fraction. -/
theorem evaluation_exists :
    ∃! e : Q.formalTensor N →ₐ[P] F, ∀ (p : Nat.Primes) (i : Fin Q.equations.length) (j : ℕ),
      (e ((Sigma.ι (Q.formalFactor N) p).hom (Q.formalVariable N p i j))).val =
        primeInclude (P := P) N p
          ((Q.primeDelta N p)^[j] (Q.primeFraction N p (Q.equations.get i))) := by
  classical
  let g (p : Nat.Primes) := (de336_factorEval_toLocalization Q N p).choose
  have hg (p : Nat.Primes) := (de336_factorEval_toLocalization Q N p).choose_spec
  let f (p : Nat.Primes) : Q.formalFactor N p →ₐ[P] F :=
    ((primeInclude N p).comp (g p)).codRestrict F (de336_factorEval_mem Q N p (g p) (hg p))
  let d (p : Nat.Primes) : Q.formalFactor N p ⟶ CommAlgCat.of P F := CommAlgCat.ofHom (f p)
  let e := (Sigma.desc d).hom
  have he (p : Nat.Primes) (x : Q.formalFactor N p) :
      e ((Sigma.ι (Q.formalFactor N) p).hom x) = f p x :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Sigma.ι_comp_desc d p)) x
  have h (p : Nat.Primes) (i : Fin Q.equations.length) (j : ℕ) :
      (e ((Sigma.ι (Q.formalFactor N) p).hom (Q.formalVariable N p i j))).val =
        primeInclude (P := P) N p (de336_variables Q N p (i, j)) := by
    rw [he]
    have hx := DFunLike.congr_fun (hg p) (MvPolynomial.X (i, j))
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X] at hx
    exact congrArg (primeInclude N p) hx
  refine ⟨e, h, fun e' he' => ?_⟩
  suffices (CommAlgCat.ofHom e' : Q.formalTensor N ⟶ CommAlgCat.of P F) = CommAlgCat.ofHom e by
    exact congrArg CommAlgCat.Hom.hom this
  apply Sigma.hom_ext
  intro p
  apply CommAlgCat.hom_ext
  apply de336_factorAlgHom_ext Q N p
  intro i j
  exact Subtype.ext ((he' p i j).trans (h p i j).symm)

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. Evaluation of the formal divisions in F. -/
def evaluation : Q.formalTensor N →ₐ[P] F := (Q.evaluation_exists N).exists.choose

theorem evaluation_def : Q.evaluation N = (Q.evaluation_exists N).exists.choose := by rfl

theorem evaluation_apply (p : Nat.Primes) (i : Fin Q.equations.length) (j : ℕ) :
    (Q.evaluation N ((Sigma.ι (Q.formalFactor N) p).hom (Q.formalVariable N p i j))).val =
      primeInclude (P := P) N p
        ((Q.primeDelta N p)^[j] (Q.primeFraction N p (Q.equations.get i))) :=
  (Q.evaluation_exists N).exists.choose_spec p i j

section

private theorem de336_adjoin_deltaStable (p : Nat.Primes) {s : Set (Lₚ[p])}
    (hs : ∀ z ∈ s, Q.primeDelta N p z ∈ Algebra.adjoin P s)
    {z : Lₚ[p]} (hz : z ∈ Algebra.adjoin P s) :
    Q.primeDelta N p z ∈ Algebra.adjoin P s := by
  let B := Algebra.adjoin P s
  let : DeltaRing p.val (Lₚ[p]) := de336_localDelta Q N p
  induction hz using Algebra.adjoin_induction with
  | mem z hz => exact hs z hz
  | algebraMap x => rw [de336_primeDelta_algebraMap]; exact B.algebraMap_mem _
  | add x y hx hy hdx hdy =>
    have hc : DeltaRing.addCorrection p.val x y ∈ B := by
      have he := DeltaRing.map_addCorrection B.val ⟨x, hx⟩ ⟨y, hy⟩ (p := p.val)
      exact he ▸ Subtype.property _
    rw [← de336_localDelta_apply, DeltaRing.delta_add, de336_localDelta_apply, de336_localDelta_apply]
    exact B.add_mem (B.add_mem hdx hdy) hc
  | mul x y hx hy hdx hdy =>
    rw [← de336_localDelta_apply, DeltaRing.delta_mul, de336_localDelta_apply, de336_localDelta_apply]
    exact B.add_mem (B.add_mem (B.mul_mem (B.pow_mem hx _) hdy)
      (B.mul_mem (B.pow_mem hy _) hdx)) (B.mul_mem (B.mul_mem (B.natCast_mem _) hdx) hdy)

private theorem de336_fraction_ideal (p : Nat.Primes) (B : Subalgebra P (Lₚ[p])) :
    ∃ J : Ideal P, (∀ x, x ∈ J ↔ Q.primeFraction N p x ∈ B) ∧ G.I.map (algebraMap A P) ≤ J := by
  let φ := Q.phi p
  let q := algebraMap P (Lₚ[p])
  let d := algebraMap A P (N.d p.val)
  have hu : IsUnit (q d) := IsLocalization.map_units (Lₚ[p])
    (⟨_, N.d p.val, Submonoid.subset_closure (Or.inr ⟨0, by simp only [zero_add, pow_one]⟩), rfl⟩ : Sₚ[p])
  have hfrac (x : P) : q d * Q.primeFraction N p x = q (φ x) := Q.mul_primeFraction N p x
  let J : Ideal P :=
    { carrier := {x | Q.primeFraction N p x ∈ B}
      zero_mem' := by
        have h : Q.primeFraction N p 0 = 0 := hu.mul_left_cancel (by rw [hfrac, map_zero, map_zero, mul_zero])
        exact show Q.primeFraction N p 0 ∈ B from h.symm ▸ B.zero_mem
      add_mem' := by
        intro x y hx hy
        have h : Q.primeFraction N p (x + y) = Q.primeFraction N p x + Q.primeFraction N p y :=
          hu.mul_left_cancel (by rw [mul_add, hfrac, hfrac, hfrac, map_add, map_add])
        exact show Q.primeFraction N p (x + y) ∈ B from h.symm ▸ B.add_mem hx hy
      smul_mem' := by
        intro a x hx
        have h : Q.primeFraction N p (a * x) = q (φ a) * Q.primeFraction N p x :=
          hu.mul_left_cancel (by rw [hfrac, map_mul, map_mul, mul_left_comm, hfrac])
        exact show Q.primeFraction N p (a * x) ∈ B from h.symm ▸ B.mul_mem (B.algebraMap_mem _) hx }
  refine ⟨J, fun _ => Iff.rfl, Ideal.map_le_iff_le_comap.mpr ?_⟩
  intro x hx
  have hd : G.psi p.val p.property.ne_zero x ∈ Ideal.span {N.d p.val} := by
    rw [N.generates _ p.property.one_lt]
    exact G.map_I_le p.val p.property.one_lt (Ideal.mem_map_of_mem (G.psi p.val p.property.ne_zero) hx)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hd
  have hmap := sw328_45_phi_algebraMap Q p x
  have h : Q.primeFraction N p (algebraMap A P x) = q (algebraMap A P y) :=
    hu.mul_left_cancel (by rw [hfrac, show φ (algebraMap A P x) = _ from hmap, hy, map_mul, map_mul])
  exact show Q.primeFraction N p (algebraMap A P x) ∈ B from h.symm ▸ B.algebraMap_mem _

private theorem de336_primeFractions_eq_range (p : Nat.Primes) :
    Q.primeFractions N p = (MvPolynomial.aeval (de336_variables Q N p)).range := by
  rw [MvPolynomial.aeval_range]
  let s := Set.range (de336_variables Q N p)
  apply le_antisymm
  · rw [primeFractions]
    apply sInf_le
    have hs : ∀ z ∈ s, Q.primeDelta N p z ∈ Algebra.adjoin P s := by
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact Algebra.subset_adjoin ⟨(i, j + 1), Function.iterate_succ_apply' (Q.primeDelta N p) j _⟩
    refine ⟨?_, fun _ hz => de336_adjoin_deltaStable Q N p hs hz⟩
    obtain ⟨J, hJ, hI⟩ := de336_fraction_ideal Q N p (Algebra.adjoin P s)
    have hK : Q.K ≤ J := by
      rw [Q.K_def, Q.kernel]
      refine sup_le hI (Ideal.span_le.mpr fun x hx => (hJ x).mpr ?_)
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (show x ∈ Q.equations from hx)
      exact Algebra.subset_adjoin ⟨(i, 0), rfl⟩
    exact fun x hx => (hJ x).mp (hK hx)
  · exact Algebra.adjoin_le (Set.range_subset_iff.mpr (de336_variables_mem Q N p))

end

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. Clause c2. Evaluation onto the fraction algebra
is surjective. -/
theorem evaluation_surjective : Function.Surjective (Q.evaluation N) := by
  let g := (Subalgebra.val F).comp (Q.evaluation N)
  have hle : F ≤ g.range := by
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy, rfl⟩ := hp
    rw [de336_primeFractions_eq_range] at hy
    obtain ⟨z, rfl⟩ := hy
    let ι := (Sigma.ι (Q.formalFactor N) p).hom
    let f := g.comp (ι.comp (de336_factorMk Q N p))
    have he : f = (primeInclude N p).comp (MvPolynomial.aeval (de336_variables Q N p)) := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i, j⟩
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
      exact Q.evaluation_apply N p i j
    exact ⟨ι (de336_factorMk Q N p z), DFunLike.congr_fun he z⟩
  intro x
  obtain ⟨y, hy⟩ := hle x.property
  exact ⟨y, Subtype.ext hy⟩

section

private def sw328_45_reduce {B C : Type*} [CommRing B] [CommRing C] [Algebra P B] [Algebra P C]
    (J : Ideal A) (f : B →ₐ[P] C) :
    (B ⧸ J.map ((algebraMap P B).comp (algebraMap A P))) →+*
      (C ⧸ J.map ((algebraMap P C).comp (algebraMap A P))) :=
  Ideal.quotientMap _ f.toRingHom (by
    refine Ideal.map_le_iff_le_comap.mp ?_
    rw [Ideal.map_map]
    apply le_of_eq
    congr 1
    exact RingHom.ext fun a => f.commutes (algebraMap A P a))

end

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. The map induced by evaluation on the quotients
where I^b vanishes. -/
def evaluationModI (b : ℕ+) :=
  sw328_45_reduce (G.I ^ b.val) (Q.evaluation N)

theorem evaluationModI_mk (b : ℕ+) (x : Q.formalTensor N) :
    Q.evaluationModI N b (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Q.evaluation N x) := by rfl

/-! ### Flatness along the special fibre

The finite stages of the δ-ideal are generated by ordinary iterates of the division equations.
The fibre calculation uses these coordinates, as in `Adams.Divisions`, and the same local
criterion for a regular sequence used in the paper. -/

section

open scoped nonZeroDivisors

private def de336_iteratedDenom (p : Nat.Primes) (n : ℕ) : A :=
  (G.psi p.val p.property.ne_zero)^[n] (N.d p.val)

private theorem de336_iteratedDenom_dvd (p : Nat.Primes) (n : ℕ) :
    de336_iteratedDenom N p n ∣ N.d (p.val ^ (n + 1)) := by
  induction n with
  | zero => simp only [zero_add, pow_one, de336_iteratedDenom, Function.iterate_zero_apply, dvd_refl]
  | succ n ih =>
    have h := (map_dvd (G.psi p.val p.property.ne_zero) ih).trans (psi_denom N p n)
    simpa only [de336_iteratedDenom, Function.iterate_succ_apply'] using h

private theorem de336_denominator_jet_residue (p : Nat.Primes) (j : ℕ) :
    Ideal.Quotient.mk G.I (de336_iteratedDenom N p j) = (p.val : A ⧸ G.I) := by
  induction j with
  | zero => simpa only [de336_iteratedDenom, Function.iterate_zero_apply, zero_add, pow_one] using
      N.residue_primePow p 0
  | succ j ih =>
    let φ := G.psi p.val p.property.ne_zero
    let ψ := Ideal.quotientMap G.I φ (Ideal.map_le_iff_le_comap.mp (N.psi_I _ p.property.ne_zero))
    exact (congrArg (Ideal.Quotient.mk G.I) (Function.iterate_succ_apply' φ j (N.d p.val))).trans
      ((congrArg ψ ih).trans (map_natCast ψ _))

private theorem de336_denoms_regular : N.denoms ≤ nonZeroDivisors A := by
  refine Submonoid.closure_le.mpr (Set.union_subset ?_ ?_)
  · rintro _ ⟨z, hz, rfl⟩
    change (z : A) ∈ nonZeroDivisors A
    apply mem_nonZeroDivisors_iff_right.mpr
    intro x hx
    let : IsAddTorsionFree A := N.torsionFree
    apply (IsAddTorsionFree.zsmul_eq_zero_iff_right hz).mp
    simpa only [zsmul_eq_mul, mul_comm] using hx
  · rintro _ ⟨n, hn, rfl⟩
    exact isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp (N.regular n hn))

private theorem de336_primeDenoms_outside (q : PrimeSpectrum A) (hq : G.I ≤ q.asIdeal)
    (ℓ : Nat.Primes) (hℓ : (ℓ.val : A) ∉ q.asIdeal) :
    N.primeDenoms ℓ ≤ q.asIdeal.primeCompl := by
  refine Submonoid.closure_le.mpr (Set.union_subset ?_ ?_)
  · rintro _ rfl
    exact hℓ
  · rintro _ ⟨j, rfl⟩ hd
    apply hℓ
    have hsub := hq (Ideal.Quotient.eq.mp ((N.residue_primePow ℓ j).trans
      (map_natCast (Ideal.Quotient.mk G.I) ℓ.val).symm))
    simpa only [sub_sub_cancel] using q.asIdeal.sub_mem hd hsub

private theorem de336_factorHom_ext_of_units (p : Nat.Primes) {T : Type*} [CommRing T] [Algebra P T]
    (hu : ∀ s : Sₚ[p], IsUnit (algebraMap P T s.val))
    (f g : Q.formalFactor N p →ₐ[P] T) : f = g := by
  let B := Q.formalFactor N p
  let : DeltaRing p.val Free := (Q.freeDelta_exists N p).exists.choose
  let : DeltaRing p.val B := DeltaRing.instDeltaRingQuotientDeltaStabilization
    (I := de336_relations Q N p)
  let φ := DeltaRing.frobenius p.val B
  let φn : ℕ → B →+* B := Nat.rec (RingHom.id B) fun _ prev => prev.comp φ
  have hφ (a : P) : φ (algebraMap P B a) = algebraMap P B (Q.phi p a) := by
    have hδ := DeltaRing.delta_mk_deltaStabilization (p := p.val) (de336_relations Q N p)
      (MvPolynomial.C a)
    rw [(Q.freeDelta_exists N p).exists.choose_spec.1] at hδ
    rw [de336_phi_eq_pow_add_delta Q, map_add, map_mul, map_pow, map_natCast]
    rw [DeltaRing.frobenius_apply]
    exact congrArg (fun y : B => (algebraMap P B a) ^ p.val + p.val * y) hδ
  let ψ := Q.phi p
  have hφn (n : ℕ) (a : P) :
      φn n (algebraMap P B a) = algebraMap P B (ψ^[n] a) := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      change φn n (φ (algebraMap P B a)) = _
      rw [hφ, Function.iterate_succ_apply]
      exact ih (ψ a)
  have hd (n : ℕ) : ψ^[n] (algebraMap A P (N.d p.val)) =
      algebraMap A P (de336_iteratedDenom N p n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, sw328_45_phi_algebraMap]
      exact congrArg (algebraMap A P) (Function.iterate_succ_apply' _ _ _).symm
  have hp : IsUnit (p.val : T) := by
    simpa only [map_natCast] using hu
      ⟨_, (p.val : A), Submonoid.subset_closure (Or.inl rfl), rfl⟩
  have hX (i : Fin Q.equations.length) (j n : ℕ) :
      f (φn n (Q.formalVariable N p i j)) = g (φn n (Q.formalVariable N p i j)) := by
    induction j generalizing n with
    | zero =>
      have hr : algebraMap P B (algebraMap A P (N.d p.val)) * Q.formalVariable N p i 0 =
          algebraMap P B (Q.phi p (Q.equations.get i)) := by
        apply sub_eq_zero.mp
        exact DeltaRing.mk_deltaStabilization_eq_zero (p := p.val) (I := de336_relations Q N p)
          (Ideal.subset_span ⟨i, rfl⟩)
      have he := congrArg (φn n) hr
      rw [map_mul, hφn, hφn, hd] at he
      have coeff (m : B →ₐ[P] T) :
          algebraMap P T (algebraMap A P (de336_iteratedDenom N p n)) * m (φn n (Q.formalVariable N p i 0)) =
            algebraMap P T (ψ^[n] (Q.phi p (Q.equations.get i))) := by
        rw [← m.commutes, ← m.commutes, ← map_mul, he]
      have hf := coeff f
      have hg := coeff g
      obtain ⟨c, hc⟩ := de336_iteratedDenom_dvd N p n
      have hunit := hu ⟨_, _, Submonoid.subset_closure (Or.inr ⟨n, rfl⟩), rfl⟩
      change IsUnit (algebraMap P T (algebraMap A P (N.d (p.val ^ (n + 1))))) at hunit
      rw [hc, map_mul, map_mul] at hunit
      exact (isUnit_of_mul_isUnit_left hunit).mul_left_cancel (hf.trans hg.symm)
    | succ j ih =>
      let x := Q.formalVariable N p i j
      have hδ : DeltaRing.delta p.val x = Q.formalVariable N p i (j + 1) := by
        rw [show DeltaRing.delta p.val x = de336_factorMk Q N p (DeltaRing.delta p.val (MvPolynomial.X (i,j))) from
          DeltaRing.delta_mk_deltaStabilization (p := p.val) (de336_relations Q N p) _,
          (Q.freeDelta_exists N p).exists.choose_spec.2 (i, j)]
        rfl
      have hs : φ x = x ^ p.val + p.val * Q.formalVariable N p i (j + 1) := by
        rw [DeltaRing.frobenius_apply, hδ]
      have hf := congrArg f (congrArg (φn n) hs)
      have hg := congrArg g (congrArg (φn n) hs)
      simp only [map_add, map_pow, map_mul, map_natCast] at hf hg
      have he := hf.symm.trans ((ih (n + 1)).trans hg)
      rw [ih n] at he
      exact hp.mul_left_cancel (add_left_cancel he)
  exact de336_factorAlgHom_ext Q N p (fun i j => hX i j 0)

/-- After inverting the denominators, maps out of every formal factor agree on its
variables. Consequently each element in the evaluation kernel has a denominator annihilator. -/
private theorem de336_evaluation_ker_torsion {x : Q.formalTensor N}
    (hx : Q.evaluation N x = 0) :
    ∃ s : N.denoms, algebraMap P (Q.formalTensor N) (algebraMap A P s.val) * x = 0 := by
  let B := Q.formalTensor N
  let S := (S₀).map (algebraMap P B)
  let T := Localization S
  let i := IsScalarTower.toAlgHom P B T
  have hu (s : S₀) : IsUnit (algebraMap P T s.val) := by
    rw [IsScalarTower.algebraMap_apply P B T]
    exact IsLocalization.map_units T (⟨_, s.val, s.property, rfl⟩ : S)
  let k : L →ₐ[P] T :=
    { toRingHom := IsLocalization.lift hu
      commutes' := IsLocalization.lift_eq hu }
  let v := (k.comp (Subalgebra.val F)).comp (Q.evaluation N)
  have he : (CommAlgCat.ofHom i : B ⟶ CommAlgCat.of P T) = CommAlgCat.ofHom v := by
    apply Sigma.hom_ext
    intro p
    apply CommAlgCat.hom_ext
    exact de336_factorHom_ext_of_units Q N p (fun s => hu ⟨_, Submonoid.monotone_map (N.primeDenoms_le p) s.property⟩) _ _
  have hx' : algebraMap B T x = 0 :=
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom he) x).trans
      (by change (k.comp (Subalgebra.val F)) (Q.evaluation N x) = 0
          rw [hx, map_zero])
  obtain ⟨⟨_, y, ⟨s, hs, rfl⟩, rfl⟩, hy⟩ := (IsLocalization.map_eq_zero_iff S T x).mp hx'
  exact ⟨⟨s, hs⟩, hy⟩

private theorem de336_primes_isCoprime (p ℓ : Nat.Primes) (hne : ℓ ≠ p) :
    IsCoprime (p.val : A) (ℓ.val : A) := by
  have hc := (Nat.coprime_primes p.property ℓ.property).mpr (fun h => hne (Subtype.ext h.symm))
  simpa only [map_natCast] using hc.isCoprime.map (Int.castRingHom A)

private theorem de336_exists_primeDenoms_outside (q : PrimeSpectrum A) (hq : G.I ≤ q.asIdeal) :
    ∃ p : Nat.Primes, ∀ ℓ : Nat.Primes, ℓ ≠ p → ∀ s ∈ N.primeDenoms ℓ, s ∉ q.asIdeal := by
  classical
  by_cases h : ∃ p : Nat.Primes, (p.val : A) ∈ q.asIdeal
  · obtain ⟨p, hp⟩ := h
    refine ⟨p, fun ℓ hn => de336_primeDenoms_outside N q hq ℓ ?_⟩
    exact Ideal.IsPrime.notMem_of_isCoprime_of_mem (de336_primes_isCoprime p ℓ hn) hp
  · exact ⟨⟨2, Nat.prime_two⟩, fun ℓ _ => de336_primeDenoms_outside N q hq ℓ (fun hℓ => h ⟨ℓ, hℓ⟩)⟩

private def de336_orderRelations {B σ : Type*} [CommRing B] {q : ℕ} [DeltaRing q B]
    (r : σ → B) (n : ℕ) : Ideal B :=
  Ideal.span {x | ∃ i j, j ≤ n ∧ (DeltaRing.delta q)^[j] (r i) = x}

private theorem de336_orderRelations_mono {B σ : Type*} [CommRing B] {q : ℕ} [DeltaRing q B]
    (r : σ → B) : Monotone (de336_orderRelations (q := q) r) := by
  intro n m h
  exact Ideal.span_mono fun x ⟨i, j, hj, he⟩ => ⟨i, j, hj.trans h, he⟩

private theorem de336_stabilization_eq_iSup {B σ : Type*} [CommRing B] (q : ℕ) [DeltaRing q B]
    (r : σ → B) : DeltaRing.deltaStabilization q (Ideal.span (Set.range r)) =
      ⨆ n, de336_orderRelations (q := q) r n := by
  let δ := DeltaRing.delta q (A := B)
  let S : Set B := {x | ∃ i j, δ^[j] (r i) = x}
  have he : Ideal.span S = ⨆ n, de336_orderRelations (q := q) r n := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, j, rfl⟩
      exact (le_iSup (de336_orderRelations (q := q) r) j) (Ideal.subset_span ⟨i, j, le_rfl, rfl⟩)
    · exact iSup_le fun n => Ideal.span_mono fun _ ⟨i, j, _, h⟩ => ⟨i, j, h⟩
  rw [← he]
  apply le_antisymm
  · apply (ClosureOperator.IsClosed.closure_le_iff ((DeltaRing.isClosed_deltaStabilization_iff (p := q) (J := Ideal.span S)).mpr
      (DeltaRing.forall_delta_mem_span_iff.mpr (by
        rintro _ ⟨i, j, rfl⟩
        exact Ideal.subset_span ⟨i, j+1, Function.iterate_succ_apply' δ j _⟩)))).mpr
    exact Ideal.span_mono fun _ ⟨i, h⟩ => ⟨i, 0, h⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, j, rfl⟩
    exact DeltaRing.iterate_delta_mem_deltaStabilization (p := q)
      (Ideal.subset_span (Set.mem_range_self i)) j

private theorem de336_flat_quotient_iSup {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (J : ℕ → Ideal B) (hm : Monotone J) (hf : ∀ n, ((Ideal.Quotient.mk (J n)).comp f).Flat) :
    ((Ideal.Quotient.mk (⨆ n, J n)).comp f).Flat := by
  let := f.toAlgebra
  let K := ⨆ n, J n
  let π (I : Ideal B) := (Ideal.Quotient.mkₐ A I).toLinearMap
  apply Module.Flat.of_forall_isTrivialRelation (R := A) (M := B ⧸ K)
  intro l a x hx
  choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
  have h0 : π K (∑ i, a i • y i) = 0 := by
    rw [map_sum]
    simpa only [map_smul, π, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, hy] using hx
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hm.directed_le).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hrel : ∑ i, a i • π (J n) (y i) = 0 := by
    have he : π (J n) (∑ i, a i • y i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hn
    simpa only [map_sum, map_smul] using he
  have : Module.Flat A (B ⧸ J n) := hf n
  obtain ⟨k, b, z, he, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := a) (x := fun i => π (J n) (y i)) hrel
  let g := (Ideal.quotientMapₐ K (AlgHom.id A B) (show J n ≤ K from le_iSup J n)).toLinearMap
  refine ⟨k, b, fun j => g (z j), fun i => ?_, hz⟩
  calc x i = g (π (J n) (y i)) := (hy i).symm
    _ = _ := by
      have h : π (J n) (y i) = _ := he i
      rw [h, map_sum]
      simp only [map_smul]

private theorem de336_flat_localized_stabilization {A B σ : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (p : ℕ) [DeltaRing p B] (r : σ → B)
    (q : PrimeSpectrum (B ⧸ DeltaRing.deltaStabilization p (Ideal.span (Set.range r)))) :
    let J := DeltaRing.deltaStabilization p (Ideal.span (Set.range r))
    let z := q.asIdeal.comap (Ideal.Quotient.mk J)
    let W := Localization.AtPrime z
    let l := algebraMap B W
    (∀ n, ((Ideal.Quotient.mk ((de336_orderRelations (q := p) r n).map l)).comp (l.comp f)).Flat) →
      ((algebraMap (B ⧸ J) (Localization.AtPrime q.asIdeal)).comp ((Ideal.Quotient.mk J).comp f)).Flat := by
  let J := DeltaRing.deltaStabilization p (Ideal.span (Set.range r))
  let z := q.asIdeal.comap (Ideal.Quotient.mk J)
  let W := Localization.AtPrime z
  let l := algebraMap B W
  let V := W ⧸ J.map l
  let T₁ := Localization.AtPrime q.asIdeal
  dsimp only
  intro h
  have : IsLocalization.AtPrime V q.asIdeal := isLocalization_atPrime_quotient z W J q.asIdeal rfl
  let e := IsLocalization.algEquiv q.asIdeal.primeCompl V T₁
  have hflat : ((Ideal.Quotient.mk (J.map l)).comp (l.comp f)).Flat := by
    have he : J.map l = ⨆ n, (de336_orderRelations (q := p) r n).map l := by
      exact (congrArg (Ideal.map l) (de336_stabilization_eq_iSup p r)).trans (Ideal.map_iSup ..)
    rw [he]
    exact de336_flat_quotient_iSup _ _ (fun _ _ h => Ideal.map_mono (de336_orderRelations_mono r h)) h
  have he : e.toRingEquiv.toRingHom.comp ((Ideal.Quotient.mk (J.map l)).comp (l.comp f)) =
      (algebraMap (B ⧸ J) T₁).comp ((Ideal.Quotient.mk J).comp f) :=
    RingHom.ext fun x => e.commutes (Ideal.Quotient.mk J (f x))
  exact he ▸ hflat.comp (RingHom.Flat.of_bijective (f := e.toRingEquiv.toRingHom) e.bijective)


section
open DeltaRing
variable {A T₁ : Type*} [CommRing A] [CommRing T₁] {p : ℕ} [hp : Fact p.Prime] [DeltaRing p A]

omit [Fact p.Prime] [DeltaRing p A] in
private theorem de336_correction_mem_subring (B : Subring A) {a b : A}
    (ha : a ∈ B) (hb : b ∈ B) : addCorrection p a b ∈ B := by
  rw [addCorrection_def]
  apply B.neg_mem
  exact B.sum_mem fun i _ => B.mul_mem (B.mul_mem (B.pow_mem ha _) (B.pow_mem hb _)) (natCast_mem B _)

private def de336_jetLow (B : Subring A) (u : ℕ → A) (n : ℕ) : Subring A :=
  Subring.closure ((B : Set A) ∪ (u '' Set.Iio n))

private theorem de336_jetLow_mono (B : Subring A) (u : ℕ → A) {m n : ℕ} (h : m ≤ n) :
    de336_jetLow B u m ≤ de336_jetLow B u n :=
  Subring.closure_mono (Set.union_subset_union_right _ (Set.image_mono (Set.Iio_subset_Iio h)))

private theorem de336_jetLow_delta (B : Subring A) (hB : ∀ a ∈ B, delta p a ∈ B)
    (u : ℕ → A) (hu : ∀ n, delta p (u n) = u (n+1)) (n : ℕ)
    {z : A} (hz : z ∈ de336_jetLow B u n) : delta p z ∈ de336_jetLow B u (n+1) := by
  let K := de336_jetLow B u (n+1)
  have hle : de336_jetLow B u n ≤ K := de336_jetLow_mono B u (Nat.le_succ _)
  induction hz using Subring.closure_induction with
  | mem a ha =>
    rcases ha with h | ⟨i, hi, rfl⟩
    · exact Subring.subset_closure (Or.inl (hB _ h))
    · exact hu i ▸ Subring.subset_closure (Or.inr ⟨i+1, Nat.succ_lt_succ hi, rfl⟩)
  | zero => rw [delta_zero]; exact K.zero_mem
  | one => rw [delta_one]; exact K.zero_mem
  | add x y hx hy dx dy =>
    rw [delta_add]
    exact K.add_mem (K.add_mem dx dy) (de336_correction_mem_subring K (hle hx) (hle hy))
  | neg x hx dx =>
    rw [delta_neg]
    exact K.sub_mem (K.neg_mem dx) (de336_correction_mem_subring K (hle hx) (K.neg_mem (hle hx)))
  | mul x y hx hy dx dy =>
    rw [delta_mul]
    exact K.add_mem (K.add_mem (K.mul_mem (K.pow_mem (hle hx) _) dy)
      (K.mul_mem (K.pow_mem (hle hy) _) dx)) (K.mul_mem (K.mul_mem (natCast_mem K _) dx) dy)


/-- The last variable enters linearly with the iterated Frobenius of the denominator.
The remainder only involves strictly earlier variables. -/
private theorem de336_division_jet_lower (B : Subring A) (hB : ∀ a ∈ B, delta p a ∈ B)
    (d u : ℕ → A) (hd : ∀ n, d n ∈ B) (hφ : ∀ n, frobenius p A (d n) = d (n+1))
    (hu : ∀ n, delta p (u n) = u (n+1)) {b : A} (hb : b ∈ B) (n : ℕ) :
    ∃ z ∈ de336_jetLow B u n, (delta p)^[n] (d 0 * u 0 - b) = d n * u n + z := by
  induction n with
  | zero => exact ⟨-b, Subring.subset_closure (Or.inl (B.neg_mem hb)), sub_eq_add_neg ..⟩
  | succ n ih =>
    obtain ⟨z,hz,he⟩ := ih
    let K := de336_jetLow B u (n+1)
    have hn : u n ∈ K := Subring.subset_closure (Or.inr ⟨n, Nat.lt_succ_self _, rfl⟩)
    have hBK : B ≤ K := fun _ ha => Subring.subset_closure (Or.inl ha)
    refine ⟨(u n)^p * delta p (d n) + delta p z + addCorrection p (d n * u n) z,
      K.add_mem (K.add_mem (K.mul_mem (K.pow_mem hn _) (hBK (hB _ (hd n)))) (de336_jetLow_delta B hB u hu _ hz))
        (de336_correction_mem_subring K (K.mul_mem (hBK (hd n)) hn) (de336_jetLow_mono B u (Nat.le_succ _) hz)), ?_⟩
    rw [Function.iterate_succ_apply', he, delta_add, delta_mul, hu, ← hφ, frobenius_apply]
    ring

private theorem de336_jetLow_image (g : A →+* T₁) (B : Subring A) (u : ℕ → A) (n : ℕ)
    (K : Subring T₁) (hc : ∀ a ∈ B, g a ∈ K) (hx : ∀ i < n, g (u i) ∈ K) :
    de336_jetLow B u n ≤ K.comap g := by
  apply Subring.closure_le.mpr
  rintro a (ha|⟨i, hi, rfl⟩)
  · exact hc _ ha
  · exact hx i hi

/-- Modulo p the derivative of a lower-order polynomial has degree at most one
in the next symbol. This also covers p = 2. -/
private theorem de336_jetLow_delta_affine (B : Subring A) (hB : ∀ a ∈ B, delta p a ∈ B)
    (u : ℕ → A) (hu : ∀ n, delta p (u n) = u (n+1)) (n : ℕ)
    (g : A →+* T₁) (hpL : (p:T₁) = 0) (K : Subring T₁)
    (hc : ∀ a ∈ B, g a ∈ K) (hx : ∀ i < n, g (u i) ∈ K)
    {z : A} (hz : z ∈ de336_jetLow B u n) :
    ∃ a ∈ K, ∃ b ∈ K, g (delta p z) = a * g (u n) + b := by
  have hlo := de336_jetLow_image g B u n K hc hx
  have const {y : T₁} (hy : y ∈ K) : ∃ a ∈ K, ∃ b ∈ K, y = a*g (u n)+b :=
    ⟨0, K.zero_mem, y, hy, by rw [zero_mul, zero_add]⟩
  induction hz using Subring.closure_induction with
  | mem z hz =>
    rcases hz with h | ⟨i, hi, rfl⟩
    · exact const (hc _ (hB _ h))
    · rw [hu]
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h|h
      · exact const (hx _ h)
      · exact ⟨1, K.one_mem, 0, K.zero_mem, by rw [one_mul, add_zero]; exact congrArg (g ∘ u) h⟩
  | zero => rw [delta_zero, map_zero]; exact const K.zero_mem
  | one => rw [delta_one, map_zero]; exact const K.zero_mem
  | add x y hx hy dx dy =>
    obtain ⟨a, ha, b, hb, e⟩ := dx
    obtain ⟨c, hc, d, hd, f⟩ := dy
    refine ⟨a+c, K.add_mem ha hc, b+d+addCorrection p (g x) (g y), K.add_mem (K.add_mem hb hd)
      (de336_correction_mem_subring K (hlo hx) (hlo hy)), ?_⟩
    rw [delta_add, map_add, map_add, map_addCorrection, e, f]
    ring
  | neg x hx dx =>
    obtain ⟨a, ha, b, hb, e⟩ := dx
    refine ⟨-a, K.neg_mem ha, -b-addCorrection p (g x) (-g x), K.sub_mem (K.neg_mem hb)
      (de336_correction_mem_subring K (hlo hx) (K.neg_mem (hlo hx))), ?_⟩
    rw [delta_neg, map_sub, map_neg, map_addCorrection, map_neg, e]
    ring
  | mul x y hx hy dx dy =>
    obtain ⟨a, ha, b, hb, e⟩ := dx
    obtain ⟨c, hc, d, hd, f⟩ := dy
    have xl := K.pow_mem (hlo hx) p
    have yl := K.pow_mem (hlo hy) p
    refine ⟨g x ^p*c + g y ^p*a, K.add_mem (K.mul_mem xl hc) (K.mul_mem yl ha),
      g x ^p*d + g y ^p*b, K.add_mem (K.mul_mem xl hd) (K.mul_mem yl hb), ?_⟩
    simp only [delta_mul, map_add, map_mul, map_pow, map_natCast, hpL, zero_mul, add_zero, e, f]
    ring

end

section
open MvPolynomial
variable {A B : Type*} [CommRing A] [CommRing B] {ι : Type*}

-- Replace one symbol by the indeterminate in a univariate polynomial ring.
-- Evaluating at its original value recovers the quotient map.
private def de336_variableProbe [DecidableEq ι] (q : MvPolynomial ι A →+* B) (k : ι) :
    MvPolynomial ι A →+* Polynomial B :=
  eval₂Hom (Polynomial.C.comp (q.comp C))
    (fun i => if i = k then Polynomial.X else Polynomial.C (q (X i)))

private theorem de336_probe_eval [DecidableEq ι] (q : MvPolynomial ι A →+* B) (k : ι) :
    (Polynomial.evalRingHom (q (X k))).comp (de336_variableProbe q k) = q := by
  apply ringHom_ext
  · intro a
    change Polynomial.eval _ (eval₂Hom _ _ (C a)) = _
    rw [eval₂Hom_C]
    exact Polynomial.eval_C
  · intro i
    change Polynomial.eval _ (eval₂Hom _ _ (X i)) = _
    rw [eval₂Hom_X']
    split_ifs with h
    · subst i; exact Polynomial.eval_X
    · exact Polynomial.eval_C

private theorem de336_regular_quotient_of_probe [DecidableEq ι] (I : Ideal (MvPolynomial ι A))
    (k : ι) (r : MvPolynomial ι A)
    (hc : ∀ z ∈ I, de336_variableProbe (Ideal.Quotient.mk I) k z = 0)
    (hr : IsRegular (de336_variableProbe (Ideal.Quotient.mk I) k r)) : IsRegular (Ideal.Quotient.mk I r) := by
  let q := Ideal.Quotient.mk I
  let test := de336_variableProbe q k
  let G := Ideal.Quotient.lift I test hc
  have hG : Function.Injective G := by
    apply Function.LeftInverse.injective (g := Polynomial.eval (q (X k)))
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) y
    exact RingHom.congr_fun (de336_probe_eval q k) x
  apply isLeftRegular_iff_isRegular.mp
  intro y z hyz
  apply hG
  apply hr.left
  exact (map_mul G _ y).symm.trans ((congrArg G hyz).trans (map_mul G _ z))

private theorem de336_monic_with_affine_tail (k : ℕ) (hk : 1 < k) (a b : A) :
    IsRegular ((Polynomial.X : Polynomial A) ^ k + Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  rw [add_assoc]
  apply Polynomial.Monic.isRegular
  apply Polynomial.monic_X_pow_add
  exact lt_of_le_of_lt (Polynomial.degree_linear_le) (by exact_mod_cast hk)
end

section
open MvPolynomial DeltaRing

private theorem de336_delta_denom_residue (p : Nat.Primes) (j : ℕ) :
    Ideal.Quotient.mk G.I (canonicalDelta G.lambda p (de336_iteratedDenom N p j)) =
      1 - (p.val : A ⧸ G.I)^(p.val-1) := by
  have : Module.Flat ℤ (A ⧸ G.I) := N.flat
  have : HasUniqueDiv (A ⧸ G.I) := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  have : IsAddTorsionFree (A ⧸ G.I) := inferInstance
  have he := de336_denominator_jet_residue N p (j+1)
  rw [show de336_iteratedDenom N p (j+1) = G.psi p.val p.property.ne_zero (de336_iteratedDenom N p j) from Function.iterate_succ_apply' _ _ _,
    Prism.psi, G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special,
    map_add, map_pow, map_mul, map_natCast, de336_denominator_jet_residue] at he
  apply eq_of_nsmul_eq_nsmul_of_addCommute p.property.ne_zero (AddCommute.all _ _)
  simp only [nsmul_eq_mul, mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel p.property.one_le]
  exact eq_sub_of_add_eq' he

/-- Probing a finite order division in a characteristic-p fibre. At order j+1 only
an affine term and a monic p-th power can involve the variable of order j. -/
private theorem de336_fibre_jet_shape (p : Nat.Primes) (i : Fin Q.equations.length)
    {T : Type*} [CommRing T] (g : Free →+* T)
    (hI : G.I ≤ RingHom.ker ((g.comp MvPolynomial.C).comp (algebraMap A P)))
    (hp : (p.val : T) = 0) (K : Subring T) (hK : ∀ x : P, g (C x) ∈ K)
    (n : ℕ) (hx : ∀ j < n, g (X (i,j)) ∈ K) :
    letI := (Q.freeDelta_exists N p).exists.choose
    let r := de336_divisionRelation Q N p i
    g ((delta p.val)^[n] r) ∈ K ∧ ∃ a ∈ K, ∃ b ∈ K,
      g ((delta p.val)^[n+1] r) = g (X (i,n)) ^ p.val + a * g (X (i,n)) + b := by
  let := (Q.freeDelta_exists N p).exists.choose
  let C' := C (σ := Vars) (R := P)
  let c := C'.comp (algebraMap A P)
  let d (j : ℕ) := c (de336_iteratedDenom N p j)
  let u (j : ℕ) : Free := X (i,j)
  let b := C' (Q.phi p (Q.equations.get i))
  have hδ (x : A) : delta p.val (c x) = c (canonicalDelta G.lambda p x) := by
    change delta p.val (C' _) = C' _
    rw [(Q.freeDelta_exists N p).exists.choose_spec.1]
    congr 1
    rw [canonicalDelta, canonicalDelta, ← RingHom.toIntAlgHom_coe, MvPolynomial.comp_aeval_apply]
    simp only [RingHom.toIntAlgHom_coe, Q.map_lambda]
  have hφ (j : ℕ) : frobenius p.val Free (d j) = d (j+1) := by
    change _ = c (de336_iteratedDenom N p (j+1))
    rw [show de336_iteratedDenom N p (j+1) = G.psi p.val p.property.ne_zero (de336_iteratedDenom N p j) from Function.iterate_succ_apply' _ _ _,
      Prism.psi, G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special,
      map_add, map_mul, map_natCast, map_pow, frobenius_apply, hδ]
  have hd (j : ℕ) : d j ∈ C'.range := C'.mem_range_self _
  have hB : ∀ x ∈ C'.range, delta p.val x ∈ C'.range := by
    rintro _ ⟨y,rfl⟩
    exact (Q.freeDelta_exists N p).exists.choose_spec.1 y ▸ C'.mem_range_self _
  have hu (j : ℕ) : delta p.val (u j) = u (j+1) := (Q.freeDelta_exists N p).exists.choose_spec.2 (i, j)
  let k := Ideal.Quotient.lift G.I (g.comp c) hI
  have hd0 : g (d n) = 0 := (congrArg k (de336_denominator_jet_residue N p n)).trans ((map_natCast k _).trans hp)
  have hd1 : g (delta p.val (d n)) = 1 := by
    rw [show delta p.val (d n) = c _ from hδ _]
    exact (congrArg k (de336_delta_denom_residue N p n)).trans (by
      rw [map_sub, map_one, map_pow, map_natCast, hp, zero_pow (Nat.sub_ne_zero_of_lt p.property.one_lt), sub_zero])
  obtain ⟨z,hz,he⟩ := de336_division_jet_lower C'.range hB d u hd hφ hu (C'.mem_range_self (Q.phi p (Q.equations.get i))) n
  have hc : ∀ x ∈ C'.range, g x ∈ K := fun _ ⟨y,hy⟩ => hy ▸ hK y
  change g ((delta p.val)^[n] (d 0*u 0-b)) ∈ K ∧ _
  constructor
  · rw [he, map_add, map_mul, hd0, zero_mul, zero_add]
    exact de336_jetLow_image g C'.range u n K hc hx hz
  · obtain ⟨a,ha,b',hb',hz'⟩ := de336_jetLow_delta_affine C'.range hB u hu n g hp K hc hx hz
    refine ⟨a,ha,b',hb',?_⟩
    change g ((delta p.val)^[n+1] (d 0*u 0-b)) = _
    rw [Function.iterate_succ_apply', he, delta_add, delta_mul]
    simp only [map_add, map_mul, map_addCorrection, map_pow, map_natCast, hd0, hd1, hp,
      zero_pow p.property.ne_zero, zero_mul, add_zero, zero_add, mul_one, addCorrection_zero_left, hz', add_assoc, u]
end

section
open RingTheory.Sequence

private theorem de336_flat_quotient_compare {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : f.Flat) (I : Ideal B) {J : Ideal C} (h : I.map f = J) :
    (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp h.le)).Flat := by
  subst J
  exact RingHom.flat_quotientMap f hf I

private theorem de336_flat_push_regular {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : f.Flat) (x : B) (h : IsRegular x) : IsRegular (f x) := by
  let := f.toAlgebra
  have : Module.Flat B C := hf
  exact isLeftRegular_iff_isRegular.mp (IsSMulRegular.of_flat (S := C) (show IsSMulRegular B x from h.left))

/-- For the finite model, regularity modulo the base ideal and the previous equations
survives flat extension to the local fibre. -/
private theorem de336_append_on_fibre {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : f.Flat) (I : Ideal B) (fs : List B) (x : B)
    (h₁ : RingTheory.Sequence.IsWeaklyRegular (C ⧸ I.map f)
      (fs.map ((Ideal.Quotient.mk (I.map f)).comp f)))
    (h₂ : IsRegular (Ideal.Quotient.mk (I ⊔ Ideal.ofList fs) x)) :
    RingTheory.Sequence.IsWeaklyRegular (C ⧸ I.map f)
      ((fs ++ [x]).map ((Ideal.Quotient.mk (I.map f)).comp f)) := by
  let π := Ideal.Quotient.mk (I.map f)
  rw [List.map_append, List.map_singleton, isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
  refine ⟨h₁, ?_⟩
  let J := Ideal.ofList fs
  have h : (I ⊔ J).map f = I.map f ⊔ J.map f := Ideal.map_sup ..
  let g := Ideal.quotientMap _ f (Ideal.map_le_iff_le_comap.mp h.le)
  let e := (DoubleQuot.quotQuotEquivQuotSup (I.map f) (J.map f)).symm
  have hr := de336_flat_push_regular g (de336_flat_quotient_compare f hf _ h) _ h₂
  have hr' := de336_flat_push_regular e.toRingHom (RingHom.Flat.of_bijective e.bijective) _ hr
  rw [Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.map_ofList, ← Ideal.map_map]
  exact hr'.left

/-- Apply the local flatness criterion at the contraction of the prime to the Noetherian base. -/
private theorem de336_finite_model_flat {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B] (q : Ideal B) [q.IsPrime]
    (fs : List B) (hm : ∀ x ∈ fs, x ∈ q) :
    let W := Localization.AtPrime q
    let l := algebraMap B W
    let a := q.comap (algebraMap A B)
    let I := a.map (algebraMap A W)
    RingTheory.Sequence.IsWeaklyRegular (W ⧸ I) (fs.map ((Ideal.Quotient.mk I).comp l)) →
    ((Ideal.Quotient.mk ((Ideal.ofList fs).map l)).comp (algebraMap A W)).Flat := by
  intro W l a I hreg
  have : a.IsPrime := Ideal.comap_isPrime _ _
  have : q.LiesOver a := ⟨rfl⟩
  let V := Localization.AtPrime a
  let : Algebra V W := Localization.AtPrime.algebraOfLiesOver a q
  have : IsLocalHom (algebraMap V W) := Localization.isLocalHom_localRingHom a q _ rfl
  have : Module.Flat V W := (Module.flat_iff_of_isLocalization V a.primeCompl W).mpr inferInstance
  have hmax : (IsLocalRing.maximalIdeal V).map (algebraMap V W) = I := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal a V, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hle : I ≤ IsLocalRing.maximalIdeal W := by
    rw [← hmax, Ideal.map_le_iff_le_comap, IsLocalRing.maximalIdeal_comap]
  have : Nontrivial (W ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (hle.trans_lt (IsLocalRing.maximalIdeal.isMaximal W).lt_top).ne
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have H := RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal (W ⧸ I) (rs := fs.map ((Ideal.Quotient.mk I).comp l))
    (by
      rintro _ hx
      obtain ⟨x,hmem,rfl⟩ := List.mem_map.mp hx
      change l x ∈ (IsLocalRing.maximalIdeal _).comap (Ideal.Quotient.mk I)
      rw [IsLocalRing.maximalIdeal_comap, ← IsLocalization.AtPrime.map_eq_maximalIdeal q W]
      exact Ideal.mem_map_of_mem l (hm x hmem)) hreg
  have hreg' : RingTheory.Sequence.IsRegular (W ⧸ (IsLocalRing.maximalIdeal V).map (algebraMap V W))
      ((fs.map l).map (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal V).map (algebraMap V W)))) := by
    rw [hmax, List.map_map]
    exact H
  have hh := (Module.Flat.isRegular_and_flat_quotient_ofList_take_of_isRegular_maximalIdeal
    (R := V) (S := W) hreg').2 (fs.map l).length
  rw [List.take_length, ← Ideal.map_ofList] at hh
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.trans A V _)
end

section
open MvPolynomial DeltaRing
/-- Negate the order-zero equation so that its closed-fibre image is the positive p-th power. -/
private def de336_jetEquation (p : Nat.Primes) (j : Vars) : Free :=
  letI := (Q.freeDelta_exists N p).exists.choose
  let r := (delta p.val)^[j.2] (de336_divisionRelation Q N p j.1)
  if j.2 = 0 then -r else r

private def de336_truncateVars {σ : Type*} [DecidableEq σ] (s : Finset σ) :
    MvPolynomial σ P →ₐ[P] MvPolynomial s P :=
  aeval (fun j => if h : j ∈ s then X ⟨j,h⟩ else 0)

private theorem de336_truncateVars_X {σ : Type*} [DecidableEq σ] (s : Finset σ) (j : σ) :
    de336_truncateVars (P := P) s (X j) = if h : j ∈ s then X ⟨j,h⟩ else 0 := aeval_X _ _

private theorem de336_rename_truncateVars {σ : Type*} [DecidableEq σ] (s : Finset σ)
    (r : MvPolynomial σ P) (hr : r.vars ⊆ s) : rename Subtype.val (de336_truncateVars s r) = r := by
  obtain ⟨v,rfl⟩ := exists_rename_eq_of_vars_subset_range r (Subtype.val : s → σ) Subtype.val_injective
    (fun j hj => ⟨⟨j,hr hj⟩,rfl⟩)
  have h : (de336_truncateVars (P := P) s).comp (rename Subtype.val) = AlgHom.id P _ := by
    apply algHom_ext
    intro j
    rw [AlgHom.comp_apply, rename_X, de336_truncateVars_X, dite_eq_left j.property]
    rfl
  exact congrArg (rename Subtype.val) (DFunLike.congr_fun h v)

/-- Earlier equations remain constant when probing the newest variable. The next
relation gives a monic polynomial in that variable in the quotient by the earlier equations. -/
private theorem de336_monic_after_prefix (p : Nat.Primes) (s : Finset Vars) (a : Ideal A)
    (hp : (p.val : A) ∈ a) (hI : G.I ≤ a) (js : List Vars) (i : Fin Q.equations.length) (m : ℕ)
    (hi : (i,m) ∈ s) (hprev : ∀ j ∈ js, ∀ t < j.2, (j.1,t) ≠ (i,m)) :
    let B := MvPolynomial s P
    let I := a.map ((C : P →+* B).comp (algebraMap A P))
    let r (j : Vars) := de336_truncateVars s (de336_jetEquation Q N p j)
    IsRegular (Ideal.Quotient.mk (I ⊔ Ideal.ofList (js.map r)) (r (i,m+1))) := by
  classical
  intro B I r
  let J := I ⊔ Ideal.ofList (js.map r)
  let T := B ⧸ J
  let q := Ideal.Quotient.mk J
  let k : s := ⟨(i,m), hi⟩
  let probe := de336_variableProbe q k
  let g := probe.comp (de336_truncateVars (P := P) s).toRingHom
  let K := (Polynomial.C : T →+* Polynomial T).range
  have coeff (x : P) : g (C x) = Polynomial.C (q (C x)) := by
    change probe (de336_truncateVars s (C x)) = _
    rw [show de336_truncateVars s (C x) = C x from (de336_truncateVars s).commutes x]
    exact eval₂Hom_C ..
  have base (x : A) (hx : x ∈ a) : g (C (algebraMap A P x)) = 0 := by
    rw [coeff, Ideal.Quotient.eq_zero_iff_mem.mpr (show C (algebraMap A P x) ∈ J from
      (le_sup_left : I ≤ J) (Ideal.mem_map_of_mem _ hx)), map_zero]
  have hI' : G.I ≤ RingHom.ker ((g.comp C).comp (algebraMap A P)) := fun x hx => base x (hI hx)
  have hp' : (p.val : Polynomial T) = 0 := by simpa only [map_natCast] using base _ hp
  have const (j : Vars) (hj : j ≠ (i,m)) : g (X j) ∈ K := by
    change probe (de336_truncateVars s (X j)) ∈ K
    rw [de336_truncateVars_X]
    split_ifs with h
    · change eval₂Hom _ _ (X _) ∈ K
      rw [eval₂Hom_X', ite_eq_right (show (⟨j,h⟩ : s) ≠ k from fun he => hj (congrArg Subtype.val he))]
      exact RingHom.mem_range_self _ _
    · rw [map_zero]; exact K.zero_mem
  have self : g (X (i,m)) = Polynomial.X := by
    change probe (de336_truncateVars s (X (i,m))) = _
    rw [de336_truncateVars_X, dite_eq_left hi]
    change eval₂Hom _ _ (X k) = _
    rw [eval₂Hom_X', ite_eq_left rfl]
  have hK (x : P) : g (C x) ∈ K := coeff x ▸ RingHom.mem_range_self _ _
  apply de336_regular_quotient_of_probe J k
  · change J ≤ RingHom.ker probe
    apply sup_le
    · apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      exact (show probe (C (algebraMap A P x)) = _ from eval₂Hom_C ..).trans ((coeff _).symm.trans (base x hx))
    · apply Ideal.span_le.mpr
      rintro y hy
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show y ∈ js.map r from hy)
      have h := (de336_fibre_jet_shape Q N p j.1 g hI' hp' K hK j.2 (fun t ht => const _ (hprev j hj t ht))).1
      have hc : probe (r j) ∈ K := by
        change g (de336_jetEquation Q N p j) ∈ K
        unfold de336_jetEquation
        split_ifs
        · rw [map_neg]; exact K.neg_mem h
        · exact h
      obtain ⟨v,hv⟩ := hc
      have eq := RingHom.congr_fun (de336_probe_eval q k) (r j)
      change Polynomial.eval _ (probe (r j)) = q (r j) at eq
      rw [← hv, Polynomial.eval_C] at eq
      change probe (r j) = 0
      rw [← hv, eq, show q (r j) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        ((le_sup_right : Ideal.ofList (js.map r) ≤ J) (Ideal.subset_span (show r j ∈ js.map r from List.mem_map.mpr ⟨j,hj,rfl⟩))), map_zero]
  · obtain ⟨b,⟨b',hb⟩,c,⟨c',hc⟩,he⟩ := (de336_fibre_jet_shape Q N p i g hI' hp' K hK m
      (fun j hj => const _ (fun e => hj.ne (congrArg Prod.snd e)))).2
    change IsRegular (g (de336_jetEquation Q N p (i,m+1)))
    unfold de336_jetEquation
    rw [ite_eq_right (Nat.succ_ne_zero m), he, self, ← hb, ← hc]
    exact de336_monic_with_affine_tail _ p.property.one_lt _ _
end

section
open RingTheory.Sequence

private theorem de336_local_powers {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (n : ℕ) (hn : 0 < n) (xs ys : List B) (hr : IsWeaklyRegular B (xs ++ ys))
    (hm : ∀ x ∈ xs ++ ys, x ∈ IsLocalRing.maximalIdeal B) :
    IsWeaklyRegular B (xs.map (· ^ n) ++ ys) := by
  induction xs generalizing ys with
  | nil => exact hr
  | cons x xs ih =>
    let rest := xs ++ ys
    have hp : ((x :: xs) ++ ys).Perm (rest ++ [x]) := List.perm_append_comm (l₁ := [x]) (l₂ := rest)
    have h := IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal hr hp hm
    rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at h
    have hy : IsWeaklyRegular B (rest ++ [x^n]) := by
      rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
      exact ⟨h.1, h.2.pow _⟩
    have hmem : ∀ y ∈ rest ++ [x^n], y ∈ IsLocalRing.maximalIdeal B := by
      intro y hy'
      rcases List.mem_append.mp hy' with h'|h'
      · exact hm _ (List.mem_cons_of_mem _ h')
      · obtain rfl := List.mem_singleton.mp h'
        exact Ideal.pow_mem_of_mem _ (hm _ (List.mem_cons_self)) _ hn
    have ih' := ih (ys ++ [x^n]) (by simpa only [List.append_assoc, rest] using hy)
      (by simpa only [List.append_assoc, rest] using hmem)
    rw [← List.append_assoc] at ih'
    apply IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal ih'
      (List.perm_append_comm (l₁ := xs.map (· ^ n) ++ ys) (l₂ := [x^n]))
    intro y hy'
    rcases List.mem_append.mp hy' with hy'|hy'
    · rcases List.mem_append.mp hy' with hy'|hy'
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy'
        exact Ideal.pow_mem_of_mem _ (hm _ (List.mem_cons_of_mem _ (List.mem_append_left _ hv))) _ hn
      · exact hm _ (List.mem_append_right _ hy')
    · exact hmem _ (List.mem_append_right _ hy')

private theorem de336_flat_map_weak {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C) (hf : f.Flat)
    (xs : List B) (hs : IsWeaklyRegular B xs) : IsWeaklyRegular C (xs.map f) := by
  let := f.toAlgebra
  have : Module.Flat B C := hf
  exact hs.of_flat

open scoped TensorProduct in
open Algebra.TensorProduct in
private theorem de336_fibre_equiv_coeff {A P : Type*} [CommRing A] [CommRing P] [Algebra A P]
    (a : Ideal A) [a.IsPrime] (q₀ : Ideal (a.Fiber P)) [q₀.IsPrime] (b : P) :
    Ideal.Fiber.algEquivAux₂ a q₀ (algebraMap _ (Localization.AtPrime q₀) ((1 : a.ResidueField) ⊗ₜ[A] b)) =
      algebraMap P (Localization.AtPrime (q₀.comap includeRight) ⧸ _) b := by
  let : Algebra P (a.Fiber P) := rightAlgebra
  unfold Ideal.Fiber.algEquivAux₂
  simp only [AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply]
  rw [← AlgEquiv.restrictScalars_apply P, ← right_algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes, AlgEquiv.commutes]

include N in
open Algebra.TensorProduct in
private theorem de336_coefficient_regular (p : Nat.Primes) (a : Ideal A) [a.IsPrime]
    (r : Ideal P) [r.IsPrime] (hr : r.comap (algebraMap A P) = a)
    (hp : (p.val : A) ∈ a) (hI : G.I ≤ a) (hm : ∀ x ∈ Q.equations, x ∈ r) :
    let V := Localization.AtPrime r
    let π := (Ideal.Quotient.mk (a.map (algebraMap A V))).comp (algebraMap P V)
    IsWeaklyRegular (V ⧸ a.map (algebraMap A V)) (Q.equations.map (fun x => π x ^ p.val)) := by
  obtain ⟨q₀, hQ, rfl⟩ : ∃ q₀ : Ideal (a.Fiber P), q₀.IsPrime ∧ q₀.comap includeRight = r := by
    let e := PrimeSpectrum.preimageEquivFiber A P ⟨a, ‹_›⟩
    refine ⟨(e ⟨⟨r, ‹_›⟩, PrimeSpectrum.ext hr⟩).asIdeal, inferInstance, ?_⟩
    have := congrArg Subtype.val (e.symm_apply_apply ⟨⟨r, ‹_›⟩, PrimeSpectrum.ext hr⟩)
    rwa [PrimeSpectrum.preimageEquivFiber_symm_apply_coe, PrimeSpectrum.ext_iff,
      PrimeSpectrum.comap_asIdeal] at this
  let r := q₀.comap (includeRight : P →ₐ[A] a.Fiber P)
  let V := Localization.AtPrime r
  let := Localization.AtPrime.algebraOfLiesOver a r
  let e := (Ideal.Fiber.localizationAlgEquivQuotient a q₀).toRingEquiv
  let inc : P →+* a.Fiber P := includeRight.toRingHom
  let f := (algebraMap (a.Fiber P) (Localization.AtPrime q₀)).comp inc
  let π := (Ideal.Quotient.mk (a.map (algebraMap A V))).comp (algebraMap P V)
  have he (x : P) : e (f x) = π x := by
    simp [e, V, r, f, inc, π, Ideal.Fiber.localizationAlgEquivQuotient,
      de336_fibre_equiv_coeff, ← Ideal.Quotient.mk_algebraMap]
  have H := (Q.regular p ⟨a, inferInstance⟩ hp hI ⟨q₀,hQ⟩ hm).toIsWeaklyRegular
  have hw := de336_flat_map_weak e.toRingHom (RingHom.Flat.of_bijective e.bijective) _ H
  have hb : IsWeaklyRegular (V ⧸ a.map (algebraMap A V)) (Q.equations.map π) := by
    rw [List.map_map] at hw
    convert hw using 1
    exact List.map_congr_left (fun x _ => (he x).symm)
  -- Power the sequence in the Noetherian local quotient.
  have : IsNoetherianRing A := N.noetherian
  have : Algebra.FiniteType A P := Q.finiteType
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing A P
  let I := a.map (algebraMap A V)
  have hle : I ≤ IsLocalRing.maximalIdeal V := by
    dsimp only [I]
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal r V, ← hr, IsScalarTower.algebraMap_eq A P V, ← Ideal.map_map]
    exact Ideal.map_mono Ideal.map_comap_le
  have : Nontrivial (V ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (hle.trans_lt (IsLocalRing.maximalIdeal.isMaximal V).lt_top).ne
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hx : ∀ x ∈ Q.equations.map π, x ∈ IsLocalRing.maximalIdeal (V ⧸ I) := by
    rintro _ h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    change algebraMap P V x ∈ (IsLocalRing.maximalIdeal _).comap (Ideal.Quotient.mk I)
    rw [IsLocalRing.maximalIdeal_comap, ← IsLocalization.AtPrime.map_eq_maximalIdeal r V]
    exact Ideal.mem_map_of_mem _ (hm x hx)
  simpa only [List.append_nil, List.map_map, Function.comp_def] using
    de336_local_powers p.val p.property.pos (Q.equations.map π) [] (by simpa only [List.append_nil] using hb)
      (by simpa only [List.append_nil] using hx)
end

section
private def de336_jetList (k : ℕ) : ℕ → List (Fin k × ℕ)
  | 0 => (List.finRange k).map (fun i => (i,0))
  | m+1 => de336_jetList k m ++ (List.finRange k).map (fun i => (i,m+1))

private theorem de336_mem_jetList {k : ℕ} (j : Fin k × ℕ) (n : ℕ) : j ∈ de336_jetList k n ↔ j.2 ≤ n := by
  rcases j with ⟨i,t⟩
  induction n with
  | zero => simp [de336_jetList, eq_comm]
  | succ n ih =>
    simp [de336_jetList, ih]
    omega

private theorem de336_jetList_induction {k : ℕ} (q₀ : List (Fin k × ℕ) → Prop) (n : ℕ)
    (h₀ : q₀ (de336_jetList k 0))
    (hs : ∀ m < n, ∀ i : Fin k, ∀ js, q₀ js → (∀ j ∈ js, ∀ t < j.2, (j.1,t) ≠ (i,m)) →
      q₀ (js ++ [(i,m+1)])) : q₀ (de336_jetList k n) := by
  suffices h : ∀ b ≤ n, q₀ (de336_jetList k b) from h _ le_rfl
  intro b
  induction b with
  | zero => exact fun _ => h₀
  | succ b ih =>
    intro hb
    have row (ys : List (Fin k)) (hy : ys.Nodup) :
        q₀ (de336_jetList k b ++ ys.map (fun i => (i,b+1))) := by
      induction ys using List.reverseRecOn with
      | nil => simpa only [List.map_nil, List.append_nil] using ih (by omega)
      | append_singleton ys i ih' =>
        rw [List.map_append, List.map_singleton, ← List.append_assoc]
        apply hs b (by omega) i _ (ih' (List.nodup_append'.mp hy).1)
        rintro ⟨v,j⟩ h t ht he
        obtain ⟨hvi,htb⟩ := Prod.mk.inj he
        subst i t
        rcases List.mem_append.mp h with h|h
        · have hh := (de336_mem_jetList (v,j) b).mp h
          change j ≤ b at hh
          exact (Nat.not_lt_of_ge hh) ht
        · obtain ⟨w,hw,eq⟩ := List.mem_map.mp h
          exact (List.nodup_append'.mp hy).2.2 hw (List.mem_singleton.mpr (congrArg Prod.fst eq))
    exact row _ (List.nodup_finRange k)

open MvPolynomial in
private theorem de336_jet_zero_image (p : Nat.Primes) {T : Type*} [CommRing T] (g : Free →+* T)
    (hI : G.I ≤ RingHom.ker ((g.comp C).comp (algebraMap A P))) (hp : (p.val : T) = 0)
    (i : Fin Q.equations.length) :
    g (de336_jetEquation Q N p (i,0)) = g (C (Q.equations.get i)) ^ p.val := by
  let f := (g.comp C).comp (algebraMap A P)
  let k := Ideal.Quotient.lift G.I f hI
  have hd : f (N.d p.val) = 0 := (congrArg k (de336_denominator_jet_residue N p 0)).trans ((map_natCast k _).trans hp)
  change g (-(C (algebraMap A P (N.d p.val)) * X (i,0) - C (Q.phi p (Q.equations.get i)))) = _
  rw [de336_phi_eq_pow_add_delta Q, map_neg, map_sub, map_mul,
    show g (C (algebraMap A P (N.d p.val))) = 0 from hd, zero_mul, zero_sub, neg_neg, map_add,
    map_pow, map_mul, map_natCast, map_add, map_pow, map_mul, map_natCast, hp, zero_mul, add_zero]
end

section
open MvPolynomial
private theorem de336_jet_mem_prime (p : Nat.Primes) (q : PrimeSpectrum (Q.formalFactor N p)) (j : Vars) :
    de336_jetEquation Q N p j ∈ q.asIdeal.comap (de336_factorMk Q N p).toRingHom := by
  let := (Q.freeDelta_exists N p).exists.choose
  let J := DeltaRing.deltaStabilization p.val (de336_relations Q N p)
  have h : (DeltaRing.delta p.val)^[j.2] (de336_divisionRelation Q N p j.1) ∈ J :=
    DeltaRing.iterate_delta_mem_deltaStabilization (p := p.val) (Ideal.subset_span (Set.mem_range_self j.1)) _
  have hj : de336_jetEquation Q N p j ∈ J := by
    unfold de336_jetEquation
    split_ifs
    · exact J.neg_mem h
    · exact h
  change Ideal.Quotient.mk J (de336_jetEquation Q N p j) ∈ q.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hj]
  exact q.asIdeal.zero_mem

private theorem de336_zero_fibre_regular (p : Nat.Primes) (s : Finset Vars)
    (z : Ideal (MvPolynomial s P)) [z.IsPrime]
    (a : Ideal A) [a.IsPrime] (ha : (z.comap C).comap (algebraMap A P) = a)
    (hp : (p.val : A) ∈ a) (hI : G.I ≤ a)
    (hz : ∀ i, de336_truncateVars s (de336_jetEquation Q N p (i,0)) ∈ z) :
    let B := MvPolynomial s P
    let W := Localization.AtPrime z
    let l := algebraMap B W
    let I := a.map ((C : P →+* B).comp (algebraMap A P))
    let π := (Ideal.Quotient.mk (I.map l)).comp l
    let r := fun j => de336_truncateVars s (de336_jetEquation Q N p j)
    RingTheory.Sequence.IsWeaklyRegular (W ⧸ I.map l) (((de336_jetList Q.equations.length 0).map r).map π) := by
  intro B W l I π r
  let zP := z.comap (C : P →+* B)
  let V := Localization.AtPrime zP
  let I₀ := a.map (algebraMap A V)
  let c := Localization.localRingHom zP z (C : P →+* B) rfl
  have hc (x : P) : c (algebraMap P V x) = l (C x) := Localization.localRingHom_to_map ..
  have he : I₀.map c = I.map l := by
    dsimp only [I₀, I]
    rw [Ideal.map_map, Ideal.map_map]
    apply congrArg (fun f => a.map f)
    exact RingHom.ext fun x => (congrArg c (IsScalarTower.algebraMap_apply A P V x)).trans (hc _)
  let g := Ideal.quotientMap (I.map l) c (Ideal.map_le_iff_le_comap.mp he.le)
  have cflat : c.Flat := RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr
    (inferInstance : Module.Flat P B)) z zP rfl
  have hg := de336_flat_quotient_compare c cflat I₀ he
  have coeff (x : P) : de336_truncateVars s (C x) = C x := (de336_truncateVars s).commutes x
  let b := (Ideal.Quotient.mk z).comp (de336_truncateVars (P := P) s).toRingHom
  have bz (x : A) (hx : x ∈ a) : b (C (algebraMap A P x)) = 0 := by
    change Ideal.Quotient.mk z (de336_truncateVars s (C _)) = 0
    rw [coeff]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show x ∈ (z.comap C).comap (algebraMap A P) from ha.symm ▸ hx)
  have bp : (p.val : B ⧸ z) = 0 := by simpa only [map_natCast] using bz _ hp
  have hm (x : P) (hx : x ∈ Q.equations) : x ∈ zP := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    have h := de336_jet_zero_image Q N p b (fun x hx => bz x (hI hx)) bp i
    have hh : b (C (Q.equations.get i)) ^ p.val = 0 := h.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hz i))
    have h' := eq_zero_of_pow_eq_zero hh
    change Ideal.Quotient.mk z (de336_truncateVars s (C _)) = 0 at h'
    change C (Q.equations.get i) ∈ z
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((congrArg (Ideal.Quotient.mk z) (coeff _)).symm.trans h')
  have hw := de336_flat_map_weak g hg _ (de336_coefficient_regular Q N p a zP ha hp hI hm)
  let γ := π.comp (de336_truncateVars (P := P) s).toRingHom
  have γa (x : A) (hx : x ∈ a) : γ (C (algebraMap A P x)) = 0 := by
    change Ideal.Quotient.mk _ (l (de336_truncateVars s (C _))) = 0
    rw [coeff]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem l (Ideal.mem_map_of_mem _ hx))
  have γp : (p.val : W ⧸ I.map l) = 0 := by simpa only [map_natCast] using γa _ hp
  have hpow (i : Fin Q.equations.length) :
      π (r (i,0)) = g ((Ideal.Quotient.mk I₀ (algebraMap P V (Q.equations.get i))) ^ p.val) := by
    change γ (de336_jetEquation Q N p (i,0)) = _
    rw [de336_jet_zero_image Q N p γ (fun x hx => γa x (hI hx)) γp i, map_pow]
    apply congrArg (· ^ p.val)
    change Ideal.Quotient.mk _ (l (de336_truncateVars s (C _))) = Ideal.Quotient.mk _ (c (algebraMap P V _))
    rw [coeff, hc]
  rw [de336_jetList, List.map_map, List.map_map, ← List.ofFn_id, List.map_ofFn]
  rw [List.map_map, ← List.ofFn_getElem_eq_map] at hw
  convert hw using 1
  exact congrArg List.ofFn (funext hpow)
end

section
open MvPolynomial

private theorem de336_finite_model_relations (p : Nat.Primes) (n : ℕ) :
    letI := (Q.freeDelta_exists N p).exists.choose
    Ideal.ofList ((de336_jetList Q.equations.length n).map (de336_jetEquation Q N p)) =
      de336_orderRelations (q := p.val) (de336_divisionRelation Q N p) n := by
  let := (Q.freeDelta_exists N p).exists.choose
  let js := de336_jetList Q.equations.length n
  let d := DeltaRing.delta p.val (A := Free)
  let r := de336_divisionRelation Q N p
  let J := Ideal.ofList (js.map (de336_jetEquation Q N p))
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro x hx
    obtain ⟨⟨i,t⟩,hj,rfl⟩ := List.mem_map.mp (show x ∈ js.map _ from hx)
    have h : d^[t] (r i) ∈ de336_orderRelations (q := p.val) r n :=
      Ideal.subset_span ⟨i,t,(de336_mem_jetList (i,t) n).mp hj,rfl⟩
    unfold de336_jetEquation
    split_ifs
    · exact (de336_orderRelations (q := p.val) r n).neg_mem h
    · exact h
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,t,ht,rfl⟩
    have h : de336_jetEquation Q N p (i,t) ∈ J := Ideal.subset_span
      (show de336_jetEquation Q N p (i,t) ∈ js.map _ from List.mem_map.mpr ⟨(i,t),(de336_mem_jetList _ _).mpr ht,rfl⟩)
    unfold de336_jetEquation at h
    split_ifs at h
    · exact (Submodule.neg_mem_iff _).mp h
    · exact h

private theorem de336_flat_jet_model (p : Nat.Primes) (n : ℕ) (s : Finset Vars)
    (hzs : ∀ j ∈ de336_jetList Q.equations.length n, j ∈ s)
    (z : Ideal (MvPolynomial s P)) [z.IsPrime]
    (hz : ∀ j ∈ de336_jetList Q.equations.length n, de336_truncateVars s (de336_jetEquation Q N p j) ∈ z)
    (a : Ideal A) [a.IsPrime] (ha : (z.comap C).comap (algebraMap A P) = a)
    (hp : (p.val : A) ∈ a) (hI : G.I ≤ a) :
    let B := MvPolynomial s P
    let W := Localization.AtPrime z
    let l := algebraMap B W
    let r := fun j => de336_truncateVars s (de336_jetEquation Q N p j)
    ((Ideal.Quotient.mk ((Ideal.ofList ((de336_jetList Q.equations.length n).map r)).map l)).comp
      (algebraMap A W)).Flat := by
  intro B W l r
  have : IsNoetherianRing A := N.noetherian
  have : Algebra.FiniteType A P := Q.finiteType
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing A P
  have : Module.Flat A P := Q.flat
  have : Module.Flat A B := Module.Flat.trans A P B
  let I := a.map ((C : P →+* B).comp (algebraMap A P))
  let π := (Ideal.Quotient.mk (I.map l)).comp l
  let test (js : List Vars) := RingTheory.Sequence.IsWeaklyRegular (W ⧸ I.map l) ((js.map r).map π)
  have h := de336_jetList_induction test n
    (de336_zero_fibre_regular Q N p s z a ha hp hI (fun i => hz _ ((de336_mem_jetList (i,0) n).mpr (Nat.zero_le _))))
    (by
      intro m hm i js hprev hbefore
      have hr := de336_monic_after_prefix Q N p s a hp hI js i m
        (hzs _ ((de336_mem_jetList (i,m) n).mpr hm.le)) hbefore
      have h := de336_append_on_fibre l (RingHom.flat_algebraMap_iff.mpr inferInstance) I (js.map r)
        (r (i,m+1)) hprev hr
      simpa only [test, List.map_append, List.map_singleton] using h)
  apply de336_finite_model_flat z _ (by
    rintro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact hz j hj)
  have hideal : I.map l = (z.comap (algebraMap A B)).map (algebraMap A W) := by
    rw [show z.comap (algebraMap A B) = a from ha]
    dsimp only [I]
    rw [Ideal.map_map]
    rfl
  rw [← hideal]
  exact h

/-- Descend the finite list to a polynomial ring on a finite set of variables.
Renaming into the full polynomial ring is flat, also after localization and quotient. -/
private theorem de336_flat_jet_localization (p : Nat.Primes) (n : ℕ) (z : Ideal Free) [z.IsPrime]
    (hz : ∀ j, de336_jetEquation Q N p j ∈ z)
    (hp : (p.val : A) ∈ (z.comap C).comap (algebraMap A P))
    (hI : G.I ≤ (z.comap C).comap (algebraMap A P)) :
    letI := (Q.freeDelta_exists N p).exists.choose
    let l := algebraMap Free (Localization.AtPrime z)
    ((Ideal.Quotient.mk ((de336_orderRelations (q := p.val) (de336_divisionRelation Q N p) n).map l)).comp
      (l.comp ((algebraMap P Free).comp (algebraMap A P)))).Flat := by
  classical
  let := (Q.freeDelta_exists N p).exists.choose
  let l := algebraMap Free (Localization.AtPrime z)
  let js := de336_jetList Q.equations.length n
  let raw := de336_jetEquation Q N p
  let s := js.toFinset ∪ js.toFinset.biUnion (fun j => (raw j).vars)
  let B := MvPolynomial s P
  let ρ : B →ₐ[P] Free := rename Subtype.val
  let r (j : Vars) := de336_truncateVars s (raw j)
  have liftEq (j : Vars) (hj : j ∈ js) : ρ (r j) = raw j := by
    apply de336_rename_truncateVars
    exact (Finset.subset_biUnion_of_mem (fun j => (raw j).vars) (List.mem_toFinset.mpr hj)).trans
      (Finset.subset_union_right (s₁ := js.toFinset) (s₂ := js.toFinset.biUnion (fun j => (raw j).vars)))
  let z₀ := z.comap ρ.toRingHom
  let W := Localization.AtPrime z₀
  let l₀ := algebraMap B W
  let a := (z.comap C).comap (algebraMap A P)
  have ha : (z₀.comap C).comap (algebraMap A P) = a := by
    apply Ideal.ext
    intro x
    change ρ (C _) ∈ z ↔ C _ ∈ z
    rw [show ∀ y : P, ρ (C y) = C y from ρ.commutes]
  have hf := de336_flat_jet_model Q N p n s (fun j hj => Finset.mem_union_left _ (List.mem_toFinset.mpr hj))
    z₀ (fun j hj => show ρ (r j) ∈ z from liftEq j hj ▸ hz j) a ha hp hI
  let g := Localization.localRingHom z₀ z ρ.toRingHom rfl
  have hg : g.Flat := RingHom.Flat.localRingHom (MvPolynomial.flat_rename Subtype.val_injective) _ _ rfl
  let I := (Ideal.ofList (js.map r)).map l₀
  let J := (de336_orderRelations (q := p.val) (de336_divisionRelation Q N p) n).map l
  have he : I.map g = J := by
    dsimp only [I,J]
    rw [Ideal.map_map, ← de336_finite_model_relations Q N p n, Ideal.map_ofList, Ideal.map_ofList,
      List.map_map, List.map_map]
    apply congrArg Ideal.ofList
    apply List.map_congr_left
    intro j hj
    exact (Localization.localRingHom_to_map z₀ z ρ.toRingHom rfl (r j)).trans (congrArg l (liftEq j hj))
  let k := Ideal.quotientMap J g (Ideal.map_le_iff_le_comap.mp he.le)
  have hmap : k.comp ((Ideal.Quotient.mk I).comp (algebraMap A W)) =
      (Ideal.Quotient.mk J).comp (l.comp ((algebraMap P Free).comp (algebraMap A P))) := by
    apply RingHom.ext
    intro x
    apply congrArg (Ideal.Quotient.mk J)
    exact (Localization.localRingHom_to_map z₀ z ρ.toRingHom rfl (C (algebraMap A P x))).trans
      (congrArg l (ρ.commutes _))
  change ((Ideal.Quotient.mk J).comp (l.comp ((algebraMap P Free).comp (algebraMap A P)))).Flat
  rw [← hmap]
  exact hf.comp (de336_flat_quotient_compare g hg I he)
end

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. At a prime of the formal factor over V(p,I), imposing the
division equations through order n on the localized polynomial ring gives a flat A-module.
The variables of higher order are free. The finite list is ordered by derivative order. -/
private theorem de336_finiteDivision_flatAt (p : Nat.Primes) (q : PrimeSpectrum (Q.formalFactor N p))
    (n : ℕ) :
    letI := (Q.freeDelta_exists N p).exists.choose
    let z := q.asIdeal.comap (de336_factorMk Q N p).toRingHom
    let W := Localization.AtPrime z
    let l := algebraMap Free W
    let c := (algebraMap P (Q.formalFactor N p)).comp (algebraMap A P)
    (p.val : A) ∈ q.asIdeal.comap c → G.I ≤ q.asIdeal.comap c →
      ((Ideal.Quotient.mk ((de336_orderRelations (q := p.val) (de336_divisionRelation Q N p) n).map l)).comp
        (l.comp ((algebraMap P Free).comp (algebraMap A P)))).Flat := by
  let := (Q.freeDelta_exists N p).exists.choose
  let z := q.asIdeal.comap (de336_factorMk Q N p).toRingHom
  dsimp only
  intro hp hI
  exact de336_flat_jet_localization Q N p n z (de336_jet_mem_prime Q N p q) hp hI

private theorem de336_formalFactor_flatAt_closedFiber (p : Nat.Primes) (q : PrimeSpectrum (Q.formalFactor N p)) :
    let c := (algebraMap P (Q.formalFactor N p)).comp (algebraMap A P)
    (p.val : A) ∈ q.asIdeal.comap c → G.I ≤ q.asIdeal.comap c →
      ((algebraMap _ (Localization.AtPrime q.asIdeal)).comp c).Flat := by
  let := (Q.freeDelta_exists N p).exists.choose
  dsimp only
  intro hp hI
  exact de336_flat_localized_stabilization ((algebraMap P Free).comp (algebraMap A P)) p.val
    (de336_divisionRelation Q N p) q (fun n => de336_finiteDivision_flatAt Q N p q n hp hI)

private theorem de336_flat_localRingHom_iff {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (q : Ideal T) [q.IsPrime] :
    (Localization.localRingHom _ q f rfl).Flat ↔
      ((algebraMap T (Localization.AtPrime q)).comp f).Flat := by
  let m := q.comap f
  let V := Localization.AtPrime q
  let l := Localization.localRingHom m q f rfl
  let := ((algebraMap T V).comp f).toAlgebra
  let := l.toAlgebra
  have : IsScalarTower S (Localization.AtPrime m) V :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext (fun x =>
      (Localization.localRingHom_to_map m q f rfl x).symm))
  exact Module.flat_iff_of_isLocalization (S := Localization.AtPrime m) (M := V) (p := m.primeCompl)

private theorem de336_localRingHom_bijective_of_lift {C B : Type*} [CommRing C] [CommRing B]
    (f : C →+* B) (q₀ : Ideal B) [q₀.IsPrime] (r : B →+* Localization.AtPrime (q₀.comap f))
    (hr : ∀ x, r (f x) = algebraMap _ _ x)
    (hs : ∀ x, Localization.localRingHom _ q₀ f rfl (r x) = algebraMap _ _ x) :
    Function.Bijective (Localization.localRingHom _ q₀ f rfl) := by
  let j := Localization.localRingHom _ q₀ f rfl
  have hu (s : q₀.primeCompl) : IsUnit (r s) := isUnit_of_map_unit j _ <|
    (hs s).symm ▸ IsLocalization.map_units (Localization.AtPrime q₀) s
  let k := IsLocalization.lift (S := Localization.AtPrime q₀) hu
  have hk (x : B) : k (algebraMap _ _ x) = r x := IsLocalization.lift_eq hu x
  have hkj : k.comp j = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (q₀.comap f).primeCompl
    exact RingHom.ext fun x => (congrArg k (Localization.localRingHom_to_map _ q₀ f rfl x)).trans
      ((hk _).trans (hr x))
  have hjk : j.comp k = RingHom.id _ := by
    apply IsLocalization.ringHom_ext q₀.primeCompl
    exact RingHom.ext fun x => (congrArg j (hk x)).trans (hs x)
  exact ⟨(show Function.LeftInverse k j from RingHom.congr_fun hkj).injective,
    (show Function.RightInverse k j from RingHom.congr_fun hjk).surjective⟩

private theorem de336_primeDenoms_units_of_base {T : Type*} [CommRing T] [Algebra P T] (ℓ : Nat.Primes)
    (hu : ∀ s ∈ N.primeDenoms ℓ, IsUnit (algebraMap P T (algebraMap A P s))) :
    ∀ s : Sₚ[ℓ], IsUnit (algebraMap P T s.val) := by
  rintro ⟨_, a, ha, rfl⟩
  exact hu a ha

private theorem de336_formalFactor_flatAt (p : Nat.Primes) (q : PrimeSpectrum (Q.formalFactor N p)) :
    let c := (algebraMap P (Q.formalFactor N p)).comp (algebraMap A P)
    G.I ≤ q.asIdeal.comap c → ((algebraMap _ (Localization.AtPrime q.asIdeal)).comp c).Flat := by
  let C := Q.formalFactor N p
  let f := algebraMap P C
  let c := f.comp (algebraMap A P)
  let V := Localization.AtPrime q.asIdeal
  let z := q.asIdeal.comap f
  let T := Localization.AtPrime z
  let j := Localization.localRingHom z q.asIdeal f rfl
  change G.I ≤ q.asIdeal.comap c → _
  intro hI
  by_cases hp : (p.val : A) ∈ q.asIdeal.comap c
  · exact de336_formalFactor_flatAt_closedFiber Q N p q hp hI
  have hs := de336_primeDenoms_outside N (PrimeSpectrum.comap c q) hI p hp
  have hu (s : Sₚ[p]) : IsUnit (algebraMap P T s.val) :=
    de336_primeDenoms_units_of_base N p (fun a ha => IsLocalization.map_units T
      (⟨algebraMap A P a, hs ha⟩ : z.primeCompl)) s
  let r := (({ toRingHom := IsLocalization.lift hu
               commutes' := IsLocalization.lift_eq hu } :
    Lₚ[p] →ₐ[P] T).comp (de336_factorEval_toLocalization Q N p).choose)
  let j' : T →ₐ[P] V :=
    { toRingHom := j
      commutes' := fun a => (Localization.localRingHom_to_map z q.asIdeal f rfl a).trans
        (IsScalarTower.algebraMap_apply P C V a).symm }
  have hv (s : Sₚ[p]) : IsUnit (algebraMap P V s.val) :=
    j'.commutes s.val ▸ (hu s).map j'.toMonoidHom
  have hr := de336_factorHom_ext_of_units Q N p hv (j'.comp r) (IsScalarTower.toAlgHom P C V)
  have hj := de336_localRingHom_bijective_of_lift f q.asIdeal r.toRingHom r.commutes
    (fun x => DFunLike.congr_fun hr x)
  have hf : (algebraMap P T).Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat T z.primeCompl)
  have he : (algebraMap C V).comp c = j.comp ((algebraMap P T).comp (algebraMap A P)) :=
    RingHom.ext fun x => (Localization.localRingHom_to_map z q.asIdeal f rfl _).symm
  exact he ▸ (((RingHom.flat_algebraMap_iff.mpr Q.flat).comp hf).comp
    (RingHom.Flat.of_bijective hj))

private theorem de336_formalTensor_flatAt (q₀ : PrimeSpectrum (Q.formalTensor N)) :
    let c := (algebraMap P (Q.formalTensor N)).comp (algebraMap A P)
    G.I ≤ q₀.asIdeal.comap c → ((algebraMap _ (Localization.AtPrime q₀.asIdeal)).comp c).Flat := by
  classical
  let B := Q.formalTensor N
  let c := (algebraMap P B).comp (algebraMap A P)
  change G.I ≤ q₀.asIdeal.comap c → _
  intro hQ
  obtain ⟨p, hp⟩ := de336_exists_primeDenoms_outside N (PrimeSpectrum.comap c q₀) hQ
  let C := Q.formalFactor N p
  let ι : C →ₐ[P] B := (Sigma.ι (Q.formalFactor N) p).hom
  let q := PrimeSpectrum.comap ι.toRingHom q₀
  let T := Localization.AtPrime q.asIdeal
  let V := Localization.AtPrime q₀.asIdeal
  let j := Localization.localRingHom q.asIdeal q₀.asIdeal ι.toRingHom rfl
  have : q₀.asIdeal.IsPrime := q₀.isPrime
  have : (q₀.asIdeal.comap ι.toRingHom).IsPrime := q.isPrime
  have : IsLocalHom j := Localization.isLocalHom_localRingHom q.asIdeal q₀.asIdeal ι.toRingHom rfl
  have hι (a : P) : ι (algebraMap P C a) = algebraMap P B a := ι.commutes a
  let j' : T →ₐ[P] V :=
    { toRingHom := j
      commutes' := fun a => by
        rw [IsScalarTower.algebraMap_apply P C T, IsScalarTower.algebraMap_apply P B V]
        exact (Localization.localRingHom_to_map q.asIdeal q₀.asIdeal ι.toRingHom rfl _).trans
          (congrArg (algebraMap B V) (hι _)) }
  have hbase (ℓ : Nat.Primes) (hn : ℓ ≠ p) (s : A) (hs : s ∈ N.primeDenoms ℓ) :
      IsUnit (algebraMap P V (algebraMap A P s)) := by
    rw [IsScalarTower.algebraMap_apply P B V]
    exact IsLocalization.map_units V (⟨_, hp ℓ hn s hs⟩ : q₀.asIdeal.primeCompl)
  have hu (ℓ : Nat.Primes) (hn : ℓ ≠ p) (s : Sₚ[ℓ]) :
      IsUnit (algebraMap P T s.val) := by
    apply isUnit_of_map_unit j
    change IsUnit (j' (algebraMap P T s.val))
    rw [j'.commutes]
    exact de336_primeDenoms_units_of_base N ℓ (hbase ℓ hn) s
  let m (ℓ : Nat.Primes) : Q.formalFactor N ℓ ⟶ CommAlgCat.of P T :=
    if h : ℓ = p then eqToHom (congrArg (Q.formalFactor N) h) ≫
        CommAlgCat.ofHom (IsScalarTower.toAlgHom P C T)
    else CommAlgCat.ofHom
      (({ toRingHom := IsLocalization.lift (hu ℓ h)
          commutes' := IsLocalization.lift_eq (hu ℓ h) } :
          Lₚ[ℓ] →ₐ[P] T).comp
        (de336_factorEval_toLocalization Q N ℓ).choose)
  let r := (Sigma.desc m).hom
  have hr (x : C) : r (ι x) = algebraMap C T x := by
    have hm := Sigma.ι_comp_desc m p
    have hpos : m p = eqToHom (congrArg (Q.formalFactor N) (show p = p from rfl)) ≫
        CommAlgCat.ofHom (IsScalarTower.toAlgHom P C T) := dite_eq_left (c := p = p) rfl
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hm.trans
      (hpos.trans (Category.id_comp (CommAlgCat.ofHom (IsScalarTower.toAlgHom P C T)))))) x
  have hs : (CommAlgCat.ofHom (j'.comp r) : B ⟶ CommAlgCat.of P V) =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom P B V) := by
    apply Sigma.hom_ext
    intro ℓ
    apply CommAlgCat.hom_ext
    by_cases h : ℓ = p
    · subst ℓ
      exact AlgHom.ext fun x => (congrArg j (hr x)).trans
        (Localization.localRingHom_to_map q.asIdeal q₀.asIdeal ι.toRingHom rfl x)
    · exact de336_factorHom_ext_of_units Q N ℓ (de336_primeDenoms_units_of_base N ℓ (hbase ℓ h)) _ _
  have hj : Function.Bijective j := de336_localRingHom_bijective_of_lift ι.toRingHom q₀.asIdeal
    r.toRingHom hr (fun x => DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hs) x)
  let d := (algebraMap P C).comp (algebraMap A P)
  have hd : G.I ≤ q.asIdeal.comap d := fun a ha =>
    show ι (algebraMap P C (algebraMap A P a)) ∈ q₀.asIdeal from hι _ ▸ hQ ha
  have he : (algebraMap B V).comp c = j.comp ((algebraMap C T).comp d) := by
    ext a
    exact ((Localization.localRingHom_to_map q.asIdeal q₀.asIdeal ι.toRingHom rfl (d a)).trans
      (congrArg (algebraMap B V) (hι _))).symm
  rw [he]
  exact (de336_formalFactor_flatAt Q N p q hd).comp (.of_bijective hj)

private theorem de336_evaluation_ker_local (q₀ : PrimeSpectrum (Q.formalTensor N))
    (hQ : G.I ≤ q₀.asIdeal.comap ((algebraMap P _).comp (algebraMap A P))) :
    RingHom.ker (Q.evaluation N).toRingHom ≤
      RingHom.ker (algebraMap _ (Localization.AtPrime q₀.asIdeal)) := by
  let B := Q.formalTensor N
  let T := Localization.AtPrime q₀.asIdeal
  let c := ((algebraMap B T).comp (algebraMap P B)).comp (algebraMap A P)
  have hf : c.Flat := de336_formalTensor_flatAt Q N q₀ hQ
  let := c.toAlgebra
  have : Module.Flat A T := hf
  intro x hx
  obtain ⟨s, hs⟩ := de336_evaluation_ker_torsion Q N (RingHom.mem_ker.mp hx)
  have hreg : IsSMulRegular T (algebraMap A T s.val) :=
    (isRegular_iff_mem_nonZeroDivisors.mpr (de336_denoms_regular N s.property)).isSMulRegular.of_flat
  apply (show IsLeftRegular (c s.val) from hreg).mul_left_eq_zero_iff.mp
  exact ((map_mul (algebraMap B T) _ _).symm.trans
    ((congrArg (algebraMap B T) hs).trans (map_zero _)))

end

section

private theorem de336_reduce_bijective {B C : Type*} [CommRing B] [CommRing C]
    [Algebra P B] [Algebra P C] (J : Ideal A) (f : B →ₐ[P] C)
    (hf : Function.Surjective f)
    (hk : RingHom.ker f.toRingHom ≤ J.map ((algebraMap P B).comp (algebraMap A P))) :
    Function.Bijective (sw328_45_reduce J f) := by
  let d := (algebraMap P B).comp (algebraMap A P)
  let c := (algebraMap P C).comp (algebraMap A P)
  have hm : (J.map d).map f.toRingHom = J.map c := by
    rw [Ideal.map_map]
    exact congrArg J.map (RingHom.ext fun x => f.commutes (algebraMap A P x))
  have he : (J.map c).comap f.toRingHom = J.map d := by
    rw [← hm, Ideal.comap_map_of_surjective f.toRingHom hf]
    exact sup_eq_left.mpr hk
  constructor
  · rintro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    rw [← he]
    apply Ideal.mem_comap.mpr
    rw [map_sub]
    exact Ideal.Quotient.eq.mp hxy
  · intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩

private theorem de336_evaluation_ker_le (J : Ideal A) (hJ : G.I ≤ J.radical) :
    RingHom.ker (Q.evaluation N).toRingHom ≤
      J.map ((algebraMap P (Q.formalTensor N)).comp (algebraMap A P)) := by
  let d := (algebraMap P (Q.formalTensor N)).comp (algebraMap A P)
  apply le_trans _ (Ideal.iInf_ker_le (J.map d))
  refine le_iInf fun q => le_iInf fun hq => le_iInf fun hle => ?_
  apply de336_evaluation_ker_local Q N ⟨q, hq⟩
  have hprime : (q.comap d).IsPrime := Ideal.comap_isPrime _ _
  exact hJ.trans (hprime.radical_le_iff.mpr (Ideal.map_le_iff_le_comap.mp hle))

end

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. Clause c3. The induced evaluation map
U/I^bU → F/I^bF is an isomorphism for every positive b. -/
theorem evaluation_mod_I (b : ℕ+) :
    IsIso (CommRingCat.ofHom (Q.evaluationModI N b)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply de336_reduce_bijective (G.I ^ b.val) _ (Q.evaluation_surjective N)
  apply de336_evaluation_ker_le Q N
  intro a ha
  exact ⟨b.val, Ideal.pow_mem_pow ha _⟩

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. The map induced by evaluation of the pth factor
on the quotients where (p,I)^b vanishes. -/
def factorEvalModPrime (p : Nat.Primes) (b : ℕ+) :=
  sw328_45_reduce ((Ideal.span {(p.val : A)} ⊔ G.I) ^ b.val)
    ((Q.evaluation N).comp (Sigma.ι (Q.formalFactor N) p).hom)

theorem factorEvalModPrime_mk (p : Nat.Primes) (b : ℕ+) (x : Q.formalFactor N p) :
    Q.factorEvalModPrime N p b (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (Q.evaluation N ((Sigma.ι (Q.formalFactor N) p).hom x)) := by rfl

section

private def de336_reduceAlgHom {B C : Type*} [CommRing B] [CommRing C] [Algebra P B] [Algebra P C]
    (J : Ideal A) (f : B →ₐ[P] C) :
    (B ⧸ J.map ((algebraMap P B).comp (algebraMap A P))) →ₐ[P]
      (C ⧸ J.map ((algebraMap P C).comp (algebraMap A P))) where
  toRingHom := sw328_45_reduce J f
  commutes' x := congrArg (Ideal.Quotient.mk _) (f.commutes x)

private theorem de336_other_prime_units {B : Type*} [CommRing B] [Algebra P B]
    (p ℓ : Nat.Primes) (b : ℕ+) (hne : ℓ ≠ p) :
    let J := (Ideal.span {(p.val : A)} ⊔ G.I) ^ b.val
    let T := B ⧸ J.map ((algebraMap P B).comp (algebraMap A P))
    ∀ s : Sₚ[ℓ], IsUnit (algebraMap P T s.val) := by
  let H := Ideal.span {(p.val : A)} ⊔ G.I
  let J := H ^ b.val
  let T := B ⧸ J.map ((algebraMap P B).comp (algebraMap A P))
  let c := (algebraMap P T).comp (algebraMap A P)
  let g := Ideal.Quotient.lift J c fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  have hp : Ideal.Quotient.mk H (p.val : A) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hc := (de336_primes_isCoprime (A := A) p ℓ hne).map (Ideal.Quotient.mk H)
  rw [hp] at hc
  have hunit := isCoprime_zero_left.mp hc
  have liftUnit (a : A) (ha : IsUnit (Ideal.Quotient.mk H a)) : IsUnit (c a) :=
    ((Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk H b.property.ne').mpr ha).map g
  have hle : N.primeDenoms ℓ ≤ (IsUnit.submonoid T).comap c := by
    apply Submonoid.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ rfl
      exact liftUnit _ hunit
    · rintro _ ⟨j, rfl⟩
      have hsub := Ideal.Quotient.eq.mp ((N.residue_primePow ℓ j).trans
        (map_natCast (Ideal.Quotient.mk G.I) ℓ.val).symm)
      have he := Ideal.Quotient.eq.mpr (Ideal.mem_sup_right (S := Ideal.span {(p.val : A)}) hsub)
      exact liftUnit _ (he.symm ▸ hunit)
  exact de336_primeDenoms_units_of_base N ℓ (fun x hx => hle hx)

private theorem de336_reduced_inclusion_bijective (p : Nat.Primes) (b : ℕ+) :
    Function.Bijective (sw328_45_reduce ((Ideal.span {(p.val : A)} ⊔ G.I) ^ b.val)
      (Sigma.ι (Q.formalFactor N) p).hom) := by
  classical
  let J := (Ideal.span {(p.val : A)} ⊔ G.I) ^ b.val
  let B := Q.formalTensor N
  let C := Q.formalFactor N p
  let ι : C →ₐ[P] B := (Sigma.ι (Q.formalFactor N) p).hom
  let JB := J.map ((algebraMap P B).comp (algebraMap A P))
  let JC := J.map ((algebraMap P C).comp (algebraMap A P))
  let QB := B ⧸ JB
  let QC := C ⧸ JC
  let qC := Ideal.Quotient.mkₐ P JC
  let ι' := de336_reduceAlgHom J ι
  let atPrime (ℓ : Nat.Primes) : Q.formalFactor N ℓ ⟶ CommAlgCat.of P QC :=
    if h : ℓ = p then eqToHom (congrArg (Q.formalFactor N) h) ≫ CommAlgCat.ofHom qC
    else
      let hu := de336_other_prime_units (B := C) N p ℓ b h
      let k : Lₚ[ℓ] →ₐ[P] QC :=
        { toRingHom := IsLocalization.lift hu, commutes' := IsLocalization.lift_eq hu }
      CommAlgCat.ofHom (k.comp (de336_factorEval_toLocalization Q N ℓ).choose)
  let m := Sigma.desc atPrime
  have hm (x : C) : m.hom (ι x) = qC x := by
    have h := Sigma.ι_comp_desc atPrime p
    have hp : atPrime p = (𝟙 (Q.formalFactor N p)) ≫ CommAlgCat.ofHom qC := dite_eq_left rfl
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (h.trans (hp.trans (Category.id_comp _)))) x
  let toC : B →ₐ[P] QC := m.hom
  let r : QB →ₐ[P] QC := Ideal.Quotient.liftₐ _ toC (by
    intro x hx
    apply RingHom.mem_ker.mp
    refine Ideal.map_le_iff_le_comap.mpr ?_ hx
    intro a ha
    apply RingHom.mem_ker.mpr
    exact (toC.commutes (algebraMap A P a)).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)))
  have hr : Function.LeftInverse r ι' := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hm x
  have hs : Function.RightInverse r ι' := by
    let qB := Ideal.Quotient.mkₐ P JB
    have he : (CommAlgCat.ofHom (ι'.comp m.hom) : B ⟶ CommAlgCat.of P QB) = CommAlgCat.ofHom qB := by
      apply Sigma.hom_ext
      intro ℓ
      apply CommAlgCat.hom_ext
      by_cases h : ℓ = p
      · subst ℓ
        exact AlgHom.ext fun x => congrArg ι' (hm x)
      · exact de336_factorHom_ext_of_units Q N ℓ (de336_other_prime_units (B := B) N p ℓ b h) _ _
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom he) x
  exact ⟨hr.injective, hs.surjective⟩

end

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. Clause c4. For every prime p and positive b,
the induced evaluation map Uₚ/(p,I)^bUₚ → F/(p,I)^bF is an isomorphism. -/
theorem factorEval_mod_prime (p : Nat.Primes) (b : ℕ+) :
    IsIso (CommRingCat.ofHom (Q.factorEvalModPrime N p b)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let J := (Ideal.span {(p.val : A)} ⊔ G.I) ^ b.val
  have hJ : G.I ≤ J.radical := fun x hx => ⟨b.val, Ideal.pow_mem_pow (Ideal.mem_sup_right hx) _⟩
  have he := de336_reduce_bijective J (Q.evaluation N) (Q.evaluation_surjective N)
    (de336_evaluation_ker_le Q N J hJ)
  let ι := (Sigma.ι (Q.formalFactor N) p).hom
  have h : Q.factorEvalModPrime N p b = (sw328_45_reduce J (Q.evaluation N)).comp
      (sw328_45_reduce J ι) := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  change Function.Bijective (Q.factorEvalModPrime N p b)
  rw [h]
  exact he.comp (de336_reduced_inclusion_bijective Q N p b)

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. Clause c5. At each point of Spec F whose
contraction lies in V(I), the local ring map from the base is flat. -/
theorem fractions_flatAt (z : PrimeSpectrum F) :
    let c := (algebraMap P F).comp (algebraMap A P)
    let a := PrimeSpectrum.comap c z
    G.I ≤ a.asIdeal → (Localization.localRingHom a.asIdeal z.asIdeal c rfl).Flat := by
  let B := Q.formalTensor N
  let f := (Q.evaluation N).toRingHom
  let q := PrimeSpectrum.comap f z
  let T := Localization.AtPrime q.asIdeal
  let V := Localization.AtPrime z.asIdeal
  let d := (algebraMap P B).comp (algebraMap A P)
  let c := (algebraMap P F).comp (algebraMap A P)
  let a := PrimeSpectrum.comap c z
  let j := Localization.localRingHom q.asIdeal z.asIdeal f rfl
  change G.I ≤ a.asIdeal → _
  intro ha
  have hfd (x : A) : f (d x) = c x := (Q.evaluation N).commutes _
  have hQ : G.I ≤ q.asIdeal.comap d := fun x hx =>
    show f (d x) ∈ z.asIdeal from hfd x ▸ ha hx
  let r := f.liftOfSurjective (Q.evaluation_surjective N)
    ⟨algebraMap B T, de336_evaluation_ker_local Q N q hQ⟩
  have hr (x : B) : r (f x) = algebraMap B T x := f.liftOfSurjective_comp_apply _ _ x
  have hj : Function.Bijective j := by
    apply de336_localRingHom_bijective_of_lift f z.asIdeal r hr
    intro x
    obtain ⟨y, rfl⟩ := Q.evaluation_surjective N x
    exact (congrArg j (hr y)).trans (Localization.localRingHom_to_map _ _ f rfl y)
  have he : j.comp ((algebraMap B T).comp d) = (algebraMap F V).comp c :=
    RingHom.ext fun x => (Localization.localRingHom_to_map _ _ f rfl (d x)).trans
      (congrArg (algebraMap F V) (hfd x))
  have hf : ((algebraMap F V).comp c).Flat := he ▸
    (de336_formalTensor_flatAt Q N q hQ).comp (RingHom.Flat.of_bijective hj)
  exact (de336_flat_localRingHom_iff c z.asIdeal).mpr hf

section

private theorem de336_quotient_flat_of_local {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (I : Ideal S) (h : ∀ (q : PrimeSpectrum T), I ≤ q.asIdeal.comap f →
      ((algebraMap T (Localization.AtPrime q.asIdeal)).comp f).Flat) :
    (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).Flat := by
  let J := I.map f
  let g := Ideal.quotientMap J f Ideal.le_comap_map
  let := g.toAlgebra
  apply Module.flat_of_isLocalized_maximal (R := S ⧸ I) (T ⧸ J) (T ⧸ J)
    (fun q _ => Localization.AtPrime q) (fun q _ => Algebra.linearMap _ _)
  intro m hm
  let q := m.comap (Ideal.Quotient.mk J)
  let V := Localization.AtPrime q
  let W := V ⧸ J.map (algebraMap T V)
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have hq : J ≤ q := fun a ha => show Ideal.Quotient.mk J a ∈ m from
    (Ideal.Quotient.eq_zero_iff_mem.mpr ha) ▸ m.zero_mem
  have hf := h ⟨q, inferInstance⟩ (Ideal.map_le_iff_le_comap.mp hq)
  let l := (algebraMap T V).comp f
  have he := Ideal.map_map f (algebraMap T V) (I := I)
  let e := Ideal.quotEquivOfEq he.symm
  have : IsLocalization.AtPrime W m := isLocalization_atPrime_quotient q V J m rfl
  let e' := IsLocalization.algEquiv m.primeCompl W (Localization.AtPrime m)
  have hflat := ((RingHom.flat_quotientMap l hf I).comp
    (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective)).comp
    (RingHom.Flat.of_bijective (f := e'.toRingEquiv.toRingHom) e'.bijective)
  apply RingHom.flat_algebraMap_iff.mp
  convert hflat using 1
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ((IsScalarTower.algebraMap_apply (S ⧸ I) (T ⧸ J) (Localization.AtPrime m) _).trans
    (e'.commutes (Ideal.Quotient.mk J (f a))).symm)

end

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. Clause c6. For every positive b,
F/I^bF is flat over A/I^b via the canonical quotient of the base map. -/
theorem fractions_mod_I_flat (b : ℕ+) :
    let c := (algebraMap P F).comp (algebraMap A P)
    (Ideal.quotientMap ((G.I ^ b.val).map c) c Ideal.le_comap_map).Flat := by
  dsimp only
  apply de336_quotient_flat_of_local
  intro q hq
  apply (de336_flat_localRingHom_iff _ q.asIdeal).mp
  apply Q.fractions_flatAt N q
  intro x hx
  apply q.isPrime.mem_of_pow_mem b.val
  exact (map_pow ((algebraMap P F).comp (algebraMap A P)) x b.val) ▸ hq (Ideal.pow_mem_pow hx _)

section

variable (p : Nat.Primes)
local notation "H" => Ideal.span {(p.val : A)} ⊔ G.I

/-- Paper: Complete Theorem II.3.6.4.1, p. 197. A map from the pth factor with
(p,I) in the Jacobson radical of the target extends from that factor to the
actual prime-power fractions. The other primes are invertible there.
The target need not be classically separated. -/
theorem factor_lift_fractions {T : Type*} [CommRing T]
    (b : Q.formalFactor N p →+* T)
    (c : A →+* T) (hc : c = (b.comp (algebraMap P (Q.formalFactor N p))).comp (algebraMap A P))
    (hJ : (H).map c ≤ Ring.jacobson T) :
    ∃ a : F →+* T, a.comp ((Q.evaluation N).comp (Sigma.ι (Q.formalFactor N) p).hom).toRingHom = b := by
  classical
  let C := Q.formalFactor N p
  let B := Q.formalTensor N
  let S := (IsUnit.submonoid T).comap b
  let V := Localization S
  let v : V →+* T := IsLocalization.lift (fun s : S => (s.property : IsUnit (b s)))
  have hv (x : C) : v (algebraMap C V x) = b x := IsLocalization.lift_eq _ _
  have hu (ℓ : Nat.Primes) (hℓ : ℓ ≠ p) (s : A) (hs : s ∈ N.primeDenoms ℓ) :
      IsUnit (algebraMap P V (algebraMap A P s)) := by
    rw [IsScalarTower.algebraMap_apply P C V]
    apply IsLocalization.map_units V (⟨_, ?_⟩ : S)
    change IsUnit (b (algebraMap P C (algebraMap A P s)))
    rw [show b (algebraMap P C (algebraMap A P s)) = c s from RingHom.congr_fun hc.symm s]
    by_contra h
    obtain ⟨m, hm, hsm⟩ := exists_max_ideal_of_mem_nonunits h
    let q := PrimeSpectrum.comap c ⟨m, hm.isPrime⟩
    have hH : H ≤ q.asIdeal := Ideal.map_le_iff_le_comap.mp (hJ.trans (Ring.jacobson_le_of_isMaximal m))
    have hc' := (Nat.coprime_primes p.property ℓ.property).mpr (fun he => hℓ (Subtype.ext he.symm))
    have hcop : IsCoprime (p.val : A) (ℓ.val : A) := by
      simpa only [map_natCast] using hc'.isCoprime.map (Int.castRingHom A)
    exact de336_primeDenoms_outside N q (le_sup_right.trans hH) ℓ
      (Ideal.IsPrime.notMem_of_isCoprime_of_mem hcop
        (hH (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))) hs hsm
  let m (ℓ : Nat.Primes) : Q.formalFactor N ℓ ⟶ CommAlgCat.of P V :=
    if h : ℓ = p then eqToHom (congrArg (Q.formalFactor N) h) ≫
      CommAlgCat.ofHom (IsScalarTower.toAlgHom P C V)
    else CommAlgCat.ofHom (({ toRingHom := IsLocalization.lift (de336_primeDenoms_units_of_base N ℓ (hu ℓ h))
                              commutes' := IsLocalization.lift_eq _ } :
      Localization (Sₚ[ℓ]) →ₐ[P] V).comp (de336_factorEval_toLocalization Q N ℓ).choose)
  let j := (Sigma.desc m).hom
  have hj (x : C) : j ((Sigma.ι (Q.formalFactor N) p).hom x) = algebraMap C V x := by
    have hm := Sigma.ι_comp_desc m p
    have hpos : m p = eqToHom (congrArg (Q.formalFactor N) (show p = p from rfl)) ≫
        CommAlgCat.ofHom (IsScalarTower.toAlgHom P C V) := dite_eq_left (c := p = p) rfl
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hm.trans
      (hpos.trans (Category.id_comp (CommAlgCat.ofHom (IsScalarTower.toAlgHom P C V)))))) x
  let g := v.comp j.toRingHom
  have hg (x : A) : g (algebraMap P B (algebraMap A P x)) = c x := by
    rw [hc]
    exact (congrArg v (j.commutes _)).trans ((congrArg v
      (IsScalarTower.algebraMap_apply P C V _)).trans (hv _))
  have hker : RingHom.ker (Q.evaluation N).toRingHom ≤ RingHom.ker g := by
    intro x hx
    apply eq_zero_of_localization
    intro m hm
    let q₀ := PrimeSpectrum.comap g ⟨m, hm.isPrime⟩
    have hQ : G.I ≤ q₀.asIdeal.comap ((algebraMap P B).comp (algebraMap A P)) := fun a ha =>
      show g (algebraMap P B (algebraMap A P a)) ∈ m from
        hg a ▸ Ring.jacobson_le_of_isMaximal m (hJ (Ideal.mem_map_of_mem c (Ideal.mem_sup_right ha)))
    have hz := RingHom.mem_ker.mp (de336_evaluation_ker_local Q N q₀ hQ hx)
    let l := Localization.localRingHom q₀.asIdeal m g rfl
    exact (Localization.localRingHom_to_map q₀.asIdeal m g rfl x).symm.trans
      ((congrArg l hz).trans (map_zero _))
  let a := (Q.evaluation N).toRingHom.liftOfSurjective (Q.evaluation_surjective N) ⟨g, hker⟩
  refine ⟨a, RingHom.ext fun x => ?_⟩
  change a (Q.evaluation N ((Sigma.ι (Q.formalFactor N) p).hom x)) = _
  exact ((Q.evaluation N).toRingHom.liftOfSurjective_comp_apply _ _ _).trans
    ((congrArg v (hj x)).trans (hv x))

end

section

variable (p : Nat.Primes)

/-- The δ-structure on the formal factor inherited from the free δ-algebra. -/
@[instance_reducible] def factorDelta : DeltaRing p.val (Q.formalFactor N p) :=
  @DeltaRing.instDeltaRingQuotientDeltaStabilization p.val Free _ (Q.freeDelta_exists N p).exists.choose
    (de336_relations Q N p)

/-- The canonical δ-operation on P agrees with the one on coefficients of the factor. -/
theorem factor_delta_coeff (x : P) :
    letI := Q.factorDelta N p
    algebraMap P (Q.formalFactor N p) (canonicalDelta Q.lambda p x) =
      DeltaRing.delta p.val (algebraMap P (Q.formalFactor N p) x) := by
  let : DeltaRing p.val Free := (Q.freeDelta_exists N p).exists.choose
  let mk := de336_factorMk Q N p
  have he := (Q.freeDelta_exists N p).exists.choose_spec.1 x
  exact (congrArg mk he.symm).trans
    ((DeltaRing.isDeltaMap_mk_deltaStabilization (p := p.val) (I := de336_relations Q N p)).map_delta _)

/-- Paper: Complete Theorem II.3.6.4.1, p. 197. Universality of the uncompleted
factor for δ-maps to a ring with regular image of the denominator. -/
theorem factor_maps_of_divisions {T : Type*} [CommRing T] [DeltaRing p.val T]
    (f : P →+* T) (hf : ∀ x, f (canonicalDelta Q.lambda p x) = DeltaRing.delta p.val (f x))
    (hd : IsLeftRegular (f (algebraMap A P (N.d p.val))))
    (hy : ∀ i : Fin Q.equations.length, f (algebraMap A P (N.d p.val)) ∣
      f (Q.phi p (Q.equations.get i))) :
    letI := Q.factorDelta N p
    ∃! g : Q.formalFactor N p →+* T, DeltaRing.IsDeltaMap p.val g ∧
      g.comp (algebraMap P (Q.formalFactor N p)) = f := by
  let C := Q.formalFactor N p
  let := f.toAlgebra
  let := (Q.freeDelta_exists N p).exists.choose
  let := Q.factorDelta N p
  choose y he using hy
  let δ := DeltaRing.delta p.val (A := T)
  let v (z : Vars) := δ^[z.2] (y z.1)
  let h : Free →ₐ[P] T := MvPolynomial.aeval v
  have hC (x : P) : h.toRingHom (MvPolynomial.C x) = f x := MvPolynomial.aeval_C _ _
  have hX (i : Vars) : h.toRingHom (MvPolynomial.X i) = v i := MvPolynomial.aeval_X _ _
  obtain ⟨hcoeff, hvar⟩ := (Q.freeDelta_exists N p).exists.choose_spec
  have hδ : DeltaRing.IsDeltaMap p.val h.toRingHom := by
    apply DeltaRing.isDeltaMap_of_closure_eq_top (sw328_45_polynomial_closure Vars)
    rintro _ (⟨a, rfl⟩ | ⟨⟨i,j⟩, rfl⟩)
    · rw [hcoeff, hC, hC]; exact hf _
    · rw [hvar, hX, hX]; exact Function.iterate_succ_apply' δ j _
  have hkill : de336_relations Q N p ≤ RingHom.ker h.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [de336_divisionRelation, map_sub, map_mul, hC, hC, hX]
    exact sub_eq_zero.mpr (he i).symm
  let J := DeltaRing.deltaStabilization p.val (de336_relations Q N p)
  have hJ : J ≤ RingHom.ker h.toRingHom := (ClosureOperator.IsClosed.closure_le_iff
    (DeltaRing.isClosed_deltaStabilization_iff.mpr hδ.delta_mem_ker)).mpr hkill
  let g := Ideal.Quotient.lift J h.toRingHom (fun x hx => RingHom.mem_ker.mp (hJ hx))
  have hg : g.comp (de336_factorMk Q N p).toRingHom = h.toRingHom := rfl
  have hdg : DeltaRing.IsDeltaMap p.val g := DeltaRing.isDeltaMap_quotient_lift _ hδ _
  refine ⟨g, ⟨hdg, RingHom.ext fun a => (RingHom.congr_fun hg (MvPolynomial.C a)).trans (hC a)⟩, ?_⟩
  rintro g' ⟨hδ', hg'⟩
  have hgen (i : Fin Q.equations.length) (j : ℕ) :
      g' (Q.formalVariable N p i j) = v (i,j) := by
    induction j with
    | zero =>
      apply hd
      have hr : algebraMap P C (algebraMap A P (N.d p.val)) * Q.formalVariable N p i 0 =
          algebraMap P C (Q.phi p (Q.equations.get i)) :=
        sub_eq_zero.mp (DeltaRing.mk_deltaStabilization_eq_zero (p := p.val) (I := de336_relations Q N p)
          (Ideal.subset_span ⟨i, rfl⟩))
      have hc (a : P) : g' (algebraMap P C a) = f a := RingHom.congr_fun hg' a
      have he' := congrArg g' hr
      rw [map_mul, hc, hc] at he'
      exact he'.trans (he i)
    | succ j ih =>
      have hnext : DeltaRing.delta p.val (Q.formalVariable N p i j) = Q.formalVariable N p i (j+1) :=
        (DeltaRing.delta_mk_deltaStabilization (p := p.val) (de336_relations Q N p) _).trans
          (congrArg (de336_factorMk Q N p) (hvar (i,j)))
      rw [← hnext, hδ'.map_delta, ih]
      exact (Function.iterate_succ_apply' δ j _).symm
  have he' : g'.comp (de336_factorMk Q N p).toRingHom = h.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · exact fun a => (RingHom.congr_fun hg' a).trans (hC a).symm
    · exact fun ⟨i,j⟩ => (hgen i j).trans (hX _).symm
  apply RingHom.ext
  intro x
  obtain ⟨z, rfl⟩ := de336_factorMk_surjective Q N p x
  exact RingHom.congr_fun (he'.trans hg.symm) z

/-- Divisibility of every Frobenius image of a relation in the prime-power algebra. -/
theorem marked_fractions (x : P) (hx : x ∈ Q.K) :
    algebraMap P F (algebraMap A P (N.d p.val)) ∣ algebraMap P F (Q.phi p x) := by
  let g := primeInclude (P := P) N p
  let u := Q.primeFraction N p x
  have hu : u ∈ Q.primeFractions N p := by
    rw [primeFractions, Algebra.mem_sInf]
    exact fun B hB => hB.1 x hx
  have hmem : g u ∈ F := Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, u, hu, rfl⟩)
  refine ⟨⟨g u, hmem⟩, Subtype.ext ?_⟩
  change algebraMap P L (Q.phi p x) = algebraMap P L (algebraMap A P (N.d p.val)) * g u
  have eq := congrArg g (Q.mul_primeFraction N p x)
  simp only [map_mul, AlgHom.commutes] at eq
  exact eq.symm

end

end Presentation

/-- Paper: Complete Definition II.1.3.1.1, p. 142. For the polynomial λ-structure with
ψⁿ(Xᵢ) = Xᵢⁿ, the general prime-power fraction algebra is the previously defined polynomial one. -/
theorem fractions_eq_polynomial {σ : Type v}
    (Q : Presentation G (MvPolynomial σ A) R) (N : Normalized G)
    (hX : ∀ n : ℕ, n ≠ 0 → ∀ i : σ, Q.lambda.adams n (MvPolynomial.X i) = MvPolynomial.X i ^ n) :
    Q.fractions N = AllOrders.fractions N σ Q.K := by
  let B := MvPolynomial σ A
  have hφ (p : Nat.Primes) (x : B) : Q.phi p x = polyPsi G σ p.val p.property.ne_zero x := by
    rw [Presentation.phi_apply]
    exact (polyPsi_eq_adams G σ Q.lambda Q.special Q.map_lambda hX p.val p.property.ne_zero x).symm
  have hloc (p : Nat.Primes) : Q.primePhi N p = AllOrders.primePhi N σ p := by
    apply IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid B (N.primeDenoms p))
    exact RingHom.ext fun x => by
      rw [RingHom.comp_apply, RingHom.comp_apply, Q.primePhi_algebraMap,
        primePhi_algebraMap, hφ]
  have hδ (p : Nat.Primes) : Q.primeDelta N p = AllOrders.primeDelta N σ p := by
    funext z
    rw [Q.primeDelta_apply, AllOrders.primeDelta, hloc]
  have hf (p : Nat.Primes) : Q.primeFraction N p = AllOrders.primeFraction N σ p := by
    funext x
    unfold Presentation.primeFraction AllOrders.primeFraction
    rw [hφ]
  have hi (p : Nat.Primes) :
      Presentation.primeInclude (P := B) N p = AllOrders.primeInclude N σ p := by rfl
  simp only [Presentation.fractions, AllOrders.fractions, Presentation.primeFractions,
    AllOrders.primeFractions, hi, hδ, hf]


section Witness

open scoped nonZeroDivisors

local notation "B" => MvPolynomial (Fin 1) ℤ
local notation "SB" => Algebra.algebraMapSubmonoid B intNormalized.denoms
local notation "LB" => Localization SB
local notation "X" => (MvPolynomial.X (0 : Fin 1) : B)

private theorem sw328_45_int_localization_injective : Function.Injective (algebraMap B LB) := by
  apply IsLocalization.injective LB (M := SB)
  have h : intNormalized.denoms ≤ (ℤ)⁰ := by
    refine Submonoid.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro a ⟨k, hk, rfl⟩
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa using hk)
    · rintro a ⟨n, hn, rfl⟩
      exact (isRegular_iff_mem_nonZeroDivisors.mp
        (isLeftRegular_iff_isRegular.mp (intNormalized.regular n hn)))
  rintro _ ⟨a, ha, rfl⟩
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  have ha₀ : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (h ha)
  exact fun hz => ha₀ (MvPolynomial.C_injective (Fin 1) ℤ (hz.trans (map_zero _).symm))

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. Joint non-vacuity for the integral presentation
with the single coordinate as its equation. The prime-two division is X²/2 and lies outside
the image of the polynomial algebra in the common localization. -/
theorem integral_witness :
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    ∃ Q : Presentation intPrism B (ℤ ⧸ intPrism.I),
      Q.equations = [X] ∧ Q.K ≠ ⊤ ∧ Q.phi p X = X ^ 2 ∧
      ∀ y : B, Presentation.primeInclude intNormalized p (Q.primeFraction intNormalized p X) ≠
        algebraMap B LB y := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hc := intPrism_complete
  let M := intNormalized.toNormalization hc.1 hc.2 (intNormalized.toGlobalPrism_bounded hc.1)
  obtain ⟨U, _, heq⟩ := Toric.presentation_exists M 1
  let Q : Presentation intPrism B (ℤ ⧸ intPrism.I) :=
    { lambda := (Toric.lambdaAlgebra M 1).lambda
      special := (Toric.lambdaAlgebra M 1).special
      map_lambda := (Toric.lambdaAlgebra M 1).map_lambda
      flat := U.flat
      finiteType := U.finiteType
      ε := U.ε
      onto := U.onto
      equations := U.equations
      kernel := U.kernel
      regular := U.regular }
  have hφ : Q.phi p X = X ^ 2 := by
    rw [Presentation.phi_apply]
    exact (Toric.lambdaAlgebra_exists 1 M).exists.choose_spec 2 (by decide) 0
  have he : Q.equations = [X] := heq.trans (by
    change List.ofFn (MvPolynomial.X : Fin 1 → B) = [X]
    rw [List.ofFn_succ, List.ofFn_zero])
  have hk : Q.K ≠ ⊤ := by
    have : Nontrivial (ℤ ⧸ intPrism.I) := by
      rw [intPrism_I]
      infer_instance
    rw [Presentation.K_def]
    exact RingHom.ker_ne_top Q.ε.toRingHom
  refine ⟨Q, he, hk, hφ, ?_⟩
  intro y hy
  have h := congrArg (Presentation.primeInclude (P := B) intNormalized p)
    (Q.mul_primeFraction intNormalized p X)
  rw [map_mul, AlgHom.commutes, hy, AlgHom.commutes, ← map_mul] at h
  apply sw328_45_int_localization_injective at h
  rw [hφ, intNormalized_d, intDenom_prime, map_natCast] at h
  have hh := congrArg (fun z : B => z.coeff (Finsupp.single (0 : Fin 1) 2)) h
  change (MvPolynomial.C (2 : ℤ) * y).coeff _ = (X ^ 2).coeff _ at hh
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow,
    ite_eq_left rfl] at hh
  omega

end Witness

end Masullo.ADIV.AllOrders.DivisionsExact
