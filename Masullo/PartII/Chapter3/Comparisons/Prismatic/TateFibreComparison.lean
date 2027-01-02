module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistBreuilKisin
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistCanonical
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistCanonical_Comparison

/-!
# Lifting the normalized projective comparison

Complete, Theorem II.3.8.1.2, p. 207. The derived reduction of Adams H² gives the
logarithmically normalized inverse twist. Given any line over B with specified
conormal fibre, we lift this comparison and take signed powers. The lift over B
is an explicit input throughout. Its existence alone does not single out a Chern class.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.PrimeComparison.Prismatic
open Masullo.ADIV.StringCobar Masullo.Foundations.PrismaticSite.HodgeTate
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard projectiveLine_smooth
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Lifting

variable {R : Type u} [CommRing R] {M P : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] [Module.Invertible R M] [Module.Invertible R P]

/-- Projectivity lifts the map on the fibre. Nakayama makes the lift surjective,
and a surjection between invertible modules is an isomorphism. -/
private theorem liftLines (I : Ideal R) (hI : I ≤ Ring.jacobson R)
    (e : (R ⧸ I) ⊗[R] M ≃ₗ[R ⧸ I] (R ⧸ I) ⊗[R] P) :
    ∃ f : M ≃ₗ[R] P, ∀ x, (1 : R ⧸ I) ⊗ₜ[R] f x = e (1 ⊗ₜ x) := by
  let q := TensorProduct.mk R (R ⧸ I) P 1
  let g := (e.toLinearMap.restrictScalars R).comp (TensorProduct.mk R (R ⧸ I) M 1)
  obtain ⟨f, hf⟩ := Module.projective_lifting_property q g
    (TensorProduct.mk_surjective R P (R ⧸ I) Ideal.Quotient.mk_surjective)
  have hs : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, ← top_le_iff]
    refine Submodule.le_of_le_smul_of_le_jacobson (Module.Finite.fg_top) hI fun y _ => ?_
    obtain ⟨x, hx⟩ := (e.surjective.comp
      (TensorProduct.mk_surjective R M (R ⧸ I) Ideal.Quotient.mk_surjective)) (q y)
    have he : q (f x) = q y := (LinearMap.congr_fun hf x).trans hx
    refine Submodule.mem_sup.mpr ⟨f x, ⟨x, rfl⟩, y - f x, ?_, add_sub_cancel _ _⟩
    rw [← LinearMap.ker_tensorProductMk, LinearMap.mem_ker, map_sub, he, sub_self]
  exact ⟨LinearEquiv.ofBijective f (Module.Invertible.bijective_of_surjective hs),
    fun x => LinearMap.congr_fun hf x⟩

end Lifting

section Composition

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] (g : S →+* T) {M : ModuleCat.{u} R} {P : ModuleCat.{u} S}
  {U : ModuleCat.{u} T} (a : S ⊗[R] M ≃ₗ[S] P) (b : extendAlong g P ≃ₗ[T] U)

private def composite : extendAlong (g.comp (algebraMap R S)) M ≃ₗ[T] U :=
  letI := g.toAlgebra
  letI := (g.comp (algebraMap R S)).toAlgebra
  haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M).symm.trans
    ((a.baseChange S T _ _).trans b)

private theorem composite_tmul (t : T) (s : S) (x : M) :
    letI := g.toAlgebra
    letI := (g.comp (algebraMap R S)).toAlgebra
    composite g a b ((g s * t) ⊗ₜ[R] x) = b (t ⊗ₜ[S] a (s ⊗ₜ[R] x)) := by
  let _ := g.toAlgebra
  let _ := (g.comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  exact congrArg ((a.baseChange S T _ _).trans b)
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M).symm_apply_apply
      (t ⊗ₜ[S] (s ⊗ₜ[R] x)))

end Composition

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "φ" => toCompletedBase (JointCompletion.prism J) p
local notation "ℙ" => projectiveLineMap (A ⧸ AllOrders.Prism.I G)
local notation "K" => KpB ℙ N k p J
local notation "π" => baseQuotient N p J
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "C" => TauCeti.PrismCat.carrier Q ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)
local notation "Λ" => conormal (completedBP p (JointCompletion.normalization J))

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Derived reduction agrees with
the comparison obtained by scalar transitivity on the global line. -/
theorem adamsDerivedReduction_eq (hc : G.IsICrystalline) :
    adamsDerivedReduction N k p J hc = adamsFibre N k p J hc := by
  refine (adamsDerivedReduction_eq_iff N k p J hc).mpr fun x => ?_
  rw [inverseTateReduction_apply]
  obtain ⟨z, hz, hy⟩ := reductionClass_spec ℙ N k p J 2 (inverseTateClass N k x)
  have h : z = primeLineClass N k p J 2 (inverseTateClass N k x) :=
    (classAlong_universal φ 2).ext (hz.trans (classExtend_spec φ K 2 _).symm)
  subst z
  exact congrArg (classEquiv (lineFibre N k p J) 2)
    ((classAlong_universal π 2).ext (hy.trans (classExtend_spec π (lineFibre N k p J) 2 _).symm))

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Reading the reduced projective
class against the class of dT/T gives the inverse Tate specialization. -/
theorem adamsDerivedReduction_specialization (hc : G.IsICrystalline) (c : C) (b : B)
    (x : inverseTateLine N k) :
    letI := (π).toAlgebra
    letI := residueAlgebra N p J
    fibreLog N k p J (adamsDerivedReduction N k p J hc
      (c ⊗ₜ[B] inverseTateAdams N k p J hc (b ⊗ₜ[Â] x))) =
        inverseTateSpecialization k p J hc ((π b * c) ⊗ₜ[Â] x) := by
  rw [adamsDerivedReduction_eq]
  exact inverseTateAdams_specialization N k p J hc c b x

/-- The unit comparing the two specializations over C is one. -/
theorem tateSpecialization_unit_eq_one (hc : G.IsICrystalline) (v : Cˣ)
    (hv : ∀ (n : ℤ) (z : reducedTate k (p := p) J n),
      tateSpecialization k p J hc n z = ((v ^ n : Cˣ) : C) • canonicalSpecialization k p J hc n z) :
    v = 1 := by
  refine (existsUnique_tateSpecialization_unit N k p J hc).unique hv fun n z => ?_
  rw [tateSpecialization_eq_canonical, one_zpow, Units.val_one, one_smul]

variable {L : ModuleCat.{u} (CompletedBase J.prism p)} [Module.Invertible (CompletedBase J.prism p) L]
  (β : extendAlong (baseQuotient N p J) L ≃ₗ[
    (completedBP p J.normalization).obj.carrier ⧸ (completedBP p J.normalization).obj.prism.ideal]
    conormal (completedBP p J.normalization))

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The reduction of the signed
powers of L induced by the specified identification of its fibre with J/J². -/
def conormalFibrePower (n : ℤ) : extendAlong π (linePower L n) ≃ₗ[C] linePower Λ n :=
  letI := (π).toAlgebra
  (lineExtend C L n).trans (lineMap (L := extendLine C L) β n)

/-- In weight one the reduction is exactly the given map. -/
theorem conormalFibrePower_one (c : C) (x : linePower L 1) :
    letI := (π).toAlgebra
    linePowerOne Λ (conormalFibrePower N p J β 1 (c ⊗ₜ[B] x)) =
      β (c ⊗ₜ[B] linePowerOne L x) :=
  letI := (π).toAlgebra
  (lineMap_one (L := extendLine C L) β _).trans (congrArg β (lineExtend_one C L c x))

/-- Reduction by the prescribed fibre identification respects multiplication. -/
theorem conormalFibrePower_mul (m n : ℤ) (c : C) (x : linePower L m) (y : linePower L n) :
    letI := (π).toAlgebra
    conormalFibrePower N p J β (m + n) (c ⊗ₜ[B] lineMul L m n (x ⊗ₜ y)) =
      lineMul Λ m n (conormalFibrePower N p J β m (c ⊗ₜ[B] x) ⊗ₜ
        conormalFibrePower N p J β n ((1 : C) ⊗ₜ[B] y)) :=
  letI := (π).toAlgebra
  (congrArg (lineMap (L := extendLine C L) β (m + n)) (lineExtend_mul C L n c x y)).trans
    (lineMap_mul (L := extendLine C L) β n _ _)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. A lift identifies Adams H²
with the inverse line so that its reduction through β agrees with the derived
quotient followed by the logarithmic edge isomorphism. -/
@[expose] def IsAdamsLift (hc : G.IsICrystalline)
    (e : adamsSecond N p J ≃ₗ[B] linePower L (-1)) : Prop :=
  letI := (π).toAlgebra
  ∀ y : adamsSecond N p J,
    conormalFibrePower N p J β (-1) ((1 : C) ⊗ₜ[B] e y) =
      fibreLog N k p J (adamsDerivedReduction N k p J hc ((1 : C) ⊗ₜ[B] y))

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. For any line with prescribed
conormal fibre there exists a lift of the normalized inverse comparison. -/
theorem exists_adamsLift (hc : G.IsICrystalline) :
    ∃ e : adamsSecond N p J ≃ₗ[B] linePower L (-1), IsAdamsLift N k p J β hc e := by
  have := adamsSecond_invertible N p J hc
  have := linePower_invertible L (-1)
  let δ := conormalFibrePower N p J β (-1)
  let σ := (adamsDerivedReduction N k p J hc).trans (fibreLog N k p J)
  let τ := σ.trans δ.symm
  let I₀ := TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)
  let I : Ideal B := I₀
  have hI : I ≤ Ring.jacobson B := TauCeti.Prism.ideal_le_jacobson (TauCeti.PrismCat.prism Q)
  obtain ⟨e, he⟩ := liftLines (R := B) (M := adamsSecond N p J) (P := linePower L (-1))
    I hI τ
  exact ⟨e, fun y => (congrArg δ (he y)).trans (δ.apply_symm_apply _)⟩

variable (e : adamsSecond N p J ≃ₗ[CompletedBase J.prism p] linePower L (-1))

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The signed comparison over B
for the chosen identification of projective cohomology in weight minus one. -/
def tateFibreComparison (hc : G.IsICrystalline) (n : ℤ) :
    B ⊗[Â] tatePower N k n ≃ₗ[B] linePower L n :=
  have := inverseTateLine_invertible N k hc
  reducePower ((inverseTateAdams N k p J hc).trans e) n

/-- In weight zero the comparison is the scalar map. -/
theorem tateFibreComparison_zero (hc : G.IsICrystalline) (b : B) (a : Â) :
    tateFibreComparison N k p J e hc 0 (b ⊗ₜ[Â] tatePowerZero.symm a) =
      (linePowerZero L).symm (φ a * b) :=
  have := inverseTateLine_invertible N k hc
  (reducePower_zero ((inverseTateAdams N k p J hc).trans e) b a).trans
    (congrArg (linePowerZero L).symm (Algebra.smul_def a b))

/-- The comparison preserves the unit. -/
theorem tateFibreComparison_unit (hc : G.IsICrystalline) :
    tateFibreComparison N k p J e hc 0 (1 ⊗ₜ[Â] tatePowerZero.symm 1) =
      (linePowerZero L).symm 1 := by
  rw [tateFibreComparison_zero, map_one, one_mul]

/-- In weight minus one the comparison recovers the chosen identification. -/
theorem tateFibreComparison_negOne (hc : G.IsICrystalline) (b : B) (x : tatePower N k (-1)) :
    tateFibreComparison N k p J e hc (-1) (b ⊗ₜ[Â] x) =
      e (inverseTateAdams N k p J hc (b ⊗ₜ[Â] tatePowerNegOne hc x)) :=
  have := inverseTateLine_invertible N k hc
  reducePower_negOne ((inverseTateAdams N k p J hc).trans e) b x

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Products in all signed weights. -/
theorem tateFibreComparison_mul (hc : G.IsICrystalline) (m n : ℤ) (b : B)
    (x : tatePower N k m) (y : tatePower N k n) :
    tateFibreComparison N k p J e hc (m + n) (b ⊗ₜ[Â] tateMul hc m n (x ⊗ₜ y)) =
      lineMul L m n (tateFibreComparison N k p J e hc m (b ⊗ₜ[Â] x) ⊗ₜ
        tateFibreComparison N k p J e hc n (1 ⊗ₜ[Â] y)) :=
  have := inverseTateLine_invertible N k hc
  reducePower_mul ((inverseTateAdams N k p J hc).trans e) n b x y

/-- The comparison commutes with transport along equalities of weights. -/
theorem tateFibreComparison_cast (hc : G.IsICrystalline) {m n : ℤ} (h : m = n) (b : B)
    (x : tatePower N k m) :
    tateFibreComparison N k p J e hc n (b ⊗ₜ[Â] tatePowerCast h x) =
      linePowerCast L h (tateFibreComparison N k p J e hc m (b ⊗ₜ[Â] x)) :=
  have := inverseTateLine_invertible N k hc
  reducePower_cast ((inverseTateAdams N k p J hc).trans e) h b x

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Duality between opposite powers. -/
theorem tateFibreComparison_pairing (hc : G.IsICrystalline) (n : ℤ) (b : B)
    (x : tatePower N k (-n)) (y : tatePower N k n) :
    linePairing L n (tateFibreComparison N k p J e hc (-n) (b ⊗ₜ[Â] x) ⊗ₜ
        tateFibreComparison N k p J e hc n (1 ⊗ₜ[Â] y)) =
      φ (tatePairing hc n (x ⊗ₜ y)) * b := by
  rw [linePairing_apply, ← tateFibreComparison_mul, ← tateFibreComparison_cast, tatePairing_apply]
  refine (congrArg (linePowerZero L) ((congrArg (fun z => tateFibreComparison N k p J e hc 0
    (b ⊗ₜ[Â] z)) (tatePowerZero.symm_apply_apply _).symm).trans
      (tateFibreComparison_zero N k p J e hc b _))).trans ?_
  exact (linePowerZero L).apply_symm_apply _


/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Reduce the chosen B-comparison
by the powers of β, using transitivity to start over the global base. -/
def tateFibreReduction (hc : G.IsICrystalline) : SpecializationFamily N k p J :=
  fun n => composite π (M := tatePower N k n) (P := linePower L n)
    (tateFibreComparison N k p J e hc n) (conormalFibrePower N p J β n)

/-- Scalar transitivity on a pure tensor, including the intermediate coefficient. -/
theorem tateFibreReduction_tmul (hc : G.IsICrystalline) (n : ℤ) (c : C) (b : B)
    (x : tatePower N k n) :
    letI := (π).toAlgebra
    letI := residueAlgebra N p J
    tateFibreReduction N k p J β e hc n ((π b * c) ⊗ₜ[Â] x) =
      conormalFibrePower N p J β n (c ⊗ₜ[B] tateFibreComparison N k p J e hc n (b ⊗ₜ[Â] x)) :=
  composite_tmul π (M := tatePower N k n) (P := linePower L n)
    (tateFibreComparison N k p J e hc n) (conormalFibrePower N p J β n) c b x

section Reduction

private theorem fibreReduction_one (hc : G.IsICrystalline) (n : ℤ) (x : tatePower N k n) :
    letI := (π).toAlgebra
    letI := residueAlgebra N p J
    tateFibreReduction N k p J β e hc n ((1 : C) ⊗ₜ[Â] x) =
      conormalFibrePower N p J β n ((1 : C) ⊗ₜ[B] tateFibreComparison N k p J e hc n (1 ⊗ₜ[Â] x)) := by
  have h := tateFibreReduction_tmul N k p J β e hc n 1 1 x
  rw [map_one, one_mul] at h
  exact h

private theorem fibreReduction_mul (hc : G.IsICrystalline) :
    SpecializationFamily.IsMultiplicative hc (tateFibreReduction N k p J β e hc) := by
  intro m n x y
  rw [fibreReduction_one, tateFibreComparison_mul, conormalFibrePower_mul,
    fibreReduction_one, fibreReduction_one]

private theorem fibreReduction_negOne (hc : G.IsICrystalline)
    (he : IsAdamsLift N k p J β hc e) (x : tatePower N k (-1)) :
    letI := residueAlgebra N p J
    tateFibreReduction N k p J β e hc (-1) ((1 : C) ⊗ₜ[Â] x) =
      tateSpecialization k p J hc (-1) ((1 : C) ⊗ₜ[Â] x) := by
  have h := adamsDerivedReduction_specialization N k p J hc 1 1 (tatePowerNegOne hc x)
  rw [map_one, one_mul] at h
  rw [fibreReduction_one, tateFibreComparison_negOne, he, h, tateSpecialization_negOne]

end Reduction

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Every normalized lift gives
the canonical specialization over C simultaneously in all signed weights. -/
theorem tateFibreReduction_eq_canonical (hc : G.IsICrystalline)
    (he : IsAdamsLift N k p J β hc e) :
    tateFibreReduction N k p J β e hc = canonicalSpecialization k p J hc := by
  refine SpecializationFamily.IsMultiplicative.ext hc (canonicalSpecialization_isMultiplicative hc)
    (fibreReduction_mul N k p J β e hc) fun x => ?_
  rw [← tateSpecialization_eq_canonical]
  exact fibreReduction_negOne N k p J β e hc he x

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207, (II.3.8.1.3). The comparison
square with the prescribed conormal reduction on arbitrary pure tensors. -/
theorem tateFibreComparison_specialization (hc : G.IsICrystalline)
    (he : IsAdamsLift N k p J β hc e) (n : ℤ) (c : C) (b : B) (x : tatePower N k n) :
    letI := (π).toAlgebra
    letI := residueAlgebra N p J
    conormalFibrePower N p J β n (c ⊗ₜ[B] tateFibreComparison N k p J e hc n (b ⊗ₜ[Â] x)) =
      canonicalSpecialization k p J hc n ((π b * c) ⊗ₜ[Â] x) := by
  rw [← tateFibreReduction_tmul, tateFibreReduction_eq_canonical N k p J β e hc he]

/-- Multiplying the inverse comparison by a unit congruent to one preserves
its normalization. The fibre condition therefore leaves this choice over B. -/
theorem isAdamsLift_smul (hc : G.IsICrystalline) (he : IsAdamsLift N k p J β hc e)
    (v : Bˣ) (hv : π v = 1) :
    IsAdamsLift N k p J β hc (e.trans (LinearEquiv.smulOfUnit v)) := by
  let _ := (π).toAlgebra
  intro y
  have h : (v : B) • (1 : C) = 1 :=
    (Algebra.smul_def (v : B) (1 : C)).trans ((mul_one (π v)).trans hv)
  refine Eq.trans (congrArg (conormalFibrePower N p J β (-1)) ?_) (he y)
  change (1 : C) ⊗ₜ[B] ((v : B) • e y) = _
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', h]

end Masullo.ADIV.TateTwist
