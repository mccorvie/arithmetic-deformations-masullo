module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistBreuilKisin_Fibre
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistInstantiated_Specialization
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistInstantiated_Scalars

/-!
# Reduction of the projective cohomology line

Complete, Theorem II.3.8.1.2, p. 207. We compute the effect of the derived quotient
on degree-two classes. Separately, tensor associativity gives the reduction of the
B-linear comparison in every weight and its normalization by the existing specialization.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.PrimeComparison.Prismatic
open Masullo.ADIV.StringCobar Masullo.Foundations.PrismaticSite.HodgeTate
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard projectiveLine_smooth
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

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
local notation "L" => conormal (completedBP p (JointCompletion.normalization J))
local notation "Λ" => dualLine (adamsSecond N p J)

/-- Apply the unit of derived scalar extension to a marked degree-two class. -/
@[expose] def markedReduction :
    classModule K 2 →ₛₗ[π] classModule (lineFibre N k p J) 2 :=
  (classExtend π (lineFibre N k p J) 2).comp
    (classMap ((totalDerivedExtensionScalars.{u, u, u + 1} π).adjunction.unit.app K) 2)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Reduction from the Adams projective line
to second cohomology of the Hodge–Tate fibre, via the marked comparison. -/
def adamsClassReduction : adamsSecond N p J →ₛₗ[π]
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) 2).obj (lineFibre N k p J) :=
  (classEquiv (lineFibre N k p J) 2).toLinearMap.comp
    ((markedReduction N k p J).comp (adamsSecondMarked N k p J).toLinearMap)

theorem adamsClassReduction_apply (y : adamsSecond N p J) :
    adamsClassReduction N k p J y = classEquiv (lineFibre N k p J) 2
      (markedReduction N k p J (adamsSecondMarked N k p J y)) := by rfl

section Basis

private theorem reduction_basis (hc : G.IsICrystalline) :
    ∃ y : adamsSecond N p J, (Function.Bijective fun b : B => b • y) ∧
      Function.Bijective fun c : C => c • adamsClassReduction N k p J y := by
  obtain ⟨x, -, h⟩ := exists_split_generator N k hc
  have hB := primeLine_split N k p J hc h
  refine ⟨toAdamsSecond N k p J x, ?_, ?_⟩
  · refine (Function.Bijective.of_comp_iff' (adamsSecondMarked N k p J).bijective _).mp ?_
    refine cast (congrArg Function.Bijective (funext fun b => ?_)) (class_basis hB)
    exact ((map_smul (adamsSecondMarked N k p J) b _).trans
      (congrArg (b • ·) (toAdamsSecond_marked N k p J x))).symm
  · let F := totalDerivedExtensionScalars.{u, u, u + 1} π
    have hC := class_basis (hB.transfer (ModuleCat.restrictScalars.{u + 1} π).mapDerivedCategory _
      (τ := F.adjunction.unit.app K) (s := classAlong π 0) (s' := classAlong π 2)
      (fun E _ => UniversalMap.unit F.adjunction _ E) (fun E _ => classAlong_universal π 0 E)
      (fun E _ => classAlong_universal π 2 E)
      (classExtend_spec π (lineFibre N k p J) 0 _) (classExtend_spec π (lineFibre N k p J) 2 _))
    refine cast (congrArg Function.Bijective (funext fun c => ?_))
      ((classEquiv (lineFibre N k p J) 2).bijective.comp hC)
    rw [adamsClassReduction_apply, toAdamsSecond_marked]
    exact map_smul (classEquiv (lineFibre N k p J) 2) c _

end Basis

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Second cohomology commutes with
derived reduction along the prism quotient. -/
def adamsDerivedReduction (hc : G.IsICrystalline) :
    extendAlong π (adamsSecond N p J) ≃ₗ[C]
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) 2).obj (lineFibre N k p J) :=
  letI := (π).toAlgebra
  LinearEquiv.ofBijective (semilinearLift (R := B) (S := C) (M := adamsSecond N p J)
    (show π = algebraMap B C from rfl) (adamsClassReduction N k p J)) (by
      obtain ⟨y, hy, hz⟩ := reduction_basis N k p J hc
      exact semilinearLift_bijective _ _ hy hz)

/-- The derived quotient on a pure tensor of a completed global class. -/
theorem adamsDerivedReduction_tmul (hc : G.IsICrystalline) (c : C) (b : B) (x : inverseTateLine N k) :
    letI := (π).toAlgebra
    adamsDerivedReduction N k p J hc (c ⊗ₜ[B] inverseTateAdams N k p J hc (b ⊗ₜ[Â] x)) =
      (π b * c) • classEquiv (lineFibre N k p J) 2
        (markedReduction N k p J (primeLineClass N k p J 2 (inverseTateClass N k x))) := by
  let _ := (π).toAlgebra
  refine (semilinearLift_tmul (show π = algebraMap B C from rfl)
    (adamsClassReduction N k p J) c _).trans ?_
  rw [inverseTateAdams_tmul, map_smulₛₗ, adamsClassReduction_apply, toAdamsSecond_marked,
    smul_smul, mul_comm]

section Transitivity

variable {R S U : Type u} [CommRing R] [CommRing S] [CommRing U]
  [Algebra R S] (g : S →+* U) {M : ModuleCat.{u} R} {P : ModuleCat.{u} S}

/-- Cancel the intermediate scalar extension after identifying the module over S. -/
private def throughLine (e : S ⊗[R] M ≃ₗ[S] P) :
    extendAlong g P ≃ₗ[U] extendAlong (g.comp (algebraMap R S)) M :=
  letI := g.toAlgebra
  letI := (g.comp (algebraMap R S)).toAlgebra
  haveI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  (e.symm.baseChange S U _ _).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S U U M)

private theorem throughLine_tmul (e : S ⊗[R] M ≃ₗ[S] P) (c : U) (b : S) (x : M) :
    letI := g.toAlgebra
    letI := (g.comp (algebraMap R S)).toAlgebra
    throughLine g e (c ⊗ₜ[S] e (b ⊗ₜ[R] x)) = (g b * c) ⊗ₜ[R] x := by
  let _ := g.toAlgebra
  let _ := (g.comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  change TensorProduct.AlgebraTensorModule.cancelBaseChange R S U U M (c ⊗ₜ[S] e.symm (e (b ⊗ₜ[R] x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private theorem tensor_ext {W : Type*} [AddCommGroup W] [Module S W]
    {Y : Type*} [AddCommGroup Y] [Module S Y]
    (e : S ⊗[R] M ≃ₗ[S] W) {u v : W ≃ₗ[S] Y}
    (h : ∀ (s : S) (m : M), u (e (s ⊗ₜ m)) = v (e (s ⊗ₜ m))) : u = v := by
  apply LinearEquiv.ext
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul s m => exact h s m

end Transitivity

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Reduction of the projective line
identification by transitivity of scalar extension and the Hodge–Tate fibre comparison. -/
def adamsFibre (hc : G.IsICrystalline) :
    extendAlong π (adamsSecond N p J) ≃ₗ[C]
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) 2).obj (lineFibre N k p J) :=
  (throughLine π (M := inverseTateLine N k) (P := adamsSecond N p J)
    (inverseTateAdams N k p J hc)).trans (inverseTateFibre N k p J hc)

theorem adamsFibre_tmul (hc : G.IsICrystalline) (c : C) (b : B) (x : inverseTateLine N k) :
    letI := (π).toAlgebra
    adamsFibre N k p J hc (c ⊗ₜ[B] inverseTateAdams N k p J hc (b ⊗ₜ[Â] x)) =
      (π b * c) • inverseTateReduction N k p J x :=
  (congrArg (inverseTateFibre N k p J hc)
    (throughLine_tmul π (M := inverseTateLine N k) (P := adamsSecond N p J)
      (inverseTateAdams N k p J hc) c b x)).trans (inverseTateFibre_tmul N k p J hc _ x)

/-- The comparison of the two reductions can be checked on the images of global
classes alone. This criterion requires no flatness of the quotient. -/
theorem adamsDerivedReduction_eq_iff (hc : G.IsICrystalline) :
    adamsDerivedReduction N k p J hc = adamsFibre N k p J hc ↔
      ∀ x : inverseTateLine N k, inverseTateReduction N k p J x =
        classEquiv (lineFibre N k p J) 2
          (markedReduction N k p J (primeLineClass N k p J 2 (inverseTateClass N k x))) := by
  let _ := (π).toAlgebra
  let _ := residueAlgebra N p J
  constructor
  · intro h x
    have e := adamsDerivedReduction_tmul N k p J hc 1 1 x
    rw [h, adamsFibre_tmul, map_one, one_mul, one_smul, one_smul] at e
    exact e
  · intro h
    let e := throughLine π (M := inverseTateLine N k) (P := adamsSecond N p J)
      (inverseTateAdams N k p J hc)
    refine tensor_ext (R := Â) (S := C) (M := inverseTateLine N k) e.symm fun c x => ?_
    exact (adamsDerivedReduction_tmul N k p J hc c 1 x).trans
      ((congrArg ((π 1 * c) • ·) (h x).symm).trans (adamsFibre_tmul N k p J hc c 1 x).symm)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The edge map followed by division by
the logarithmic differential class. -/
def fibreLog :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) 2).obj (lineFibre N k p J) ≃ₗ[C]
      linePower L (-1) :=
  (lineEdge N k p J (lineForms_zero N p J)).toLinearEquiv.trans
    ((lineFormsClass N p J).symm.trans (linePowerCast L (zero_sub 1)))

theorem fibreLog_apply (y : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) 2).obj
    (lineFibre N k p J)) :
    fibreLog N k p J y = linePowerCast L (zero_sub 1)
      ((lineFormsClass N p J).symm ((lineEdge N k p J (lineForms_zero N p J)).hom y)) := by rfl

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Reducing a pure tensor of the B-linear
comparison through the Hodge–Tate fibre yields the existing specialization. -/
theorem inverseTateAdams_specialization (hc : G.IsICrystalline) (c : C) (b : B)
    (x : inverseTateLine N k) :
    letI := (π).toAlgebra
    letI := residueAlgebra N p J
    fibreLog N k p J (adamsFibre N k p J hc
      (c ⊗ₜ[B] inverseTateAdams N k p J hc (b ⊗ₜ[Â] x))) =
        inverseTateSpecialization k p J hc ((π b * c) ⊗ₜ[Â] x) :=
  (congrArg (fibreLog N k p J) (adamsFibre_tmul N k p J hc c b x)).trans
    (inverseTateSpecialization_tmul hc (π b * c) x).symm

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The scalar reduction of the signed
projective powers, using the specialization of the global line. -/
def adamsPowerReduction (hc : G.IsICrystalline) (n : ℤ) :
    extendAlong π (linePower Λ n) ≃ₗ[C] linePower L n :=
  (throughLine π (M := tatePower N k n) (P := linePower Λ n)
    (tateAdams N k p J hc n)).trans (tateSpecialization k p J hc n)

theorem adamsPowerReduction_tmul (hc : G.IsICrystalline) (n : ℤ) (c : C) (b : B)
    (x : tatePower N k n) :
    letI := (π).toAlgebra
    letI := residueAlgebra N p J
    adamsPowerReduction N k p J hc n (c ⊗ₜ[B] tateAdams N k p J hc n (b ⊗ₜ[Â] x)) =
      tateSpecialization k p J hc n ((π b * c) ⊗ₜ[Â] x) :=
  congrArg (tateSpecialization k p J hc n)
    (throughLine_tmul π (M := tatePower N k n) (P := linePower Λ n)
      (tateAdams N k p J hc n) c b x)

end Masullo.ADIV.TateTwist
