module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Completion
public import Masullo.AppendixA.Primewise.LastAlgebraComparison
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_BaseChange_Imports

/-!
# Completed change of scalars for Jackson coefficients

Complete I.3.5.3.1, p. 102. Keep the h-adic and (p,h)-adic completions
in the source and use the universal property against complete modules.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.JacksonLog

open CategoryTheory CategoryTheory.Limits Masullo.ADII Masullo.ADII.Scholze Masullo.ADI.Primewise
open scoped TensorProduct
local notation "S" => Polynomial ℤ

section Completion

variable {K M N : Type} [CommRing K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] (J : Ideal K)

theorem completed_flat [IsNoetherianRing K] [Module.Flat K M] :
    Module.Flat (AdicCompletion J K) (AdicCompletion J M) := by
  have : Module.Flat (ULift.{0} K) (ULift.{0} M) := by
    rw [Module.Flat.ulift_left_iff, Module.Flat.ulift_right_iff]
    infer_instance
  exact (AdicCompletion.isNoetherianRing_and_flat_of_flat_quotient J (J).fg_of_isNoetherianRing
    inferInstance (Module.Flat.quotient_smul_top (P := M) J)
    (Tor_iso_Tor'.tor_flat_isZero (ULift.{0} K)
      (ModuleCat.of (ULift.{0} K) (ULift.{0} M))
      (ModuleCat.of (ULift.{0} K) (ULift.{0} (K ⧸ J))) 0)).2

theorem completion_ext (fg : (J).FG) [IsAdicComplete J N]
    {f g : AdicCompletion J M →ₗ[K] N}
    (eq : ∀ m, f (AdicCompletion.of J M m) = g (AdicCompletion.of J M m)) : f = g := by
  let j := AdicCompletion.of J N
  have e := ToricNerve.complete_ext J fg (M := ModuleCat.of K M) (N := ModuleCat.of K N)
    (f := ModuleCat.ofHom (j.comp f)) (g := ModuleCat.ofHom (j.comp g))
    (fun m => congrArg j (eq m))
  apply LinearMap.ext
  intro x
  exact AdicCompletion.of_inj.mp (congrArg (fun u => ModuleCat.Hom.hom u x) e)

/-- Restriction along the completion map into a complete target. -/
@[expose] def restrictCompletion (fg : (J).FG) [IsAdicComplete J N] :
    (AdicCompletion J M →ₗ[K] N) ≃ (M →ₗ[K] N) :=
  Equiv.ofBijective (fun f => f.comp (AdicCompletion.of J M)) <| by
    refine ⟨fun _ _ e => completion_ext J fg (LinearMap.congr_fun e), fun g => ?_⟩
    refine ⟨(AdicCompletion.ofLinearEquiv J N).symm.toLinearMap.comp
      ((AdicCompletion.map J g).restrictScalars K), LinearMap.ext fun m => ?_⟩
    change (AdicCompletion.ofLinearEquiv J N).symm
      (AdicCompletion.map J g (AdicCompletion.of J M m)) = g m
    rw [AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of]

theorem restrictCompletion_apply (fg : J.FG) [IsAdicComplete J N]
    (f : AdicCompletion J M →ₗ[K] N) (x : M) :
    restrictCompletion J fg f x = f (AdicCompletion.of J M x) := by rfl

/-- The previous bijection, retaining linearity over the completed base. -/
def restrictCompletedBase (fg : (J).FG) [Module (AdicCompletion J K) N]
    [IsScalarTower K (AdicCompletion J K) N] [IsAdicComplete J N] :
    (AdicCompletion J M →ₗ[AdicCompletion J K] N) ≃ (M →ₗ[K] N) :=
  Equiv.ofBijective (fun f => (f.restrictScalars K).comp (AdicCompletion.of J M)) <| by
    constructor
    · intro f g e
      have a := completion_ext J fg (f := f.restrictScalars K) (g := g.restrictScalars K)
        (LinearMap.congr_fun e)
      exact LinearMap.ext fun m => LinearMap.congr_fun a m
    · intro g
      let t : N ≃ₗ[AdicCompletion J K] AdicCompletion J N :=
        { __ := AdicCompletion.ofLinearEquiv J N
          map_smul' := AdicCompletion.of_smul fg }
      refine ⟨t.symm.toLinearMap.comp (AdicCompletion.map J g), LinearMap.ext fun m => ?_⟩
      change t.symm (AdicCompletion.map J g (AdicCompletion.of J M m)) = g m
      rw [AdicCompletion.map_of]
      exact t.symm_apply_apply _

end Completion

section Extension

variable (p : Nat.Primes) {B : Type} [CommRing B]
local notation "J" => phIdeal p S
local notation "D" => AdicCompletion (phIdeal p (Polynomial ℤ)) (Polynomial ℤ)
variable (β : AdicCompletion (phIdeal p (Polynomial ℤ)) (Polynomial ℤ) →+* B) (I : Ideal B)

/-- Paper: Complete I.3.5.3.1, p. 102. First the direct (p,h)-completion,
then extension along the given map and completion over the target. -/
@[expose] def completedExtension : ModuleCat.{0} S ⥤ ModuleCat.{0} B :=
  phCompletion p ⋙ ModuleCat.extendScalars β ⋙ ToricNerve.complete I

instance extendAdditive : (completedExtension p β I).Additive := by
  have : (phCompletion p).Additive := by
    constructor
    intro X Y f g
    exact congrArg ModuleCat.ofHom (map_add (AdicCompletion.map J) f.hom g.hom)
  have : (ModuleCat.extendScalars.{0,0,0} β).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj β).isLeftAdjoint
  have : PreservesBinaryBiproducts (ModuleCat.extendScalars.{0,0,0} β) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (ModuleCat.extendScalars.{0,0,0} β).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  unfold completedExtension
  infer_instance

variable {M : Type} [AddCommGroup M] [Module S M]

/-- The canonical image of an original coefficient. -/
@[expose] def includeCoeff (x : M) : ↥((completedExtension p β I).obj (ModuleCat.of S M)) :=
  letI := β.toAlgebra
  AdicCompletion.of I (B ⊗[D] AdicCompletion J M) (1 ⊗ₜ[D] AdicCompletion.of J M x)

theorem map_includeCoeff {N : Type} [AddCommGroup N] [Module S N] (f : M →ₗ[S] N) (x : M) :
    (completedExtension p β I).map (ModuleCat.ofHom f) (includeCoeff p β I x) = includeCoeff p β I (f x) := by
  let := β.toAlgebra
  change AdicCompletion.map I ((AdicCompletion.map J f).baseChange B)
    (AdicCompletion.of I _ (1 ⊗ₜ[D] AdicCompletion.of J M x)) =
      AdicCompletion.of I _ (1 ⊗ₜ[D] AdicCompletion.of J N (f x))
  rw [AdicCompletion.map_of, LinearMap.baseChange_tmul, AdicCompletion.map_of]

theorem includeCoeff_smul (a : S) (x : M) :
    includeCoeff p β I (a • x) = β (algebraMap S D a) • includeCoeff p β I x := by
  let := β.toAlgebra
  change AdicCompletion.of I (B ⊗[D] AdicCompletion J M) (1 ⊗ₜ[D] AdicCompletion.of J M (a • x)) =
    algebraMap D B (algebraMap S D a) •
      AdicCompletion.of I (B ⊗[D] AdicCompletion J M) (1 ⊗ₜ[D] AdicCompletion.of J M x)
  rw [map_smul, ← algebraMap_smul D a, ← map_smul (AdicCompletion.of I _) (algebraMap D B _),
    ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]

theorem extended_complete (fg : I.FG) :
    IsAdicComplete I ((completedExtension p β I).obj (ModuleCat.of S M)) := by
  let := β.toAlgebra
  exact AdicCompletion.isAdicComplete (M := B ⊗[D] AdicCompletion J M) fg

theorem includeCoeff_add (x y : M) :
    includeCoeff p β I (x + y) = includeCoeff p β I x + includeCoeff p β I y := by
  let := β.toAlgebra
  simp only [includeCoeff, map_add, TensorProduct.tmul_add]
  rfl

/-- Universal property of the actual three functors on the coefficient module.
The target is restricted along the composite S → D → B. -/
def extensionHomEquiv (fg : I.FG) (le : (J).map (β.comp (algebraMap S D)) ≤ I)
    (N : Type) [AddCommGroup N] [Module B N] [IsAdicComplete I N] :
    letI := β.toAlgebra
    letI := (β.comp (algebraMap S D)).toAlgebra
    letI := Module.compHom N (algebraMap D B)
    letI := Module.compHom N (algebraMap S B)
    (((completedExtension p β I).obj (ModuleCat.of S M)) →ₗ[B] N) ≃ (M →ₗ[S] N) := by
  letI := β.toAlgebra
  letI := (β.comp (algebraMap S D)).toAlgebra
  letI := Module.compHom N (algebraMap D B)
  letI := Module.compHom N (algebraMap S B)
  have : IsScalarTower S B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower D B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower S D N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsAdicComplete J N :=
    (IsAdicComplete.map_algebraMap_iff J N («S» := B)).mp
      (IsAdicComplete.of_fg_le ((J).fg_of_isNoetherianRing.map _) le)
  exact (restrictCompletion I fg).trans
    ((LinearMap.liftBaseChangeEquiv B).symm.toEquiv.trans
      (restrictCompletedBase J (J).fg_of_isNoetherianRing))

theorem extensionHomEquiv_apply (fg : I.FG) (le : (J).map (β.comp (algebraMap S D)) ≤ I)
    {N : Type} [AddCommGroup N] [Module B N] [IsAdicComplete I N]
    (f : ((completedExtension p β I).obj (ModuleCat.of S M)) →ₗ[B] N) (x : M) :
    extensionHomEquiv p β I fg le N f x = f (includeCoeff p β I x) := by rfl

theorem extension_ext (fg : I.FG) (le : (J).map (β.comp (algebraMap S D)) ≤ I)
    {N : Type} [AddCommGroup N] [Module B N] [IsAdicComplete I N]
    {f g : ((completedExtension p β I).obj (ModuleCat.of S M)) →ₗ[B] N}
    (eq : ∀ x, f (includeCoeff p β I x) = g (includeCoeff p β I x)) : f = g := by
  let := Module.compHom N (β.comp (algebraMap S D))
  apply (extensionHomEquiv p β I fg le N).injective
  exact LinearMap.ext fun x => eq x

theorem map_smul_extension (fg : I.FG) (le : (J).map (β.comp (algebraMap S D)) ≤ I)
    (a : S) (f : M →ₗ[S] M) :
    ((completedExtension p β I).map (ModuleCat.ofHom (a • f))).hom =
      β (algebraMap S D a) • ((completedExtension p β I).map (ModuleCat.ofHom f)).hom := by
  have := extended_complete p β I (M := M) fg
  apply extension_ext p β I fg le
  intro x
  change (completedExtension p β I).map (ModuleCat.ofHom (a • f)) (includeCoeff p β I x) =
    β (algebraMap S D a) • (completedExtension p β I).map (ModuleCat.ofHom f) (includeCoeff p β I x)
  rw [map_includeCoeff, map_includeCoeff, LinearMap.smul_apply, includeCoeff_smul]

end Extension

end Masullo.Foundations.PrismaticSite.AOmega.JacksonLog
