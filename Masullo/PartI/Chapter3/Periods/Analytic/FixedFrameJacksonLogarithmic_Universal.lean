module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_BaseChange
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Frame
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Universal_Imports

/-!
# Identifying completed period coefficients by restriction to the integral algebra

For the constant lift, completion in the source is invisible to maps
into a complete period module. The same argument applies to the zero algebra.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.JacksonLog

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze Masullo.ADI.Primewise
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "H(" R ")" => AdicCompletion (Ideal.span {algebraMap S R h}) R

section Universal

variable {B A : Type} [CommRing B] [CommRing A]
  (p : Nat.Primes) (β : AdicCompletion (phIdeal p S) S →+* B) (I : Ideal B)

local notation "Ap" => AdicCompletion (phIdeal p S) S
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "R" => S ⊗[ℤ] A
/-- Period coefficients of the h-completed constant lift. -/
@[expose] def coefficients (X : Type) [CommRing X] : ModuleCat.{0} B :=
  (completedExtension p β I).obj (ModuleCat.of S H(S ⊗[ℤ] X))

local notation "V" => coefficients p β I A

/-- The images of the original elements of A in the iterated construction. -/
@[expose] def original (a : A) : V :=
  includeCoeff p β I (algebraMap R H(R) (1 ⊗ₜ[ℤ] a))

/-- Restrict complete linear maps to the integral algebra A. -/
def originalHomEquiv (fg : I.FG) (le : (phIdeal p S).map (β.comp (algebraMap S Ap)) ≤ I)
    (N : Type) [AddCommGroup N] [Module B N] [IsAdicComplete I N] :
    (V →ₗ[B] N) ≃ (A →ₗ[ℤ] N) := by
  letI := (β.comp (algebraMap S Ap)).toAlgebra
  letI := Module.compHom N (algebraMap S B)
  have : IsScalarTower S B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsAdicComplete (phIdeal p S) N :=
    (IsAdicComplete.map_algebraMap_iff _ N («S» := B)).mp
      (IsAdicComplete.of_fg_le ((phIdeal p S).fg_of_isNoetherianRing.map _) le)
  have : IsAdicComplete Ih N :=
    IsAdicComplete.of_fg_le (I := phIdeal p S) (Submodule.fg_span_singleton _)
      (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)))
  let e : AdicCompletion Ih R ≃ₗ[S] H(R) :=
    ToricNerve.extended Ih R _ (by erw [Ideal.map_span, Set.image_singleton])
  exact (extensionHomEquiv p β I fg le N).trans
    ((e.symm.arrowCongr (LinearEquiv.refl S N)).toEquiv.trans
      ((restrictCompletion Ih (Submodule.fg_span_singleton _)).trans
        (LinearMap.liftBaseChangeEquiv S).symm.toEquiv))

theorem originalHomEquiv_apply (fg : I.FG)
    (le : (phIdeal p S).map (β.comp (algebraMap S Ap)) ≤ I)
    {N : Type} [AddCommGroup N] [Module B N] [IsAdicComplete I N]
    (f : V →ₗ[B] N) (a : A) :
    originalHomEquiv p β I fg le N f a = f (original p β I a) := by
  have eq : (Ih).map (algebraMap S R) = Ideal.span {algebraMap S R h} := by
    erw [Ideal.map_span, Set.image_singleton]
  change extensionHomEquiv p β I fg le N f (ToricNerve.extended Ih R _ eq
    (AdicCompletion.of Ih R (1 ⊗ₜ[ℤ] a))) = _
  erw [ToricNerve.extended_of, extensionHomEquiv_apply]
  rfl

theorem original_ext (fg : I.FG) (le : (phIdeal p S).map (β.comp (algebraMap S Ap)) ≤ I)
    {N : Type} [AddCommGroup N] [Module B N] [IsAdicComplete I N]
    {f g : V →ₗ[B] N} (e : ∀ a : A, f (original p β I a) = g (original p β I a)) : f = g := by
  apply (originalHomEquiv p β I fg le N).injective
  ext a
  rw [originalHomEquiv_apply, originalHomEquiv_apply, e]

variable (A) in
/-- Paper: Complete I.3.5.3.1, p. 102. The period module of the constant lift
is canonically the completion of B ⊗ A for the extended ideal. -/
def coefficientEquiv (fg : I.FG) (le : (phIdeal p S).map (β.comp (algebraMap S Ap)) ≤ I) :
    V ≃ₗ[B] AdicCompletion (I.map (algebraMap B (B ⊗[ℤ] A))) (B ⊗[ℤ] A) := by
  let U := B ⊗[ℤ] A
  let Y := AdicCompletion I U
  have : IsAdicComplete I Y := AdicCompletion.isAdicComplete fg
  have : IsAdicComplete I V := extended_complete p β I fg
  let f := (originalHomEquiv p β I fg le (A := A) Y).symm
    ((LinearMap.liftBaseChangeEquiv B).symm (AdicCompletion.of I U))
  let g := (restrictCompletion I fg).symm
    ((originalHomEquiv p β I fg le (A := A) V LinearMap.id).liftBaseChange B)
  have hf (a : A) : f (original p β I a) = AdicCompletion.of I U (1 ⊗ₜ[ℤ] a) := by
    rw [← originalHomEquiv_apply p β I fg le]
    exact LinearMap.congr_fun (Equiv.apply_symm_apply _ _) a
  have hg (a : A) : g (AdicCompletion.of I U (1 ⊗ₜ[ℤ] a)) = original p β I a := by
    rw [← restrictCompletion_apply I fg g]
    rw [show restrictCompletion I fg g =
      (originalHomEquiv p β I fg le (A := A) V LinearMap.id).liftBaseChange B from
        Equiv.apply_symm_apply _ _, LinearMap.liftBaseChange_one_tmul, originalHomEquiv_apply]
    rfl
  have left : g.comp f = LinearMap.id := by
    apply original_ext p β I fg le
    intro a
    rw [LinearMap.comp_apply, hf, hg, LinearMap.id_apply]
  have right : f.comp g = LinearMap.id := by
    apply completion_ext I fg
    suffices h : (f.comp g).comp (AdicCompletion.of I U) =
        (LinearMap.id (M := Y)).comp (AdicCompletion.of I U) from fun x => LinearMap.congr_fun h x
    apply (LinearMap.liftBaseChangeEquiv B (M := A)).symm.injective
    ext a
    simp only [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.comp_apply, hg, hf,
      LinearMap.id_apply]
  let e : V ≃ₗ[B] Y := LinearEquiv.ofLinearMap f g right left
  exact e.trans (ToricNerve.extended I U _ rfl)

theorem coefficientEquiv_original (fg : I.FG)
    (le : (phIdeal p S).map (β.comp (algebraMap S Ap)) ≤ I) (a : A) :
    coefficientEquiv A p β I fg le (original p β I a) =
      algebraMap (B ⊗[ℤ] A) _ (1 ⊗ₜ[ℤ] a) := by
  let U := B ⊗[ℤ] A
  let Y := AdicCompletion I U
  have : IsAdicComplete I Y := AdicCompletion.isAdicComplete fg
  let f := (originalHomEquiv p β I fg le (A := A) Y).symm
    ((LinearMap.liftBaseChangeEquiv B).symm (AdicCompletion.of I U))
  have hf : f (original p β I a) = AdicCompletion.of I U (1 ⊗ₜ[ℤ] a) := by
    rw [← originalHomEquiv_apply p β I fg le]
    exact LinearMap.congr_fun (Equiv.apply_symm_apply _ _) a
  change ToricNerve.extended I U _ rfl (f (original p β I a)) = _
  rw [hf, ToricNerve.extended_of]

/-- If p is invertible in the original algebra the completed module vanishes.
This case does not require a Kummer tower or any nontriviality assumption. -/
theorem zeroModel (fg : I.FG) (le : (phIdeal p S).map (β.comp (algebraMap S Ap)) ≤ I)
    (hp : IsUnit (p.val : A)) : Subsingleton V := by
  let U := B ⊗[ℤ] A
  have hu : IsUnit (p.val : U) := by
    simpa only [map_natCast] using hp.map (Algebra.TensorProduct.includeRight («R» := ℤ) (A := B))
  have hm : (p.val : B) ∈ I := by
    simpa only [map_natCast] using le (Ideal.mem_map_of_mem _ (show (p.val : S) ∈ phIdeal p S
      from Ideal.subset_span (Set.mem_insert _ _)))
  have ht : I.map (algebraMap B U) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (by
      simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap B U) hm) hu
  have : Subsingleton (AdicCompletion (I.map (algebraMap B U)) U) := by
    rw [ht]
    exact IsAdicComplete.subsingleton _ (AdicCompletion.isAdicComplete (Ideal.fg_top U))
  exact (coefficientEquiv A p β I fg le).injective.subsingleton

end Universal

end Masullo.Foundations.PrismaticSite.AOmega.JacksonLog
