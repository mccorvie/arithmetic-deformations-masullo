module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Completion
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Products

/-!
# Completed maps into a composite of direct images

Paper: Complete, Theorem I.3.5.3.1, p. 102. The derived completion of a map into a direct image
is compatible with composition of direct images. This is the transposed form of the composition
law for comparisons of completions under exact inverse images.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits Stacks.DerivedFunctor ProperPullback
attribute [local instance] HasDerivedCategory.standard

section Abstract

variable {C B E : Type 2} [Category.{1} C] [Category.{1} B] [Category.{1} E]
    [Abelian C] [Abelian B] [Abelian E] [IsGrothendieckAbelian.{1} C]
    [IsGrothendieckAbelian.{1} B] [IsGrothendieckAbelian.{1} E]
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape ℕᵒᵖ B] [HasLimitsOfShape ℕᵒᵖ E]
    [EnoughInjectives (ℕᵒᵖ ⥤ C)] [EnoughInjectives (ℕᵒᵖ ⥤ B)] [EnoughInjectives (ℕᵒᵖ ⥤ E)]
    {Lu : C ⥤ B} {U : B ⥤ C} {Lv : B ⥤ E} {V : E ⥤ B} {Lw : C ⥤ E} {W : E ⥤ C}
    [Lu.Additive] [U.Additive] [Lv.Additive] [V.Additive] [Lw.Additive] [W.Additive]
    [PreservesFiniteLimits Lu] [PreservesFiniteColimits Lu]
    [PreservesFiniteLimits Lv] [PreservesFiniteColimits Lv]
    [PreservesFiniteLimits Lw] [PreservesFiniteColimits Lw]
    (au : Lu ⊣ U) (av : Lv ⊣ V) (aw : Lw ⊣ W) (e : V ⋙ U ≅ W)

/-- The completed transpose of a map into the value of a right adjoint. -/
@[expose] def completedTranspose (p : ℕ) {X : C} {Y : B} (a : X ⟶ U.obj Y) :
    koszulCompletion p X ⟶ (totalRightDerived U).obj (koszulCompletion p Y) :=
  (exactLeftAdjunctionModel _ _ au).homEquiv _ _
    (koszulCompletionChange Lu p ((au.homEquiv _ _).symm a))

/-- Completed transposes compose. -/
theorem completedTranspose_comp (p : ℕ) {X : C} {Y : B} {Z : E}
    (a : X ⟶ U.obj Y) (b : Y ⟶ V.obj Z) (c : X ⟶ W.obj Z)
    (h : c ≫ e.inv.app Z = a ≫ U.map b) :
    completedTranspose aw p c ≫ (derivedComposite V U W e).app (koszulCompletion p Z) =
      completedTranspose au p a ≫ (totalRightDerived U).map (completedTranspose av p b) := by
  let t : Lu ⋙ Lv ⟶ Lw := (conjugateEquiv aw (au.comp av)).symm e.inv
  have ht (X : C) : aw.unit.app X ≫ e.inv.app (Lw.obj X) =
      au.unit.app X ≫ U.map (av.unit.app (Lu.obj X)) ≫ U.map (V.map (t.app X)) := by
    have k := unit_conjugateEquiv aw (au.comp av) t X
    rw [Equiv.apply_symm_apply] at k
    rw [k]
    simp
  have hc : t.app X ≫ (aw.homEquiv _ _).symm c =
      Lv.map ((au.homEquiv _ _).symm a) ≫ (av.homEquiv _ _).symm b := by
    apply (av.homEquiv _ _).injective
    apply (au.homEquiv _ _).injective
    have n : W.map ((aw.homEquiv _ _).symm c) ≫ e.inv.app Z =
        e.inv.app (Lw.obj X) ≫ U.map (V.map ((aw.homEquiv _ _).symm c)) :=
      e.inv.naturality ((aw.homEquiv _ _).symm c)
    have k : aw.unit.app X ≫ W.map ((aw.homEquiv _ _).symm c) = c :=
      (aw.homEquiv_apply _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
    calc _ = (au.unit.app X ≫ U.map (av.unit.app (Lu.obj X)) ≫ U.map (V.map (t.app X))) ≫
          U.map (V.map ((aw.homEquiv _ _).symm c)) := by
            rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply]
            simp only [Functor.map_comp, Category.assoc]
      _ = c ≫ e.inv.app Z := by
            rw [← ht X, Category.assoc, ← n, ← Category.assoc]
            exact congrArg (· ≫ e.inv.app Z) k
      _ = _ := by
            rw [av.homEquiv_naturality_left, Equiv.apply_symm_apply, au.homEquiv_naturality_right,
              Equiv.apply_symm_apply, h]
  exact homEquiv_derivedComposite au av aw e t ht _ _ _
    (koszulCompletionChange_comp Lu Lv Lw t p _ _ _ hc)

end Abstract

section Sites

variable {C B T : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} T]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (L : GrothendieckTopology T)
    (A : Type 1) [CommRing A]

local instance pushSheafGrothendieck : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} A)

local instance pushTowerInjectives : EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) := by
  let : HasProducts.{0} (Sheaf J (ModuleCat.{1} A)) := has_smallest_products_of_hasProducts
  exact Masullo.ADIV.CoefficientReduction.enoughDiagrams

variable (u : C ⥤ B) (v : B ⥤ T) (w : C ⥤ T) [u.IsContinuous J K] [v.IsContinuous K L]
    [w.IsContinuous J L] (e : u ⋙ v ≅ w)

/-- Derived completion of maps into direct images respects a triangle of continuous functors. -/
theorem koszulCompletionPush_comp (p : ℕ)
    [PreservesFiniteLimits (u.sheafPullback (ModuleCat.{1} A) J K)]
    [PreservesFiniteLimits (v.sheafPullback (ModuleCat.{1} A) K L)]
    [PreservesFiniteLimits (w.sheafPullback (ModuleCat.{1} A) J L)]
    {X : Sheaf J (ModuleCat.{1} A)} {Y : Sheaf K (ModuleCat.{1} A)}
    {Z : Sheaf L (ModuleCat.{1} A)}
    (a : X ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj Y)
    (b : Y ⟶ (v.sheafPushforwardContinuous (ModuleCat.{1} A) K L).obj Z)
    (c : X ⟶ (w.sheafPushforwardContinuous (ModuleCat.{1} A) J L).obj Z)
    (h : c ≫ (Functor.sheafPushforwardContinuousComp' e (ModuleCat.{1} A) J K L).inv.app Z =
      a ≫ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).map b) :
    koszulCompletionPush J L A w p c ≫
        (derivedPushComparison J K L A u v w e).app (koszulCompletion p Z) =
      koszulCompletionPush J K A u p a ≫
        (derivedPush J K A u).map (koszulCompletionPush K L A v p b) := by
  let au := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  let av := v.sheafAdjunctionContinuous (ModuleCat.{1} A) K L
  let aw := w.sheafAdjunctionContinuous (ModuleCat.{1} A) J L
  have := au.isLeftAdjoint
  have := au.left_adjoint_additive
  have := av.isLeftAdjoint
  have := av.left_adjoint_additive
  have := aw.isLeftAdjoint
  have := aw.left_adjoint_additive
  rw [koszulCompletionPush_eq, koszulCompletionPush_eq, koszulCompletionPush_eq]
  exact completedTranspose_comp au av aw
    (Functor.sheafPushforwardContinuousComp' e (ModuleCat.{1} A) J K L) p a b c h

end Sites

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
