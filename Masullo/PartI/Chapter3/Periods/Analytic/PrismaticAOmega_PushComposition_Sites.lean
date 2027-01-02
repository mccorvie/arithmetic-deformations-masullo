module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Witt
import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackFinal_Sections

/-!
# Associativity for triangles of derived direct images on sites

Paper: Complete, Theorem I.3.5.3.1, p. 102. The comparisons of derived direct images for
triangles of site functors satisfy the cocycle identity as soon as the comparisons of functors
do. Two squares of sites then paste to the square of the composite.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.DerivedFunctor PullbackFinal
attribute [local instance] HasDerivedCategory.standard

local instance sitesGrothendieck {C : Type 1} [Category.{0} C]
    (J : GrothendieckTopology C) (A : Type 1) [CommRing A] :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} A)

section Triangle

variable {C B T V : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} T] [Category.{0} V]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (L : GrothendieckTopology T)
    (N : GrothendieckTopology V) (A : Type 1) [CommRing A]
    (u : C ⥤ B) (v : B ⥤ T) (w : T ⥤ V) (uv : C ⥤ T) (vw : B ⥤ V) (z : C ⥤ V)
    [u.IsContinuous J K] [v.IsContinuous K L] [w.IsContinuous L N] [uv.IsContinuous J L]
    [vw.IsContinuous K N] [z.IsContinuous J N]
    (e₁ : u ⋙ v ≅ uv) (e₂ : v ⋙ w ≅ vw) (e₃ : uv ⋙ w ≅ z) (e₄ : u ⋙ vw ≅ z)

private theorem restrict_square (X : Sheaf N (ModuleCat.{1} A)) (S : Cᵒᵖ)
    (h : w.map (e₁.hom.app S.unop) ≫ e₃.hom.app S.unop =
      e₂.hom.app (u.obj S.unop) ≫ e₄.hom.app S.unop) :
    X.obj.map (e₄.hom.app S.unop).op ≫ X.obj.map (e₂.hom.app (u.obj S.unop)).op =
      X.obj.map (e₃.hom.app S.unop).op ≫ X.obj.map (w.map (e₁.hom.app S.unop)).op := by
  rw [← X.obj.map_comp, ← X.obj.map_comp, ← op_comp, ← op_comp, h]

/-- The cocycle identity for comparisons of derived direct images. -/
theorem derivedPushComparison_assoc
    (h : ∀ X, w.map (e₁.hom.app X) ≫ e₃.hom.app X = e₂.hom.app (u.obj X) ≫ e₄.hom.app X)
    (M : DerivedCategory (Sheaf N (ModuleCat.{1} A))) :
    (derivedPushComparison J K N A u vw z e₄).app M ≫
        (derivedPush J K A u).map ((derivedPushComparison K L N A v w vw e₂).app M) =
      (derivedPushComparison J L N A uv w z e₃).app M ≫
        (derivedPushComparison J K L A u v uv e₁).app ((derivedPush L N A w).obj M) := by
  refine derivedComposite_assoc _ _ _ _ (fun X => ?_) M
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext S
  have h₁ := pushComp_inv_app J K L u v uv e₁
    ((w.sheafPushforwardContinuous (ModuleCat.{1} A) L N).obj X) S
  have h₂ := pushComp_inv_app K L N v w vw e₂ X (u.op.obj S)
  have h₃ := pushComp_inv_app J L N uv w z e₃ X S
  have h₄ := pushComp_inv_app J K N u vw z e₄ X S
  exact (congrArg₂ (fun a b => a ≫ b) h₄ h₂).trans
    ((restrict_square N A u v w uv vw z e₁ e₂ e₃ e₄ X S (h S.unop)).trans
      (congrArg₂ (fun a b => a ≫ b) h₃ h₁).symm)

end Triangle

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
