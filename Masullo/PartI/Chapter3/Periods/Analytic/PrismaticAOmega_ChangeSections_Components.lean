module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeSections_Unit

/-!
# Terminal comparison before passing to derived categories

Paper: Complete I.3.5.3.1, p. 102. The square on coefficient functors induces the square on homotopy complexes.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits DerivedCategory Stacks.DerivedFunctor
open Stacks.Cohomology.SiteCohomologyPresheaf ProperPullback
attribute [local instance] HasDerivedCategory.standard

local notation "R" F:max => totalRightDerived F
local notation "M" F:max => Functor.mapHomotopyCategory F (ComplexShape.up ℤ)
local notation "δ" e:max => derivedComposite _ _ _ e
local notation "η" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
local notation "κ" e:max => Iso.inv (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ))
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactorsh F
local notation "μ" a:max => NatTrans.mapHomotopyCategory a (ComplexShape.up ℤ)
local notation "χ" e:max => Iso.hom (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ))

variable {C B C' B' E : Type 2} [Category.{1} C] [Category.{1} B] [Category.{1} C']
    [Category.{1} B'] [Category.{1} E] [Abelian C] [Abelian B] [Abelian C'] [Abelian B']
    [Abelian E] [IsGrothendieckAbelian.{1} C] [IsGrothendieckAbelian.{1} B]
    (F : C ⥤ E) (G : B ⥤ E) (U : B ⥤ C) (S : C ⥤ C') (T : B ⥤ B')
    (V : B' ⥤ C') (H : C' ⥤ E) (W : B' ⥤ E)
    [F.Additive] [G.Additive] [U.Additive] [S.Additive] [T.Additive]
    [V.Additive] [H.Additive] [W.Additive]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    (a : F ≅ S ⋙ H) (b : G ≅ T ⋙ W) (t : U ⋙ F ≅ G) (e : U ⋙ S ≅ T ⋙ V)
    (ρ : W ⟶ V ⋙ H)

omit [IsGrothendieckAbelian.{1} C] [IsGrothendieckAbelian.{1} B]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W] in
theorem terminal_homotopy (h : ∀ X, b.hom.app X ≫ ρ.app (T.obj X) =
      t.inv.app X ≫ a.hom.app (U.obj X) ≫ H.map (e.hom.app X))
    (X : HomotopyCategory B (.up ℤ)) :
    ((μ b.hom).app X ≫ (κ (Iso.refl (T ⋙ W))).app X) ≫
        (μ ρ).app ((M T).obj X) ≫ (κ (Iso.refl (V ⋙ H))).app ((M T).obj X) =
      (κ t).app X ≫
        ((μ a.hom).app ((M U).obj X) ≫ (κ (Iso.refl (S ⋙ H))).app ((M U).obj X)) ≫
        (M H).map ((χ e).app X ≫ (κ (Iso.refl (T ⋙ V))).app X) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  have hc : ((NatTrans.mapHomologicalComplex b.hom (.up ℤ)).app K ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ W)) (.up ℤ)).inv.app K) ≫
      (NatTrans.mapHomologicalComplex ρ (.up ℤ)).app ((T.mapHomologicalComplex (.up ℤ)).obj K) ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (V ⋙ H)) (.up ℤ)).inv.app
        ((T.mapHomologicalComplex (.up ℤ)).obj K) =
    (Functor.mapHomologicalComplexCompIso t (.up ℤ)).inv.app K ≫
      ((NatTrans.mapHomologicalComplex a.hom (.up ℤ)).app ((U.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (S ⋙ H)) (.up ℤ)).inv.app
          ((U.mapHomologicalComplex (.up ℤ)).obj K)) ≫
      (H.mapHomologicalComplex (.up ℤ)).map
        ((Functor.mapHomologicalComplexCompIso e (.up ℤ)).hom.app K ≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ V)) (.up ℤ)).inv.app K) := by
    apply HomologicalComplex.Hom.ext
    funext i
    have he := h (K.X i)
    simp [Functor.mapHomologicalComplexCompIso] at he ⊢
    exact he
  exact congrArg (HomotopyCategory.quotient E (.up ℤ)).map hc

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
