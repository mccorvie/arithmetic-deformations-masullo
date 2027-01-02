module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Derived

/-!
# Derived evaluation of sections

Paper: Complete I.3.5.3.1, p. 102. Derive a specified identification of a functor with a composite whose second step is exact. Keep its formula on the derived unit.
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

variable {C B E : Type 2} [Category.{1} C] [Category.{1} B] [Category.{1} E]
    [Abelian C] [Abelian B] [Abelian E] [IsGrothendieckAbelian.{1} C]
    (F : C ⥤ E) (S : C ⥤ B) (H : B ⥤ E) [F.Additive] [S.Additive] [H.Additive]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H] (a : F ≅ S ⋙ H)

@[expose] def terminalIso : R F ≅ R S ⋙ D H :=
  totalRightDerivedIsoOfIso F a ≪≫ derivedPostExactModel S H

theorem terminalIso_unit (X : HomotopyCategory C (.up ℤ)) :
    (η F).app X ≫ (terminalIso F S H a).hom.app (Qh.obj X) =
      Qh.map ((μ a.hom).app X ≫ (κ (Iso.refl (S ⋙ H))).app X) ≫
        (φ H).inv.app ((M S).obj X) ≫ (D H).map ((η S).app X) := by
  have ht : (η F).app X ≫ (totalRightDerivedIsoOfIso F a).hom.app (Qh.obj X) =
      Qh.map ((μ a.hom).app X) ≫ (η (S ⋙ H)).app X := by
    dsimp only [totalRightDerivedIsoOfIso]
    rw [Functor.rightDerivedNatIso_hom]
    exact Functor.rightDerivedNatTrans_app _ _ _ _ _ _ X
  rw [terminalIso, Iso.trans_hom, NatTrans.comp_app, reassoc_of% ht,
    postExact_unit, Qh.map_comp, Category.assoc]

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
