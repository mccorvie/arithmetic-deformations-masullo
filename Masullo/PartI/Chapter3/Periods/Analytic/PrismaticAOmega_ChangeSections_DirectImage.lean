module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeSections_Composite

/-!
# Terminal evaluation for arbitrary complexes

Paper: Complete I.3.5.3.1, p. 102. Apply the universal property of the right derived functor to pass from the unit calculation to any object.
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

variable [IsIso (δ e)]
theorem terminal_square (h : ∀ X, b.hom.app X ≫ ρ.app (T.obj X) =
      t.inv.app X ≫ a.hom.app (U.obj X) ≫ H.map (e.hom.app X))
    (X : DerivedCategory B) :
    (terminalIso G T W b).hom.app X ≫ (exactTransfer V H W ρ).app ((R T).obj X) =
    (δ t).app X ≫ (terminalIso F S H a).hom.app ((R U).obj X) ≫
      (D H).map ((exactReindex U S T V e).hom.app X) := by
  let l : R G ⟶ R T ⋙ D V ⋙ D H :=
    (terminalIso G T W b).hom ≫ Functor.whiskerLeft (R T) (exactTransfer V H W ρ)
  let r : R G ⟶ R T ⋙ D V ⋙ D H :=
    (δ t) ≫ Functor.whiskerLeft (R U) (terminalIso F S H a).hom ≫
      Functor.whiskerRight (exactReindex U S T V e).hom (D H)
  change l.app X = r.app X
  have he : l = r := by
    apply Functor.rightDerived_ext (R G) (η G) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
    ext K
    exact terminal_square_unit F G U S T V H W a b t e ρ h K
  rw [he]

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
