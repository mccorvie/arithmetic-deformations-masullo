module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeSections_Components

/-!
# Compatibility of the terminal evaluation with direct images

Paper: Complete I.3.5.3.1, p. 102. Derive the terminal square. The equation is for the specified projection, and applies to unbounded complexes.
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

theorem terminal_square_unit (h : ∀ X, b.hom.app X ≫ ρ.app (T.obj X) =
      t.inv.app X ≫ a.hom.app (U.obj X) ≫ H.map (e.hom.app X))
    (X : HomotopyCategory B (.up ℤ)) :
    (η G).app X ≫ (terminalIso G T W b).hom.app (Qh.obj X) ≫
        (exactTransfer V H W ρ).app ((R T).obj (Qh.obj X)) =
      (η G).app X ≫ (δ t).app (Qh.obj X) ≫
        (terminalIso F S H a).hom.app ((R U).obj (Qh.obj X)) ≫
        (D H).map ((exactReindex U S T V e).hom.app (Qh.obj X)) := by
  have hn : (D W).map ((η T).app X) ≫ (exactTransfer V H W ρ).app ((R T).obj (Qh.obj X)) =
      (exactTransfer V H W ρ).app (Qh.obj ((M T).obj X)) ≫
        (D H).map ((D V).map ((η T).app X)) :=
    (exactTransfer V H W ρ).naturality ((η T).app X)
  have hm : (R F).map ((η U).app X) ≫ (terminalIso F S H a).hom.app ((R U).obj (Qh.obj X)) =
      (terminalIso F S H a).hom.app (Qh.obj ((M U).obj X)) ≫ (D H).map ((R S).map ((η U).app X)) :=
    (terminalIso F S H a).hom.naturality ((η U).app X)
  have hp : (φ H).inv.app ((M S).obj ((M U).obj X)) ≫
      (D H).map (Qh.map ((χ e).app X ≫ (κ (Iso.refl (T ⋙ V))).app X)) =
    Qh.map ((M H).map ((χ e).app X ≫ (κ (Iso.refl (T ⋙ V))).app X)) ≫
      (φ H).inv.app ((M V).obj ((M T).obj X)) :=
    ((φ H).inv.naturality _).symm
  have hh := terminal_homotopy F G U S T V H W a b t e ρ h X
  have hc := exactReindex_unit U S T V e X
  have hd := composite_unit U F G t X
  have hb := terminalIso_unit F S H a ((M U).obj X)
  have ha := terminalIso_unit G T W b X
  have hr := exactTransfer_app_Qh V H W ρ ((M T).obj X)
  rw [reassoc_of% ha, hn, reassoc_of% hr, reassoc_of% hd, reassoc_of% hm, reassoc_of% hb]
  conv_rhs =>
    rw [← Functor.map_comp (D H), ← Functor.map_comp (D H), hc, (D H).map_comp,
      reassoc_of% hp, (D H).map_comp]
  rw [← Functor.map_comp_assoc, hh, Qh.map_comp ((κ t).app X),
    Qh.map_comp (_ ≫ _) ((M H).map _), Category.assoc, Category.assoc]

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
