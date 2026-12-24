module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Restriction

/-! # Reading identity charts and restricting framed crystals -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.GlobalBasis
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open ListDescent TestPull Presented
open Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open FramedEtale FramedEtale.Representative
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "K" => (SimplexCategory × J)
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

variable (P : Presented)
local notation "Y" => smoothSpec.obj (op P.ring)
local notation "R" => etaleRings (Y)
local notation "L" => identityLabel P.ring P.list

private theorem evaluation {A B C D E : Kᵒᵖᵒᵖ ⥤ CommRingCat.{0}}
    (p : A = B) (f : B ⟶ C) (q : C = D) (r : D = E) (s : Kᵒᵖᵒᵖ) :
    ((eqToHom p ≫ f ≫ eqToHom q) ≫ eqToHom r).app s =
      (eqToHom (CategoryTheory.Functor.congr_obj p s) ≫ f.app s ≫
        eqToHom (CategoryTheory.Functor.congr_obj q s)) ≫ eqToHom (CategoryTheory.Functor.congr_obj r s) := by
  simp only [NatTrans.comp_app, eqToHom_app]

private theorem finite_spec (s : Kᵒᵖᵒᵖ) : (identityLevels P.ring P.list).inv.app s =
    (substMod (rename P)).app (s.unop.unop.1,s.unop.unop.2,s.unop.unop.2) ≫ (identify P s).hom := by
  rw [identityLevels_inv_app]
  dsimp only
  simp only [rowIso_eq,eqToIso.hom,eqToIso.inv]
  refine (evaluation _ _ _ _ _).trans ?_
  rfl

/-- The chosen small representative computes substitution at each equal order. -/
theorem formulas : Formulas P := ⟨identityRing_over P.ring P.list,finite_spec P⟩

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Restriction in inherited coordinates. -/
def restrictionSquare {F : Frame} (X : Patch F) :
    (hatCrysFramedEquiv F).functor ⋙ pullConnection X.restrict ≅
      GlobalPull.pullHat (smoothSpec.map X.base.op) ⋙ (hatCrysFramedEquiv X.frame).functor :=
  X.restrictionSquare formulas

/-- The comparison on a framed refinement over any smooth target. -/
def onTestRefine {F : Frame} (X : Patch F) {S : Descent.smoothSchemes.FullSubcategory}
    (p : smoothSpec.obj (op F.R) ⟶ S) :
    FramedEtale.Patch.onTest F p ⋙ pullConnection X.restrict ≅
      FramedEtale.Patch.onTest X.frame (smoothSpec.map X.base.op ≫ p) :=
  X.onTestRefine formulas p

end Masullo.Complete.Crystals.GlobalBasis
