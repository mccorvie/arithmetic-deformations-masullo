module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Equivalence
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Frames

/-! # Geometric comparison and the cocycle on the original cover -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)
open CategoryTheory.Limits
namespace Geometric

local notation "Idx" Y:arg => (Test Y × Shape)ᵒᵖᵒᵖ

variable {Y : SmSch} (F : Family Y)

namespace Family

/-- The global crystal of a system of descent coactions on lifted covers. -/
@[expose] def comparison : Datum F.basis ⥤ HatCrys Y :=
  Datum.descend F.basis ⋙ onCharts Y

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92–93, 97. Descent on
the finite quotients for the affine refinements of a geometric étale
cover, on objects and morphisms. -/
theorem comparison_isEquivalence : F.comparison.IsEquivalence := by
  have := Datum.descend_equivalence F.basis
  have : (onCharts Y).IsEquivalence := descentAt Y
  exact inferInstanceAs (Datum.descend F.basis ⋙ onCharts Y).IsEquivalence

def equivalence : Datum F.basis ≌ HatCrys Y :=
  letI := F.comparison_isEquivalence
  F.comparison.asEquivalence

theorem comparison_obj (d : Datum F.basis) :
    F.comparison.obj d = (onCharts Y).obj d.glued := by
  rw [comparison,Functor.comp_obj]
  exact congrArg (onCharts Y).obj (show (Datum.descend F.basis).obj d = d.glued from rfl)

def evaluated (a : F.I) (d : Datum F.basis) :
    (F.comparison ⋙ GlobalPull.pullHat (F.f a)).obj d ≅ F.localObject d a := by
  rw [Functor.comp_obj,comparison_obj]
  exact Family.recover (F := F) (X := d.glued) (d := d) d.solution a

/-- The object on each member is read at the identity coverings.
The maps use the comparison with the restriction of the glued crystal. -/
@[expose] def onMemberFunctor (a : F.I) : Datum F.basis ⥤ HatCrys (F.U a) :=
  (F.comparison ⋙ GlobalPull.pullHat (F.f a)).copyObj
    (fun d => F.localObject d a) (F.evaluated a)

def onMemberIso (a : F.I) :
    F.comparison ⋙ GlobalPull.pullHat (F.f a) ≅ F.onMemberFunctor a :=
  Functor.isoCopyObj _ _ (F.evaluated a)

variable {W : SmSch} (v : W ⟶ Y)

/-- A factorization of a common test through a member, for example
either projection of a double overlap. -/
structure Leg where
  a : F.I
  g : W ⟶ F.U a
  comm : g ≫ F.f a = v

variable {F v}

@[expose] def Leg.read (p : F.Leg v) : Datum F.basis ⥤ HatCrys W :=
  F.onMemberFunctor p.a ⋙ GlobalPull.pullHat p.g

def Leg.align (p : F.Leg v) : p.read ≅ F.comparison ⋙ GlobalPull.pullHat v :=
  Functor.isoWhiskerRight (F.onMemberIso p.a).symm (GlobalPull.pullHat p.g) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F.comparison
      (GlobalPull.pullHatComp p.g (F.f p.a) ≪≫ eqToIso (congrArg GlobalPull.pullHat p.comm))

/-- The comparison between the two restrictions to an overlap. -/
def overlap (p q : F.Leg v) : p.read ≅ q.read := p.align ≪≫ q.align.symm

theorem overlap_self (p : F.Leg v) : overlap p p = Iso.refl _ :=
  Iso.ext p.align.hom_inv_id

/-- The triangle agrees on every smooth common refinement. -/
theorem overlap_cocycle (p q r : F.Leg v) :
    overlap p q ≪≫ overlap q r = overlap p r := by
  apply Iso.ext
  simp only [overlap,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc]

end Family

end Geometric
end Masullo.Complete.Crystals.EtaleDescent
