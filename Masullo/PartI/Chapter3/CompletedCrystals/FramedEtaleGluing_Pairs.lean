module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Pullback
public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Lists

/-! # Simultaneous scalar extension along a diagram of pairs of tests -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FramedEtale
open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open ListDescent TestPull
open Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J

section
variable {C : Type*} [Category.{0} C] {I L K : Type} [SmallCategory I]
  [SmallCategory L] [SmallCategory K]
  (R : Cᵒᵖ ⥤ CommRingCat.{0}) (u : I ⥤ C) (v : L ⥤ C)
  {A : Iᵒᵖ ⥤ CommRingCat.{0}} {B : Lᵒᵖ ⥤ CommRingCat.{0}}
  (i : K ⥤ I) (j : K ⥤ L)
  (p : i.op ⋙ u.op ⟶ j.op ⋙ v.op)

private def alongMove (a : i.op ⋙ (u.op ⋙ R) ⟶ j.op ⋙ (v.op ⋙ R))
    (w : ∀ s, R.map (p.app s) = a.app s) (M : Cart R) :
    Move a ((TestPull.restrict u R ⋙ TestPull.restrict i _).obj M) ((TestPull.restrict v R ⋙ TestPull.restrict j _).obj M) where
  app s x := M.obj.map (p.app s) x
  base s := by
    rw [← w]
    exact (base_iff _ _).mpr (M.property.1 (p.app s))
  nat {s t} g x := by
    have h := p.naturality g
    exact (PresheafOfModules.map_comp_apply M.obj (p.app s) (v.op.map (j.op.map g)) x).symm.trans
      ((congrArg (fun f : u.op.obj (i.op.obj s) ⟶ v.op.obj (j.op.obj t) => (M.obj.map f x : M.obj.obj (v.op.obj (j.op.obj t)))) h.symm).trans
        (PresheafOfModules.map_comp_apply M.obj _ _ x))

/-- The diagram version of the pair comparison before transport. -/
def alongPairs (hu : u.op ⋙ R = A) (hv : v.op ⋙ R = B)
    {a : i.op ⋙ A ⟶ j.op ⋙ B} (P : Extension a)
    (w : ∀ s, substAlong R u hu v hv (i := i.op.obj s) (j := j.op.obj s) (p.app s) = a.app s) :
    along R u hu ⋙ TestPull.restrict i A ⋙ P.push ≅ along R v hv ⋙ TestPull.restrict j B := by
  subst A B
  have h (s) : R.map (p.app s) = a.app s := by
    simpa only [substAlong, eqToHom_refl, Category.id_comp, Category.comp_id] using w s
  exact compareFunctor (F := TestPull.restrict u R ⋙ TestPull.restrict i _) (f := a)
    (fun _ => Move.unit P _) (alongMove R u v i j p a h)
    (fun l => P.on_maps ((TestPull.restrict u R ⋙ TestPull.restrict i _).map l))
    (fun l s x => PresheafOfModules.naturality_apply l.hom (p.app s) x)

end

section
variable {X Y : SmSch} (f : X ⟶ Y) {K : Type} [SmallCategory K]
local notation:max "Ix" X:arg => (Index (etaleRings X) × ℕ+)
variable (i : K ⥤ Ix Y) (j : K ⥤ Ix X)

@[expose] def targetCharts :=
  charts X ⋙ ((post f).prod (𝟭 Shape)).op

/-- Paper: Complete I.3.4.3.1, pp. 97–98. Simultaneous version of
`GlobalPull.onPair`, natural also in the index of the pair. -/
def onPairs (p : i.op ⋙ (charts Y).op ⟶ j.op ⋙ (targetCharts f).op)
    {a : i.op ⋙ modRings (etaleRings Y) ⟶ j.op ⋙ modRings (etaleRings X)} (P : Extension a)
    (w : ∀ s : Kᵒᵖ, pairSubstitution f (i := i.obj s.unop) (j := j.obj s.unop)
      (p.app s) = a.app s) :
    TestPull.restrict i (modRings (etaleRings Y)) ⋙ P.push ≅
      GlobalPull.pullHat f ⋙ TestPull.restrict j (modRings (etaleRings X)) := by
  let d := alongPairs (rings Y) (charts Y) (targetCharts f) i j p
    (charts_rings Y) (charts_rings X) P w
  let e := restrict_along (rings Y) ((post f).prod (𝟭 Shape)).op (charts X)
    (charts_rings X)
  exact transportPair (back (onCharts Y) (descentAt Y)) (TestPull.pull f) (onCharts X)
    (onCharts Y) (backCounit _ _) _ _ (d ≪≫ Functor.isoWhiskerRight (eqToIso e.symm) _)

end
end Masullo.Complete.Crystals.FramedEtale
