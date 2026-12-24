module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Cover

/-! # Comparing the entire framed diagram with a list -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.GlobalBasis
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open ListDescent TestPull Presented
open Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open EtaleDescent EtaleDescent.Rows
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "K" => (SimplexCategory × J)
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

open FramedEtale OpenNerve
open Masullo.ADII.Site.Frame
local notation "D" F:arg => Equivalence.functor (opOpEquivalence Shape) ⋙ Frame.diagonalDiagram F
local notation "L" P:arg => Equivalence.functor (opOpEquivalence Shape) ⋙ Presented.levels P

section
variable (F : Frame) {V : generatingSets F.R.obj}

/-- Comparison before restricting the two orders to the diagonal. -/
@[expose] def via (h : HasCoords F V) :
    (D F) ⟶ (L (⟨F.R,V⟩ : Presented)) :=
  Functor.whiskerLeft (opOpEquivalence Shape).functor (finiteFrameMap F V h)

private theorem limit_square (h : HasCoords F V) :
    (completion F).hom ≫ lim.map (equalMap (via F h)) = u (frameMap F V h) := by
  refine NatTrans.ext (funext fun a => ConcreteCategory.hom_ext _ _ fun x =>
    listProj_ext F.R V a ?_)
  intro n
  refine Eq.trans ?_ (frameMap_proj F V h a n n x).symm
  rw [listProj_diag]
  have w := NatTrans.congr_app (limit.map_π (equalMap (via F h)) (op n)) a
  rw [NatTrans.comp_app, NatTrans.comp_app] at w
  refine (CategoryTheory.congr_fun w ((completion F).hom.app a x)).trans ?_
  exact (congrArg ((equalMap (via F h)).app (op n) |>.app a)
    (CategoryTheory.congr_fun (completion_proj F a n) x)).trans
      (CategoryTheory.congr_fun (finiteFrameMap_app F V h _) _)

private theorem cancel_equiv {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (f : A ⥤ B) (g : B ⥤ C) (k : A ⥤ C) (e : f ⋙ g ≅ k)
    (hf : f.IsEquivalence) (hk : k.IsEquivalence) : g.IsEquivalence := by
  have := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_left f g

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. The comparison is effective
for cartesian modules including both precision indices. -/
theorem via_effective (h : HasCoords F V) : Effective (via F h) := by
  refine OpenNerve.effective (via F h) (tower_surj F) (tower_nil F)
    (diagonalTower_surj F.R V) (diagonalTower_nil F.R V) ?_
  let f := lim.map (equalMap (via F h))
  exact cancel_equiv (bc (completion F).hom) (bc f) _
    (FrameChange.compIso _ _ _ (limit_square F h)) (FrameChange.bc_iso (completion F))
    (frame_bc_isEquivalence F V h)
end

open FramedEtale.Patch
variable {F : Frame} {A B C : FramedEtale.Patch F}

@[expose] def edge (g : A.ring ⟶ B.ring) (w : A.base ≫ g = B.base) :
    (D A.frame) ⟶ (D B.frame) :=
  Functor.whiskerLeft (opOpEquivalence Shape).functor (changeChart g w)

@[expose] def legTo (A : FramedEtale.Patch F) : (D F) ⟶ (D A.frame) :=
  Functor.whiskerLeft (opOpEquivalence Shape).functor A.restrict

theorem leg_edge (g : A.ring ⟶ B.ring) (w : A.base ≫ g = B.base) :
    legTo A ≫ edge g w = legTo B :=
  NatTrans.ext (funext fun _ => restrict_comp g w _)

theorem edge_comp (g : A.ring ⟶ B.ring) (w : A.base ≫ g = B.base)
    (k : B.ring ⟶ C.ring) (v : B.base ≫ k = C.base)
    (l : A.ring ⟶ C.ring) (u : A.base ≫ l = C.base) (e : g ≫ k = l) :
    edge g w ≫ edge k v = edge l u :=
  NatTrans.ext (funext fun _ => stage_comp g w k v l u e _)

private theorem natural_aux (A : FramedEtale.Patch F) (S : Sm)
    (g : A.ring ⟶ S) (hg : g.hom.hom.Etale)
    (p : F.R ⟶ S) (hp : p.hom.hom.Etale) (w : A.base ≫ g = p)
    {V : generatingSets A.ring.obj} {W : generatingSets S.obj}
    (hv : HasCoords A.frame V) (hw : HasCoords (inherited F p hp) W)
    (l : ∀ x ∈ V.val, g.hom x ∈ W.val) (t : Shape) :
    substAndLift A.frame V hv t ≫
      (substMod (P := ⟨A.ring,V⟩) (Q := ⟨S,W⟩) ⟨g,l⟩).app t =
    stage (A := A) (B := ⟨S,p,hp⟩) g w t ≫ substAndLift (inherited F p hp) W hw t := by
  subst p
  let X : FramedEtale.Patch A.frame := ⟨S,g,hg⟩
  refine (X.finite_square hv hw l t).trans ?_
  have eq : X.restrict.app t = stage (A := A) (B := ⟨S,A.base ≫ g,hp⟩) g rfl t := by
    apply (A.frame.diagonalRing_isPushout t).hom_ext
    · exact (stage_chart (A := root A.frame) (B := X) g (Category.id_comp _) t).trans
        (stage_chart (A := A) (B := ⟨S,A.base ≫ g,hp⟩) g rfl t).symm
    · exact (stage_poly (A := root A.frame) (B := X) g (Category.id_comp _) t).trans
        (stage_poly (A := A) (B := ⟨S,A.base ≫ g,hp⟩) g rfl t).symm
  exact congrArg (· ≫ substAndLift X.frame W hw t) eq

theorem edge_square (g : A.ring ⟶ B.ring) (w : A.base ≫ g = B.base)
    (hg : g.hom.hom.Etale)
    {V : generatingSets A.ring.obj} {W : generatingSets B.ring.obj}
    (hv : HasCoords A.frame V) (hw : HasCoords B.frame W)
    (l : ∀ x ∈ V.val, g.hom x ∈ W.val) :
    via A.frame hv ≫ Functor.whiskerLeft (opOpEquivalence Shape).functor
      (substMod (P := ⟨A.ring,V⟩) (Q := ⟨B.ring,W⟩) ⟨g,l⟩) = edge g w ≫ via B.frame hw := by
  refine NatTrans.ext (funext fun t => ?_)
  change (finiteFrameMap A.frame V hv).app t.unop.unop ≫ _ =
    _ ≫ (finiteFrameMap B.frame W hw).app t.unop.unop
  erw [finiteFrameMap_app, finiteFrameMap_app]
  exact natural_aux A B.ring g hg B.base B.etale w hv hw l _

theorem edge_etale (g : A.ring ⟶ B.ring) (w : A.base ≫ g = B.base) :
    g.hom.hom.Etale := by
  have : Etale (Spec.map A.base.hom) := HasRingHomProperty.Spec_iff.mpr A.etale
  have : Etale (Spec.map g.hom ≫ Spec.map A.base.hom) := by
    rw [← Spec.map_comp,show A.base.hom ≫ g.hom = B.base.hom from congrArg (·.hom) w]
    exact HasRingHomProperty.Spec_iff.mpr B.etale
  exact HasRingHomProperty.Spec_iff.mp (Etale.of_comp _ (Spec.map A.base.hom))

theorem leg_square (A : FramedEtale.Patch F)
    {V : generatingSets F.R.obj} (hv : HasCoords F V)
    {W : generatingSets A.ring.obj} (hw : HasCoords A.frame W)
    (l : ∀ x ∈ V.val, A.base.hom x ∈ W.val) :
    via F hv ≫ Functor.whiskerLeft (opOpEquivalence Shape).functor
      (substMod (A.onLists l)) = legTo A ≫ via A.frame hw := by
  refine NatTrans.ext (funext fun t => ?_)
  change (finiteFrameMap F V hv).app t.unop.unop ≫ _ =
    _ ≫ (finiteFrameMap A.frame W hw).app t.unop.unop
  erw [finiteFrameMap_app, finiteFrameMap_app]
  exact A.finite_square hv hw l _

end Masullo.Complete.Crystals.GlobalBasis
