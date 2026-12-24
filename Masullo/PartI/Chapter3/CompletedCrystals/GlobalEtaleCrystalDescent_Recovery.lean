module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Existence

/-! # Recovery on the labelled charts -/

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

namespace Rows
variable {Y : SmSch} {U V W : Test Y} {A B : Cart (levelsAt U)}

local notation "Labels" Y:arg => Label (etaleRings Y)
local notation "overLabels" Y:arg => Equivalence.functor (opOpEquivalence _) ⋙ labelLevels Y
local notation "objAt" M:arg L:arg => Functor.obj (atRow (labelLevels _) L) M
variable {M : Cart (overLabels Y)} {L N J' : Labels Y}

open scoped CategoryTheory.Prod
local notation "pt" k:arg => op (op k)

private theorem read_cmp {f : chartTest L ⟶ U} {g : chartTest N ⟶ V}
    {D : Cart (levelsAt V)}
    (l : Move (leg f) (objAt M L) A) (m : Move (leg g) (objAt M N) D)
    (a : L ⟶ N) (u : U ⟶ V) (h : asTest a ≫ g = f ≫ u)
    (b : Move (applyTest u) A D)
    (hb : ∀ i x, b.app i (l.app i x) = m.app i ((step M a).app i x))
    {C : Cart (levelsAt W)} (v : V ⟶ W) (z : Move (applyTest v) D C) (o : OpenAt J' W) (j y) :
    (Link.read o (l.comp (b.comp z (applyTest_comp u v).symm) (leg_post f (u ≫ v)))).app j y =
      (Link.read o (m.comp z (leg_post g v))).app j y := by
  have hg : asTest a ≫ g ≫ v = f ≫ u ≫ v := by rw [← Category.assoc,h,Category.assoc]
  let d := m.comp z (leg_post g v)
  let c := l.comp (b.comp z (applyTest_comp u v).symm) (leg_post f (u ≫ v))
  have he : ∀ k t, d.app k ((step M a).app k t) = c.app k t := by
    intro k t
    dsimp only [d,c,Move.comp]
    rw [hb]
  exact Link.read_pre o d a c hg he j y

private theorem respect_chart {f : chartTest L ⟶ U} {g : chartTest N ⟶ V}
    {D : Cart (levelsAt V)}
    (l : Move (leg f) (objAt M L) A) (m : Move (leg g) (objAt M N) D)
    (a : L ⟶ N) (u : U ⟶ V) (h : asTest a ≫ g = f ≫ u)
    (b : Move (applyTest u) A D)
    (hb : ∀ i x, b.app i (l.app i x) = m.app i ((step M a).app i x)) :
    (Link.profile l).Respects (Link.profile m) u b := by
  intro W K C v z o j y
  exact read_cmp l m a u h b hb v z o j y

private theorem recover {A : Cart (levelsAt (chartTest L))} {B : Cart (levelsAt (chartTest N))}
    (l : Move (leg (𝟙 (chartTest L))) (objAt M L) A)
    (m : Move (leg (𝟙 (chartTest N))) (objAt M N) B) (a : L ⟶ N) (i x) :
    ((Link.profile l).transport (Link.profile m) (asTest a)).app i (l.app i x) =
      m.app i ((step M a).app i x) := by
  have h : leg (𝟙 (chartTest L)) ≫ applyTest (asTest a) =
      (rows (labelLevels Y)).map a ≫ leg (𝟙 (chartTest N)) := by
    rw [leg_post,leg_comp,Category.id_comp,Category.comp_id]
  obtain ⟨b,hb⟩ := l.factor ((step M a).comp m rfl) h
  have hr : (Link.profile l).Respects (Link.profile m) (asTest a) b :=
    respect_chart l m a (asTest a) (by rw [Category.comp_id,Category.id_comp]) b hb
  exact ((Link.profile l).unique (Link.profile m)
    ((Link.profile l).transport_respects (Link.profile m) (asTest a)) hr i _).trans (hb i x)

variable (P : (U : Test Y) → Profile M U)

private theorem choose_chart {A : Cart (levelsAt (chartTest L))} {B : Cart (levelsAt (chartTest N))}
    (l : Move (leg (𝟙 (chartTest L))) (objAt M L) A)
    (m : Move (leg (𝟙 (chartTest N))) (objAt M N) B) (a : L ⟶ N)
    (c : Move (applyTest (𝟙 (chartTest L))) A (P (chartTest L)).X)
    (d : Move (applyTest (𝟙 (chartTest N))) B (P (chartTest N)).X)
    (hc : c = (Link.profile l).transport (P _) (𝟙 _))
    (hd : d = (Link.profile m).transport (P _) (𝟙 _)) (i x) :
    ((P (chartTest L)).transport (P (chartTest N)) (asTest a)).app i (c.app i (l.app i x)) =
      d.app i (m.app i ((step M a).app i x)) := by
  subst c d
  exact ((Link.profile l).transport_comp (P _) (P _) (𝟙 _) (asTest a) (Category.id_comp _)
    i (l.app i x)).trans (((Link.profile l).transport_comp (Link.profile m) (P _)
      (asTest a) (𝟙 _) (Category.comp_id _) i _).symm.trans
        (congrArg (((Link.profile m).transport (P _) (𝟙 _)).app i) (recover l m a i x)))

theorem chart_moves :
    ∃ e : ∀ L : Labels Y, Move (leg (𝟙 (chartTest L))) (objAt M L) (P (chartTest L)).X,
      ∀ {L N} (a : L ⟶ N) i x,
        ((P (chartTest L)).transport (P (chartTest N)) (asTest a)).app i ((e L).app i x) =
          (e N).app i ((step M a).app i x) := by
  let l := fun L : Labels Y =>
    Move.unit (exists_extension (leg (𝟙 (chartTest L)))).some (objAt M L)
  let R := fun L => Link.profile (l L)
  let c := fun L => (R L).transport (P (chartTest L)) (𝟙 _)
  refine ⟨fun L => (l L).comp (c L) (by rw [leg_post,Category.id_comp]),?_⟩
  intro L N a i x
  exact choose_chart P (l L) (l N) a (c L) (c N) rfl rfl i x

@[expose] def HasIso {R : CommRingCat.{0}} (A B : ModuleCat.{0} R) (a : A → B) : Prop :=
  ∃ t : A ≅ B, ∀ x, t.hom x = a x

theorem chart_iso (e : Move (leg (𝟙 (chartTest L))) (objAt M L) (P (chartTest L)).X)
    (i : Shapeᵒᵖᵒᵖ) :
    HasIso (R := (levelsAt (chartTest L)).obj i) ((objAt M L).obj.obj i)
      ((P (chartTest L)).X.obj.obj i) (e.app i) := by
  have h := (base_iff _ _).mpr ((objAt M L).property.1 (𝟙 i))
  have w : (fun x => (objAt M L).obj.map (𝟙 i) x :
      (objAt M L).obj.obj i → (objAt M L).obj.obj i) = fun x => x := by
    funext x
    simp only [PresheafOfModules.map_id]
    rfl
  rw [w,CategoryTheory.Functor.map_id] at h
  have he := e.base i
  change Base ((applyTest (𝟙 (chartTest L))).app i).hom _ at he
  rw [applyTest_id] at he
  exact h.compare he

end Rows
end Masullo.Complete.Crystals.EtaleDescent
