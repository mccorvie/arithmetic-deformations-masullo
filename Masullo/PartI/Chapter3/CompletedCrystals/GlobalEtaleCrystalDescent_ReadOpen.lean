module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_LinkMap

/-! # Evaluations in open charts from an arbitrary starting chart -/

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

namespace Link
variable {f : chartTest L ⟶ U} {g : chartTest L ⟶ V} {C : Cart (levelsAt V)}
  (o : OpenAt N U) (l : Move (leg f) (objAt M L) A)
  (v : U ⟶ V) (z : Move (applyTest v) A C) (D : Link (f ≫ v) N)

@[expose] def sample : View (leg o.arrow) (objAt M N) A :=
  ⟨V,v,C,changeMove (D.via (o.post v) (l.comp z (leg_post f v))) (leg_post o.arrow v).symm,z⟩

private theorem sample_compatible (hd : D.Principal)
    {C' : Cart (levelsAt W)} (w : U ⟶ W) (z' : Move (applyTest w) A C')
    (E : Link (f ≫ w) N) :
    (D.sample o l v z).Compatible (E.sample o l w z') := by
  intro T p q h B c d hc i x
  change V ⟶ T at p
  change W ⟶ T at q
  change v ≫ p = w ≫ q at h
  let k := w ≫ q
  have hp : (f ≫ v) ≫ p = f ≫ k := (Category.assoc f v p).trans (congrArg (f ≫ ·) h)
  have hq : (f ≫ w) ≫ q = f ≫ k := Category.assoc f w q
  let a := l.comp (z'.comp d (applyTest_comp w q).symm) (leg_post f k)
  have h₁ := D.post_apply (o.post v) (l.comp z (leg_post f v)) p hp c a
    (fun j y => hc j (l.app j y)) i x
  have h₂ := E.post_apply (o.post w) (l.comp z' (leg_post f w)) q hq d a
    (fun _ _ => rfl) i x
  have eq : (o.post v).post p = (o.post w).post q := by
    have e : (o.arrow ≫ v) ≫ p = (o.arrow ≫ w) ≫ q := by
      rw [Category.assoc,h,Category.assoc]
    exact congrArg (fun t => (⟨o.open_,t⟩ : OpenAt N T)) e
  rw [eq] at h₁
  exact h₁.trans (((D.post p hp).independence _ a (E.post q hq) hd i x).trans h₂.symm)

theorem read_exists :
    ∃ m : Move (leg o.arrow) (objAt M N) A, ∀ {V : Test Y} {C : Cart (levelsAt V)}
      (v : U ⟶ V) (z : Move (applyTest v) A C) (D : Link (f ≫ v) N),
      (D.sample o l v z).Fits m := by
  obtain ⟨s,hs,h⟩ := cover f o
  choose V v D hv hd using h
  let z := fun i => Move.unit (exists_extension (applyTest (v i))).some A
  obtain ⟨m,hm⟩ := View.glue (fun i => (D i).sample o l (v i) (z i)) hs hv
    (fun i j => (D i).sample_compatible o l _ _ (hd i) (v j) (z j) (D j))
  refine ⟨m,?_⟩
  intro T B p c E
  exact hm _ fun i => (D i).sample_compatible o l _ _ (hd i) p c E

def read : Move (leg o.arrow) (objAt M N) A := (read_exists o l).choose

theorem read_apply (i x) :
    z.app i ((read o l).app i x) =
      (D.via (o.post v) (l.comp z (leg_post f v))).app i x :=
  (read_exists o l).choose_spec v z D i x

theorem read_on (t : OpenAt N V) (E : Link g N) (m : Move (leg g) (objAt M L) C)
    (h : f ≫ v = g) (hz : ∀ j y, z.app j (l.app j y) = m.app j y) (i x) :
    z.app i ((read o l).app i x) = (E.via t m).app i x := by
  subst g
  refine (E.read_apply o l v z i x).trans ?_
  have he : E.p ≫ 𝟙 V = asTest (𝟙 E.T) ≫ E.p := by
    rw [asTest_id,Category.id_comp,Category.comp_id]
  exact (idle_app C i _).symm.trans
    ((E.transport (o.post v) (l.comp z (leg_post f v)) E t m _ (idle C) (𝟙 E.T) (𝟙 N)
      (Category.comp_id _) he (fun j y => (idle_app _ _ _).trans (hz j y)) i x).trans
      (congrArg _ (step_id M N i x)))

end Link
end Rows
end Masullo.Complete.Crystals.EtaleDescent
