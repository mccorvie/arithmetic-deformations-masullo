module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Separated

/-! # Gluing morphisms of cartesian systems over a principal cover -/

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

namespace Thickening

variable {R : Type} [CommRing R] {K : Type} [SmallCategory K] {A : Kᵒᵖ ⥤ CommRingCat.{0}}
  (d : Thickening A R) (s : Finset R) {X Y : Cart A}
  {U V : ∀ r : s, Cart (d.openRings r)}
  (a : ∀ r : s, Move (d.localize r) X (U r))
  (b : ∀ r : s, Move (d.localize r) Y (V r))
  (l : ∀ r : s, U r ⟶ V r)

/-- Equality of the two maps on a double open, tested on the original
generators. The ring used on the intersection need only realize the
indicated localization. -/
@[expose] def Agree (r t : s) : Prop :=
  ∃ (C : Kᵒᵖ ⥤ CommRingCat.{0}) (f : d.openRings r ⟶ C) (g : d.openRings t ⟶ C)
    (_ : d.localize r ≫ f = d.localize t ≫ g)
    (_ : ∀ i, letI := (g.app i).hom.toAlgebra
              IsLocalization.Away ((d.localize t).app i (d.rep i r)) (C.obj i))
    (Z : Cart C) (c : Move f (V r) Z) (e : Move g (V t) Z),
    (∀ i y, c.app i ((b r).app i y) = e.app i ((b t).app i y)) ∧
    ∀ i x, c.app i ((l r).hom.app i ((a r).app i x)) =
      e.app i ((l t).hom.app i ((a t).app i x))

theorem joint (hs : Ideal.span (s : Set R) = ⊤) (i : Kᵒᵖ) (x y : Y.obj.obj i)
    (h : ∀ r : s, (b r).app i x = (b r).app i y) : x = y :=
  Patch.unique (M := Y.obj.obj i) (fun r : s => d.rep i r)
    (B := fun r => (d.openRings r).obj i) (fun r => ((d.localize r).app i).hom)
    (D := fun r => (V r).obj.obj i) (fun r => (b r).app i)
    (d.span s hs i) (fun _ => Patch.loc _) (fun r => (b r).base i) x y h

private theorem section_exists (hs : Ideal.span (s : Set R) = ⊤)
    (h : ∀ r t, d.Agree s a b l r t) (i : Kᵒᵖ) (x : X.obj.obj i) :
    ∃ y : Y.obj.obj i, ∀ r : s, (b r).app i y = (l r).hom.app i ((a r).app i x) := by
  refine Patch.glue (M := Y.obj.obj i) (fun r : s => d.rep i r)
    (B := fun r => (d.openRings r).obj i) (fun r => ((d.localize r).app i).hom)
    (D := fun r => (V r).obj.obj i) (fun r => (b r).app i)
    (d.span s hs i) (fun _ => Patch.loc _) (fun r => (b r).base i) _ ?_
  intro r t n z hz
  obtain ⟨C,f,g,w,hg,Z,c,e,he,hx⟩ := h r t
  change (b r).app i z = ((d.localize r).app i).hom (d.rep i r ^ n) •
    (l r).hom.app i ((a r).app i x) at hz
  have eq : e.app i ((b t).app i z) =
      e.app i (((d.localize t).app i).hom (d.rep i r ^ n) •
        (l t).hom.app i ((a t).app i x)) := by
    rw [← he, hz, Patch.smul (c.base i), Patch.smul (e.base i), hx]
    exact congrArg (· • e.app i ((l t).hom.app i ((a t).app i x)))
      (CategoryTheory.congr_fun (NatTrans.congr_app w i) _)
  obtain ⟨m,hm⟩ := Patch.kill (e.base i) _ (hg i) _ _ eq
  refine ⟨m,?_⟩
  rw [map_pow]
  exact hm

/-- Paper: Complete Proposition I.3.4.3.1, pp. 97–98. Descent of
morphisms of finite cartesian diagrams from a principal cover,
including naturality for every arrow of the indexing category. -/
theorem glue (hs : Ideal.span (s : Set R) = ⊤) (h : ∀ r t, d.Agree s a b l r t) :
    ∃! m : X ⟶ Y, ∀ r, Move.Square (a r) (b r) m (l r) := by
  choose u hu using d.section_exists s a b l hs h
  let v (i) : X.obj.obj i ⟶ Y.obj.obj i := ModuleCat.ofHom {
    toFun := u i
    map_add' := by
      intro x y
      apply d.joint s b hs i
      intro r
      rw [Patch.add ((b r).base i),hu,hu,hu,Patch.add ((a r).base i),map_add]
    map_smul' := by
      intro z x
      apply d.joint s b hs i
      intro r
      rw [Patch.smul ((b r).base i),hu,hu,Patch.smul ((a r).base i),map_smul]
      rfl }
  have hn {i j : Kᵒᵖ} (g : i ⟶ j) (x : X.obj.obj i) :
      u j (X.obj.map g x) = Y.obj.map g (u i x) := by
    apply d.joint s b hs j
    intro r
    erw [hu j _ r, ← (a r).nat g, ← (b r).nat g, hu i _ r]
    exact PresheafOfModules.naturality_apply (l r).hom g _
  let m : X ⟶ Y := ObjectProperty.homMk {
    app := v
    naturality := fun g => ModuleCat.hom_ext (LinearMap.ext (hn g)) }
  refine ⟨m,fun r i x => (hu i x r).symm,fun p hp => ?_⟩
  exact ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i =>
    ModuleCat.hom_ext (LinearMap.ext fun x => d.joint s b hs i _ _ fun r =>
      (hp r i x).symm.trans (hu i x r).symm))

end Thickening
end Masullo.Complete.Crystals.EtaleDescent
