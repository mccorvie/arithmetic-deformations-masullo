module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Stages
import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Invariant_Imports

/-! # Descending along a map of lifted covers -/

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

open ModuleCat
variable {K : Type*} [Category.{0} K] {A : Kᵒᵖ ⥤ CommRingCat.{0}}
variable {D : Basis A} {i j k : Kᵒᵖ} {P : Stage D i} {Q : Stage D j} {T : Stage D k}
  {g : i ⟶ j} {h : j ⟶ k}

namespace Datum
variable (d : Datum D)

section
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {M : ModuleCat.{0} R} {N : ModuleCat.{0} S} {P : ModuleCat.{0} T}
  {p : R →+* S} {q : S →+* T}

private theorem descend_base (hq : q.FaithfullyFlat) {b : N → P}
    (hb : Base q b) (ib : Function.Injective b) (c : M → P)
    (hc : Base (q.comp p) c) (h : ∀ x, ∃ y, b y = c x) :
    ∃ a : M → N, Base p a ∧ ∀ x, b (a x) = c x := by
  choose a ha using h
  let u : M ⟶ (restrictScalars p).obj N := ModuleCat.ofHom (X := M)
    (Y := (restrictScalars p).obj N) {
      toFun := a
      map_add' := by
        intro x y
        apply ib
        exact (ha _).trans ((Patch.add hc x y).trans
          ((congrArg₂ (· + ·) (ha x).symm (ha y).symm).trans (Patch.add hb _ _).symm))
      map_smul' := by
        intro r x
        apply ib
        exact (ha _).trans ((Patch.smul hc r x).trans
          ((congrArg (q (p r) • ·) (ha x).symm).trans (Patch.smul hb (p r) _).symm)) }
  refine ⟨a,(base_iff p u).mpr ?_,ha⟩
  let t := ((extendRestrictScalarsAdj p).homEquiv M N).symm u
  have hv (x : M) : t (gen p x) = a x :=
    congrArg (fun k => k x) (((extendRestrictScalarsAdj p).homEquiv M N).apply_symm_apply u)
  have hg : Base p (gen p (M := M)) := ⟨Iso.refl _,fun _ => rfl⟩
  have hk : Base q (gen q (M := (extendScalars p).obj M)) := ⟨Iso.refl _,fun _ => rfl⟩
  obtain ⟨e,he⟩ := (hg.comp hk rfl).compare hc
  obtain ⟨b',hb'⟩ := hb
  have ht : (extendScalars q).map t ≫ b'.hom = e.hom := by
    refine base_ext (hg.comp hk rfl) _ _ fun x => ?_
    exact (congrArg b'.hom (Step.map_gen q t (gen p x))).trans ((hb' _).trans
      ((congrArg b (hv x)).trans ((ha x).trans (he x).symm)))
  have := reflectsIsomorphisms_extendScalars_of_faithfullyFlat hq
  have : IsIso ((extendScalars q).map t) := by
    rw [show (extendScalars q).map t = e.hom ≫ b'.inv from (Iso.eq_comp_inv _).mpr ht]
    infer_instance
  exact isIso_of_reflects_iso t (extendScalars q)

theorem identity_base (M : ModuleCat.{0} R) : Base (RingHom.id R) (id : M → M) :=
  ⟨(extendScalarsId R).app M,extendScalarsId_hom_app_one_tmul M⟩

end

/-- Modules of sections invariant under the overlap coactions. -/
structure Fiber (P : Stage D i) where
  X : ModuleCat.{0} (A.obj i)
  fp : Step.FP X
  app : X → d.M P
  base : Base P.p.hom app
  inj : Function.Injective app
  fixed (x) : (∃ y, app y = x) ↔ (d.overlap P).Fixed x

def fiber (P : Stage D i) : d.Fiber P :=
  let e := (d.overlap P).effective P.flat (d.fp P)
  let u := e.choose_spec.choose_spec
  ⟨_,u.1,_,u.2.1,u.2.2.1,u.2.2.2⟩

theorem on_arrow (a : Arrow P Q g) :
    ∃ u : (d.fiber P).X → (d.fiber Q).X, Base (A.map g).hom u ∧
      ∀ x, (d.fiber Q).app (u x) = d.send a ((d.fiber P).app x) :=
  descend_base Q.flat (d.fiber Q).base (d.fiber Q).inj _
    ((d.fiber P).base.comp (d.base a) (congrArg CommRingCat.Hom.hom a.square))
    fun x => ((d.fiber Q).fixed _).mpr (d.along a _ (((d.fiber P).fixed _).mp ⟨x,rfl⟩))

def act (a : Arrow P Q g) := (d.on_arrow a).choose

theorem act_base (a : Arrow P Q g) : Base (A.map g).hom (d.act a) :=
  (d.on_arrow a).choose_spec.1

theorem act_app (a : Arrow P Q g) (x) :
    (d.fiber Q).app (d.act a x) = d.send a ((d.fiber P).app x) :=
  (d.on_arrow a).choose_spec.2 x

theorem act_eq (a b : Arrow P Q g) (x) : d.act a x = d.act b x := by
  apply (d.fiber Q).inj
  rw [d.act_app,d.act_app]
  exact d.agree a b _ (((d.fiber P).fixed _).mp ⟨x,rfl⟩)

theorem act_comp (a : Arrow P Q g) (b : Arrow Q T h) {v : i ⟶ k} (e : g ≫ h = v) (x) :
    d.act b (d.act a x) = d.act (a.comp b e) x := by
  apply (d.fiber T).inj
  rw [d.act_app,d.act_app,d.act_app,d.comp a b e]

theorem act_id (P : Stage D i) (x) : d.act (Arrow.refl P) x = x := by
  apply (d.fiber P).inj
  rw [d.act_app,d.unit]

theorem act_iso {B : Stage D i} (a : Arrow P B (𝟙 i)) :
    ∃ e : (d.fiber P).X ≅ (d.fiber B).X, ∀ x, e.hom x = d.act a x := by
  have h := d.act_base a
  rw [A.map_id] at h
  exact (identity_base _).compare h

end Datum

end Geometric
end Masullo.Complete.Crystals.EtaleDescent
