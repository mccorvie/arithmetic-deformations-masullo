module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Existence

/-! # Assembly over the product of tests and levels -/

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

variable (P : (U : Test Y) → Profile M U)

@[expose] def value (U : Test Y) (k : Shape) : ModuleCat.{0} ((rings Y).obj (pt (U,k))) :=
  (P U).X.obj.obj (pt k)

@[expose] def run (f : U ⟶ V) {k m : Shape} (g : k ⟶ m) (x : value P U k) : value P V m :=
  (P V).X.obj.map g.op.op (((P U).transport (P V) f).app (pt k) x)

theorem run_base (f : U ⟶ V) {k m : Shape} (g : k ⟶ m) :
    Base ((rings Y).map (f ×ₘ g).op.op).hom (run P f g) := by
  apply (((P U).transport (P V) f).base (pt k)).comp
    ((base_iff _ _).mpr ((P V).X.property.1 g.op.op))
  apply congrArg CommRingCat.Hom.hom
  change (rings Y).map (f ×ₘ 𝟙 k).op.op ≫ (rings Y).map (𝟙 V ×ₘ g).op.op = _
  rw [← (rings Y).map_comp]
  change (rings Y).map ((f ≫ 𝟙 _) ×ₘ (𝟙 _ ≫ g)).op.op = _
  rw [Category.comp_id,Category.id_comp]

theorem run_comp (f : U ⟶ V) (g : V ⟶ W) {k m n : Shape}
    (u : k ⟶ m) (v : m ⟶ n) (x : value P U k) :
    run P (f ≫ g) (u ≫ v) x = run P g v (run P f u x) := by
  refine (PresheafOfModules.map_comp_apply (P W).X.obj u.op.op v.op.op _).trans ?_
  refine congrArg (fun z => ((P W).X.obj.map v.op.op z : value P W n)) ?_
  exact (congrArg (fun y => ((P W).X.obj.map u.op.op y : value P W m))
    ((P U).transport_comp (P V) (P W) f g rfl _ x).symm).trans
      (((P V).transport (P W) g).nat u.op.op _)

theorem id_at {C : Type} [SmallCategory C] {R : Cᵒᵖ ⥤ CommRingCat.{0}}
    (X : Cart R) (i : Cᵒᵖ) (x : X.obj.obj i) : X.obj.map (𝟙 i) x = x := by
  simp only [PresheafOfModules.map_id]
  rfl

/-- Assemble arbitrary choices of evaluations using the unique substitutions
respecting all local readings. -/
@[expose] def assemble : Cart (rings Y) :=
  let X : PresheafOfModulesOfCommRing.{0} (rings Y) :=
    PresheafOfModulesOfCommRing.mk
      (fun t => value P t.unop.unop.1 t.unop.unop.2)
      (fun f => (run_base P f.unop.unop.1 f.unop.unop.2).hom.choose)
      (fun t => by
        apply ModuleCat.hom_ext
        let i := t.unop.unop.1
        let k := t.unop.unop.2
        refine LinearMap.ext fun x => ((run_base P (𝟙 i) (𝟙 k)).hom.choose_spec x).trans ?_
        exact (id_at (P i).X _ _).trans ((P i).transport_id _ x))
      (fun f g => by
        apply ModuleCat.hom_ext
        let p := f.unop.unop
        let q := g.unop.unop
        refine LinearMap.ext fun x =>
          ((run_base P (p.1 ≫ q.1) (p.2 ≫ q.2)).hom.choose_spec x).trans ?_
        exact (run_comp P p.1 q.1 p.2 q.2 x).trans
          ((congrArg (run P q.1 q.2) ((run_base P p.1 p.2).hom.choose_spec x).symm).trans
            ((run_base P q.1 q.2).hom.choose_spec _).symm))
  ⟨X, fun _ _ f => (base_iff _ _).mp
    ((funext (run_base P f.unop.unop.1 f.unop.unop.2).hom.choose_spec).symm ▸
      (run_base P f.unop.unop.1 f.unop.unop.2)),
    fun t => (P t.unop.unop.1).X.property.2 (pt t.unop.unop.2)⟩

theorem assemble_map (f : U ⟶ V) {k m : Shape} (g : k ⟶ m) (x : (P U).X.obj.obj (pt k)) :
    (assemble P).obj.map (f ×ₘ g).op.op x =
      (P V).X.obj.map g.op.op (((P U).transport (P V) f).app (pt k) x) :=
  (run_base P f g).hom.choose_spec x

end Rows
end Masullo.Complete.Crystals.EtaleDescent
