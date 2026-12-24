module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Comparison

/-! # Compatibility with prescribed comparisons on the original member tests -/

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

/-- Two tests landing in members of the family can be compared along
any test arrow over the target. Identity covering rings suffice for
these arrows, even between distinct members. -/
@[expose] def between {a b : F.I} {i : Idx (F.U a)} {j : Idx (F.U b)}
    (g : (F.index a).obj i ⟶ (F.index b).obj j) :
    Arrow (F.member a i) (F.member b j) g :=
  ⟨(rings Y).map g,by
    change 𝟙 _ ≫ (rings Y).map g = (rings Y).map g ≫ 𝟙 _
    rw [Category.id_comp,Category.comp_id]⟩

@[expose] def send {K : Type*} [Category.{0} K] {A : Kᵒᵖ ⥤ CommRingCat.{0}} (M : Cart A)
    {i j : Kᵒᵖ} (g : i ⟶ j) (x : M.obj.obj i) : M.obj.obj j :=
  M.obj.map g x

/-- Local systems with prescribed comparisons. In particular, two lifts
of the very same test give two modules and the specified overlap map.
The equations on these maps will follow from the lifted descent data. -/
structure Comparisons (M : ∀ a, Cart (rings (F.U a))) where
  change {a b : F.I} {i : Idx (F.U a)} {j : Idx (F.U b)}
    (g : (F.index a).obj i ⟶ (F.index b).obj j) :
    (M a).obj.obj i → (M b).obj.obj j
  internal (a : F.I) {i j : Idx (F.U a)} (g : i ⟶ j) (x) :
    @change a a i j ((F.index a).map g) x = send (M a) g x

variable {F} {M : ∀ a, Cart (rings (F.U a))}

namespace Comparisons

/-- Compatibility at the lifted rings, specified before descending
any modules. The maps between members are those of the given datum. -/
structure Lifted (c : F.Comparisons M) (d : Datum F.basis) where
  app (a : F.I) (i : Idx (F.U a)) : d.M (F.member a i) → (M a).obj.obj i
  iso (a : F.I) (i : Idx (F.U a)) :
    Rows.HasIso (R := (rings (F.U a)).obj i) (d.M (F.member a i)) ((M a).obj.obj i) (app a i)
  nat {a b : F.I} {i : Idx (F.U a)} {j : Idx (F.U b)}
    (g : (F.index a).obj i ⟶ (F.index b).obj j) (x) :
    app b j (d.send (F.between (a := a) (b := b) (i := i) (j := j) g) x) =
      c.change (a := a) (b := b) (i := i) (j := j) g (app a i x)

/-- The glued system is required to realize the specified transitions
on all overlaps and their refinements. -/
structure Gluing (c : F.Comparisons M) (X : Cart (rings Y)) where
  iso (a : F.I) : (TestPull.pull (F.f a)).obj X ≅ M a
  nat {a b : F.I} {i : Idx (F.U a)} {j : Idx (F.U b)}
    (g : (F.index a).obj i ⟶ (F.index b).obj j) (x) :
    (iso b).hom.hom.app j (send X g x) =
      c.change (a := a) (b := b) (i := i) (j := j) g ((iso a).hom.hom.app i x)

variable {c : F.Comparisons M} {d : Datum F.basis} {X : Cart (rings Y)}
  (l : c.Lifted d) (s : d.Solution X)

private theorem member_iso (a : F.I) (i : Idx (F.U a)) :
    ∃ e : ((TestPull.pull (F.f a)).obj X).obj.obj i ≅ (M a).obj.obj i,
      ∀ x, e.hom x = l.app a i (s.app (F.member a i) x) := by
  let P := F.member a i
  obtain ⟨t,ht⟩ := (Datum.identity_base (X.obj.obj ((F.index a).obj i))).compare (s.base P)
  obtain ⟨u,hu⟩ := l.iso a i
  exact ⟨t ≪≫ u,fun x => (hu _).trans (congrArg (l.app a i) (ht x))⟩

private theorem compatible {a b : F.I} {i : Idx (F.U a)} {j : Idx (F.U b)}
    (g : (F.index a).obj i ⟶ (F.index b).obj j) (x) :
    l.app b j (s.app (F.member b j) (send X g x)) =
      c.change (a := a) (b := b) (i := i) (j := j) g (l.app a i (s.app (F.member a i) x)) :=
  (congrArg (l.app b j) (s.nat (F.between (a := a) (b := b) (i := i) (j := j) g) x).symm).trans
    (l.nat (a := a) (b := b) (i := i) (j := j) g _)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92–93, 97. The local
identifications given by the coaction equalizers realize the prescribed
comparisons between tests of different members. -/
theorem recover (l : c.Lifted d) (s : d.Solution X) : Nonempty (c.Gluing X) := by
  choose t ht using member_iso l s
  have w {a b : F.I} {i : Idx (F.U a)} {j : Idx (F.U b)}
      (g : (F.index a).obj i ⟶ (F.index b).obj j) (x) :
      (t b j).hom (send X g x) = c.change (a := a) (b := b) (i := i) (j := j) g ((t a i).hom x) :=
    (ht b j _).trans ((compatible (a := a) (b := b) (i := i) (j := j) l s g x).trans
      (congrArg (c.change (a := a) (b := b) (i := i) (j := j) g) (ht a i x).symm))
  refine ⟨⟨fun a => (finiteCartesian _).isoMk (PresheafOfModules.isoMk (t a) ?_),w⟩⟩
  intro i j g
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => (@w a a i j ((F.index a).map g) x).trans (c.internal a g _)

theorem glue (l : c.Lifted d) :
    ∃ X : Cart (rings Y), Nonempty (d.Solution X) ∧ Nonempty (c.Gluing X) :=
  ⟨d.glued,⟨d.solution⟩,recover l d.solution⟩

/-- Recovery of the specified local crystals along the original maps,
together with the comparison equation on every arrow between member tests. -/
theorem glueCrystals (l : c.Lifted d) (N : ∀ a, HatCrys (F.U a))
    (e : ∀ a, (onCharts (F.U a)).obj (M a) ≅ N a) :
    ∃ X : Cart (rings Y), Nonempty (c.Gluing X) ∧
      ∀ a, Nonempty ((GlobalPull.pullHat (F.f a)).obj ((onCharts Y).obj X) ≅ N a) := by
  obtain ⟨X,_,⟨t⟩⟩ := glue l
  exact ⟨X,⟨t⟩,fun a => ⟨pullOfTests (F.f a) X ≪≫
    (onCharts (F.U a)).mapIso (t.iso a) ≪≫ e a⟩⟩

end Comparisons
end Family

end Geometric
end Masullo.Complete.Crystals.EtaleDescent
