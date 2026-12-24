module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Triangle
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Send

/-! # Descent of comparisons from enlarged lists to localized diagrams -/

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
variable {Y : SmSch} {U : Test Y} {r t v : U.pres.ring.obj}
local notation "nerve" U:arg => levelThickening (Presented.ring (Test.pres U)) (Presented.list (Test.pres U))

/-- An object on a test presenting a principal open, with a chosen
enlargement of the receiving generators. -/
structure Entry (U : Test Y) (r : U.pres.ring.obj) where
  V : Test Y
  f : U ⟶ V
  hl : IsPrincipal r f
  X : Cart (levelsAt V)

namespace Entry
variable (P : Entry U r) (Q : Entry U t) (T : Entry U v)

/-- Transition map on the actual enlarged lists. -/
structure Edge where
  arrow : P.V ⟶ Q.V
  over : P.f ≫ arrow = Q.f
  move : Move (applyTest arrow) P.X Q.X

/-- Recover a diagram over the localized original nerve. -/
structure Local where
  X : Cart ((nerve U).openRings r)
  g : (nerve U).openRings r ⟶ levelsAt P.V
  fac : (nerve U).localize r ≫ g = applyTest P.f
  eff : Effective g
  map : Move g X P.X

theorem recover : Nonempty P.Local := by
  obtain ⟨g,hg,he⟩ := factor P.hl
  obtain ⟨X,⟨a⟩⟩ := Move.chooseSource he P.X
  exact ⟨⟨X,g,hg,he,a⟩⟩

namespace Local
variable {P Q T} (A : P.Local) (B : Q.Local) (C : T.Local)

theorem along (e : P.Edge Q)
    {g : (nerve U).openRings r ⟶ (nerve U).openRings t}
    (h : (nerve U).localize r ≫ g = (nerve U).localize t) :
    ∃ a : Move g A.X B.X, ∀ i x, B.map.app i (a.app i x) = e.move.app i (A.map.app i x) := by
  refine B.map.descend B.eff (A.map.comp e.move rfl) ?_
  apply (nerve U).localize_ext r
  rw [← Category.assoc,h,B.fac,← Category.assoc,A.fac]
  exact (congrArg applyTest e.over.symm).trans (applyTest_comp P.f e.arrow)

/-- Two paths through different double overlaps agree after recovery
as soon as they agree on the given enlarged presentations. -/
theorem square {v' : U.pres.ring.obj} {T' : Entry U v'} (C' : T'.Local)
    (e : P.Edge Q) (u : Q.Edge T) (e' : P.Edge T') (u' : T'.Edge T)
    {g : (nerve U).openRings r ⟶ (nerve U).openRings t}
    {p : (nerve U).openRings t ⟶ (nerve U).openRings v}
    {g' : (nerve U).openRings r ⟶ (nerve U).openRings v'}
    {p' : (nerve U).openRings v' ⟶ (nerve U).openRings v}
    (a : Move g A.X B.X) (b : Move p B.X C.X) (a' : Move g' A.X C'.X) (b' : Move p' C'.X C.X)
    (h : g ≫ p = g' ≫ p')
    (ha : ∀ i x, B.map.app i (a.app i x) = e.move.app i (A.map.app i x))
    (hb : ∀ i x, C.map.app i (b.app i x) = u.move.app i (B.map.app i x))
    (ha' : ∀ i x, C'.map.app i (a'.app i x) = e'.move.app i (A.map.app i x))
    (hb' : ∀ i x, C.map.app i (b'.app i x) = u'.move.app i (C'.map.app i x))
    (hw : ∀ i x, u.move.app i (e.move.app i x) = u'.move.app i (e'.move.app i x)) (i x) :
    b.app i (a.app i x) = b'.app i (a'.app i x) := by
  refine (a.comp b h).cancel (a'.comp b' rfl) C.map C.eff (fun k y => ?_) i x
  exact (hb k _).trans ((congrArg (u.move.app k) (ha k y)).trans ((hw k _).trans
    ((congrArg (u'.move.app k) (ha' k y).symm).trans (hb' k _).symm)))

end Local
end Entry
end Rows
end Masullo.Complete.Crystals.EtaleDescent
