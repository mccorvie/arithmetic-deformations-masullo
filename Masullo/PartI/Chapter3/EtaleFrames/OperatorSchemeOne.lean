module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeIncidence

/-!
# A principal atlas on a single framed chart

Paper: Complete I.3.5.3.1–2, pp. 102–104. Use the section 1 at every
vertex of the one-chart diagram. Every ordered intersection, including
the repeated tuples, has invertible base map.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory Opposite Principal.Tuple
open scoped Simplicial
variable {R : smoothZ.FullSubcategory}

theorem Piece.iso_one (P : Piece R) (ha : P.a = 1) : IsIso P.base := by
  have hu : IsUnit ((RingHom.id R.obj) P.a) := by rw [ha, map_one]; exact isUnit_one
  let g : Localization.Away P.a →+* R.obj := IsLocalization.Away.lift P.a hu
  let u : P.ring ⟶ R := ObjectProperty.homMk (CommRingCat.ofHom g)
  have h : P.base ≫ u = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    apply CommRingCat.hom_ext
    exact IsLocalization.Away.lift_comp (S := Localization.Away P.a) P.a hu
  exact ⟨u, h, P.cancel (by rw [← Category.assoc, h, Category.id_comp, Category.comp_id])⟩

/-- The cover consisting of the localization at 1. -/
@[expose] def Cover.one (F : VerySmallFrame R.obj) : Cover R where
  ι := Unit
  piece _ := ⟨1, F.restrict 1 (Localization.Away (1 : R.obj))⟩
  spans := (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨(), rfl⟩)

theorem Cover.one_inter (F : VerySmallFrame R.obj) (n : ℕ)
    (x : Fin (n+1) → (Cover.one (R := R) F).ι) :
    ((Cover.one (R := R) F).inter n x).a = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (1 : R.obj) * ((Cover.one (R := R) F).inter n (fun j => x j.succ)).a = 1
    rw [one_mul, ih]

namespace CoverDiagram
variable {I : Type} [PartialOrder I] (T : I ⥤ smoothZ.FullSubcategory)

/-- A diagram of whole pieces over a subsingleton partially ordered set. -/
@[expose] def one (hI : ∀ i j : I, i = j) (F : ∀ i, VerySmallFrame (T.obj i).obj) :
    CoverDiagram T where
  cover i := Cover.one (R := T.obj i) (F i)
  pick _ := id
  ident _ _ := rfl
  comp _ _ _ := rfl
  respects {i j} f x := by
    obtain rfl := hI i j
    rw [Subsingleton.elim f (𝟙 i), T.map_id]
    exact Piece.ident _

variable (F : (i : I) → VerySmallFrame (T.obj i).obj)
local notation "s" h:max => CoverDiagram.atlas (one T h F)
local notation "Idx" h:max => (Functor.Elements (labels (s h)))ᵒᵖ

theorem one_iso (hI : ∀ i j : I, i = j) (x : Idx hI) :
    IsIso ((tupleBase (s hI)).app x) := by
  apply Piece.iso_one (openPiece ((incidence (s hI)).obj x).label)
  exact Cover.one_inter (R := T.obj ((outer (s hI)).obj x)) (F _) x.unop.obj.unop.2.len x.unop.val

@[expose] def oneVertex (hI : ∀ i j : I, i = j) (i : I) : Idx hI :=
  op ((labels (s hI)).elementsMk (op (i, ⦋0⦌)) (fun _ => ()))

end CoverDiagram
end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
