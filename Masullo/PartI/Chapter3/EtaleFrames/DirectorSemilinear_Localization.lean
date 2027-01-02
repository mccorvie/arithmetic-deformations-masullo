module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRelative_Descent
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUniqueness
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Existence

/-!
# Localization along a family of choices

When each string admits a contraction relative to its image, the
projection is a localization at the vertical arrows. This allows a
specified comparison between diagrams to descend, even when it is
not invertible. We need this distinction for extension of scalars.
-/

public section
noncomputable section

universe u
namespace Masullo.Complete.EInfinity.OperatorDescent.Strings

open CategoryTheory SSet HomotopyCategory MonoidalClosed
open scoped Simplicial

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

/-- The edges over identity arrows, allowing equality of the two projected objects. -/
@[expose] def verticalEdges : Set ((nerve C) _⦋1⦌) :=
  { w | ∃ (x y : C) (f : x ⟶ y), OverId P f ∧ w = (nerve.edgeMk f).edge }

theorem inverts_iff_vertical {X : SSet.{u}} (F : nerve C ⟶ X) :
    Inverts P F ↔ ∀ w ∈ verticalEdges P, ((Edge.mk' w).map F).IsEquivalence := by
  constructor
  · rintro h _ ⟨x, y, f, hf, rfl⟩
    exact (Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' (nerve.edgeMk f).edge).map F)
      (e' := (nerve.edgeMk f).map F) rfl).2 (h f hf)
  · intro h x y f hf
    exact (Edge.isEquivalence_iff_of_edge_eq (e := (nerve.edgeMk f).map F)
      (e' := (Edge.mk' (nerve.edgeMk f).edge).map F) rfl).2
        (h _ ⟨x, y, f, hf, rfl⟩)

private theorem comp_step {X Y Z : SSet.{u}} [Quasicategory Z] [Quasicategory Y]
    {a : X ⟶ Y} {b : X ⟶ Z} {g : Y ⟶ Z} {h : Z ⟶ Y}
    (hg : Equivalent Z (a ≫ g) b) (hh : Equivalent Y (b ≫ h) a) :
    Equivalent Y (a ≫ g ≫ h) (a ≫ 𝟙 Y) := by
  obtain ⟨e, he⟩ := hg
  have w := HomotopyCategory.nonempty_iso_mk_iff.2
    ⟨e.map ((ihom X).map h), he.map _⟩
  have post (f : X ⟶ Z) : ((ihom X).map h).app _ pt(f) = pt(f ≫ h) :=
    (Equiv.eq_symm_apply _).2 (by simp)
  rw [post, post, Category.assoc] at w
  rw [Category.comp_id]
  exact Equivalent.trans (HomotopyCategory.nonempty_iso_mk_iff.1 w) hh

private theorem inverse_equivalence {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (g : X ⟶ Y) (h : Y ⟶ X)
    (a : Equivalent X (g ≫ h) (𝟙 X)) (b : Equivalent Y (h ≫ g) (𝟙 Y)) :
    QCat.IsCategoricalEquivalence (X := ⟨X, inferInstance⟩) (Y := ⟨Y, inferInstance⟩)
      (ObjectProperty.homMk g) := by
  let G : (⟨X, inferInstance⟩ : QCat) ⟶ ⟨Y, inferInstance⟩ := ObjectProperty.homMk g
  let H : (⟨Y, inferInstance⟩ : QCat) ⟶ ⟨X, inferInstance⟩ := ObjectProperty.homMk h
  obtain ⟨e, he⟩ := a
  obtain ⟨d, hd⟩ := b
  have i := QCat.nonempty_iso_of_isEquivalence (f := G ≫ H) (g := 𝟙 _) (α := e) he
  have j := QCat.nonempty_iso_of_isEquivalence (f := H ≫ G) (g := 𝟙 _) (α := d) hd
  exact (QCat.isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit i.some.symm j.some, rfl⟩

/-- A contraction on all string categories presents the nerve of the base
as the localization of the nerve of the category of choices. -/
theorem localization_of_contractions (hc : ∀ n : ℕ, Nonempty (Contraction P n)) :
    IsLocalization (nerveMap P) (verticalEdges P) := by
  obtain ⟨L, q, hL, hq⟩ := exists_isLocalization _ (verticalEdges P)
  have hp : Inverts P (nerveMap P) := by
    simpa only [Category.comp_id] using inverts_pre P (𝟙 (nerve D))
  obtain ⟨g, e, he⟩ := hq.exists_factorization_up_to_equivalence (nerveMap P)
    ((inverts_iff_vertical P _).mp hp)
  obtain ⟨h, hh⟩ := descend_relative P q ((inverts_iff_vertical P _).mpr hq.isEquivalence_map) hc
  have hg : Equivalent (nerve D) (q ≫ g) (nerveMap P) := ⟨e, he⟩
  have hr := Rigid.reverse hh
  have a : Equivalent L (g ≫ h) (𝟙 L) :=
    HomotopyCategory.nonempty_iso_mk_iff.1 ((hq.nonempty_iso_comp_iff _ _).mp
      (HomotopyCategory.nonempty_iso_mk_iff.2 (comp_step hg hr)))
  have b := detect_equivalence P hc (comp_step hr hg)
  exact ((IsLocalization.comp_iff (inverse_equivalence g h a b)).mpr hq).of_isEquivalence e he

end Masullo.Complete.EInfinity.OperatorDescent.Strings
