module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_Levels

/-!
# Adjoining the pullbacks of the base labels on the supplied fibre charts
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Sections

open AlgebraicGeometry CategoryTheory Limits
open Masullo.PartII.Chapter2 (Chart chartScalars)
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}
  {M L T : MixedChart g f}

/-- Paper: Complete II.3.5.2.3, p. 191. Enlarge the list on W by
the pullbacks of all generators of U, without changing either open. -/
@[expose] def labels (M : MixedChart g f) : Finset M.fibre.U.left.unop := by
  classical
  exact M.fibre.V ∪ M.base.V.image M.baseFunctions

theorem mem_labels (x : M.fibre.U.left.unop) :
    x ∈ labels M ↔ x ∈ M.fibre.V ∨ ∃ v ∈ M.base.V, M.baseFunctions v = x := by
  classical
  exact Finset.mem_union.trans (or_congr_right Finset.mem_image)

theorem labels_generate (M : MixedChart g f) :
    Function.Surjective (MvPolynomial.eval₂Hom (chartScalars (fibreStructure f M.base) M.fibre.U)
      (Subtype.val : labels M → M.fibre.U.left.unop)) := by
  let l : M.fibre.V → labels M := fun q ↦ ⟨q.val, (mem_labels _).mpr (.inl q.property)⟩
  intro x
  obtain ⟨p, rfl⟩ := M.fibre.generates x
  exact ⟨MvPolynomial.rename l p, MvPolynomial.eval₂Hom_rename _ _ _ _⟩

/-- The mixed chart with the enlarged list of fibre variables. -/
@[expose] def enlarged (M : MixedChart g f) : MixedChart g f :=
  ⟨M.base, ⟨M.fibre.U, labels M, labels_generate M⟩⟩

/-- The enlargement is functorial even for simultaneous changes of both charts. -/
@[expose] def enlargeMap (p : M ⟶ L) : enlarged M ⟶ enlarged L where
  base := p.base
  pull := p.pull
  w := p.w
  labels x hx := by
    apply (mem_labels (M := L) _).mpr
    rcases (mem_labels (M := M) x).mp hx with h | ⟨v, hv, rfl⟩
    · exact .inl (p.labels _ h)
    · exact .inr ⟨_, p.base.labels _ hv,
        (ConcreteCategory.congr_hom (MixedChart.baseFunctions_naturality p) v).symm⟩

variable (g f) in
/-- The endofunctor adjoining the specified base variables. -/
@[expose] def enlarge : MixedChart g f ⥤ MixedChart g f where
  obj := enlarged
  map := enlargeMap
  map_id _ := MixedChart.hom_ext rfl rfl
  map_comp _ _ := MixedChart.hom_ext rfl rfl

variable (g f) in
/-- The map from the original diagram to the enlarged diagram. -/
@[expose] def inclusion : 𝟭 _ ⟶ enlarge g f where
  app M := {
    base := 𝟙 M.base
    pull := 𝟙 _
    w := (𝟙 M : M ⟶ M).w
    labels := fun _ h ↦ (mem_labels _).mpr (.inl h) }
  naturality {_ _} p := MixedChart.hom_ext ((Category.comp_id p.base).trans (Category.id_comp p.base).symm)
    ((Category.comp_id p.pull).trans (Category.id_comp p.pull).symm)

/-- The label picked in the zeroth W-slot for a given label on U. -/
@[expose] def pulled (M : MixedChart g f) (v : M.base.V) : (enlarged M).fibre.V :=
  ⟨M.baseFunctions v.val, (mem_labels _).mpr (.inr ⟨_, v.property, rfl⟩)⟩

end Masullo.PartII.Chapter3.EtaleMixed.Sections
