module

public import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Local products from embeddings over an open set

Restrict a product description to the complement of a constant set of
markings. We use the embedding of the open family in its compactification.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Filter Topology TopologicalSpace

variable {B F D U : Type} [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace D] [TopologicalSpace U]

/-- A product embedding onto the entire preimage of an open set gives
a trivialization. -/
theorem product_trivialization (p : U → B) (A : Opens B) (y : B) (hy : y ∈ A)
    [Nonempty F] (g : A × F → U) (hg : IsOpenEmbedding g)
    (hp : ∀ x, p (g x) = x.1.val) (hr : Set.range g = p ⁻¹' (A : Set B)) :
    ∃ e : Bundle.Trivialization F p, y ∈ e.baseSet := by
  have : Nonempty B := ⟨y⟩
  let e := (A.openPartialHomeomorphSubtypeCoe ⟨⟨y,hy⟩⟩).prod
    (OpenPartialHomeomorph.refl F)
  have hs : e.source = Set.univ := by simp [e]
  have ht : e.target = (A : Set B) ×ˢ (Set.univ : Set F) := by simp [e]
  refine ⟨⟨e.lift_openEmbedding hg, A, A.isOpen, ?_, ht, ?_⟩, hy⟩
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source, hs, Set.image_univ, hr]
  · rintro _ ⟨x, _, rfl⟩
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply, hp]
    rfl

/-- Remove a constant closed subset of the model by restricting a
product homeomorphism. The nonempty fibre supplies a point of the
punctured model for the global functions of a trivialization. -/
theorem restrict_product (p : D → B) (j : U → D) (q : U → B) (hj : IsEmbedding j)
    (hq : Continuous q) (he : ∀ x, p (j x) = q x)
    (A : Opens B) (y : B) (hy : y ∈ A) (hn : y ∈ Set.range q)
    (H : A × F ≃ₜ (p ⁻¹' (A : Set B)))
    (hp : ∀ z, p (H z).val = z.1.val) (S : Set F)
    (hs : ∀ z, (H z).val ∈ Set.range j ↔ z.2 ∈ S) :
    ∃ e : Bundle.Trivialization S q, y ∈ e.baseSet := by
  have hi (x : U) (hx : q x ∈ A) : ∃ w : A × S, (H (w.1,w.2.val)).val = j x := by
    let d : p ⁻¹' (A : Set B) := ⟨j x, by rw [Set.mem_preimage, he]; exact hx⟩
    have hd : (H.symm d).2 ∈ S := (hs _).mp (by rw [H.apply_symm_apply]; exact ⟨x,rfl⟩)
    exact ⟨((H.symm d).1,⟨_,hd⟩), congrArg Subtype.val (H.apply_symm_apply d)⟩
  have : Nonempty S := by
    obtain ⟨x,rfl⟩ := hn
    obtain ⟨w,-⟩ := hi x hy
    exact ⟨w.2⟩
  let f : A × S → A × F := Prod.map id Subtype.val
  have hg (w : A × S) : (H (f w)).val ∈ Set.range j := (hs _).mpr w.2.property
  choose g h using hg
  have hk : IsEmbedding g := by
    apply (IsEmbedding.of_comp_iff hj).mp
    have e : j ∘ g = Subtype.val ∘ H ∘ f := funext h
    rw [e]
    exact IsEmbedding.subtypeVal.comp (H.isEmbedding.comp
      (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))
  have hqg (w : A × S) : q (g w) = w.1.val := by rw [← he, h, hp]; rfl
  have hr : Set.range g = q ⁻¹' (A : Set B) := by
    ext x
    constructor
    · rintro ⟨w,rfl⟩
      rw [Set.mem_preimage, hqg]
      exact w.1.property
    · intro hx
      obtain ⟨w,hw⟩ := hi x hx
      exact ⟨w,hj.injective ((h w).trans hw)⟩
  exact product_trivialization q A y hy g ⟨hk, by rw [hr]; exact A.isOpen.preimage hq⟩ hqg hr

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
