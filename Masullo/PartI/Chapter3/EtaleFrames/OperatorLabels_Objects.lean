module

public import TauCeti.CategoryTheory.CategoryOfOperators.SymmetricMonoidal
public import Mathlib.CategoryTheory.FintypeCat

/-!
# Finite indexing sets with injections

Use the finite sets of the positive chain algebra model. The tensor unit is the empty set, even though the tuples used for comparison will have nonempty entries.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

/-- A finite indexing set. Morphisms will be embeddings. -/
structure Label where
  val : FintypeCat.{0}

namespace Label

instance instCategory : Category.{0} Label where
  Hom X Y := X.val ↪ Y.val
  id X := Function.Embedding.refl _
  comp f g := Function.Embedding.trans f g
  id_comp f := by rfl
  comp_id f := by rfl
  assoc f g h := by rfl

/-- The underlying injection of a morphism. -/
@[expose] def emb {X Y : Label} (f : X ⟶ Y) : X.val ↪ Y.val := f

theorem ext {X Y : Label} {f g : X ⟶ Y} (h : ∀ x, emb f x = emb g x) : f = g :=
  Function.Embedding.ext h

theorem emb_comp {X Y Z : Label} (f : X ⟶ Y) (g : Y ⟶ Z) :
    emb (f ≫ g) = (emb f).trans (emb g) := rfl

/-- A bijection of the indexing sets gives an isomorphism of labels. -/
@[expose] def iso {X Y : Label} (e : X.val ≃ Y.val) : X ≅ Y where
  hom := e.toEmbedding
  inv := e.symm.toEmbedding
  hom_inv_id := ext (fun i => e.symm_apply_apply i)
  inv_hom_id := ext (fun i => e.apply_symm_apply i)

end Label

end Masullo.Complete.EInfinity.OperatorLabels
