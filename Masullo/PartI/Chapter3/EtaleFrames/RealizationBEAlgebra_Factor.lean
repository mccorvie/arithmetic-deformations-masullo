module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Coordinate
public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Entry

/-! # The singleton map on cohomology -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂ Opposite
open AlgebraicTopology AlgebraicTopology.DoldKan SimplicialShuffle
open Masullo.ADII.Higher BarrattEccles InjectionBar InjectionBar.Element External Equiv
open scoped Mixed DoldKan Simplicial TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

namespace RealizationBE
variable {R : CommRingCat.{0}}

variable (A : ChainAlgebra R)
local notation "pt" => FintypeCat.of (Fin 1)
local notation "ord" n => FintypeCat.of (Fin n)
local notation "F" => constantFlag 1 ⦋0⦌
local notation "X" => replacement A
local notation "V" => Functor.obj (realization R) A

local notation "two" => FintypeCat.of (Fin 1 ⊕ Fin 1)
local notation "inputMap" => ι A F ≫ vertices X

private theorem numbered (w : Fin 1 → Equiv.Perm (Fin 2)) :
    join F F w = constantFlag 2 ⦋0⦌ := by
  suffices h : @Flag.arrow _ (join F F w) = @Flag.arrow _ (constantFlag 2 ⦋0⦌) by
    unfold join constantFlag at *
    congr
  funext i j h
  have : i = j := Subsingleton.elim (α := Fin 1) _ _
  subst j
  exact (join F F w).refl i

private theorem throughTwo (w : Fin 1 → Equiv.Perm (Fin 2)) (n : ℤ) :
    homologyMap (inputMap) n =
      (inclusionIso A n).hom ≫
        homologyMap (sortMap F F w A ≫ ι A (join F F w) ≫ vertices (replacement A)) n := by
  let v : Fin 1 ↪ Fin 2 := Function.Embedding.inl.trans (number F F w 0).toEmbedding
  have h := vertex_rename A v n
  have he : A.rename (I := pt) (J := ord 2) v =
      A.rename (I := pt) (J := two) Function.Embedding.inl ≫ sortMap F F w A :=
    A.rename_comp (I := pt) (J := two) (K := ord 2) _ _
  have hedge : ι A (constantFlag 2 ⦋0⦌) = ι A (join F F w) := by
    apply eq_of_heq
    exact (show ∀ G H : Flag ⦋0⦌, G = H → HEq (ι A G) (ι A H) from
      fun G H e ↦ by subst H; rfl) _ _ (numbered w).symm
  refine h.trans ?_
  erw [he, hedge, Category.assoc]
  rw [singletonInclusion]
  exact homologyMap_comp (A.rename (I := pt) (J := two) Function.Embedding.inl)
    (sortMap F F w A ≫ ι A (join F F w) ≫ vertices (replacement A)) n

private lemma agree_product (p q : ℤ) (b : (A.level pt).homology p) (d : (A.level pt).homology q) :
    homologyMap (singletonToRealization A) (p+q) (singletonProduct A p q b d) =
      homologyMap (inputMap) (p+q) (singletonProduct A p q b d) := by
  obtain ⟨x,hx⟩ := exists_rep b
  obtain ⟨y,hy⟩ := exists_rep d
  let a := (word (Perm (Fin 2)) (op ⦋0⦌)).symm (fun _ ↦ 1)
  let w := word _ _ a
  apply (singletonToRealization_entry A a p q hx hy).unique
  erw [throughTwo A w, ModuleCat.comp_apply, singletonProduct_spec]
  exact (mul_rep A pt pt p q hx hy).map (sortMap F F w A ≫ ι A (join F F w) ≫ vertices X)

private lemma agree_of_heq {p q : ℤ} (e : p = q)
    {x : (A.level pt).homology p} {y : (A.level pt).homology q} (h : HEq x y)
    (h' : homologyMap (singletonToRealization A) p x = homologyMap (inputMap) p x) :
    homologyMap (singletonToRealization A) q y = homologyMap (inputMap) q y := by
  subst q
  rwa [← eq_of_heq h]

/-- The exported singleton map is the vertex inclusion on cohomology.
It suffices to compare classes of products since every class is a product with the unit. -/
theorem singleton_factor (p : ℤ) :
    homologyMap (singletonToRealization A) p =
      homologyMap (singleton A) p ≫ homologyMap (alignment (V)).hom p := by
  have he : homologyMap (singletonToRealization A) p = homologyMap (inputMap) p := by
    ext b
    exact agree_of_heq A (add_zero p) (singletonProduct_right A p b)
      (agree_product A p 0 b (singletonUnit A))
  erw [he, vertices_factor, ← Category.assoc, ← homologyMap_comp]
  rfl

theorem singleton_quasiIso : QuasiIso (singleton A) := by
  have h := singletonToRealization_quasiIso A
  rw [quasiIso_iff] at h ⊢
  intro p
  specialize h p
  rw [quasiIsoAt_iff_isIso_homologyMap, singleton_factor] at h
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (isIso_comp_right_iff _ _).mp h

theorem singleton_natural {B : ChainAlgebra R} (f : A ⟶ B) :
    singleton A ≫ (realization R).map f = f.app pt ≫ singleton B := by
  unfold singleton
  erw [Category.assoc, includeZero_natural, ← Category.assoc, ι_rowMap, Category.assoc]

end RealizationBE
end Masullo.Complete.EInfinity
