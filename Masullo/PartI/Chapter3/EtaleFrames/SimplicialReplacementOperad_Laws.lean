module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Rows

/-! # Equivariance and substitution on the generators of every replacement row -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory MonoidalCategory Masullo.ADII.Higher BarrattEccles Labelled Equiv Opposite
open scoped Mixed Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}} (A : ChainAlgebra R) {s t : SimplexCategory}
  {r m : ℕ} {k : Fin r → ℕ} (a : («EΣ» r).obj (op s))

/-- Multiply a homogeneous element by a sign. -/
@[expose] def Element.sign {X : CochainComplex (ModuleCat.{0} R) ℤ}
    (z : ℤˣ) (x : Element X) : Element X := ⟨x.deg,(z : ℤ) • x.val⟩

theorem insert_sign (F : Flag s) (x : Coeff A F.start) (z : ℤˣ) :
    insert A F (x.sign z) = (insert A F x).sign z := by
  simp only [insert, Coeff.sign, Coeff.elem, Element.map, Element.sign]
  congr 1
  exact map_zsmul ((ι A F).f x.deg).hom _ _

/-- Simultaneous reindexing of the argument list and right translation
of the permutation word. -/
theorem rowAction_act (ρ : Perm (Fin r)) (F : Fin r → Flag s)
    (x : ∀ i, Coeff A (F i).start) :
    (Element.pack fun i ↦ insert A (F (ρ i)) (x (ρ i))).map
        (rowAction A ((act ρ).app (op s) a)) =
      ((Element.pack fun i ↦ insert A (F i) (x i)).map (rowAction A a)).sign
        (inversionDegree (fun i ↦ (x i).deg) ((List.finRange r).map ρ)).negOnePow := by
  let L := Flag.layout F (word _ _ a)
  exact (rowAction_layout A ((act ρ).app (op s) a)
      (Flag.Layout.reindex F _ L ρ) (fun i ↦ x (ρ i))).trans (by
    erw [L.aggregate_act x ρ, insert_sign, rowAction_pack])

/-- The substitution simplex uses the specified ordering of leaves. -/
@[expose] def substituteSimplex (b : (Σ i, Fin (k i)) ≃ Fin m)
    (d : ∀ i, («EΣ» (k i)).obj (op s)) : («EΣ» m).obj (op s) :=
  (gammaWith b).app (op s) ((word _ _).symm fun v ↦
    (word _ _ a v,fun i ↦ word _ _ (d i) v))

/-- Operadic composition with arbitrary block sizes and arbitrary
numbering, on a generating family for the full source tensor. -/
theorem rowAction_substitute (b : (Σ i, Fin (k i)) ≃ Fin m)
    (d : ∀ i, («EΣ» (k i)).obj (op s)) (Z : Fin m → Flag s)
    (y : ∀ i, Coeff A (Z i).start) :
    (Element.pack fun i ↦ insert A (Z i) (y i)).map (rowAction A (substituteSimplex a b d)) =
      ((Element.pack fun i ↦
        (Element.pack (fun j ↦ insert A (Z (b ⟨i,j⟩)) (y (b ⟨i,j⟩)))).map
          (rowAction A (d i))).map (rowAction A a)).sign
        (inversionDegree (fun i ↦ (y i).deg) (leafOrder b)).negOnePow := by
  let F := fun i ↦ Flag.collect (fun j ↦ Z (b ⟨i,j⟩)) (word _ _ (d i))
  let M := fun i ↦ Flag.layout (fun j ↦ Z (b ⟨i,j⟩)) (word _ _ (d i))
  let L := Flag.layout F (word _ _ a)
  exact (rowAction_layout A (substituteSimplex a b d)
    (Flag.Layout.compose F _ b Z _ L M) y).trans (by
      erw [L.aggregate_substitute b Z (fun i ↦ word _ _ (d i)) M y, insert_sign]
      simp only [rowAction_pack]
      rfl)

/-- The word acting on the stored flag when its vertices are read in
the terminal-coefficient convention. -/
@[expose] def reverseSimplex : («EΣ» r).obj (op s) :=
  (word _ _).symm fun i ↦ word _ _ a i.rev

theorem reverseSimplex_vertex :
    word _ _ (reverseSimplex a) 0 = word _ _ a (Fin.last s.len) :=
  congrArg (word _ _ a) (Fin.rev_zero _)

/-- In terminal indexing the product uses the last permutation. -/
@[expose] def terminalRowAction :
    many (fun _ : Fin r ↦ (terminalReplacement A).obj (op s)) ⟶
      (terminalReplacement A).obj (op s) := rowAction A (reverseSimplex a)

/-- All faces and degeneracies in terminal indexing, including the
last face identified in `terminal_last`. -/
theorem terminalRowAction_restrict (g : t ⟶ s) :
    terminalRowAction A a ≫ (terminalReplacement A).map g.op =
      manyMap (fun _ : Fin r ↦ (terminalReplacement A).map g.op) ≫
        terminalRowAction A ((«EΣ» r).map g.op a) := by
  have e : («EΣ» r).map (SimplexCategory.rev.map g).op (reverseSimplex a) =
      reverseSimplex ((«EΣ» r).map g.op a) := by
    apply (word _ _).injective
    funext v
    change word _ _ a (g.toOrderHom v.rev).rev.rev = word _ _ a (g.toOrderHom v.rev)
    rw [Fin.rev_rev]
  have h := rowAction_restrict A (reverseSimplex a) (SimplexCategory.rev.map g)
  rw [e] at h
  exact h

end Masullo.Complete.EInfinity.InjectionBar
