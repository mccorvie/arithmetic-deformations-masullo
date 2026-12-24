module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Vertices

/-! # The binary summand in the all-arity action -/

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
local notation "F" s:max => constantFlag 1 s
local notation "X" => replacement A

section
variable {s : SimplexCategory}

private lemma numbers (g : Perm (Fin 2)) (x : Fin 1) :
    enumerate g 1 1 (Sum.inl x) = g 0 ∧ enumerate g 1 1 (Sum.inr x) = g 1 := by
  have hx : x = 0 := Subsingleton.elim _ _
  subst x
  by_cases hg : g = 1
  · subst g
    rw [enumerate, ite_eq_left rfl]
    exact ⟨rfl,rfl⟩
  have hn : g 0 ≠ g 1 := g.injective.ne (by decide)
  have h : g 0 = 1 ∧ g 1 = 0 := by
    have he : ¬(g 0 = 0 ∧ g 1 = 1) := by
      rintro ⟨h,k⟩
      apply hg
      ext i : 1
      fin_cases i
      · exact h
      · exact k
    omega
  rw [enumerate, ite_eq_right hg, h.1, h.2]
  exact ⟨rfl,rfl⟩

private def binaryLayout (w : Fin (s.len + 1) → Perm (Fin 2)) :
    Flag.Layout (fun _ : Fin 2 ↦ F s) w (join (F s) (F s) w) where
  coord v := {
    toFun z := w v z.1
    invFun j := ⟨(w v).symm j,(0 : Fin 1)⟩
    left_inv z := Sigma.ext ((w v).symm_apply_apply z.1)
      (heq_of_eq (Subsingleton.elim (α := Fin 1) _ _))
    right_inv j := (w v).apply_symm_apply j }
  same _ _ x y := by
    have h : x = y := Subsingleton.elim (α := Fin 1) _ _
    subst y
    exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  diff _ _ _ _ _ _ := Iff.rfl
  comm {v u} h i x := by
    change (join (F s) (F s) w).arrow h (w v i) = w u i
    fin_cases i
    · erw [← (numbers (w v) x).1, ← (numbers (w u) x).1]
      exact joinArrow_apply (F s) (F s) w h (Sum.inl x)
    · erw [← (numbers (w v) x).2, ← (numbers (w u) x).2]
      exact joinArrow_apply (F s) (F s) w h (Sum.inr x)

private theorem aggregate_two (w : Fin (s.len + 1) → Perm (Fin 2))
    (x y : Coeff A pt) :
    (binaryLayout (s := s) w).aggregate (A := A) ![x,y] =
      (x.mul y).rename (J := (join (F s) (F s) w).start)
        (number (F s) (F s) w 0).toEmbedding := by
  let L := binaryLayout (s := s) w
  let P := L.input (A := A) ![x,y] 0
  let D := L.input (A := A) ![x,y] 1
  let G := join (F s) (F s) w
  let Z : Labelled A G.start :=
    ⟨FintypeCat.of (Sum pt pt),number (F s) (F s) w 0,x.mul y⟩
  have hz : P.mul D = Z := by
    have he : (P.mul D).label = Z.label := by
      funext t
      rcases t with i|i
      · exact (numbers (w 0) i).1.symm
      · exact (numbers (w 0) i).2.symm
    exact congrArg (fun u ↦ Labelled.mk (A := A) (FintypeCat.of (Sum pt pt)) u (x.mul y)) he
  have hr := (Labelled.Rel.refl P).mul_one (Labelled.Rel.right D)
  rw [hz] at hr
  have h : Labelled.Rel 1 (Labelled.fold (L.input ![x,y]) (List.finRange 2)) Z := hr
  exact (h.place (L.label_injective ![x,y]) (number (F s) (F s) w 0).injective).trans
    (Coeff.sign_one _)

/-- On two singleton flags the binary action is the ordered entry map
for every simplex of the permutation nerve, including edges. -/
theorem row_entry (a : («EΣ» 2).obj (op s)) (p q : ℤ)
    (x : (A.level pt).X p) (y : (A.level pt).X q) :
    (Element.pack (fun i ↦ insert A (F s) (![⟨p,x⟩,⟨q,y⟩] i))).map (rowAction A a) =
      ⟨p+q,entry (F s) (F s) A a p q x y⟩ := by
  let w := word _ _ a
  erw [rowAction_layout A a (binaryLayout (s := s) w), aggregate_two]
  rfl

end

/-- A concrete singleton inclusion with the Moore degree-zero coordinate specified. -/
@[expose] def singleton : A.level pt ⟶ (realization R).obj A :=
  ι A (F ⦋0⦌) ≫ includeZero X

/-- Binary identity vertex computed directly on singleton cochains. -/
theorem singleton_binary (p q : ℤ) (x : (A.level pt).X p) (y : (A.level pt).X q) :
    (realizationBEAlgebra A).mul p q ((singleton A).f p x) ((singleton A).f q y) =
      (includeZero X).f (p+q)
        (entry (F ⦋0⦌) (F ⦋0⦌) A ((word _ _).symm (fun _ ↦ 1)) p q x y) := by
  let z := fun i : Fin 2 ↦ insert A (F ⦋0⦌) (![⟨p,x⟩,⟨q,y⟩] i)
  let t := (![⟨p,(singleton A).f p x⟩,⟨q,(singleton A).f q y⟩] :
    Fin 2 → (Σ n : ℤ, ↥(((realization R).obj A).X n)))
  have he : (fun i ↦ elem (K := (realization R).obj A) (t i)) =
      fun i ↦ (z i).map (includeZero X) := by
    funext i
    fin_cases i <;> rfl
  have h := run A (BEOperations.identityVertex R 2) t
  erw [he, evaluate_zero A (1 : Perm (Fin 2)) z, row_entry A _ p q x y] at h
  unfold t at h
  erw [binary_run] at h
  exact eq_of_heq (Element.mk.inj h).2

end RealizationBE
end Masullo.Complete.EInfinity
