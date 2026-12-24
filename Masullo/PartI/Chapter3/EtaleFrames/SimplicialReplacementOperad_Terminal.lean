module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Laws

/-!
# Formula in terminal indexing

The same flag is read starting from its opposite end. The k-th permutation
thus indexes the coefficient. The face deleting that vertex transports
the resulting product along the adjacent block injection.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory MonoidalCategory Masullo.ADII.Higher BarrattEccles Labelled Equiv Opposite
open scoped Mixed Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}} (A : ChainAlgebra R) {s : SimplexCategory}
  {r m n : ℕ} {k : Fin r → ℕ} (a : («EΣ» r).obj (op s))

/-- In terminal indexing the word is read in reverse on the stored injections. -/
theorem terminalRowAction_pack (F : Fin r → Flag s) (x : ∀ i, Coeff A (F i).start) :
    (Element.pack fun i ↦ insert A (F i) (x i)).map (terminalRowAction A a) =
      insert A (Flag.collect F (fun v ↦ word _ _ a v.rev))
        ((Flag.layout F (fun v ↦ word _ _ a v.rev)).aggregate x) :=
  rowAction_pack A (reverseSimplex a) F x

/-- The final face after the operation transports the entire external
product. Here `δ 0` on the right acts on the stored flag. -/
theorem terminalRowAction_last (v : («EΣ» r).obj (op ⦋n+1⦌)) (F : Fin r → Flag ⦋n+1⦌) :
    let w := word _ _ (reverseSimplex v)
    let G := Flag.collect F w
    manyMap (fun i ↦ ι A (F i)) ≫ terminalRowAction A v ≫
        (terminalReplacement A).δ (Fin.last (n+1)) =
      external A (Flag.layout F w) ≫ transport A G (SimplexCategory.δ 0) ≫
        ι A (G.pull (SimplexCategory.δ 0)) := by
  dsimp only
  erw [← Category.assoc (manyMap (fun i ↦ ι A (F i))), terminalRowAction,
    rowAction_ι A (reverseSimplex v) F, Category.assoc, terminal_last]
  rfl

theorem terminalRowAction_unit :
    terminalRowAction A ((word _ (op s)).symm (fun _ ↦ (1 : Perm (Fin 1)))) =
      (ρ_ (row A s)).hom :=
  rowAction_unit A

theorem terminalRowAction_act (ρ : Perm (Fin r)) (F : Fin r → Flag s)
    (x : ∀ i, Coeff A (F i).start) :
    (Element.pack fun i ↦ insert A (F (ρ i)) (x (ρ i))).map
        (terminalRowAction A ((act ρ).app (op s) a)) =
      ((Element.pack fun i ↦ insert A (F i) (x i)).map (terminalRowAction A a)).sign
        (inversionDegree (fun i ↦ (x i).deg) ((List.finRange r).map ρ)).negOnePow := by
  have h : reverseSimplex ((act ρ).app (op s) a) = (act ρ).app (op s) (reverseSimplex a) :=
    (word _ _).injective rfl
  rw [terminalRowAction, h]
  exact rowAction_act A (reverseSimplex a) ρ F x

/-- Reversing every word commutes with arbitrary block substitution. -/
theorem terminalRowAction_substitute (b : (Σ i, Fin (k i)) ≃ Fin m)
    (d : ∀ i, («EΣ» (k i)).obj (op s)) (Z : Fin m → Flag s)
    (y : ∀ i, Coeff A (Z i).start) :
    (Element.pack fun i ↦ insert A (Z i) (y i)).map
        (terminalRowAction A (substituteSimplex a b d)) =
      ((Element.pack fun i ↦
        (Element.pack (fun j ↦ insert A (Z (b ⟨i,j⟩)) (y (b ⟨i,j⟩)))).map
          (terminalRowAction A (d i))).map (terminalRowAction A a)).sign
        (inversionDegree (fun i ↦ (y i).deg) (leafOrder b)).negOnePow := by
  have h : reverseSimplex (substituteSimplex a b d) =
      substituteSimplex (reverseSimplex a) b (fun i ↦ reverseSimplex (d i)) :=
    (word _ _).injective rfl
  rw [terminalRowAction, h]
  exact rowAction_substitute A (reverseSimplex a) b (fun i ↦ reverseSimplex (d i)) Z y

end Masullo.Complete.EInfinity.InjectionBar
