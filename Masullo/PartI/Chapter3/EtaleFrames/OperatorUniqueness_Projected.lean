module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUniqueness_Comparison

/-!
# Projection to the strings of an identity

Paper: Complete I.3.5.3.1, pp. 102–103. Project each string to its image and every transformation to its image under P. The resulting vertical category over the identity has at most one map between any two objects.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial
open MonoidalCategory CartesianMonoidalCategory Opposite MonoidalClosed

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

namespace Strings
variable {n m : ℕ}

theorem identity_thin {a b : Strings (𝟭 D) n} (f g : a ⟶ b) : f = g := by
  refine Hom.ext (NatTrans.ext (funext fun i => ?_))
  obtain ⟨e,he⟩ := f.over i
  obtain ⟨d,hd⟩ := g.over i
  exact he.trans hd.symm

/-- The identity projection already has contractible choices over every string. -/
@[expose] def identity_contraction (D : Type u) [SmallCategory D] (n : ℕ) :
    Contraction (𝟭 D) n where
  lift x := ⟨x⟩
  section_eq _ := rfl
  links := Linked.of_arrow { app := fun _ => 𝟙 _
                             naturality := fun _ _ _ => identity_thin _ _ }

/-- Project the underlying string and each component of a transformation. -/
@[expose] def projected (n : ℕ) : Strings P n ⥤ Strings (𝟭 D) n where
  obj x := ⟨x.seq ⋙ P⟩
  map f := ⟨Functor.whiskerRight f.map P, f.over⟩
  map_id _ := identity_thin _ _
  map_comp _ _ := identity_thin _ _

/-- The entire projection to the simplicial space of strings in the base. -/
@[expose] def projectRows : rows P ⟶ rows (𝟭 D) where
  app t := nerveMap (projected P t.unop.len)
  naturality _ _ _ := rfl

theorem projectRows_eq : projectRows P ≫ projection (𝟭 D) = projection P := by
  refine NatTrans.ext (funext fun t => ?_)
  change nerveMap (projected P t.unop.len ⋙ base (𝟭 D) _) = nerveMap (base P _)
  exact congrArg nerveMap (CategoryTheory.Functor.ext (fun _ => rfl)
    (fun _ _ _ => Subsingleton.elim _ _))

theorem projectRows_weak (hc : ∀ n : ℕ, Nonempty (Contraction P n)) (n : ℕ) :
    IsWeakHomotopyEquivalence ((projectRows P).app (op ⦋n⦌)) := by
  have := projection_weak (𝟭 D) (fun m => ⟨identity_contraction D m⟩) n
  have : IsWeakHomotopyEquivalence ((projectRows P).app (op ⦋n⦌) ≫
      (projection (𝟭 D)).app (op ⦋n⦌)) := by
    rw [← NatTrans.comp_app, projectRows_eq]
    exact projection_weak P hc n
  exact IsWeakHomotopyEquivalence.of_postcomp _ ((projection (𝟭 D)).app (op ⦋n⦌))

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
