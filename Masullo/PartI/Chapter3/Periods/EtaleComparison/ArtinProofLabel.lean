module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# Equality of constant labels on a nonempty object
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Opposite

local notation "Ab₁" => (AddCommGrpCat : Type 2)
variable {D : Type*} [Category* D] (K : GrothendieckTopology D)
  [HasSheafify K Ab₁] [K.WEqualsLocallyBijective Ab₁]

/-- Equality in the sheafification implies equality if every covering
sieve contains an arrow. -/
theorem label_equalizer {V : D} (ne : ∀ S : Sieve V, S ∈ K V → ∃ (W : D) (i : W ⟶ V), S i)
    (A : Ab₁) : Function.Injective
    ((toSheafify K ((Functor.const Dᵒᵖ).obj A)).app (op V)) := by
  intro a b h
  obtain ⟨_, _, he⟩ := ne _ (Presheaf.equalizerSieve_mem K
    (toSheafify K ((Functor.const Dᵒᵖ).obj A)) a b h)
  exact he

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
