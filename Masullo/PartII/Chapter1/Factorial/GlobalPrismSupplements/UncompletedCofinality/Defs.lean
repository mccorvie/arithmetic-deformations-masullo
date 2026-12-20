module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.ReductionDefs

/-! Complete, Part II, Chapter 1.

Lemma II.1.4.3.1 and Theorem II.1.4.3.2, pp. 149–151, over a base that need not be `I`-complete.
The shared definitions: the clearing integer `c_r` of (II.1.4.3.4) and the jet-clearing condition
(II.1.4.3.3).
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open TauCeti CategoryTheory CategoryTheory.Limits Crystalline
open scoped TensorProduct Pointwise
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u v w
variable {A : Type u} [CommRing A] {G : Prism A}

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. The integer `c_r = (r-1)! ∏_{p ∈ S_r} p^{r-1}` of
(II.1.4.3.4), where `S_r` is the finite set of primes with `J_p ⊄ pA + I^r` (finite by
`I`-crystallinity). -/
@[expose] def cofinalConstant (h : G.IsICrystalline) (r : ℕ+) : ℕ :=
  (r.val - 1).factorial * ∏ p ∈ (h r.val r.property).toFinset, p.val ^ (r.val - 1)

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. The integer `c_r` is positive. -/
theorem cofinalConstant_pos (h : G.IsICrystalline) (r : ℕ+) : 0 < cofinalConstant h r :=
  Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun p _ => pow_pos p.property.pos _)

namespace Presentation
variable {R : Type v} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type w} (U : Presentation G R σ)
  (N : Normalized G) (ch : Choice)

/-- Paper: Complete Lemma II.1.4.3.1, p. 150, condition (II.1.4.3.3). The positive integer `c`
clears the denominators of every rational jet of order `r` of the Adams algebra `F`:
`c τ_r(F) ⊆ im(P → (P/K^r) ⊗ ℚ)`. -/
@[expose] def ClearsJets (r c : ℕ) : Prop :=
  ∀ x : adams N σ ch U.K,
    (c : ℚ ⊗[ℤ] (MvPolynomial σ A ⧸ U.K ^ r)) * U.eta N ch r x ∈ Set.range (U.polyJet r)

/-- Paper: Complete Lemma II.1.4.3.1, p. 150. Unfolding of `ClearsJets`. -/
theorem clearsJets_iff (r c : ℕ) : U.ClearsJets N ch r c ↔
    ∀ x : adams N σ ch U.K,
      (c : ℚ ⊗[ℤ] (MvPolynomial σ A ⧸ U.K ^ r)) * U.eta N ch r x ∈ Set.range (U.polyJet r) :=
  by rfl

/-- Paper: Complete Lemma II.1.4.3.1, p. 150. Sanity witness: the condition is satisfiable, trivially
at `c = 0`; the positive witness `c = c_r` is `clearsJets_cofinalConstant`. -/
theorem clearsJets_zero (r : ℕ) : U.ClearsJets N ch r 0 := fun x =>
  ⟨0, by rw [map_zero, Nat.cast_zero, zero_mul]⟩

end Presentation
end Masullo.ADIV.AllOrders
