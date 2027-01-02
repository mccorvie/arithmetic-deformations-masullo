module

public import Masullo.PartII.Chapter3.PrimeBase.AdamsCompletion_Fraction
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Regular.Flat

/-!
# The fraction algebra before completion

Paper: Complete Theorem II.3.6.4.1, p. 197. The first parameter stays regular by embedding in a flat localization. Apply finite flatness for the second.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A] {G : Prism A}
variable {P : Type u} [CommRing P] [Algebra A P]
variable {R : Type*} [CommRing R] [Algebra A R]
variable (Q : DivisionsExact.Presentation G P R) (N : Normalized G)
local notation "F" => Q.fractions N

/-- The specified map from the original base through the presentation. -/
@[expose] def ground : A →+* F := (algebraMap P F).comp (algebraMap A P)

theorem ground_regular (h : A) (hh : IsLeftRegular h) :
    IsLeftRegular (ground Q N h) := by
  have : Module.Flat A P := Q.flat
  let S := Algebra.algebraMapSubmonoid P N.denoms
  have hr : IsSMulRegular (Localization S) (algebraMap P (Localization S) (algebraMap A P h)) :=
    (hh.isSMulRegular.of_flat (S := P)).of_flat
  intro a b hab
  apply Subtype.ext
  exact hr (congrArg (fun z : F => z.val) hab)

/-- The two hypotheses for joint completion on the actual prime-power fractions. -/
theorem parameters (p : Nat.Primes) :
    letI := (ground Q N).toAlgebra
    (G.I = ⊥ ∨ ∃ h : A, IsSMulRegular F h ∧ G.I = Ideal.span {h}) ∧
    (∀ n : ℕ, IsSMulRegular (F ⧸ (G.I ^ n • ⊤ : Submodule A F)) (p.val : A)) := by
  let := (ground Q N).toAlgebra
  have hf : G.I = ⊥ ∨ ∃ h : A, IsSMulRegular F h ∧ G.I = Ideal.span {h} := by
    rcases N.principal with hi | ⟨h,hh,he⟩
    · exact Or.inl hi
    · refine Or.inr ⟨h,?_,he⟩
      intro a b hab
      dsimp only at hab
      rw [Algebra.smul_def,Algebra.smul_def] at hab
      exact ground_regular Q N h hh hab
  refine ⟨hf,powers _ _ hf (regular_fibre _ _ N.flat ?_)⟩
  let c := ground Q N
  have aux (I : Ideal A) (e : I = G.I) :
      (Ideal.quotientMap (I.map c) c Ideal.le_comap_map).Flat →
        (Ideal.quotientMap (G.I.map c) c Ideal.le_comap_map).Flat := by
    rw [e]
    exact id
  exact aux (G.I ^ 1) (pow_one _) (Q.fractions_mod_I_flat N ⟨1,Nat.zero_lt_one⟩)

end Masullo.ADIV.AllOrders.AdamsCompletion
