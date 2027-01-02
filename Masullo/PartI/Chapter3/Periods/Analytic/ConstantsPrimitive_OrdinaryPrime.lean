module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinaryGroups
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_WittModSquare
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinarySections

/-!
# Annihilation by p for the period sheaf of length one

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Multiplication by p on the length-two sheaf factors through the
reduction followed by the inclusion in the short exact sequence.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open TiltedCech CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow ProEtale
attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers levelLex levelRex
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso


variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (p : ℕ) [Fact p.Prime] (F : Sheaf (ProEtaleSite S) CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V) {A : Type 1} [CommRing A]
    (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶
      (wittSheaf p F).obj)

local notation "W(" k ")" => periodTrunc p F a b k
local notation "T" => periodTower S p F a b


private theorem nsmul_first {D : Type*} [Category* D] [Preadditive D]
    {M N : D} (f : M ⟶ N) (g : N ⟶ M) [Epi g] (h : f ≫ g = 0)
    (he : g ≫ f = p • 𝟙 N) : p • 𝟙 M = 0 := by
  apply (cancel_epi g).mp
  rw [Preadditive.comp_nsmul, Category.comp_id, Limits.comp_zero]
  have e := congrArg (fun t : N ⟶ N => t ≫ g) he
  rw [Category.assoc, h, Limits.comp_zero, Preadditive.nsmul_comp, Category.id_comp] at e
  exact e.symm

theorem periodTrunc_one_nsmul (hF : ∀ V, PerfectRing (F.obj.obj V) p) :
    p • 𝟙 W(1) = 0 := by
  obtain ⟨w,h⟩ := witt_modSquare S p F a b hF
  have : Epi (periodTruncation p F a b 1) := h.epi_g
  exact nsmul_first p _ _ w (reduce_raise_witt S p F a b hF)

/-- The actual target of the prime comparison is killed by p. -/
theorem ordinary_prime_nsmul (hF : ∀ V, PerfectRing (F.obj.obj V) p) (i : ℤ)
    (x : (ordinaryGroups (directImage S A ⋙ global S A) i).obj W(1)) : p • x = 0 :=
  ordinaryGroups_nsmul _ i _ p (periodTrunc_one_nsmul S p F a b hF) x

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
