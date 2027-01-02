module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConstantModSquare
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_WittModSquare

/-!
# Compatibility of the two coefficient inclusions

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The reductions commute by construction. Precompose by the epic
reduction to deduce compatibility with the two inclusions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow ProEtale
attribute [local instance] HasDerivedCategory.standard enoughModuleTowers levelLex levelRex
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (p : ℕ) [Fact p.Prime] (F : Sheaf (ProEtaleSite S) CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V) {A : Type 1} [CommRing A]
    (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶
      (wittSheaf p F).obj) (f : ULift.{1} ℤ_[p] →+* A)

local notation "R" => (ULift ℤ_[p] : Type 1)
local notation "G" => global S R
local notation "H" => (directImage S A ⋙ global S A)
local notation "P" => push S f

local notation "K" => constantSheaf (EtaleSite S) (ModuleCat R : Type 2)
local notation "J(" k ")" => restrictedFinite S p F a b f k

private theorem epi_square {B E : Type 2} [Category.{1} B] [Category.{1} E]
    [Preadditive B] [Preadditive E] (q : ℕ) (U : E ⥤ B) [U.Additive]
    {X Y : B} {V W : E} (i : X ⟶ Y) (r : Y ⟶ X) [Epi r] (j : V ⟶ W) (s : W ⟶ V)
    (a : X ⟶ U.obj V) (d : Y ⟶ U.obj W)
    (hi : r ≫ i = q • 𝟙 Y) (hj : s ≫ j = q • 𝟙 W) (hr : r ≫ a = d ≫ U.map s) :
    a ≫ U.map j = i ≫ d := by
  apply (cancel_epi r).mp
  rw [← Category.assoc, hr, Category.assoc, ← U.map_comp, hj, U.map_nsmul, U.map_id,
    ← Category.assoc r, hi, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
    Category.id_comp, Category.comp_id]

theorem restrictedFinite_lift (hF : ∀ V, PerfectRing (F.obj.obj V) p) :
    J(1) ≫ (P).map (Trunc.liftOne p F a b hF 1) =
      (K).map (Finite.raise p 1) ≫ J(2) := by
  obtain ⟨w,hw⟩ := constant_modSquare p S
  have : Epi ((K).map (reduce p 1)) := hw.epi_g
  exact epi_square p P _ _ _ _ J(1) J(2) (reduce_raise_constant p S)
    (reduce_raise_witt S p F a b hF) (restrictedFinite_reduce S p F a b f 1)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
