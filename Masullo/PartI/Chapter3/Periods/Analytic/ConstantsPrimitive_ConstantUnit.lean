module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_RestrictedArrow

/-!
# The pullback of constants on the pro-étale site

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Specify the comparison by the universal property at the image of
the terminal object. This determines it on all local sections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow ProEtale
attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers levelLex levelRex
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso



variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    {R : Type 1} [CommRing R]

local notation "J" => constantSheaf (EtaleSite S) (ModuleCat R : Type 2)
local notation "L" => constantSheaf (ProEtaleSite S) (ModuleCat R : Type 2)
local notation "P" => directImage S R
local notation "adj" => constantSheafAdj (EtaleSite S) (ModuleCat R : Type 2)
  (terminalIsTerminal (C := C))
local notation "adp" => constantSheafAdj (ProEtaleSite S) (ModuleCat R : Type 2)
  (terminal_image S)


/-- The unit on constant coefficients, using the chosen terminal
object and its image. -/
@[expose] def constantUnit (M : ModuleCat.{1} R) : (J).obj M ⟶ (P).obj ((L).obj M) :=
  ((adj).homEquiv _ _).symm ((adp).unit.app M)

theorem constantUnit_post (M : ModuleCat.{1} R)
    {N : Sheaf (ProEtaleSite S) (ModuleCat R : Type 2)} (v : (L).obj M ⟶ N) :
    (adj).homEquiv _ _ (constantUnit S M ≫ (P).map v) = (adp).homEquiv _ _ v := by
  erw [(adj).homEquiv_naturality_right, constantUnit, Equiv.apply_symm_apply]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
