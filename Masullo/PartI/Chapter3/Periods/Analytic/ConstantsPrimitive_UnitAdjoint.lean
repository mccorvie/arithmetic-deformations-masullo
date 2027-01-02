module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConstantUnit
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Sheaves
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity

/-!
# The underlying additive morphism of the constant unit

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The adjoint of the specified map is the canonical comparison
between inverse image of constants and the constant sheaf.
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


open Masullo.Complete.BettiLattices.ProperBetaBMS57.FiniteStage

local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "Ur" => forget₂ (ModuleCat R : Type 2) Ab
local notation "V" => sheafCompose (EtaleSite S) Ur
local notation "W" => sheafCompose (ProEtaleSite S) Ur
local notation "Z" => pushforward S
local notation "J₀" => EtaleSite S
local notation "J₁" => ProEtaleSite S
local notation "T₀" => terminalIsTerminal (C := C)
local notation "T₁" => terminal_image S


/-- Adjoint after passing to sheaves of abelian groups. -/
@[expose] def adjointUnit (M : ModuleCat.{1} R) :
    (inverseImage S).obj ((V).obj ((J).obj M)) ⟶ (W).obj ((L).obj M) :=
  ((adjunction S).homEquiv _ _).symm ((V).map (constantUnit S M))


theorem adjoint_iso_change {D E : Type*} [Category* D] [Category* E]
    {F F' : D ⥤ E} {G : E ⥤ D} (a : F ⊣ G) (b : F' ⊣ G)
    {X : D} {Y : E} (f : X ⟶ G.obj Y) (h : IsIso ((a.homEquiv _ _).symm f)) :
    IsIso ((b.homEquiv _ _).symm f) := by
  have he : (b.homEquiv _ _).symm f = (Adjunction.leftAdjointUniq b a).hom.app X ≫
      (a.homEquiv _ _).symm f := by
    apply (b.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply, b.homEquiv_naturality_right,
      Adjunction.homEquiv_leftAdjointUniq_hom_app]
    exact (a.homEquiv _ _).apply_symm_apply f |>.symm
  rw [he]
  infer_instance

theorem adjointUnit_iso (M : ModuleCat.{1} R) : IsIso (adjointUnit S M) := by
  have hm : (adj).homEquiv _ _ (constantUnit S M) ≫
      ((L).obj M).obj.map (((T₀).isTerminalObj (ν S) _).from ((ν S).obj (⊤_ C))).op = (adp).unit.app M := by
    have h : ((T₀).isTerminalObj (ν S) _).from ((ν S).obj (⊤_ C)) = 𝟙 _ := (T₁).hom_ext _ _
    erw [h, op_id, CategoryTheory.Functor.map_id, Category.comp_id, constantUnit,
      Equiv.apply_symm_apply]
  have h := constant_pull J₀ J₁ T₀ T₁ R (ν S) M (constantUnit S M) hm
  let a := (ν S).sheafAdjunctionContinuous Ab J₀ J₁
  refine adjoint_iso_change a (adjunction S) (X := (V).obj ((J).obj M))
    (Y := (W).obj ((L).obj M)) ((V).map (constantUnit S M)) ?_
  apply (isIso_comp_left_iff (((ν S).sheafPullback Ab J₀ J₁).map ((forgetIso J₀ R).hom.app M)) _).mp
  unfold a
  erw [h]
  infer_instance

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
