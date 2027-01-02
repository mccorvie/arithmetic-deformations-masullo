module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitRestriction_Contract
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDirectComparison_Canonical

/-!
# Restriction preserving an initial vertex

Paper: Complete I.3.5.3.1, pp. 102–103. Evaluation at the first vertex detects the pullback
when the indexing functor preserves that vertex.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.PrismaticSite AOmega.DirectComparison
open Stacks.DerivedFunctor

attribute [local instance] HasDerivedCategory.standard

namespace Restriction

variable (R : Type) [CommRing R]
  {I J L : Type} [SmallCategory I] [SmallCategory J] [SmallCategory L]

local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "pre(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) w
local notation "q(" I ")" => HomotopyCategory.quotient (I ⥤ (ModuleCat R : Type 2)) (ComplexShape.up ℤ)
local notation "T(" I ")" => coverDerivedLimit I R

theorem initial_inv {i : I} (hi : IsInitial i) (K : DerivedCategory (I ⥤ N)) :
    IsIso ((limitProjection R i).app K) := by
  rw [← initialIso_hom R hi]
  infer_instance

theorem preserves_initial (w : J ⥤ I) {j : J} (hj : IsInitial j)
    (hi : IsInitial (w.obj j)) (K : CochainComplex (I ⥤ N) ℤ) : IsIso (pull R w K) := by
  apply (pull_iff R w K).mpr
  let Y := (pre(w)).mapDerivedCategory.obj (Q.obj K)
  let a := (limitProjection R j).app Y
  let b := (mapDerivedCategoryCompIso (pre(w)) ((evaluation J N).obj j)).hom.app (Q.obj K)
  have h : (coverDerivedLimitPull R w).app (Q.obj K) ≫ a ≫ b =
      (limitProjection R (w.obj j)).app (Q.obj K) :=
    NatTrans.congr_app (coverDerivedLimitPull_projection R w j) (Q.obj K)
  have : IsIso a := initial_inv R hj Y
  have : IsIso b := by unfold b; infer_instance
  have : IsIso ((coverDerivedLimitPull R w).app (Q.obj K) ≫ a ≫ b) :=
    h.symm ▸ initial_inv R hi _
  exact IsIso.of_isIso_comp_right _ (a ≫ b)

end Restriction

end Masullo.Complete.EInfinity.CechLimit
