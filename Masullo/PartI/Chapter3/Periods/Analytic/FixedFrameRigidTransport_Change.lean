module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Cone
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Square
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedPlusExactSquare

/-!
# Completion commutes with an equivalence

The actual comparison used in the completion is a composite of the
derived limit square, the localization isomorphism and the map on
two-term towers.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech.Rigid

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus
open ConstantsArrow ConstantsAssembly ProperPullback

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
  [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N]
  [EnoughInjectives (ℕᵒᵖ ⥤ M)] [EnoughInjectives (ℕᵒᵖ ⥤ N)]
  (F : M ⥤ N) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local instance limAdd : (lim : (ℕᵒᵖ ⥤ M) ⥤ M).Additive :=
  Functor.additive_of_preserves_binary_products _

attribute [local instance] levelLex levelRex

private theorem tower_square [F.IsEquivalence] :
    IsIso (boundedSquareModel lim lim (levelwise F) F (towerComparisonModel F)) := by
  have : IsIso (towerComparisonModel F) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro T
    exact inferInstanceAs (IsIso (limit.post T F))
  have : (levelwise F).IsEquivalence :=
    (F.asEquivalence.congrRight (E := ℕᵒᵖ)).isEquivalence_functor
  refine boundedSquare_isIso _ _ _ _ _ fun I hi => ?_
  have := (levelwise F).injective_obj_of_injective hi
  exact Functor.rightAcyclic_of_injective _ _

/-- For an equivalence and an isomorphism on coefficients, the very
comparison through the bounded derived limit used for completion is invertible. -/
theorem koszulCompletionChange_isIso [F.IsEquivalence]
    (p : ℕ) {X : M} {Y : N} (a : F.obj X ⟶ Y) [IsIso a] :
    IsIso (koszulCompletionChange F p a) := by
  let T := pKoszulTower p X
  let b := boundedSquareModel lim lim (levelwise F) F (towerComparisonModel F)
  let h : (levelwise F).mapDerivedCategoryPlus.obj (Q.obj T) ⟶
      Q.obj ((levelwise F).mapCochainComplexPlus.obj T) :=
    ObjectProperty.homMk ((levelwise F).mapDerivedCategoryFactors.hom.app T.obj)
  have hb : IsIso b := tower_square F
  have hh : IsIso h := by
    apply (isIso_iff_of_reflects_iso h ι).mp
    exact inferInstanceAs (IsIso ((levelwise F).mapDerivedCategoryFactors.hom.app T.obj))
  have := mapPKoszulTower_isIso F p a
  rw [koszulCompletionChange_eq]
  change IsIso (ι.map (b.app (Q.obj T) ≫
    lim.rightDerivedFunctorPlus.map (h ≫ Q.map (mapPKoszulTower F p a))))
  refine @Functor.map_isIso _ _ _ _ _ _ _ _
    (IsIso.comp_isIso' (NatIso.isIso_app_of_isIso b _) ?_)
  refine @Functor.map_isIso _ _ _ _ _ _ _ _ (IsIso.comp_isIso' hh ?_)
  exact Functor.map_isIso Q (mapPKoszulTower F p a)
