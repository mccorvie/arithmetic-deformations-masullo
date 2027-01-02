module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDirectComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Evaluation

/-!
# Canonical normalization of the direct comparison

Apply the defining equations of the initial-chart and fixed-frame maps.
Identify the first leg using the pointwise Witt evaluation result.
-/

public section
noncomputable section
open CategoryTheory Limits DerivedCategory Stacks.DerivedFunctor
attribute [local instance] HasDerivedCategory.standard

namespace Masullo.Foundations.PrismaticSite.AOmega

open EnlargedKummer GlobalComparison Masullo.ADI.Scholze
open Masullo.ADIV.PrimeComparison.FiniteFixed

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
variable [PeriodPair c] (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

namespace DirectComparison
section Consequences

/-- Both legs use the named canonical Čech comparison. -/
theorem fixedFrameUnfolded : FixedFrameUnfolded c E F := canonicalFixedFrameToFormal_eq c E F

/-- The constant-preserving Čech arrow is the canonical one. -/
theorem cechUnfolded : CechUnfolded c E F := canonicalFixedFrameCechArrow_eq c E F

/-- Paper: Complete I.3.5.3.1, p. 102. The first leg of
`FixedFrameObligations` from tilted acyclicity and rigid transport. -/
theorem leg_one_of_acyclicity
    (ha : AdmissibleTiltedAcyclicity c (affineGeneric_isLocallyNoetherianAnalytic c E)
      (FixedCech.affineGenericBase c E))
    (hr : IsIso ((derivedReduction (p : ℕ)).map (FixedCech.rigidPeriodTransport c E))) :
    IsIso ((largeModuleLEta (Ainf c) (ULift.down (periodMu c))).map
      (canonicalFixedFrameCechArrow c E F)) :=
  (isIso_comp_left_iff (GlobalComparison.frameDecalageIso c E F).hom _).mp
    (FixedCech.canonicalFrameToProEtale_of_acyclicity c E F ha hr)

variable {I : Type} [SmallCategory I] (R : Type) [CommRing R] {i : I}
local notation "M" => (ModuleCat R : Type 2)

/-- Evaluation at the initial chart is the specified projection. -/
theorem initialIso_hom (hi : IsInitial i) :
    (coverDerivedLimitInitialIso R hi).hom = limitProjection R i := by
  apply limitUnitAt_ext
  intro k
  refine Eq.trans ?_ (limitUnitAt_projection R i k).symm
  rw [coverDerivedLimitInitialIso_eq, Iso.trans_hom, NatTrans.comp_app, coverExactIso_eq]
  have e : (coverInitialIso R hi).hom = coneProjection R i :=
    NatTrans.ext (funext fun F => coverInitialIso_hom_app R hi F)
  have := Functor.isRightDerivedFunctor_of_inverts
    (HomotopyCategory.quasiIso (I ⥤ M) (ComplexShape.up ℤ))
    ((evaluation I M).obj i).mapDerivedCategory
    ((evaluation I M).obj i).mapDerivedCategoryFactorsh
  have h₁ := Functor.rightDerivedNatTrans_app _ _
    ((homotopyMap (lim : (I ⥤ M) ⥤ M)).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
    ((homotopyMap ((evaluation I M).obj i)).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
    (Functor.whiskerRight (NatTrans.mapHomotopyCategory (coverInitialIso R hi).hom (.up ℤ))
      DerivedCategory.Qh) k
  have h₂ := Functor.rightDerivedNatTrans_app _ _
    ((homotopyMap ((evaluation I M).obj i)).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
    ((evaluation I M).obj i).mapDerivedCategoryFactorsh.inv
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) (𝟙 _) k
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₂.trans (Category.id_comp _))).trans ?_)))
  rw [e]
  rfl

/-- The initial-chart comparison on a single affine chart is normalized. -/
theorem limitNormalized : LimitNormalized c := fun E => by
  rw [coverDerivedLimitUniqueIso_eq]
  exact initialIso_hom (Ainf c) (spectrumTopInitial E)

/-- The combined statement reduces to one coherent normalized comparison. -/
theorem combined_iff_map_unconditional :
    CombinedPrismaticAOmegaComparison c ↔ Nonempty (CoherentMapData c) :=
  combined_iff_map (limitNormalized c)

end Consequences
end DirectComparison
end Masullo.Foundations.PrismaticSite.AOmega
