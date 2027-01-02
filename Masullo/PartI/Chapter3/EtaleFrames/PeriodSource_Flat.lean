module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Cochains
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_ScalarAtlas
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Frames

/-!
# The derived extension represented by the ordinary tensor model

Paper: Complete I.3.5.3.1, p. 102. Flatness of the period homomorphism
identifies the derived scalar extension on all Taylor cochains. Apply
this before completion, including on the left leg of the augmentation.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open ToricNerve RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "B" => periodBase p.val c.C c.ε c.roots

open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.Complete.EInfinity Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "Ev" => ChainAlgebra.evaluation RW
local notation "A₀" => affineCochains W
local notation "QW" => (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat
  (ModuleCat W : Type 1) ⋙ DerivedCategory.Q)
local notation "K" => tensorNerve B
local notation "U" => Factor.allFrames
local notation "Ind" => Atlas × SimplexCategory

local notation "Qh" => (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat Sh) ⋙ DerivedCategory.Q)
local notation "Ext" => extension c
local notation "E₀" => Functor.mapHomologicalComplex (ModuleCat.extendScalars B) (ComplexShape.up ℕ)
local notation "N(" X ")" => Affine.normalize X
local notation "F₀" => nonnegativeExtensionIso B (periodBase_flat p.val c.C c.ε c.roots)

local notation "R₁" => (Affine.normalization ⋙ Qh ⋙ Ext)
local notation "R₂" => (K ⋙ A₀ ⋙ QW)

section

private theorem change_inclusion (X : SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    IsIso ((QW).map ((E₀).map (Descent.normalizationInclusion.app X))) := by
  let i := Descent.normalizationInclusion.app X
  have hi : IsIso ((Qh).map i) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr
      (Descent.quasiIso_normalizationInclusion X))
  exact (NatIso.isIso_map_iff (F₀) i).mp ((Ext).map_isIso ((Qh).map i))

end

theorem tensorInclusion_iso (X : SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    IsIso ((QW).map ((tensorInclusion B).app X)) := by
  have := change_inclusion c X
  change IsIso ((QW).map ((E₀).map (Descent.normalizationInclusion.app X) ≫
    (tensorCochains B).hom.app X))
  erw [(QW).map_comp]
  exact IsIso.comp_isIso' this ((QW).map_isIso ((tensorCochains B).hom.app X))

/-- The derived extension comparison on the entire cosimplicial
algebra category, using the specified period flatness theorem. -/
@[expose] def ordinaryIso : R₁ ≅ R₂ := by
  let u := Functor.whiskerRight (tensorInclusion B) (QW)
  have h (X) : IsIso (u.app X) := tensorInclusion_iso c X
  exact Functor.isoWhiskerLeft Affine.normalization (F₀) ≪≫
    @asIso _ _ _ _ u (NatIso.isIso_of_isIso_app u)

theorem ordinaryIso_hom (X : SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    (ordinaryIso c).hom.app X =
      (F₀).hom.app N(X) ≫ (QW).map ((tensorInclusion B).app X) := rfl

/-- Read arity one after changing the *algebras* coefficientwise. -/
@[expose] def ordinaryMark :
    R₁ ≅ (K ⋙ Rel ⋙ Ev ⋙ DerivedCategory.Q) :=
  ordinaryIso c ≪≫ Functor.isoWhiskerLeft (K)
    ((OperatorOrdinal.alternatingIso (Ainf c)).symm ≪≫
      Functor.isoWhiskerLeft (Rel) (OperatorSingleton.forgetIso RW))

variable {I : Type 1} [SmallCategory I] (P : Frames I)

/-- The backwards algebra arrow over A_inf is already an equivalence
before taking any further completion. -/
theorem insertion_quasi (i : I) : QuasiIso ((Ev).map ((insertion c P).app i)) := by
  have := stage_iso P i
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    ((NatIso.isIso_map_iff (ordinaryMark c) ((toCommon P).app i)).mp
      ((Ext).map_isIso ((Qh).map (normalizeMap ((toCommon P).app i)))))

theorem insertRows_quasi (d : Ind) : QuasiIso ((Ev).map ((insertRows c).app d)) :=
  transform_quasiIso _ (insertion_quasi c U) d

theorem insertRows_equivalence : (AlgebraRoof.Family.leg (insertRows c)).IsEquivalence :=
  AlgebraRoof.Family.leg_equiv _ (insertRows_quasi c)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
