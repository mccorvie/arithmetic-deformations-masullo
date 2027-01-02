module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperPuncturedCochains
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_FiniteMap
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperSpecialRestriction
import TauCeti.RingTheory.Valuation.AdicSeparated

/-!
# Étale cochains on the generic fibre of the proper integral model

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Apply proper base change on the
whole model before passing to the punctured completions of a finite affine cover.
The torsion complexes compute ordinary degree `n` in degree `n + 1`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ProperPuncturedModel

open CategoryTheory Limits HomologicalComplex Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic ArcSupport LiftConstants ProperPunctured
open Masullo.Foundations.PrismaticSite Analytification
open IntegralEtale ProperBetaBMS57
open scoped NormedField Valued
attribute [local instance 2000] NormedField.toValued
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard
attribute [local instance] AffineCris.cochainSigns

section Restriction

private theorem sections_quasi {X Y : Scheme.{0}} (f : Y ⟶ X) (m : ℕ) [NeZero m]
    (h : ∀ n, Function.Bijective (constantPullback.{2} f
      (AddCommGrpCat.of (ULift.{1} (ZMod m))) n)) :
    QuasiIso ((sections m).map f.op) := by
  refine (quasiIso_iff _).mpr fun q ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_
  cases q with
  | zero => exact (bigTorsion_zero m integers X).isIso (bigTorsion_zero m integers Y) _
  | succ n =>
    have e : constantPullback.{2} f (AddCommGrpCat.of (ULift.{1} (ZMod m))) n ∘
        bigSmallEquiv.{2} m integers X n = bigSmallEquiv.{2} m integers Y n ∘
          homologyMap ((sections m).map f.op) (n + 1) :=
      funext (bigSmallEquiv_natural.{2} m integers f n)
    rw [ConcreteCategory.isIso_iff_bijective]
    apply ((bigSmallEquiv.{2} m integers Y n).bijective.of_comp_iff' _).mp
    rw [← e]
    exact (h n).comp (bigSmallEquiv.{2} m integers X n).bijective

end Restriction

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {Z : Scheme.{0}} (g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ))))

local notation "Oₚ" => 𝒪[ℂ_[p.val]]
local notation "Rₚ" => CommRingCat.of Oₚ
local notation "η" => sp (Subring.subtype Oₚ)
local notation "modelMap₀" => structureMap d g
local notation "G" => Limits.pullback modelMap₀ η
local notation "modP" => Spec.map (NatTrans.app (reduction p.val) Rₚ)
local notation "ι" => pullback.fst modelMap₀ modP

/-- The quotient square used for the restriction of the whole model. -/
theorem specialSquare : IsPullback ι (pullback.snd modelMap₀ modP) modelMap₀ modP :=
  IsPullback.of_hasPullback _ _

section Field

include d

/-- Inverting the rational prime in the integers gives the actual coefficient field. -/
def fieldIso : Spec (CommRingCat.of ℂ_[p.val]) ≅ Spec ((away p.val).obj Rₚ) := by
  letI : IsAdicComplete (Ideal.span {(p.val : Oₚ)}) Oₚ := d.adic
  have hp : (p.val : Oₚ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have : IsLocalization.Away (p.val : Oₚ) ℂ_[p.val] :=
    TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing hp _
  let e := IsLocalization.algEquiv (Submonoid.powers (p.val : Oₚ))
    (Localization.Away (p.val : Oₚ)) ℂ_[p.val]
  exact Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op

theorem fieldIso_over : (fieldIso d).hom ≫ Spec.map ((toAway p.val).app Rₚ) = η := by
  have : IsAdicComplete (Ideal.span {(p.val : Oₚ)}) Oₚ := d.adic
  have hp : (p.val : Oₚ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have : IsLocalization.Away (p.val : Oₚ) ℂ_[p.val] :=
    TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing hp _
  let e := IsLocalization.algEquiv (Submonoid.powers (p.val : Oₚ))
    (Localization.Away (p.val : Oₚ)) ℂ_[p.val]
  change Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ _ = _
  refine (Spec.map_comp ((toAway p.val).app Rₚ) (CommRingCat.ofHom e.toRingEquiv.toRingHom)).symm.trans ?_
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.commutes))

end Field

/-- Transport the bottom left corner of the generic fibre square along the localization. -/
theorem genericSquare : IsPullback (pullback.fst modelMap₀ η)
    (pullback.snd modelMap₀ η ≫ (fieldIso d).hom) modelMap₀ (Spec.map ((toAway p.val).app Rₚ)) := by
  refine (IsPullback.of_hasPullback modelMap₀ η).of_iso (Iso.refl _) (Iso.refl _)
    (fieldIso d) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (fieldIso_over d).symm

variable [IsProper g] (k : ℕ)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Reduction of the entire model induces
a quasi-isomorphism for the fixed resolution, for all prime powers. -/
theorem special_quasi : QuasiIso ((sections (p.val ^ k)).map (ι).op) := by
  have : NeZero (p.val ^ k) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  exact sections_quasi ι (p.val ^ k) (properSpecial_constantPullback_bijective.{2} d g k)

variable (U : Scheme.OpenCover.{0} (Limits.pullback g (ProperBetaBMS57.base d))) [Finite U.I₀] [∀ i, IsAffine (U.X i)]

/-- The cochain comparison for any finite affine cover of this model. -/
theorem restriction_quasi :
    QuasiIso (restrictGeneric p.val (p.val ^ k) (chartAug U modelMap₀) (genericSquare d g)) :=
  proper_quasi p.val k U
    (specialSquare d g) (genericSquare d g) (special_quasi d g k)

/-- There is no degree-zero contribution from the shifted complex. -/
theorem completed_zero :
    IsZero ((completedTotal p.val (p.val ^ k) (chartRings U)).homology 0) := by
  have := restriction_quasi d g k U
  exact (bigTorsion_zero (p.val ^ k) integers G).of_iso
    (asIso (homologyMap (restrictGeneric p.val (p.val ^ k) (chartAug U modelMap₀)
      (genericSquare d g)) 0)).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The generic small étale group in
the Ext universe used by integral comparison, with its restriction isomorphism. -/
def comparison (n : ℕ) :
    (etaleFunctor G n).obj (coefficients p k) ≅ AddCommGrpCat.uliftFunctor.{2,1}.obj
      ((completedTotal p.val (p.val ^ k) (chartRings U)).homology (n + 1)) :=
  let e := etaleComparison.{2} p.val k (A := Rₚ) (b := modelMap₀) («G» := G) U
    (specialSquare d g)
    (genericSquare d g) (special_quasi d g k) n
  AddEquiv.toAddCommGrpIso (X := (etaleFunctor G n).obj (coefficients p k))
    (e.trans AddEquiv.ulift.symm)

/-- Compute the forward map on the class of any cocycle in the fixed resolution. -/
theorem comparison_hom (n : ℕ) (x : ((sections (p.val ^ k)).obj (op G)).homology (n + 1)) :
    (comparison d g k U n).hom (bigSmallEquiv.{2} (p.val ^ k) integers G n x) =
      ULift.up (homologyMap (restrictGeneric p.val (p.val ^ k) (chartAug U modelMap₀)
        (genericSquare d g)) (n + 1) x) :=
  congrArg ULift.up (etaleComparison_apply.{2} p.val k (A := Rₚ) (b := modelMap₀) («G» := G) U
    (specialSquare d g)
    (genericSquare d g) (special_quasi d g k) n x)

end Masullo.Complete.BettiLattices.FormalGluing.ProperPuncturedModel
