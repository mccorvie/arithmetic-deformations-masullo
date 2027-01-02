module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeArrows
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeSpec
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeTilt
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentTiltMiddle
import TauCeti.RingTheory.Perfectoid.UniformTilt.Tate

/-!
# Perfectoidness and almost gluing on the Laurent square

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.5 and BMS
Lemma 5.6. Construct all three mixed charts from a single approximation
on the base. The ordinary and tilted comparisons use the same pro-objects
and all four of their restriction maps.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity
open TauCeti Huber Perfectoid SharpResidue AnalyticSite AdicSpace
open LaurentApproximation Ordinary LocalizedTower
open scoped nonZeroDivisors Classical
open LaurentDetection LaurentUntilt UniformSpace
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

namespace BinaryStages

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {U : (objects S).FullSubcategory}
  {I : Type} [SmallCategory I] [IsCofiltered I] {B : Stages U.obj I}
  {i : I} {Y₁ Y₂ : C} {d : Y₁ ⟶ B.F.obj i} {e : Y₂ ⟶ B.F.obj i}
  (Q : BinaryStages S B i d e)
  {p : Nat.Primes} [Fact p.val.Prime]

local notation "F" => integralPresheaf S Γ

/-- The three ordinary Laurent universal properties and the chosen detectors.
Only the right leg requires an inverse up to a power of p. -/
structure CutData (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (p : Nat.Primes) [Fact p.val.Prime]
    (x : (integralPresheaf S Γ).obj (op U)) (n : ℕ) where
  left : MixedCut p.val x n ((integralPresheaf S Γ).map Q.f.op).hom .left
  right : MixedCut p.val x n ((integralPresheaf S Γ).map Q.g.op).hom .right
  meet : MixedCut p.val x n ((integralPresheaf S Γ).map (Q.l ≫ Q.f).op).hom .meet
  inverse : ClearedInverse p.val ((integralPresheaf S Γ).map Q.g.op x)
  testL : Detector p.val ((completedColimit S Γ p.val).obj (op Q.left))
  testR : Detector p.val ((completedColimit S Γ p.val).obj (op Q.right))
  testH : Detector p.val ((completedColimit S Γ p.val).obj (op Q.meet))

variable (c : Cyclo p) (a : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))
  (O : StageChart S Γ p.val (B.reindex (Over.forget i)))
  {x : (integralPresheaf S Γ).obj (op U)} {n : ℕ}

/-- The completed integral conditions and the two mod p exactness assertions. -/
structure LaurentRows : Prop where
  left : IsIntegralPerfectoid p.val ((completedColimit S Γ p.val).obj (op Q.left))
  right : IsIntegralPerfectoid p.val ((completedColimit S Γ p.val).obj (op Q.right))
  meet : IsIntegralPerfectoid p.val ((completedColimit S Γ p.val).obj (op Q.meet))
  middle : Q.Middle c a
  difference : Difference c S Γ a Q.l Q.r

private theorem meet_inverse (cut : Q.CutData Γ p x n) :
    ClearedInverse p.val ((F).map (Q.l ≫ Q.f).op x) := by
  rw [Q.overlap.w, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  exact cut.inverse.map ((F).map Q.r.op).hom

section

variable [IsTateRing (uniformTilt p.val O.mixed.carrier)]

local notation "A" => uniformTilt p.val O.mixed.carrier
local notation "V" => O.mixed.pair.tilt (p := p.val)

variable (P : PairOfDefinition (uniformTilt p.val O.mixed.carrier))
  (h : uniformTilt p.val O.mixed.carrier)
  (L R H : Type) [CommRing L] [Algebra (uniformTilt p.val O.mixed.carrier) L] [IsLocalization.Away (1 : uniformTilt p.val O.mixed.carrier) L]
  [CommRing R] [Algebra (uniformTilt p.val O.mixed.carrier) R] [IsLocalization.Away h R]
  [CommRing H] [Algebra (uniformTilt p.val O.mixed.carrier) H] [IsLocalization.Away h H]

local notation "Tl" => (Singleton.singleton h : Finset (A))
local notation "Tr" => ({1} : Finset (A))
local notation "Th" => ({1, h * h} : Finset (A))

private theorem rowsWithApproximation
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ (V).plus)
    (dl : P.HasDenominatorPower Tl 1 L) (dr : P.HasDenominatorPower Tr h R)
    (dh : P.HasDenominatorPower Th h H)
    (cut : Q.CutData Γ p x n) {z : O.mixed.carrier}
    (hx : (p.val : O.mixed.carrier) ^ n * z = O.toPlus x)
    (ha : Approximates O.mixed z (uniformTilt.coeff p.val O.mixed.carrier 0 h))
    (b : Base O.mixed) : Q.LaurentRows c a := by
  let _ := P.locUniformSpace Tl 1 L dl
  have := P.isUniformAddGroup_locUniformSpace Tl 1 L dl
  have := P.isTopologicalRing_locUniformSpace Tl 1 L dl
  have := P.isTateRing_completion_locTopology_of_isTateRing Tl 1 L dl
  have := P.perfectRing_completion_locTopology Tl 1 L dl (tiltZero O.mixed)
  let _ := P.locUniformSpace Tr h R dr
  have := P.isUniformAddGroup_locUniformSpace Tr h R dr
  have := P.isTopologicalRing_locUniformSpace Tr h R dr
  have := P.isTateRing_completion_locTopology_of_isTateRing Tr h R dr
  have := P.perfectRing_completion_locTopology Tr h R dr (tiltZero O.mixed)
  let _ := P.locUniformSpace Th h H dh
  have := P.isUniformAddGroup_locUniformSpace Th h H dh
  have := P.isTopologicalRing_locUniformSpace Th h H dh
  have := P.isTateRing_completion_locTopology_of_isTateRing Th h H dh
  have := P.perfectRing_completion_locTopology Th h H dh (tiltZero O.mixed)
  let f := toLocal P V Tl 1 L hI dl
  let g := toLocal P V Tr h R hI dr
  let t := toLocal P V Th h H hI dh
  let l := refineMap P V Tl 1 L Th h H hI dl dh h (one_mul h).symm (by simp)
  let r := refineMap P V Tr h R Th h H hI dr dh 1 (mul_one h).symm (by simp)
  obtain ⟨X⟩ := localComparison O Q.J cut.testL hx ha cut.left (fun h ↦ (h rfl).elim)
    (specLeft b P h L hI dl)
  obtain ⟨Y⟩ := localComparison O Q.K cut.testR hx ha cut.right (fun _ ↦ cut.inverse)
    (specRight b P h R hI dr)
  obtain ⟨Z⟩ := localComparison O Q.T cut.testH hx ha cut.meet (fun _ ↦ Q.meet_inverse cut)
    (specOverlap b P h H hI dh)
  let af := baseArrow O b f X Q.ha
  let ag := baseArrow O b g Y Q.hb
  let al := sideArrow O b f t l X Z
    (P.restrictionRingHom_comp_toCompletionLoc Tl 1 L dl Th h H dh h (one_mul h).symm (by simp))
    Q.hs rfl cut.left
  let ar := sideArrow O b g t r Y Z
    (P.restrictionRingHom_comp_toCompletionLoc Tr h R dr Th h H dh 1 (mul_one h).symm (by simp))
    Q.ht Q.overlap.w.symm cut.right
  let xl := localTilt O b f X
  let yr := localTilt O b g Y
  let zh := localTilt O b t Z
  obtain ⟨π, hπ, ker⟩ := chartKernel O b t c (O.scalar c a) Z
  have : IsUniform (uniformTilt p.val O.mixed.carrier) :=
    ⟨(uniformTilt.isBounded_plusSubring (p := p.val)
      (isRingOfIntegralElements_powerBoundedSubring O.mixed.carrier)).subset
      (fun _ hx ↦ uniformTilt.powerBoundedSubring_le_plusSubring (p := p.val)
        (B := O.mixed.carrier) (mem_powerBoundedSubring.mpr hx))⟩
  obtain ⟨glue, diff⟩ := ambientRows P V h L R H p.val (tiltZero O.mixed) hI dl dr dh
  refine ⟨(X.chart O).perfectoid, (Y.chart O).perfectoid, (Z.chart O).perfectoid, ?_, ?_⟩
  · exact Q.glueLaurentTilt c a P (V).plus h L R H dl dr dh O (X.chart O) (Y.chart O)
      (Z.chart O) O.baseTilt xl yr zh af ag al ar π hπ ker glue diff
  · exact Q.difference c a P (V).plus h L R H (tiltZero O.mixed) hI
      (V).isRingOfIntegralElements.isPowerBounded_of_mem dl dr dh
      (X.chart O) (Y.chart O) (Z.chart O) xl yr zh al ar

end

private theorem tateTilt (B : MixedPair.{0} p.val) (ι : 𝒪[c.C] →+* B.pair.plus) :
    IsTateRing (uniformTilt p.val B.carrier) := by
  obtain ⟨π, hπ⟩ := existsSharpPrime c B ι
  apply uniformTilt.isTateRing_of_sharp (ϖ := π.val)
  rw [← uniformTilt.coe_plusSharp B.pair.isRingOfIntegralElements π, hπ, Subring.coe_natCast]
  exact isPseudoUniformizer_iff.mpr ⟨B.unit, B.nil.out⟩

include O in
/-- Paper: Complete I.3.5.3.1, pp. 102–103. For an ordinary Laurent square
with the three integral universal properties, the localized completions are
perfectoid and the actual row of residues has almost gluing and difference. -/
theorem rows_of_cut (cut : Q.CutData Γ p x n) : Q.LaurentRows c a := by
  have := tateTilt c O.mixed (O.scalar c a)
  let V := O.mixed.pair.tilt (p := p.val)
  obtain ⟨b⟩ := existsBase O.mixed
  obtain ⟨P, hP⟩ := exists_pairOfDefinition_ringOfDefinition_le V.isRingOfIntegralElements.isOpen
  obtain ⟨y, hy⟩ := (O.mixed.unit.pow n).exists_right_inv
  let z := y * ↑(O.toPlus x)
  have hx : (p.val : O.mixed.carrier) ^ n * z = O.toPlus x := by
    dsimp only [z]
    rw [← mul_assoc, hy, one_mul]
  obtain ⟨h, ha⟩ := exists_approximation c O.mixed (O.scalar c a) z
  let L := Localization.Away (1 : uniformTilt p.val O.mixed.carrier)
  let R := Localization.Away h
  exact Q.rowsWithApproximation c a O P h L R R (fun j _ ↦ hP j.property)
    (P.hasDenominatorPower_denom_one _ _)
    (P.hasDenominatorPower_of_isOpen_span _ _ _ (Side.open_span .right h))
    (P.hasDenominatorPower_of_isOpen_span _ _ _ (Side.open_span .meet h)) cut hx ha b

end BinaryStages

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
