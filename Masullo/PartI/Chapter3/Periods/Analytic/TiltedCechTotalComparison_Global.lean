module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Nerve
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Reduction
public import Mathlib.Algebra.Category.Grp.Ulift

/-!
# Global additive comparison modulo the prime

Paper: Complete I.3.5.3.1, p. 102, via BMS §9. Both endpoints of the
Čech-to-derived map are derived reductions. The total quotient describes
its cone and the scalar action is lifted along the chosen resolution.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open scoped Simplicial
open AlgebraicTopology HomologicalComplex

open DerivedCategory Pretriangulated ComplexShape
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "Z" k:max => periodFibrePowers c F s k
local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "A" => analyticTilted hn q
local notation "J" => ProEtale.analyticTopology X hn
local notation "u" => affineGenericBase c E
local notation "β" => analyticTiltScalars c (geometricScalars c u) hn

local instance globalLimits : HasFiniteLimits (AnalyticEtale X) :=
  AnalyticEtale.finiteLimits hn

local instance globalGrothendieck {D : Type*} [Category* D] [EssentiallySmall.{1} D]
    (K : GrothendieckTopology D) [HasSheafify K AddCommGrpCat.{1}] :
    IsGrothendieckAbelian.{1} (Sheaf K AddCommGrpCat.{1}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} K AddCommGrpCat.{1}

local notation "base" => Functor.obj (ν (ProEtale.analyticData X hn)) (AnalyticEtale.base hn)
local notation "row" => Q.obj (HomologicalComplex.extend (tiltedRow c F s) embeddingUpNat)
local notation "global" => derivedSections J base (additiveSheaf A)

/-- The Čech nerve data with the covering and terminal-object proofs. -/
def periodNerveCover : Cover J (periodDiagram c F s) (periodCover c F s) where
  top := IsTerminal.isTerminalObj (ν (ProEtale.analyticData X hn)) _ (AnalyticEtale.baseIsTerminal hn)
  covers := periodCover_mem c F s
  proj i := (Z i.len).proj
  natural {i j} g a := (Z i.len).select_proj (Z j.len) g.toOrderHom a
  power i := (Z i.len).power

/-- The comparison morphism of additive complexes after derived reduction. -/
def globalComparison (I : InjectiveResolution (additiveSheaf A)) : row ⟶ global :=
  (periodNerveCover c F s).comparisonMap I

/-- The quotient model for the cone after reduction. -/
@[expose] def globalCone (I : InjectiveResolution (additiveSheaf A)) :=
  Q.obj (totalize.obj (cokernel (augmentation J (periodDiagram c F s) I)))

/-- The quotient is the third term of the comparison triangle. -/
theorem globalComparison_triangle (I : InjectiveResolution (additiveSheaf A)) :
    ∃ (v : global ⟶ globalCone c F s I) (w : globalCone c F s I ⟶ (row)⟦(1 : ℤ)⟧),
      Triangle.mk (globalComparison c F s I) v w ∈ distTriang _ :=
  (periodNerveCover c F s).comparison_triangle I

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
local notation "W" => WittVector q (PreTilt B q)
local instance globalWeak : TopologicalSpace W := weakTopology c b U
local instance globalRing : IsTopologicalRing W := topologicalWitt c b U
local instance globalScalars : TopologicalSpace (WittVector q (PreTilt 𝒪[Cyclo.C c] q)) := ⊥
local notation "L" k:max => C(H k, W)
local notation "π₀" k:max => Ideal.Quotient.mk (span {(q : L k)})

/-- Continuous cochains with the underlying groups lifted to the sheaf universe. -/
@[expose] def continuousGroups : CochainComplex AddCommGrpCat.{1} ℕ :=
  ((forget₂ (ModuleCat.{0} (WittVector q (PreTilt 𝒪[c.C] q))) AddCommGrpCat.{0} ⋙
    AddCommGrpCat.uliftFunctor).mapHomologicalComplex (.up ℕ)).obj (continuousCochains c b U)

/-- Reduction of continuous cochains followed by evaluation on the nerve. -/
@[expose] def continuousReduction : continuousGroups c F s ⟶ tiltedRow c F s where
  f k := AddCommGrpCat.ofHom (((reductionMap c F s k).comp (π₀ k)).toAddMonoidHom.comp
    AddEquiv.ulift.toAddMonoidHom)
  comm' := by
    rintro k l (rfl : k + 1 = l)
    ext y
    symm
    exact (reductionMap_boundary c F s k y.down).trans (tiltedRow_d c F s k _).symm

private theorem continuous_regular (k : ℕ) : Function.Injective (fun x : L k => q • x) := by
  intro x y e
  ext t : 1
  apply (mul_cancel_left_mem_nonZeroDivisors (WittVector.p_mem_nonZeroDivisors (R := PreTilt B q))).mp
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  exact congrArg (fun z : L k => z t) e

/-- The tilted row computes the derived reduction of continuous cochains. -/
theorem continuous_modP (h : ∀ k, Function.Bijective (reductionMap c F s k)) :
    ModPrime q (Q.obj ((continuousGroups c F s).extend embeddingUpNat)) row :=
  reduction_modPrime q (continuousReduction c F s) fun k =>
    reduction_of_equiv q (continuous_regular c F s k) (RingEquiv.ofBijective _ (h k)) _ (fun _ => rfl)

local notation "Λ" => (ULift (Ainf c) : Type 1)

/-- The additive derived reductions and the cone of their comparison, with
annihilation by nonunits of the base tilt for the specified scalar action. -/
structure AdditiveComparison (a : 𝒪[c.C] →+* adicPlus.obj (op X))
    (I : InjectiveResolution (additiveSheaf A)) : Prop where
  source : ModPrime q (Q.obj ((continuousGroups c F s).extend embeddingUpNat)) row
  target : ModPrime q ((forget₂ (ModuleCat.{1} Λ) AddCommGrpCat.{1}).mapDerivedCategory.obj
    ((RΓ J Λ).obj (analyticPeriodComplex c a hn))) global
  triangle : ∃ (v : global ⟶ globalCone c F s I) (w : globalCone c F s I ⟶ (row)⟦(1 : ℤ)⟧),
    Triangle.mk (globalComparison c F s I) v w ∈ distTriang _
  almost : ∀ i (x : PreTilt 𝒪[c.C] q), ¬ IsUnit x →
    KillsTotal (F := A) (periodDiagram c F s) (analyticTiltScalars c a hn) I x i

/-- Paper: BMS §9. Global comparison under the general acyclicity assumption. -/
theorem comparison_of_acyclicTilt (h : AcyclicTilt c hn)
    (I : InjectiveResolution (additiveSheaf A)) : AdditiveComparison c F s h.base I := by
  refine ⟨continuous_modP c F s ?_, globalPeriodSections_modP c h.base hn,
    globalComparison_triangle c F s I, fun i x hx =>
      totalComparison_almost_of_acyclicTilt c F s h I x hx i⟩
  intro k
  rw [reductionMap_eq c F s h]
  exact (tiltedCochainModP c F s h k).bijective

/-- Paper: BMS §9. Only the admissible powers are needed in the geometric case. -/
theorem comparison_of_admissible (h : AdmissibleTiltedAcyclicity c hn u)
    (I : InjectiveResolution (additiveSheaf A)) :
    AdditiveComparison c F s (geometricScalars c u) I :=
  ⟨continuous_modP c F s (reductionMap_bijective c F s h),
   globalPeriodSections_modP c (geometricScalars c u) hn, globalComparison_triangle c F s I,
   fun i x hx => totalComparison_almost c F s h I x hx i⟩

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
