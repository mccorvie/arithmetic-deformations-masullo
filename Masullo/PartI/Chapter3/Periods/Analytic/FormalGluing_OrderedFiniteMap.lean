module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedCochains
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CycleNormalization
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CycleNormalization_Source
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCarry
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperAnalyticCech_Comparison

/-!
# The ordered global comparison on finite coefficients

Paper: Complete I.3.5.3.2–3, pp. 103–104. Evaluate the ordered cochain comparison
at the terminal analytic object. Both sides use the spliced class of the same big
cycle, with the algebraic section restricted along the fibre isomorphism.

The splice recurrences and the two source normalization identities are explicit
hypotheses. The terminal equivalence already uses the Yoneda convention.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
open CategoryTheory Limits Abelian HomologicalComplex Opposite TauCeti
open AlgebraicGeometry (Scheme Spec IsProper)
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open AOmega.InvertMu ProperBetaBMS57 ProperBeta IntegralEtale AnalyticModel
open ShiftedResolution ProperAnalytic
open scoped NormedField Valued

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "BigSh" => Sheaf (Scheme.etaleTopology : GrothendieckTopology (Scheme : Type 1)) Ab₁
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : Ab₁)
local notation "Zm(" m ")" => (AddCommGrpCat.of (ULift (ZMod m)) : Ab₁)

section Cover
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X Z : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)} (D : SchemeCover s) [Geometry D]
local notation "L" => AnalyticEtale.topology D.space
local notation "V" => AnalyticEtale.base (locallyNoetherian D)
local notation "v" => AnalyticEtale.baseIsTerminal (locallyNoetherian D)
local notation "F" => specFunctionsPullback D.space

/-- The glued unit is the section transformation of the analytic comparison. -/
theorem gluedUnit_eq_onSections (W : AnalyticEtale D.space) :
    gluedUnit D W = AnalyticCarry.onSections D W := by
  apply NatTrans.ext
  funext P
  exact (AnalyticCarry.onSections_apply D W P).symm

/-- Restricting the section before applying the glued unit classifies the
analytic cycle of the restricted section. -/
theorem sectionMap_restrict_cycle (f : X ⟶ Z) (P : BigSh) (z : P.obj.obj (op Z)) :
    sectionMap Z L v F (ShiftedResolution.restriction f.op ≫ gluedUnit D V) (Y := P) z =
      AnalyticCarry.cycle D P (P.obj.map f.op z) := by
  rw [gluedUnit_eq_onSections]
  rfl

variable [(specFunctions D.space).IsCocontinuous (AnalyticEtale.topology D.space)
    Scheme.etaleTopology] {m : ℕ} [NeZero m] (J : InjectiveResolution (analyticConstant D.space m))

/-- Paper: Complete I.3.5.3.2, p. 103. After an algebraic pullback the
terminal map carries the restricted cycle with the inverse constant identification. -/
theorem gluedMap_carry (f : X ⟶ Z)
    (hb : Spliced (shiftClass.{2} (big_onlyFirst.{0} m)))
    (hj : Spliced (shiftClass.{2} (shifted_onlyFirst J))) (n : ℕ)
    (z : ((big m).cycles (n+1)).obj.obj (op Z)) :
    terminalClasses L J v n
      (homologyMap ((ProperPunctured.sections m).map f.op ≫ gluedMap D J) (n+1)
        (representative m Z n z)) =
      carry.{2,2} F (shiftClass (big_onlyFirst m) n)
        (AnalyticCarry.cycle D ((big m).cycles (n+1)) (((big m).cycles (n+1)).obj.map f.op z))
        ((F).map (bigFirst m).hom ≫ (specFunctionsConstant D.space).inv.app Zm(m)) := by
  rw [gluedMap, compareAt_restrict, ← sectionMap_restrict_cycle]
  exact onSections_carry m Z L v F (coefficient D.space m) J
    (ShiftedResolution.restriction f.op ≫ gluedUnit D V) hb hj n z

end Cover

section Source
variable (m : ℕ) [NeZero m] (X : Scheme.{0})

/-- The coefficient endpoint on the small site is the inverse of the map
classified by the unit section of first cohomology. -/
theorem smallUnit_inverse :
    inv (fromConstant X ((big m).homology 1) Zm(m) (smallUnit m X)) =
      inv (fromConstant X ((big m).homology 1) Zm(m) (AnalyticCarry.unitSection m X)) :=
  rfl

/-- The small-site extension carried by a big cycle. -/
@[expose] def smallCarry (n : ℕ) (z : ((big m).cycles (n+1)).obj.obj (op X)) :
    Sheaf.H.{2} ((constantSheaf X.smallEtaleTopology Ab₁).obj Zm(m)) n :=
  carry.{2,2} (restrictSmall X) (shiftClass (big_onlyFirst m) n)
    (fromConstant X ((big m).cycles (n+1)) ℤ₁ ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z))
    (inv (fromConstant X ((big m).homology 1) Zm(m) (smallUnit m X)))

end Source

section Model

attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.extension
  atlasGeometry atlasCocontinuous

variable {N : ℕ+} {Z : Scheme.{0}}
  {g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))} [IsProper g]
  {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData N p} (M : Atlas g d)

local notation "D" => ModelCover.genericCover (model d g M.smooth)
local notation "Y" => SchemeCover.space D
local notation "T" => AnalyticEtale.topology Y
local notation "v" => AnalyticEtale.baseIsTerminal (locallyNoetherian D)
local notation "X₀" => padicFiber p g

variable (k : ℕ) (J : InjectiveResolution
  (analyticConstant (SchemeCover.space (ModelCover.genericCover (model d g (Atlas.smooth M)))) (p.val ^ k)))
local notation "m" => p.val ^ k

/-- Paper: Complete I.3.5.3.2, p. 103. The terminal formula on a section of
big cycles uses the actual finite map and its inverse coefficient endpoint. -/
theorem globalMap_cycle
    (hb : Spliced (shiftClass.{2} (big_onlyFirst.{0} m)))
    (hj : Spliced (shiftClass.{2} (shifted_onlyFirst J))) (n : ℕ)
    (z : ((big m).cycles (n+1)).obj.obj (op X₀)) :
    terminalClasses T J v n
        (homologyMap (globalMap M k J) (n+1) (representative m X₀ n z)) =
      finiteMap d g M.smooth k n (smallCarry m X₀ n z) := by
  rw [smallCarry, smallUnit_inverse]
  exact (gluedMap_carry D J (fibreIso d g).hom hb hj n z).trans
    (AnalyticCarry.finiteMap_cycle d g M.smooth k n z).symm

/-- Paper: Complete I.3.5.3.2, pp. 103–104. In the algebraic and terminal
coordinates the ordered comparison in degree n+1 is the specified finite map
in degree n. The two source identities compare the kernel representatives
and evaluate the small-site equivalence on them. -/
theorem globalMap_finiteMap
    (hb : Spliced (shiftClass.{2} (big_onlyFirst.{0} m)))
    (hj : Spliced (shiftClass.{2} (shifted_onlyFirst J))) (n : ℕ)
    (hrep : cyclesRepresentative m X₀ n = representative m X₀ n)
    (hshift : ∀ z, shiftedEquiv p k X₀ n (cyclesRepresentative m X₀ n z) = smallCarry m X₀ n z)
    (x : ((ProperPunctured.sections m).obj (op X₀)).homology (n+1)) :
    terminalClasses T J v n (homologyMap (globalMap M k J) (n+1) x) =
      finiteMap d g M.smooth k n (shiftedEquiv p k X₀ n x) := by
  obtain ⟨z, rfl⟩ := cyclesRepresentative_surjective m X₀ n x
  rw [hshift, hrep]
  exact globalMap_cycle M k J hb hj n z

/-- A quasi-isomorphism of the ordered global cochains implies invertibility
of the named finite comparison at the same precision, including k = 0. -/
theorem finiteMap_of_global_quasi
    (hb : Spliced (shiftClass.{2} (big_onlyFirst.{0} m)))
    (hj : Spliced (shiftClass.{2} (shifted_onlyFirst J))) (n : ℕ)
    (hrep : cyclesRepresentative m X₀ n = representative m X₀ n)
    (hshift : ∀ z, shiftedEquiv p k X₀ n (cyclesRepresentative m X₀ n z) = smallCarry m X₀ n z)
    (hq : QuasiIso (globalMap M k J)) :
    IsIso (finiteMap d g M.smooth k n) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply (Function.Bijective.of_comp_iff _ (shiftedEquiv p k X₀ n).bijective).mp
  have e := funext (globalMap_finiteMap M k J hb hj n hrep hshift)
  apply (congrArg Function.Bijective e).mp
  exact (terminalClasses T J v n).bijective.comp
    (ConcreteCategory.bijective_of_isIso (homologyMap (globalMap M k J) (n+1)))

/-- Paper: Complete I.3.5.3.2–3, pp. 103–104. Transport the comparisons at
all prime powers to any presentation of the geometric generic fibre. -/
theorem finiteComparison_of_global_quasi
    (E : SchemeCover (pullback.snd g (EtaleComparison.padicSpec p N))) (n : ℕ)
    (I : ∀ k : ℕ, InjectiveResolution (analyticConstant Y (p.val ^ k)))
    (hb : ∀ k : ℕ, Spliced (shiftClass.{2} (big_onlyFirst.{0} (p.val ^ k))))
    (hj : ∀ k, Spliced (shiftClass.{2} (shifted_onlyFirst (I k))))
    (hrep : ∀ k : ℕ, cyclesRepresentative (p.val ^ k) X₀ n = representative (p.val ^ k) X₀ n)
    (hshift : ∀ (k : ℕ) z, shiftedEquiv p k X₀ n (cyclesRepresentative (p.val ^ k) X₀ n z) =
      smallCarry (p.val ^ k) X₀ n z)
    (hq : ∀ k, QuasiIso (globalMap M k (I k))) :
    ProperBetaMaster.FiniteComparison p g E n := by
  intro k
  exact (finiteMap_iff g d M.smooth E k n).mp
    (finiteMap_of_global_quasi M k (I k) (hb k) (hj k) n (hrep k) (hshift k) (hq k))

end Model

end Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
