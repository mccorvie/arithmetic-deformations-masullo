module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Completion
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Scalars

/-!
# Constants on the analytic generic fibre

Paper: Complete I.3.5.3.2, p. 103 and BMS Theorem 5.7. The structure map
of the period module restricts on p-adic integers at every finite Witt
length to the scalar map used in the tower of cohomology complexes.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open AnalyticSite Analytification AnalyticEtale
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard enoughSheaves enoughTowers enoughModuleTowers
  Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {p : ℕ} [Fact p.Prime] {B : Type 1} [CommRing B]

/-- Compatibility with the scalar action holds for every p-adic ring map to
the Witt vectors, even when the ring of sections is zero. -/
theorem truncate_padic (a : ZMod p →+* B) (b : ULift.{1} ℤ_[p] →+* WittVector p B)
    (k : ℕ) (x : ULift.{1} ℤ_[p]) :
    WittVector.truncate k (b x) = finiteScalar p k a (modPower p k x) :=
  factor_through_reduction k
    ((WittVector.truncate k).comp (b.comp (ULift.ringEquiv (R := ℤ_[p])).symm.toRingHom))
    ((finiteScalar p k a).comp (ULift.ringEquiv (R := ZMod (p ^ k))).symm.toRingHom) x.down

end

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]

section

variable {X : AdicSpace.{0}} (b : 𝒪[c.C] →+* adicPlus.obj (op X))

local notation "S" h:max => ProEtale.analyticData X h
local notation "G" => (Functor.op (toAdic X) ⋙ adicPlus)
local notation "A" => (ULift (Ainf c) : Type 1)
local notation "R" => (ULift ℤ_[l.val] : Type 1)
local notation "F" h:max => analyticTilted h l.val
local notation "J" h:max => ProEtale.analyticTopology X h

/-- The prime field in the tilted structure sheaf, obtained from the tilted base. -/
@[expose] def tiltedConstants (hX : X.IsLocallyNoetherianAnalytic) (V : (AnalyticProEtale X hX)ᵒᵖ) :
    ZMod l.val →+* (F hX).obj.obj V := by
  letI := finiteLimits hX
  let a := tiltBase (S hX) G c (analyticScalars c b hX)
  exact (a.app V).hom.comp (ULift.ringEquiv.symm.toRingHom.comp
    (ZMod.castHom (dvd_refl l.val) (PreTilt 𝒪[c.C] l.val)))

/-- The structure map defining the scalar action on the period module. -/
@[expose] def wittConstants (hX : X.IsLocallyNoetherianAnalytic) (V : (AnalyticProEtale X hX)ᵒᵖ) :
    A →+* WittVector l.val ((F hX).obj.obj V) :=
  letI := finiteLimits hX
  ((wittBase (S hX) G c (analyticScalars c b hX)).app V).hom

/-- On every chart and at every length the two descriptions of constants agree. -/
theorem wittConstants_reduce (hX : X.IsLocallyNoetherianAnalytic) (V : (AnalyticProEtale X hX)ᵒᵖ) (k : ℕ) (x : R) :
    WittVector.truncate k (wittConstants c b hX V (liftedScalars c x)) =
      action l.val (F hX) (tiltedConstants c b hX) k V x :=
  truncate_padic (tiltedConstants c b hX V) ((wittConstants c b hX V).comp (liftedScalars c)) k x

/-- The map from the constant period ring to the ordinary Witt module. -/
@[expose] def periodSheafArrow (hX : X.IsLocallyNoetherianAnalytic) :
    (constantSheaf (J hX) (ModuleCat.{1} A)).obj (ModuleCat.of A A) ⟶
      analyticPeriodModule c b hX := by
  letI := finiteLimits hX
  let V := op ((ν (S hX)).obj (⊤_ (AnalyticEtale X)))
  letI := (wittConstants c b hX V).toAlgebra
  exact ((constantSheafAdj (J hX) (ModuleCat.{1} A) (terminal_image (S hX))).homEquiv _ _).symm
    (ModuleCat.ofHom (Algebra.linearMap A (WittVector l.val ((F hX).obj.obj V))))

/-- The canonical map on derived sections of the two p-completed pro-étale
sheaves, computed by the Koszul towers of BMS Definition 5.4(vi). -/
@[expose] def completedPeriodArrow (hX : X.IsLocallyNoetherianAnalytic) :
    (RΓ (J hX) A).obj ((RlimSheaves (J hX) A).obj (pKoszulTower l.val
      ((constantSheaf (J hX) (ModuleCat.{1} A)).obj (ModuleCat.of A A)))) ⟶
    (RΓ (J hX) A).obj ((RlimSheaves (J hX) A).obj
      (pKoszulTower l.val (analyticPeriodModule c b hX))) :=
  completedSectionsMap l.val (periodSheafArrow c b hX)

end

variable {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)

local notation "S" => ProEtale.analyticData (ModelCover.rigid D) (rigid_analytic D)
local notation "F" => analyticTilted (rigid_analytic D) l.val
local notation "a" => tiltedConstants c (Specialization.scalars D) (rigid_analytic D)
local notation "R" => (ULift ℤ_[l.val] : Type 1)

/-- Paper: BMS Theorem 5.7. The finite Witt tower map on the analytic fibre
of the model, after derived inverse limit over all precisions. -/
@[expose] def modelLimitArrow :
    letI := finiteLimits (rigid_analytic D)
    (RlimModules R).obj ((derivedSections (levelwise (global S R))).obj (constantTower S l.val)) ⟶
      (RlimModules R).obj ((derivedSections
        (levelwise (directImage S R) ⋙ levelwise (global S R))).obj (wittTower S l.val F a)) :=
  letI := finiteLimits (rigid_analytic D)
  limitArrow S l.val F a

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
