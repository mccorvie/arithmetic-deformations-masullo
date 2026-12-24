module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Site
public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Comparison

/-!
# Period sheaves on the analytic pro-étale site

Paper: Complete, I.3.5.3.1, p. 102. All constructions use the affinoid-test
finite étale predicate and its proved stability laws.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open AnalyticSite Analytification
open Stacks.DerivedFunctor
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {C : Type 1} [Category.{0} C] (A : Type 1) [CommRing A]

/-- The analytic comparison, on precisely the functors of `toAbelianRν`. -/
def forgetProjectionIso [HasFiniteLimits C] (S : Data C) [Module.Flat ℤ A] :
    RνModules A S ⋙ forgetDerived (EtaleSite S) A ≅
      forgetDerived (ProEtaleSite S) A ⋙ ProEtale.Rν S :=
  @asIso _ _ _ _ _ (forgetComparison_isIso (EtaleSite S) (ProEtaleSite S) A (ν S))

/-- The Witt coefficient ring is a domain of characteristic zero by θ. -/
theorem periodFlatInt {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c] :
    Module.Flat ℤ (ULift.{1} (Ainf c)) := by
  have : CharZero c.C := charZero_of_injective_algebraMap (algebraMap ℚ_[p.val] c.C).injective
  have : IsDomain (Ainf c) := inferInstanceAs (IsDomain (WittVector p.val (PreTilt 𝒪[c.C] p.val)))
  let θ : Ainf c →+* c.C := (𝒪[c.C]).subtype.comp (WittVector.fontaineTheta 𝒪[c.C] p.val)
  have : IsDomain (ULift.{1} (Ainf c)) := inferInstance
  have : CharZero (ULift.{1} (Ainf c)) := by
    refine ⟨fun m n h => Nat.cast_injective (R := c.C) ?_⟩
    simpa only [map_natCast] using congrArg (θ.comp ULift.ringEquiv.toRingHom) h
  have : Module.IsTorsionFree ℤ (ULift.{1} (Ainf c)) := inferInstance
  infer_instance

end

open AnalyticEtale

variable {X : AdicSpace.{0}}

local notation "S" h:max => ProEtale.analyticData X h
local notation "J" h:max => ProEtale.analyticTopology X h
local notation "G" => (Functor.op (toAdic X) ⋙ adicPlus)

/-- Paper: BMS Definition 5.4(i). The integral pro-étale sheaf. -/
@[expose] def analyticIntegral (hX : X.IsLocallyNoetherianAnalytic) :
    Sheaf (J hX) CommRingCat.{1} := integralSheaf (S hX) G

/-- Paper: BMS Definition 5.4(iii). Limit of the sheafified reductions. -/
@[expose] def analyticCompleted (hX : X.IsLocallyNoetherianAnalytic) (l : ℕ) :
    Sheaf (J hX) CommRingCat.{1} := completedSheaf (S hX) G l

/-- Paper: BMS Definition 5.4(v). The inverse limit under Frobenius. -/
@[expose] def analyticTilted (hX : X.IsLocallyNoetherianAnalytic) (l : ℕ) [Fact l.Prime] :
    Sheaf (J hX) CommRingCat.{1} := tiltedSheaf (S hX) G l

/-- The ordinary Witt vectors, before derived completion. -/
@[expose] def analyticWitt (hX : X.IsLocallyNoetherianAnalytic) (l : ℕ) [Fact l.Prime] :
    Sheaf (J hX) CommRingCat.{1} := wittSheaf l (analyticTilted hX l)

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (b : 𝒪[c.C] →+* adicPlus.obj (op X))

/-- The element [ε] - 1 in the lifted period ring. -/
@[expose] def periodMu : ULift.{1} (Ainf c) :=
  ULift.up ((QBase.period c).q - (1 : (QBase.period c).P.obj.carrier))

/-- Pull the base ring map to the terminal étale chart. -/
@[expose] def analyticScalars (hX : X.IsLocallyNoetherianAnalytic) :
    letI := finiteLimits hX
    𝒪[c.C] →+* (G).obj (op (⊤_ (AnalyticEtale X))) :=
  letI := finiteLimits hX
  (adicPlus.map (⊤_ (AnalyticEtale X)).π.op).hom.comp b

/-- Witt vectors as an algebra over the constant period ring. -/
def analyticPeriodAlgebra (hX : X.IsLocallyNoetherianAnalytic) :
    Sheaf (J hX) (CommAlgCat.{1} (ULift.{1} (Ainf c))) :=
  letI := finiteLimits hX
  periodAlgebra (S hX) G c (analyticScalars c b hX)

/-- The module of Witt vectors. -/
@[expose] def analyticPeriodModule (hX : X.IsLocallyNoetherianAnalytic) :
    Sheaf (J hX) (ModuleCat.{1} (ULift.{1} (Ainf c))) :=
  letI := finiteLimits hX
  periodModule (S hX) G c (analyticScalars c b hX)

/-- Multiplication by μ on all sections, assuming p is invertible in the
ambient analytic functions. -/
theorem analyticPeriodModule_regular (hX : X.IsLocallyNoetherianAnalytic)
    (h : ∀ U : AnalyticEtale X, IsUnit (p.val :
      ((toAdic X).obj U).obj.toRingPresheafedSpace.presheaf.obj (op ⊤)))
    (V : (AnalyticProEtale X hX)ᵒᵖ) :
    Function.Injective (fun x : (analyticPeriodModule c b hX).obj.obj V => periodMu c • x) := by
  let := finiteLimits hX
  exact periodModule_mu_injective (S hX) c G (analyticScalars c b hX)
    (fun i => adicPlus_regular p.val _ (h i.unop)) V

/-- Paper: BMS Definition 5.4(vi). Derived p-completion of the Witt sheaf. -/
@[expose] def analyticPeriodComplex (hX : X.IsLocallyNoetherianAnalytic) :
    DerivedCategory (Sheaf (J hX) (ModuleCat.{1} (ULift.{1} (Ainf c)))) :=
  letI := finiteLimits hX
  periodComplex (S hX) G c (analyticScalars c b hX)

theorem analyticPeriodComplex_eq (hX : X.IsLocallyNoetherianAnalytic) :
    analyticPeriodComplex c b hX = completeDerived (J hX) (ULift.{1} (Ainf c)) p.val
      (analyticPeriodModule c b hX) := rfl

/-- The analytic étale construction on the same input as the formal projection. -/
@[expose] def analyticAOmega (hX : X.IsLocallyNoetherianAnalytic) :
    DerivedCategory (Sheaf (EtaleSite (S hX)) (ModuleCat.{1} (ULift.{1} (Ainf c)))) :=
  letI := finiteLimits hX
  AOmega_X (S hX) G c (analyticScalars c b hX)

/-- Comparison with the abelian direct image on the analytic étale site. -/
def analyticRνIso (hX : X.IsLocallyNoetherianAnalytic) :
    letI := finiteLimits hX
    RνModules (ULift.{1} (Ainf c)) (S hX) ⋙ forgetDerived (EtaleSite (S hX)) (ULift.{1} (Ainf c)) ≅
      forgetDerived (J hX) (ULift.{1} (Ainf c)) ⋙ Rν_X X hX :=
  letI := finiteLimits hX
  have := periodFlatInt c
  forgetProjectionIso (ULift.{1} (Ainf c)) (S hX)

end Masullo.Foundations.PrismaticSite.AOmega
