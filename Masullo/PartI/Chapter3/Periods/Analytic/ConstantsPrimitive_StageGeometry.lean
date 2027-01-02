module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Geometry
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticSurjection

/-!
# Stage geometry over the geometric ground field

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The divisibility and splitting arguments apply at every stage of
the analytic site, using its structure map to the ground field.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open ProEtale Analytification AnalyticSite AlmostCech
open Masullo.Complete.BettiLattices.FormalGluing
open AnalyticASRoot AnalyticCoker
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    {X : AdicSpace.{0}} [HasFiniteLimits (AnalyticEtale X)]


theorem ground_geometry (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (ground c.C).space)
    (b : 𝒪[c.C] →+* (analyticPlus X).obj (op (⊤_ (AnalyticEtale X)))) :
    StageGeometry (ProEtale.analyticData X hX) (analyticPlus X) c b where
  testable := fun U R hR f h =>
    dvd_of_cover hX hR _ (prime_isUnit _ (Period.pseudo c) ((⊤_ (AnalyticEtale X)).π ≫ u)) f h
  regular := fun i => adicPlus_regular p.val (op ((AnalyticEtale.toAdic X).obj i.unop))
    (prime_isUnit _ (Period.pseudo c) (i.unop.π ≫ u))
  root := by
    intro W z x q hx hq h
    refine dvd_of_pow_dvd _ z hq ?_ h
    obtain ⟨k, y, hy⟩ := hx
    have e := congrArg ((plusVal ((AnalyticEtale.toAdic X).obj W)).comp
      (stageScalar (analyticPlus X) c b W)) hy
    rw [map_pow, map_natCast, map_mul] at e
    exact isUnit_of_mul_isUnit_left (e ▸ (prime_isUnit _ (Period.pseudo c) (W.π ≫ u)).pow k)
  split := by
    intro W f x h
    rw [analyticEtaleSite_eq X hX]
    exact prime_split hX p.val W (prime_isUnit _ (Period.pseudo c) (W.π ≫ u)) f _ h
  empty := by
    intro W h
    rw [analyticEtaleSite_eq X hX]
    have := prime_empty _ (Period.pseudo c) (W.π ≫ u) h
    exact (AnalyticEtale.mem_topology hX).mpr fun x => isEmptyElim x

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
