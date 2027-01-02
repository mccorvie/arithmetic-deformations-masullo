module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_StageGeometry
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralRoot
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsLift

/-!
# Local solutions to the integral Artin–Schreier equations

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Choose the coefficient index above mp in the power scale.
The pro-étale root at this coefficient and the integral correction
give local solutions with the specified exponent m.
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


open AnalyticLocalRoots

local notation "S(" h ")" => ProEtale.analyticData X h
local notation "Γ" => analyticPlus X
local notation "F(" h ")" => tiltedSheaf S(h) Γ p.val
local notation "t(" h "," b "," V ")" =>
  GlobalSection.val (tiltParameter S(h) Γ c b (primeFlat c)) (op V)


theorem twist_local (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (ground c.C).space)
    (b : 𝒪[c.C] →+* (Γ).obj (op (⊤_ (AnalyticEtale X))))
    (a : ∀ V, ZMod p.val →+* (F(hX)).obj.obj V) (m : ℕ)
    {U : (objects S(hX)).FullSubcategory} (y : (F(hX)).obj.obj (op U)) :
    ∃ R ∈ ProEtaleSite S(hX) U, ∀ ⦃V : (objects S(hX)).FullSubcategory⦄ (g : V ⟶ U), R g →
      ∃ x : (F(hX)).obj.obj (op V),
        x ^ p.val - t(hX,b,V) ^ (m * (p.val - 1)) * x = ((F(hX)).obj.map g.op).hom y := by
  have h := prime_isUnit _ (Period.pseudo c) u
  have G := ground_geometry c hX u b
  let n := p.val * m
  have hn : p.val * m < p.val ^ n := Nat.lt_pow_self (Fact.out : p.val.Prime).one_lt
  obtain ⟨R,hR,hl⟩ := exists_tilted_root_at hX c b h n m y
  refine ⟨R,hR,?_⟩
  intro V g hg
  obtain ⟨x,hx⟩ := hl g hg
  have hz : (p.val : (F(hX)).obj.obj (op V)) = 0 := by
    rw [← map_natCast (a (op V)), ZMod.natCast_self, map_zero]
  exact integral_root_at G hn hz _ x hx

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
