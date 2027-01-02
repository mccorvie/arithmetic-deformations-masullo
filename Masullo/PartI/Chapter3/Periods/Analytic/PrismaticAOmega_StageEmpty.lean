module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerGeometry

/-!
# The empty covering at an ordinary stage

Paper: Complete, Theorem I.3.5.3.1, pp. 102–103. The empty case of the
finite stage test for the tilted acyclicity argument of BMS, Lemma 5.6.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite
open ProEtale ProEtaleAcyclicity TowerGeometry TauCeti AnalyticSite Analytification
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section EmptyFamily

private theorem modExact_of_empty {C : Type 1} [Category.{0} C] [HasFiniteLimits C]
    (S : Data C) (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {p : Nat.Primes} [Fact p.val.Prime]
    (c : Cyclo p) (a : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))
    {U : (objects S).FullSubcategory} (E : PreZeroHypercover.{1} U) [IsEmpty E.I₀]
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]
    (x : 𝒪[c.C]) : ModExact S Γ c a E x := by
  have uniqueCochain (n : ℕ) :
      Subsingleton ((cechComplex E (additivePresheaf (modPresheaf S Γ p.val))).X n) :=
    ⟨fun _ _ => cochain_ext E fun k => isEmptyElim (k 0)⟩
  constructor
  · exact fun n _ _ => ⟨0, (uniqueCochain (n + 1)).elim _ _⟩
  · exact fun _ _ => ⟨0, (uniqueCochain 0).elim _ _⟩

end EmptyFamily

/-- Paper: Complete, Theorem I.3.5.3.1, pp. 102–103. A perfectoid chart mapping
to an ordinary stage without points reaches the bottom sieve in one step.
The empty family has no members or nonempty finite products to test. -/
theorem reached_bot_of_empty_stage {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) {Y : AnalyticEtale X}
    (hY : IsEmpty ((ProEtale.points (ProEtale.analyticData X hX)).obj Y))
    {V : AnalyticProEtale X hX} (_hV : V ∈ perfectoidCharts hX p.val)
    (b : V ⟶ (ν (ProEtale.analyticData X hX)).obj Y) :
    Reached (exactCovers c hX u (perfectoidCharts hX p.val)) V ⊥ := by
  let S := ProEtale.analyticData X hX
  have hV : IsEmpty ((proPoints S).obj V) := ⟨fun x => hY.false (project S b x)⟩
  let E : CartanCover (ProEtale.analyticTopology X hX) (perfectoidCharts hX p.val) V :=
    { family := PreZeroHypercover.empty.{1} V
      products := fun _ k => isEmptyElim (k 0)
      covers := ProEtale.covers S ((family_iff S _ _).mpr
        ⟨fun i => isEmptyElim i, fun x => (hV.false x).elim⟩)
      member := fun i => isEmptyElim i
      mem := fun _ k => isEmptyElim (k 0) }
  refine Reached.step E ?_ (fun i => isEmptyElim i)
  let _ := AnalyticEtale.finiteLimits hX
  intro x _
  exact @modExact_of_empty _ _ _ S (analyticPlus X) p _ c
    (analyticScalars c (geometricScalars c u) hX) V E.family _ E.products x

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
