module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Refine_Faithful

/-!
# Passing from a collection of charts to all admissible objects

Paper: Complete I.3.5.3.1, pp. 102–103. Adjoin each outstanding affinoid perfectoid after a single almost exact covering by members of the original collection. The covering itself may be chosen before the sieve is known.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

variable {D : Type 1} [Category.{0} D] {J : GrothendieckTopology D}
  {B B' : Set D} {U : D}

/-- The same covering viewed in a larger collection. -/
@[expose] def CartanCover.enlarge (E : CartanCover J B U) (h : B ⊆ B') :
    CartanCover J B' U where
  family := E.family
  products := E.products
  covers := E.covers
  member i := h (E.member i)
  mem n k := h (E.mem n k)

theorem Reached.enlarge {P : ∀ U, Set (CartanCover J B U)}
    {Q : ∀ U, Set (CartanCover J B' U)} (h : B ⊆ B')
    (step : ∀ {V} (E : CartanCover J B V), E ∈ P V → E.enlarge h ∈ Q V)
    {R : Sieve U} (hr : Reached P U R) : Reached Q U R := by
  induction hr with
  | top => exact .top _
  | step E he _ ih => exact .step (E.enlarge h) (step E he) ih

section
open ProEtale TauCeti TauCeti.Perfectoid AnalyticSite Analytification
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {X : AdicSpace.{0}}


theorem obligation_of_initial_covers
    (hX : X.IsLocallyNoetherianAnalytic) (u : X ⟶ (Analytification.ground c.C).space)
    {B : Set (AnalyticProEtale X hX)} (hb : PerfectoidCechData c hX u B)
    (first : ∀ Y, AdmissibleAffinoidPerfectoid hX p.val Y →
      Y ∈ B ∨ ∃ E : CartanCover (ProEtale.analyticTopology X hX) B Y,
        E ∈ exactCovers c hX u B Y) : PerfectoidCechObligation c hX u := by
  let B' := B ∪ {Y | AdmissibleAffinoidPerfectoid hX p.val Y}
  have h : B ⊆ B' := Set.subset_union_left
  refine ⟨B', fun _ hy => Or.inr hy, ?_, ?_⟩
  · rintro Y (hy|hy)
    · exact hb.perfectoid Y hy
    · exact admissible_perfectoid hy
  · intro Y hy R hr
    have step : ∀ V ∈ B, ∀ T ∈ ProEtale.analyticTopology X hX V,
        Reached (exactCovers c hX u B') V T := fun V hv T ht =>
      Reached.enlarge h (fun _ he => he) (hb.reached V hv T ht)
    rcases hy with hy|hy
    · exact step Y hy R hr
    rcases first Y hy with hv|⟨E, he⟩
    · exact step Y hv R hr
    exact .step (E.enlarge h) he fun i => step _ (E.member i) _
      ((ProEtale.analyticTopology X hX).pullback_stable (E.family.f i) hr)

end


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
