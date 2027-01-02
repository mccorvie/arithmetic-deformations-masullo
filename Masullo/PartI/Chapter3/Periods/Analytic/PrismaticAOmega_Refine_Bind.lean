module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Cartan

/-!
# Composing successive almost exact covers

Paper: Complete I.3.5.3.1, pp. 102–103. For the argument of BMS Lemmas 5.5–5.6, membership in the collection is required only at the successive members of the selected covering families.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

variable {D : Type 1} [Category.{0} D] {J : GrothendieckTopology D}
  {B : Set D} {P : ∀ U, Set (CartanCover J B U)} {U : D}

/-- The second refinement is needed only at objects in the collection. -/
theorem Reached.bind {T : Sieve U} (h : Reached P U T) (hu : U ∈ B) {R : Sieve U}
    (next : ∀ {V : D}, V ∈ B → ∀ f : V ⟶ U, T f → Reached P V (R.pullback f)) :
    Reached P U R := by
  induction h with
  | top U =>
    simpa only [Sieve.pullback_id] using next hu (𝟙 U) (by trivial)
  | step E hE _ ih =>
    refine .step E hE ?_
    intro i
    apply ih i (E.member i)
    intro V hV f hf
    rw [← Sieve.pullback_comp]
    exact next hV (f ≫ E.family.f i) hf

theorem Reached.mono {T R : Sieve U} (h : Reached P U T) (ht : T ≤ R) :
    Reached P U R := by
  induction h with
  | top U => exact (top_unique ht).symm ▸ Reached.top U
  | step E hE _ ih =>
    exact .step E hE (fun i => ih i (Sieve.pullback_monotone _ ht))

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
