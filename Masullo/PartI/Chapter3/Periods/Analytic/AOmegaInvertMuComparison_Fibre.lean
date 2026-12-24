module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Topology.KrullDimension
import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Fibre_Imports

/-!
# The underlying space of the formal model

Paper: Complete, Theorem I.3.5.3.2, p. 103. The formal completion and the
fibre over the closed point have the same topological space. Finiteness
uses the finite type hypothesis on the integral model.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.InvertMu

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)

local notation "O" => 𝒪[c.C]
local notation "base" => Spec (CommRingCat.of O)
local notation "closed" => IsLocalRing.closedPoint O

/-- The primes containing the rational prime are exactly the closed point. -/
theorem prime_iff_closed (x : PrimeSpectrum O) :
    (l.val : O) ∈ x.asIdeal ↔ x = closed := by
  constructor
  · intro hx
    apply PrimeSpectrum.ext
    refine le_antisymm (IsLocalRing.le_maximalIdeal x.isPrime.ne_top) ?_
    intro a ha
    have hn : ‖(a : c.C)‖ < 1 := by
      apply lt_of_not_ge
      intro h
      apply (show ¬ IsUnit a from ha)
      rw [isUnit_iff_dvd_one, Valued.integer.dvd_iff_norm_le, Subring.coe_one, norm_one]
      exact h
    exact (formalFibre_iff c (𝟙 base) x).mpr hx a
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn)
  · rintro rfl
    exact (Cyclo.nonunit c).out

/-- There is a unique prime of the mod-p base, with preimage the maximal ideal. -/
theorem unique_prime_mod_p :
    ∃ x : PrimeSpectrum (O ⧸ Ideal.span {(l.val : O)}),
      PrimeSpectrum.comap (Ideal.Quotient.mk _) x = closed ∧ ∀ y, y = x := by
  let I : Ideal O := Ideal.span {(l.val : O)}
  have hI : I ≤ IsLocalRing.maximalIdeal O := (Ideal.span_singleton_le_iff_mem _).mpr
    (show ¬ IsUnit (l.val : O) from (Cyclo.nonunit c).out)
  have : I ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal O).ne_top hI
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr this
  have h (x : PrimeSpectrum (O ⧸ I)) : PrimeSpectrum.comap (Ideal.Quotient.mk I) x = closed := by
    apply (prime_iff_closed c _).mp
    change Ideal.Quotient.mk I (l.val : O) ∈ x.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
    exact x.asIdeal.zero_mem
  obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum (O ⧸ I)))
  exact ⟨x, h x, fun y =>
    PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
      ((h y).trans (h x).symm)⟩

variable {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C]))

/-- The special fibre here is scheme-theoretic, over the residue field. -/
def specialFibre : formalSpace p ≃ₜ p.fiber closed :=
  (formalFibreHomeo c p).trans ((Homeomorph.setCongr (t := p ⁻¹' {closed})
    (Set.ext fun y => prime_iff_closed c (p y))).trans (p.fiberHomeo closed).symm)

section

private theorem noetherianFibre {X Z : Scheme.{0}} (f : X ⟶ Z)
    [LocallyOfFiniteType f] [QuasiCompact f] (z : Z) : NoetherianSpace (f.fiber z) := by
  have := isLocallyNoetherian_fiber_of_locallyOfFiniteType f z
  have : AlgebraicGeometry.IsNoetherian (f.fiber z) := ⟨⟩
  infer_instance

end

variable [LocallyOfFiniteType p] [QuasiCompact p]

/-- Finite type suffices, even for an empty fibre. -/
theorem formalNoetherian : NoetherianSpace (formalSpace p) := by
  apply (noetherianSpace_iff_of_homeomorph (specialFibre c p)).mpr
  exact noetherianFibre p closed

/-- Every open used to compute sections is quasi-compact. -/
theorem formalOpenCompact (U : FormalOpens (formalSpace p)) :
    IsCompact (U.down : Set (formalSpace p)) :=
  (noetherianSpace_iff_opens _).mp (formalNoetherian c p) U.down

/-- The bound on all scheme fibres applies in particular to the formal space. -/
theorem formalDimension : ∃ n : ℕ, topologicalKrullDim (formalSpace p) ≤ n := by
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_fiber_le p
  rw [IsHomeomorph.topologicalKrullDim_eq _ (specialFibre c p).isHomeomorph]
  exact ⟨n, hn closed⟩

end Masullo.Foundations.PrismaticSite.AOmega.InvertMu
