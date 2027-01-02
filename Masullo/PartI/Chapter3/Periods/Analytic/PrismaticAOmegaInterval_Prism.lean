module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_DividedPowers
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Complete
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Quotients
public import TauCeti.LinearAlgebra.Span.Basic
import StacksFrontier.Homology.Tor.Presentation

/-!
# The bounded interval prism

Paper: Complete I.3.5.3.1, p. 102. The interval adds one free summand to the base. Its prism
ideal is the extension of the original ideal. The principal resolution computing Tor requires
only regularity.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open TauCeti TauCeti.QCrys TauCeti.DeltaRing
variable {R : Type} [CommRing R] (t : R)

open CategoryTheory CategoryTheory.Limits

/-- The principal resolution for a nonzerodivisor, including rings with zero divisors. -/
theorem finiteCompleteTor_regular {E : Type} [CommRing E] {x : E} (hx : IsRegular x) (I : Ideal E) :
    finiteCompleteTor E I (ModuleCat.of E (E ⧸ Ideal.span {x})) := by
  let J := Ideal.span {x}
  let e := LinearEquiv.funUnique (Fin 1) E E
  let f := J.mkQ.comp e.toLinearMap
  have hf : Function.Surjective f := J.mkQ_surjective.comp e.surjective
  have h : Submodule.map e.toLinearMap (LinearMap.ker f) = J := by
    rw [show LinearMap.ker f = Submodule.comap e.toLinearMap J by
      rw [show f = J.mkQ.comp e.toLinearMap from rfl, LinearMap.ker_comp, Submodule.ker_mkQ]]
    exact Submodule.map_comap_eq_of_surjective e.surjective _
  let a := LinearEquiv.toSpanSingletonOfInjective x hx.right
  let : Module.Flat E (LinearMap.ker f) :=
    Module.Flat.of_linearEquiv ((e.ofSubmodules _ J h).trans a.symm)
  refine ⟨1, fun N _ n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n from hn)
  exact (isZero_Tor_succ_of_flat (ModuleCat.of E (LinearMap.ker f)) N k).of_iso
    (torShiftIsoApp k (ModuleCat.of E (E ⧸ J)) f hf N)

variable {p : ℕ} [Fact p.Prime] {P : BP.{0} p}
  {q : P.obj.carrier} {J : Ideal P.obj.carrier}
local notation "A" => P.obj.carrier
local notation "E" => pairs (q - 1)
local notation "ι" => algebraMap A E
local notation "d₀" => qInteger q p

theorem diagonal_ideal (s : IsQPD P q J) :
    P.obj.prism.ideal.map ι = Ideal.span {ι d₀} := by
  rw [s.prismIdeal, Ideal.map_span, Set.image_singleton]

theorem diagonal_isDeltaMap (s : IsQPD P q J) :
    letI := deltaStructure s.delta_q s.pRegular
    IsDeltaMap p ι :=
  letI := deltaStructure s.delta_q s.pRegular
  ⟨fun a => (diagonal_delta s.delta_q s.pRegular a).symm⟩

/-- The extended prism with the two endpoint delta structure. -/
@[expose] def prism (s : IsQPD P q J) (ht : IsRegular (q - 1)) :
    letI := deltaStructure s.delta_q s.pRegular
    Prism p E :=
  letI := deltaStructure s.delta_q s.pRegular
  { ideal := Ideal.span {ι d₀}
    invertible := Module.Invertible.congr
      (LinearEquiv.toSpanSingletonOfInjective _ (regular (q - 1) s.regular).right)
    isDerivedComplete := by
      rw [← Ideal.span_insert]
      simpa only [map_natCast] using ring_complete (q - 1) ht s.ringComplete
    natCast_mem_sup := by
      rw [← diagonal_ideal s]
      exact P.obj.prism.natCast_mem_map_sup (diagonal_isDeltaMap s) }

theorem prism_bounded (s : IsQPD P q J) (ht : IsRegular (q - 1)) :
    letI := deltaStructure s.delta_q s.pRegular
    (prism s ht).IsBounded := by
  let := deltaStructure s.delta_q s.pRegular
  apply (prism s ht).isBounded_iff.mpr
  have hb := P.obj.prism.isBounded_iff.mp P.property
  rw [s.prismIdeal] at hb
  exact QInterval.bounded (q - 1) ht (d := d₀) (p := p) hb

@[expose] def bp (s : IsQPD P q J) (ht : IsRegular (q - 1)) : BP.{0} p :=
  letI := deltaStructure s.delta_q s.pRegular
  ⟨PrismCat.of (prism s ht), prism_bounded s ht⟩

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
