module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierUntilt_General
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Evaluation
import TauCeti.RingTheory.Huber.OpenMapping
import TauCeti.RingTheory.Huber.ModuleTopology.Pair
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The Huber pair of the Artin–Schreier untilt over a given pair

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. Let `(T, T⁺)` be a Huber pair on
a complete Tate ring and `U` a finite `T`-algebra which is a complete Hausdorff Tate ring with
continuous structure map. The integral closure `U⁺` of `T⁺` in `U` is a ring of integral elements.
This is the pair `closurePair`, with the structure map `closureHom`. The case of interest is the
Artin–Schreier untilt `U = Untilt P a`, where the morphism of tilts is `Untilt.tiltMap`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
open TauCeti TauCeti.Huber TauCeti.Perfectoid
open ArtinSchreier

section Closure
variable {T U : Type} [CommRing T] [UniformSpace T] [IsUniformAddGroup T] [IsTopologicalRing T]
  [IsTateRing T] [CompleteSpace T] [CommRing U] [UniformSpace U] [IsUniformAddGroup U]
  [IsTopologicalRing U] [IsTateRing U] [T2Space U] [CompleteSpace U] [Algebra T U]
  [Module.Finite T U] (Q : Pair T)

private theorem module_topology (hc : Continuous (algebraMap T U)) : IsModuleTopology T U := by
  have : ContinuousSMul T U := continuousSMul_of_algebraMap T U hc
  have : (uniformity U).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact IsTateRing.isModuleTopology (A := T) (M := U)

private theorem closure_eq (hc : Continuous (algebraMap T U)) :
    have := module_topology hc
    (Q.finiteAlgebra U).plus = (integralClosure Q.plus U).toSubring :=
  have := module_topology hc
  Subring.ext fun b ↦ (Pair.mem_finiteAlgebra_plus Q U (b := b)).trans
    (integral_image (algebraMap T U) Q.plus b)

variable (U) in
/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The integral closure of the
plus ring in a finite algebra, as a Huber pair. -/
@[expose] def closurePair (hc : Continuous (algebraMap T U)) : Pair U where
  plus := (integralClosure Q.plus U).toSubring
  isRingOfIntegralElements := by
    have := module_topology hc
    exact closure_eq Q hc ▸ (Q.finiteAlgebra U).isRingOfIntegralElements

/-- The structure map, as a morphism of Huber pairs. -/
@[expose] def closureHom (hc : Continuous (algebraMap T U)) : Pair.Hom Q (closurePair U Q hc) where
  toRingHom := algebraMap T U
  continuous_toRingHom := hc
  map_mem_plus t ht :=
    RingHom.isIntegralElem_map ((algebraMap T U).comp Q.plus.subtype) (x := ⟨t, ht⟩)

end Closure

section Untilt
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [CommRing T] [UniformSpace T]
  [IsUniformAddGroup T] [IsTopologicalRing T] [IsTateRing T] [CompleteSpace T] [T2Space T]
  [IsUniform T] [Fact (IsTopologicallyNilpotent (p : T))] [IsTateRing (uniformTilt p T)]
  [Nontrivial T] [IsPerfectoidTateRing p T] (P Q : Pair T) (a : uniformTilt p T)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The Huber pair on the
Artin–Schreier untilt whose plus ring is the integral closure of the plus ring of `Q`. -/
@[expose] def untiltPair : Pair (Untilt P a) :=
  closurePair (Untilt P a) Q (Untilt.continuous_algebraMap_untilt P a)

/-- The structure map from the base to the Artin–Schreier untilt, as a morphism of pairs. -/
@[expose] def untiltHom : Pair.Hom Q (untiltPair P Q a) :=
  closureHom Q (Untilt.continuous_algebraMap_untilt P a)

theorem untiltHom_toRingHom : (untiltHom P Q a).toRingHom = algebraMap T (Untilt P a) := rfl

/-- The map of tilts given by the morphism of pairs is the tilt of the structure map. -/
theorem untiltHom_tilt (x : uniformTilt p T) :
    ((untiltHom P Q a).tilt (p := p)).toRingHom x = Untilt.tiltMap P a x := by
  refine uniformTilt.ext fun n ↦ ?_
  rw [Untilt.coeff_tiltMap, Pair.Hom.toRingHom_tilt, uniformTilt.coeff_map]
  rfl

/-- Paper: Sch1 Theorem 9.3. The Artin–Schreier equation for the chosen root. -/
theorem untilt_root_equation : Untilt.root P a ^ p - Untilt.root P a =
    ((untiltHom P Q a).tilt (p := p)).toRingHom a :=
  (Untilt.root_equation P a).trans (untiltHom_tilt P Q a a).symm

end Untilt

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
