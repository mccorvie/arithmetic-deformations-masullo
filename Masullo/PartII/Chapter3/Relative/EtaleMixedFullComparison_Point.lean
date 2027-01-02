module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Dual

/-!
# The double diagonal evaluated in the dual numbers
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory AlgebraicGeometry Crystalline DividedPowers
open Masullo.PartII.Chapter2 (Chart)
open SpecialDiagonal SmoothLift
open scoped Simplicial Pointwise

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth g] (C : Chart g)
  (v : Derivation (A ⧸ G.I) (baseChartRing C) (baseChartRing C))

local notation "R" => baseChartRing C
local notation "targetD" => dualTarget R
local notation "P(" a ")" => basePresentation C a

/-- The two copies of each generator are evaluated at the two vertices. -/
@[expose] def pointPolynomials : MvPolynomial (C.Variables 1) (A ⧸ G.I) →+* DualNumber R :=
  MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom R R).comp (algebraMap (A ⧸ G.I) R))
    (fun i : C.Variables 1 ↦ vertex v i.1 i.2.val)

theorem point_ideal : (P(1)).baseKernel ≤ (targetD).ideal.comap (pointPolynomials C v) := by
  let e := (TrivSqZeroExt.fstHom R R R).toRingHom
  have h : e.comp (pointPolynomials C v) = (P(1)).baseEval := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [pointPolynomials, ADIV.AllOrders.Presentation.baseEval,
        RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      rfl
    · intro i
      simp only [pointPolynomials, ADIV.AllOrders.Presentation.baseEval,
        RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      rfl
  intro x hx
  exact RingHom.mem_ker.mpr ((RingHom.congr_fun h x).trans (RingHom.mem_ker.mp hx))

/-- The map of divided power rings on the envelope before truncation. -/
@[expose] def envelopePoint :
    DPMorphism (baseEnvelope C 1).dividedPowers (targetD).dividedPowers :=
  envelopeLift (T := targetD) (P(1)).pdEnvelope (pointPolynomials C v) (point_ideal C v)

theorem envelopePoint_order :
    order (baseEnvelope C 1) 2 ≤ RingHom.ker (envelopePoint C v).toRingHom := by
  have h := order_map_le (D := baseEnvelope C 1) (L := targetD) (envelopePoint C v) 2
  rw [dual_order] at h
  exact Ideal.map_le_iff_le_comap.mp h

/-- Paper: Complete II.3.5.2.2, p. 190. The first-order point on D₂
of the doubled base chart. -/
@[expose] def point :
    DPMorphism (truncation (baseEnvelope C 1) 2).dividedPowers (targetD).dividedPowers :=
  quotientLift (T := targetD) (order_isSubDPIdeal (baseEnvelope C 1) 2)
    (envelopePoint C v) (envelopePoint_order C v)

theorem point_polynomial (p : MvPolynomial (C.Variables 1) (A ⧸ G.I)) :
    (point C v).toRingHom (Ideal.Quotient.mk (order (baseEnvelope C 1) 2)
      ((P(1)).pdEnvelope.algebraMap.toRingHom p)) = pointPolynomials C v p :=
  envelopeLift_algebraMap (T := targetD) (P(1)).pdEnvelope _ (point_ideal C v) p

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
