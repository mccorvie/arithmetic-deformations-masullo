module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Point

/-!
# Restriction of the point to the two vertices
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

/-- The i-th inclusion of a vertex in the doubled base. -/
@[expose] def face (i : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const _ _ i

theorem point_rename (i : Fin 2) (p : MvPolynomial (C.Variables 0) (A ⧸ G.I)) :
    pointPolynomials C v (MvPolynomial.rename (Chart.substitute (𝟙 C) (face i)) p) =
      vertex v i ((P(0)).baseEval p) := by
  let ρ := Chart.substitute (𝟙 C) (face i)
  suffices h : (pointPolynomials C v).comp (MvPolynomial.rename ρ).toRingHom =
      (vertex v i).comp (P(0)).baseEval from RingHom.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [pointPolynomials, ADIV.AllOrders.Presentation.baseEval, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
    exact (vertex_constants v i x).symm
  · intro x
    simp only [pointPolynomials, ADIV.AllOrders.Presentation.baseEval, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
    rfl

/-- The envelope point restricted along either vertex is evaluation
followed by the corresponding graph of the derivation. -/
theorem envelopePoint_face (i : Fin 2) (x : baseEnvelope C 0) :
    (envelopePoint C v).toRingHom
        ((pdChange (baseSubstitution (𝟙 C) (face i))).toRingHom x) =
      vertex v i (envelopeResidue (P(0)).pdEnvelope (P(0)).baseEval le_rfl x) := by
  let j := vertex v i
  let q : DPMorphism (botDPRing R).dividedPowers (targetD).dividedPowers :=
    .mk' (bot_isDPMorphism (B := R) (T := targetD) j)
  let d := pdChange (baseSubstitution (𝟙 C) (face i))
  let r := residueHom (P(0)).pdEnvelope (P(0)).baseEval le_rfl
  have h : (envelopePoint C v).comp d = q.comp r := by
    apply envelope_hom_ext (T := targetD) (P(0)).pdEnvelope
    intro p
    change (envelopePoint C v).toRingHom
        ((pdChange (baseSubstitution (𝟙 C) (face i))).toRingHom
        ((P(0)).pdEnvelope.algebraMap.toRingHom p)) =
      vertex v i (envelopeResidue (P(0)).pdEnvelope (P(0)).baseEval le_rfl
        ((P(0)).pdEnvelope.algebraMap.toRingHom p))
    erw [pdChange_algebraMap _ _ (baseSubstitution_hom (𝟙 C) (face i)),
      envelopeResidue_algebraMap, ← point_rename C v i]
    exact envelopeLift_algebraMap (T := targetD) (P(1)).pdEnvelope _ (point_ideal C v) _
  exact congrArg (fun t ↦ DPMorphism.toRingHom t x) h

/-- Paper: Complete II.3.5.2.2, p. 190. Both first-order base squares,
on the maps of the given finite-level system. -/
theorem point_face (i : Fin 2) (x : truncation (baseEnvelope C 0) 2) :
    (point C v).toRingHom
        ((baseTruncationMap (𝟙 C) (face i) (le_refl 2)).toRingHom x) =
      vertex v i (truncReduction C 0 2 x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  erw [baseTruncationMap_mk, chartReduction_mk]
  exact envelopePoint_face C v i y

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
