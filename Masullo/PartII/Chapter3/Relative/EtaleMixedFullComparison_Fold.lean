module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Infinitesimal

/-!
# Reduction of the dual point at zero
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

open PerfectTower CoefficientIdentification
variable {X : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
  (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

local notation "R" => baseChartRing C
local notation "targetD" => dualTarget R
local notation "P(" a ")" => basePresentation C a

/-- Reduction of the dual numbers. -/
@[expose] def constantPart : DualNumber R →+* R :=
  (TrivSqZeroExt.fstHom R R R).toRingHom

theorem constant_vertex (i : Fin 2) :
    (constantPart C).comp (vertex v i) = RingHom.id R := RingHom.ext (vertex_fst v i)

theorem constant_point (x : truncation (baseEnvelope C 1) 2) :
    constantPart C ((point C v).toRingHom x) = truncReduction C 1 2 x := by
  let j : DPMorphism (targetD).dividedPowers (botDPRing R).dividedPowers :=
    { toRingHom := constantPart C
      ideal_comp := Ideal.map_le_iff_le_comap.mpr fun _ h ↦ h
      dpow_comp := by
        intro n y hy
        have e : constantPart C y = 0 := hy
        rcases n with _ | n
        · have h : constantPart C y ∈ (botDPRing R).ideal := e
          erw [(targetD).dividedPowers.dpow_zero hy, (botDPRing R).dividedPowers.dpow_zero h]
          exact (constantPart C).map_one.symm
        · have hm := (targetD).dividedPowers.dpow_mem (Nat.succ_ne_zero n) hy
          erw [e, (botDPRing R).dividedPowers.dpow_eval_zero (Nat.succ_ne_zero n)]
          exact (show constantPart C ((targetD).dividedPowers.dpow (n+1) y) = 0 from hm).symm }
  let r := residueHom (P(1)).pdEnvelope (P(1)).baseEval le_rfl
  have e : (constantPart C).comp (pointPolynomials C v) = (P(1)).baseEval := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [pointPolynomials, ADIV.AllOrders.Presentation.baseEval,
        RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      rfl
    · intro i
      simp only [pointPolynomials, ADIV.AllOrders.Presentation.baseEval,
        RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      rfl
  have h : j.comp (envelopePoint C v) = r := by
    apply envelope_hom_ext (T := botDPRing R) (P(1)).pdEnvelope
    intro p
    exact (congrArg (constantPart C) (point_polynomial C v p)).trans
      ((RingHom.congr_fun e p).trans (residueHom_algebraMap (P(1)).pdEnvelope _ le_rfl p).symm)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  erw [chartReduction_mk]
  exact congrArg (fun t ↦ DPMorphism.toRingHom t y) h

/-- The double diagonal folds to the original chart at ε = 0. -/
@[expose] def foldFace : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0

theorem constant_square :
    (constantPart C).comp (completedPoint C v f N k) =
      (towerAugmentation N k C ⦋0⦌).comp (completedBaseMap N k (𝟙 C) foldFace) := by
  apply RingHom.ext
  intro x
  have h := ConcreteCategory.congr_hom
    (ringProjection_map f C ⦋1⦌ (show (1 : ℕ+) ≤ 2 by decide))
    (completedReduction N k f C ⦋1⦌ x)
  have hr (y : levelRing C ⦋1⦌ 2) :
      truncReduction C 1 2 y =
        firstResidue C ⦋1⦌ ((levelMap C ⦋1⦌ (show (1 : ℕ+) ≤ 2 by decide)).hom y) := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    erw [chartReduction_mk, PerfectTower.levelMap_mk]
    rfl
  exact (constant_point C v _).trans ((hr _).trans ((congrArg (firstResidue C ⦋1⦌) h).trans
    ((RingHom.congr_fun (residue_square N k f C ⦋1⦌) x).trans
      (RingHom.congr_fun (towerAugmentation_map N k (𝟙 C) foldFace) x))))

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
