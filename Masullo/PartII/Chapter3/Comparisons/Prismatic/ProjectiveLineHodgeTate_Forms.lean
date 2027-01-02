module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Acyclic
import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Tower
import StacksFrontier.AlgebraicGeometry.Thickenings.Affine

/-!
# Continuous forms are acyclic on affine charts

Complete, Theorem II.3.8.3.1, pp. 209–210. On an affine formal étale chart the relative forms at
every precision, and the continuous relative forms, have no higher cohomology.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.PrimeComparison.HodgeTateCup

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}

local notation "C" => P.obj.carrier ⧸ P.obj.prism.ideal

section Surjective

variable {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]

private theorem pullForms_surjective (φ : R →ₐ[k] T) (h : Function.Surjective φ) (j : ℕ) :
    Function.Surjective (pullForms φ j) := by
  let H := (pullForms φ j).toAddMonoidHom.range
  have hq : QuotientAddGroup.mk' H = 0 := forms_ext j fun t v => by
    obtain ⟨r, rfl⟩ := h t
    choose w hw using fun i => h (v i)
    rw [AddMonoidHom.zero_apply]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨r • exteriorPower.ιMulti R j (fun i => KaehlerDifferential.D k R (w i)), ?_⟩
    refine (pullForms_smul φ j r _).trans ?_
    rw [pullForms_apply]
    simp only [hw]
  intro x
  exact (QuotientAddGroup.eq_zero_iff x).mp (DFunLike.congr_fun hq x)

/-- Forms at precision `p^(n+1)` on an affine formal scheme lift to precision `p^(n+2)`. -/
theorem levelStep_surjective (X : PadicFormalTarget P) (h : ∀ n, IsAffine (X.level n)) (j n : ℕ) :
    Function.Surjective (levelStep X j n) := by
  have := h n
  have := h (n + 1)
  have := step_isClosedImmersion X n
  let g := levelBase X (n + 1)
  let g' := levelBase X n
  let ρ : schemeFunctions g →ₐ[C] schemeFunctions g' :=
    functionsPull (X.step n) (step_levelBase X n)
  have hρ : Function.Surjective ρ :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine (X.step n)).2
  have hs : specMap ρ ≫ (functionPoint g).map = (functionPoint g').map ≫ X.step n :=
    Scheme.isoSpec_inv_naturality (X.step n)
  intro t
  obtain ⟨x, hx⟩ := pullForms_surjective ρ hρ j (schemeFormsEval j (functionPoint g') t)
  obtain ⟨s, rfl⟩ := (schemeFormsEval j (functionPoint g)).surjective x
  refine ⟨s, (schemeFormsEval j (functionPoint g')).injective (Eq.trans ?_ hx)⟩
  exact (schemeFormsEval_apply (functionPoint g')
      (schemePull j (X.step n) (step_levelBase X n) s)).trans
    ((schemeForms_map s (x := functionPoint g)
      (y := (functionPoint g').push (X.step n) (step_levelBase X n)) ρ hs).symm.trans
        (congrArg (pullForms ρ j) (schemeFormsEval_apply (functionPoint g) s).symm))

end Surjective

variable (Y) in
/-- The relative forms at one precision have no higher cohomology on an affine chart. -/
theorem omegaLevel_acyclic (j n : ℕ) {V : FormalEt Y} (hV : V ∈ affineCharts Y) (q : ℕ) :
    IsZero (((sectionsAt (JEt Y) C V).rightDerived (q + 1)).obj (omegaLevel Y j n)) :=
  sectionsAt_isZero_of_cech C _ (fun _ _ hE m => omegaLevel_cech hE j n (m + 1) m.succ_pos) hV q

variable (Y) in
/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The continuous relative forms have no higher
cohomology on an affine chart. -/
theorem omegaHat_acyclic (j : ℕ) {V : FormalEt Y} (hV : V ∈ affineCharts Y) (q : ℕ) :
    IsZero (((sectionsAt (JEt Y) C V).rightDerived (q + 1)).obj (omegaHat Y j)) := by
  refine sectionsAt_isZero_of_cech C _ (fun V E hE m => ?_) hV q
  let := fun q i => formalEt_hasProduct E q i
  let W := forget₂ (ModuleCat.{u + 1} C) AddCommGrpCat.{u + 1}
  refine CechTower.isZero_cech_limit E
    (Q := fun n => (omegaLevel Y j n).obj ⋙ W)
    (fun n => Functor.whiskerRight (omegaReduce Y j n).hom W)
    (fun n => Functor.whiskerRight (omegaStep Y j n).hom W) hE.sieve_mem ?_ ?_ ?_ ?_ ?_ ?_ ?_ m
  · intro n
    exact (Functor.whiskerRight_comp _ _ W).symm.trans
      (congrArg (fun f : omegaHat Y j ⟶ omegaLevel Y j n => Functor.whiskerRight f.hom W)
        (omegaReduce_step Y j n))
  · exact fun V x y h => Subtype.ext (funext h)
  · exact fun V s h => ⟨⟨s, h⟩, fun _ => rfl⟩
  · exact fun n => ((sheafCompose (JEt Y) W).obj (omegaLevel Y j n)).property
  · exact fun n => levelStep_surjective _ hE.target j n
  · exact fun n m k => levelStep_surjective _ (hE.product_mem m k) j n
  · exact fun n m => omegaLevel_cech hE j n (m + 1) m.succ_pos

end Masullo.ADIV.PrimeComparison.LineCohomology
