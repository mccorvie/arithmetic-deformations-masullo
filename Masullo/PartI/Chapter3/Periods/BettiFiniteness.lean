module

public import Masullo.AppendixA.SingularComparison.FreeDeRhamCriterion
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import Masullo.PartI.Chapter3.Periods.BettiFiniteness_Imports

/-!
# Integral finiteness for the Betti group

Complete, Theorem I.3.5.3.2, p. 103. We work directly on the classical complex
point space and identify the integral cochain complexes by unbundling linear maps.
Properness gives compactness by the valuative criterion. Smoothness supplies
a Euclidean chart around each point, with dimension allowed to depend on the
point. The shrinking Mayer–Vietoris argument applies directly to these charts.
-/

noncomputable section

namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open scoped TauCeti.PointTopology

section Cochains

local notation "Zc" => ModuleCat.of ℤ ℤ

/-- In each degree, forget the bundling on the maps into the coefficient module. -/
private def singularCochainComplexIntIso (X : TopCat.{0}) :
    X.singularCochainComplex Zc ℤ Zc ≅ singularCochainComplexInt X := by
  let C := (TopCat.toSSet.obj X).chainComplex Zc
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (ModuleCat.homLinearEquiv (M := C.X i) (N := Zc) (S := ℤ)).toModuleIso) ?_
  intro i j hij
  obtain rfl : i + 1 = j := hij
  dsimp only [singularCochainComplexInt, CochainComplex.of]
  rw [CochainComplex.of_d]
  rfl

/-- Unbundling morphisms from integral singular chains identifies the two
cohomology modules, since both coboundaries act by precomposition. -/
public def singularCohomologyIntIso (X : TopCat.{0}) (n : ℕ) :
    singularCohomologyInt X n ≅ X.singularCohomology Zc ℤ Zc n :=
  HomologicalComplex.homologyMapIso (singularCochainComplexIntIso X).symm n

end Cochains

section Local

private lemma chart_ball {X : Type} [TopologicalSpace X] {x : X}
    {d : ℕ} (e : OpenPartialHomeomorph X (Fin d → ℂ)) (hx : x ∈ e.source)
    (W : Set X) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ ContractibleSpace U := by
  have he : e x ∈ e.target ∩ e.symm ⁻¹' W :=
    ⟨e.map_source hx, by simpa only [Set.mem_preimage, e.left_inv hx] using hxW⟩
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp (e.isOpen_inter_preimage_symm hW) _ he
  have hb := h.trans Set.inter_subset_left
  refine ⟨e.symm '' Metric.ball (e x) r, e.isOpen_image_symm_of_subset_target
    Metric.isOpen_ball hb, ⟨_, Metric.mem_ball_self hr, e.left_inv hx⟩, ?_, ?_⟩
  · exact Set.image_subset_iff.mpr (h.trans Set.inter_subset_right)
  · have := Metric.contractibleSpace_ball (x := e x) hr
    exact (e.symm.homeomorphOfImageSubsetSource hb rfl).symm.contractibleSpace

private lemma smooth_algebra {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [Smooth f]
    (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ f = Spec.algebraMap ℂ A) : Algebra.Smooth ℂ A := by
  have h : Smooth (Spec.algebraMap ℂ A) := hj ▸ inferInstanceAs (Smooth (j ≫ f))
  exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)

/-- Only the chart at the given point is needed, including when its dimension is zero. -/
private lemma scheme_basis {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [Smooth f]
    (W : Set (complexPointSpace f)) (hW : IsOpen W) (x : complexPointSpace f) (hx : x ∈ W) :
    ∃ U : Set (complexPointSpace f), IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ ContractibleSpace U := by
  obtain ⟨A, j, hj, hj', c, -, hjc, a, rfl⟩ := exists_complexPointChart f x
  have := smooth_algebra f A j hj
  obtain ⟨d, e, _, _, ha, -⟩ := Algebra.Smooth.exists_openPartialHomeomorph_points a
  exact chart_ball (e.lift_openEmbedding hjc) (Set.mem_image_of_mem _ ha) W hW hx

end Local

section Betti

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)

private lemma finite_complexPointSpace {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ))
    [Smooth f] [IsProper f] (n : ℕ) :
    Module.Finite ℤ (singularCohomologyInt (complexPointSpace f) n) := by
  have := compactSpace_complexPointSpace f
  have := t2Space_complexPointSpace f
  have := finite_singularCohomology_of_contractible_basis (scheme_basis f) n
  exact Module.Finite.equiv (singularCohomologyIntIso (complexPointSpace f) n).symm.toLinearEquiv

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. This finiteness input for the integral Betti group of a
smooth proper scheme over ℤ[1/N] asserts finite generation in each nonnegative
degree. This uses only the topology of its complex points. -/
public theorem bettiCoh_finite_int {N : ℕ+} {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (hp : IsProper g) (n : ℕ) :
    Module.Finite ℤ (bettiCoh g n) :=
  finite_complexPointSpace (Limits.pullback.snd g (Spec.map (CommRingCat.ofHom
    (bettiToComplex N)))) n

end Betti

end Masullo.ADI.Scholze
