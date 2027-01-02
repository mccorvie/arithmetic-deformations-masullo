module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Points
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Affine evaluation and the classical point functor

On an affine scheme the point topology is the topology of pointwise
convergence of algebra homomorphisms. In particular an étale ring map
induces a local homeomorphism on these spaces.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits AlgebraicGeometry Topology Filter
open Masullo.ADI.Scholze Masullo.Complete.EtaleToClassicalSite
open scoped TauCeti.PointTopology
local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "C(" s ")" => complexPointSpace s
local notation "sp(" x ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom x))
local notation "P(" A ")" => (A →ₐ[ℂ] ℂ)
local notation "aS(" A ")" => Spec.algebraMap ℂ A

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
  [Algebra ℂ A] [Algebra ℂ R] [Algebra ℂ S]

theorem spec_comp (g : A →ₐ[ℂ] R) (x : R →ₐ[ℂ] S) : sp(x.comp g) = sp(x) ≫ sp(g) := by
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, CommRingCat.ofHom_comp, Spec.map_comp]

theorem spec_inj {x y : A →ₐ[ℂ] R} (e : sp(x) = sp(y)) : x = y :=
  AlgHom.ext fun a => congrArg (fun u => u.hom a) (Spec.map_injective e)

private theorem base_self : aS(ℂ) = 𝟙 pt := Spec.map_eq_id.mpr (by ext; rfl)

/-- The homeomorphism sends an algebra map to its spectrum. -/
theorem affine_homeo (A : Type) [CommRing A] [Algebra ℂ A] :
    ∃ e : P(A) ≃ₜ C(aS(A)), ∀ x, (e x).val = sp(x) := by
  let g := fun x : P(A) => (⟨sp(x), (Spec.map_algHom_comp_map_algebraMap x).trans
    base_self⟩ : C(aS(A)))
  let h := fun y : C(aS(A)) => (Spec.homEquivAlgHom ⟨y.val, y.property.trans base_self.symm⟩ : P(A))
  refine ⟨⟨⟨g,h,fun x => Spec.homEquivAlgHom.apply_symm_apply x,
    fun y => Subtype.ext (Spec.map_preimage y.val)⟩,?_,?_⟩,fun _ => rfl⟩
  · let α := CommRingCat.ofHom (algebraMap ℂ A)
    let := TopologicalSpace.induced (affineComplexEval α) Pi.topologicalSpace
    let k : ComplexPointSet (Spec.map α) → C(aS(A)) := fun x =>
      ⟨x.val ≫ 𝟙 _, by rw [Category.comp_id]; exact x.property⟩
    have hk : Continuous k := continuous_iff_coinduced_le.mpr
      (le_iSup_of_le (.of A) (le_iSup_of_le α (le_iSup_of_le (𝟙 _)
        (le_iSup_of_le (Category.id_comp _) (le_iSup_of_le (inferInstance : IsOpenImmersion (𝟙 _))
          le_rfl)))))
    let b : P(A) → ComplexPointSet (Spec.map α) := g
    have hb : Continuous b := by
      apply continuous_induced_rng.mpr
      refine TauCeti.PointTopology.isEmbedding_coeFn.continuous.congr fun x => ?_
      funext a
      change x a = (Spec.preimage (sp(x))).hom a
      rw [Spec.preimage_map]
      rfl
    exact (hk.comp hb).congr (fun x => Subtype.ext (Category.comp_id _))
  · apply TauCeti.PointTopology.isEmbedding_coeFn.isInducing.continuous_iff.mpr
    refine continuous_iSup_dom.mpr fun R => continuous_iSup_dom.mpr fun α =>
      continuous_iSup_dom.mpr fun j => continuous_iSup_dom.mpr fun hj =>
      continuous_iSup_dom.mpr fun ho => continuous_coinduced_dom.mpr ?_
    let := TopologicalSpace.induced (affineComplexEval α) Pi.topologicalSpace
    refine continuous_pi fun a => ((continuous_apply ((Spec.preimage j).hom a)).comp
      (continuous_induced_dom (f := affineComplexEval α))).congr fun x => ?_
    change (Spec.preimage x.val).hom ((Spec.preimage j).hom a) =
      (Spec.preimage (x.val ≫ j)).hom a
    rw [Spec.preimage_comp]
    rfl

theorem affine_etale (g : A →ₐ[ℂ] R) (hg : g.toRingHom.Etale) :
    IsLocalHomeomorph (fun x : P(R) => x.comp g) := by
  obtain ⟨i,hi⟩ := affine_homeo A
  obtain ⟨j,hj⟩ := affine_homeo R
  have : Etale (sp(g)) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hg
  let m := pointMap (sp(g)) (Spec.map_algHom_comp_map_algebraMap g)
  have e : (fun x : P(R) => x.comp g) = i.symm ∘ m ∘ j := by
    funext x
    apply i.injective
    rw [Function.comp_apply,i.apply_symm_apply]
    apply Subtype.ext
    unfold m
    erw [Function.comp_apply,pointMap_apply,hj,hi,spec_comp]
  rw [e]
  exact i.symm.isLocalHomeomorph.comp ((isLocalHomeomorph_pointMap _ _).comp j.isLocalHomeomorph)

/-- The complex points of a prescribed affine open chart. -/
theorem affine_chart {X : Scheme.{0}} (t : X ⟶ pt) (j : Spec (.of A) ⟶ X)
    [IsOpenImmersion j] (hj : j ≫ t = aS(A)) :
    ∃ i : P(A) → C(t), IsOpenEmbedding i ∧ ∀ z, (i z).val = sp(z) ≫ j := by
  obtain ⟨e,he⟩ := affine_homeo A
  have hi : Function.Injective (pointMap j hj) := by
    intro x y h
    apply Subtype.ext
    exact (cancel_mono j).mp ((pointMap_apply j hj x).symm.trans
      ((congrArg Subtype.val h).trans (pointMap_apply j hj y)))
  exact ⟨pointMap j hj ∘ e,
    ((isLocalHomeomorph_pointMap j hj).isOpenEmbedding_of_injective hi).comp e.isOpenEmbedding,
    fun z => (pointMap_apply j hj _).trans (congrArg (· ≫ j) (he z))⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
