module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofParameters
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofEuclidean
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import Masullo.PartI.Chapter3.Periods.BettiFiniteness_Compact

/-!
# A common Hausdorff region above a base chart

The whole base need not be separated. Take an affine open through
the chosen point. The inverse image under a separated morphism is a
separated complex scheme.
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

variable {D B : Scheme.{0}} (p : D ⟶ B) (t : B ⟶ pt)

/-- A base chart built from an étale map to affine space. -/
theorem base_params [Smooth t] (y : C(t)) :
    ∃ (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ B) (a : P(A)) (d : ℕ)
      (g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A), IsOpenImmersion j ∧
        j ≫ t = aS(A) ∧ sp(a) ≫ j = y.val ∧ g.toRingHom.Etale := by
  obtain ⟨R,k,hk,hko,l,hl,_,x,hx⟩ := exists_complexPointChart t y
  have h₁ : Smooth (aS(R)) := hk ▸ inferInstanceAs (Smooth (k ≫ t))
  let u : ℂ →ₐ[ℂ] R := Algebra.ofId ℂ R
  have hu : u.toRingHom.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h₁
  obtain ⟨A,i,a,d,g,hi,he,hg,-⟩ := refine_params u hu x
  refine ⟨A,sp(i) ≫ k,a,d,g,inferInstance,?_,?_,hg⟩
  · rw [Category.assoc,hk]
    exact Spec.map_algHom_comp_map_algebraMap i
  · rw [← Category.assoc,← spec_comp,he,← hl,hx]

private theorem over_separated {S : Scheme.{0}} (j : S ⟶ B) [IsOpenImmersion j]
    [IsSeparated (j ≫ t)] [IsSeparated p] :
    T2Space (pointMap p (t := t) rfl ⁻¹' Set.range (pointMap j (t := t) rfl)) := by
  let k := pullback.fst p j
  let a := pullback.snd p j
  have e : k ≫ p ≫ t = a ≫ j ≫ t := pullback.condition_assoc t
  have := t2Space_complexPointSpace (a ≫ j ≫ t)
  let g := pointMap k e
  have hi : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    exact (cancel_mono k).mp ((pointMap_apply k e x).symm.trans
      ((congrArg Subtype.val h).trans (pointMap_apply k e y)))
  have hg := ((isLocalHomeomorph_pointMap k e).isOpenEmbedding_of_injective hi).isEmbedding
  have h : pointMap p (t := t) rfl ⁻¹' Set.range (pointMap j (t := t) rfl) ⊆ Set.range g := by
    rintro z ⟨w,hw⟩
    have hq : z.val ≫ p = w.val ≫ j :=
      (pointMap_apply p rfl z).symm.trans
        ((congrArg Subtype.val hw.symm).trans (pointMap_apply j rfl w))
    have hz : pullback.lift _ _ hq ≫ a ≫ j ≫ t = 𝟙 pt := by
      rw [pullback.lift_snd_assoc]
      exact w.property
    exact ⟨⟨_,hz⟩,Subtype.ext ((pointMap_apply _ _ _).trans (pullback.lift_fst _ _ _))⟩
  have := hg.toHomeomorph.symm.isEmbedding.t2Space
  exact (IsEmbedding.inclusion h).t2Space

/-- Above an affine chart in the base the classical total space is
Hausdorff for a separated morphism. -/
theorem separated_region [IsSeparated p] (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ B)
    [IsOpenImmersion j] (hj : j ≫ t = aS(A)) (W : Set C(t))
    (hw : ∀ y ∈ W, ∃ a : P(A), sp(a) ≫ j = y.val) :
    T2Space (pointMap p (t := t) rfl ⁻¹' W) := by
  have : IsSeparated (j ≫ t) := by rw [hj]; infer_instance
  have := over_separated p t j
  have h : W ⊆ Set.range (pointMap j (t := t) rfl) := by
    intro y hy
    obtain ⟨a,ha⟩ := hw y hy
    apply pointMap_lift j rfl
    rw [← ha]
    exact ⟨_,rfl⟩
  exact (IsEmbedding.inclusion (Set.preimage_mono (f := pointMap p (t := t) rfl) h)).t2Space

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
