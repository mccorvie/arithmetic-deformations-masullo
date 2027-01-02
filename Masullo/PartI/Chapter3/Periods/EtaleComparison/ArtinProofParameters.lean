module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofAffine
public import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import Masullo.PartI.Chapter3.Periods.BettiFiniteness_Compact

/-!
# Relative étale coordinates with a prescribed affine base chart

First pass to the inverse image of that affine chart. Then take a
principal open through the specified complex point and use standard
smoothness to obtain étale coordinates over the fixed base algebra.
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

section
variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
  [Algebra ℂ A] [Algebra ℂ R] [Algebra ℂ S]

private theorem standard_params (u : A →ₐ[ℂ] R) (h : u.toRingHom.IsStandardSmooth) :
    ∃ (n : ℕ) (g : MvPolynomial (Fin n) A →ₐ[ℂ] R), g.toRingHom.Etale ∧
      ∀ a, g (MvPolynomial.C a) = u a := by
  obtain ⟨n,g,hc,hg⟩ := h.exists_etale_mvPolynomial
  have he (a : A) : g (MvPolynomial.C a) = u a := DFunLike.congr_fun hc a
  refine ⟨n,{toRingHom := g, commutes' := ?_},hg,he⟩
  intro z
  rw [IsScalarTower.algebraMap_apply ℂ A (MvPolynomial (Fin n) A)]
  exact (he _).trans (u.commutes z)

theorem refine_params (u : A →ₐ[ℂ] R) (h : u.toRingHom.Smooth) (x : P(R)) :
    ∃ (B : CommAlgCat.{0} ℂ) (j : R →ₐ[ℂ] B) (z : P(B)) (n : ℕ)
      (g : MvPolynomial (Fin n) A →ₐ[ℂ] B), IsOpenImmersion (sp(j)) ∧ z.comp j = x ∧
      g.toRingHom.Etale ∧ ∀ a, g (MvPolynomial.C a) = j (u a) := by
  obtain ⟨s,hs,hh⟩ := h.locally_isStandardSmooth
  obtain ⟨f,hf,hx⟩ : ∃ f ∈ s, x f ≠ 0 := by
    by_contra! hn
    have hle : Ideal.span s ≤ RingHom.ker x := Ideal.span_le.mpr hn
    have h1 : (1 : R) ∈ RingHom.ker x := hle (hs ▸ Submodule.mem_top)
    simp at h1
  let j := IsScalarTower.toAlgHom ℂ R (Localization.Away f)
  let z : P(Localization.Away f) := IsLocalization.Away.liftAlgHom f (isUnit_iff_ne_zero.mpr hx)
  have hj : IsOpenImmersion (sp(j)) := IsOpenImmersion.of_isLocalization (S := Localization.Away f) f
  obtain ⟨n,g,hg,he⟩ := standard_params (j.comp u) (hh f hf)
  refine ⟨CommAlgCat.of ℂ (Localization.Away f),j,z,n,g,hj,?_,hg,he⟩
  exact AlgHom.ext fun a => IsLocalization.Away.lift_eq (S := Localization.Away f) (g := x.toRingHom) f (isUnit_iff_ne_zero.mpr hx) a

end

section
variable {X Y : Scheme.{0}} (p : X ⟶ Y) (t : Y ⟶ pt)
  (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j]

/-- A chart of the total space lying over the chosen base chart and
passing through the chosen complex point. -/
theorem relative_params [Smooth p] (hj : j ≫ t = aS(A)) (x : C(p ≫ t)) (a : P(A))
    (ha : x.val ≫ p = sp(a) ≫ j) :
    ∃ (B : CommAlgCat.{0} ℂ) (k : Spec (.of B) ⟶ X) (u : A →ₐ[ℂ] B)
      (z : P(B)) (n : ℕ) (g : MvPolynomial (Fin n) A →ₐ[ℂ] B),
      IsOpenImmersion k ∧ k ≫ p ≫ t = aS(B) ∧ k ≫ p = sp(u) ≫ j ∧
      sp(z) ≫ k = x.val ∧ g.toRingHom.Etale ∧ ∀ v, g (MvPolynomial.C v) = u v := by
  let q := pullback.snd p j
  let r := pullback.fst p j
  let w : C(q ≫ aS(A)) := ⟨pullback.lift _ _ ha, by
    rw [pullback.lift_snd_assoc,← hj,← Category.assoc,← ha,Category.assoc]; exact x.property⟩
  obtain ⟨R,b,hb,hbo,i,hi,_,v,hv⟩ := exists_complexPointChart _ w
  let u := (Spec.homEquivAlgHom ⟨b ≫ q,(Category.assoc b q _).trans hb⟩ : A →ₐ[ℂ] R)
  have he : sp(u) = b ≫ q := Spec.map_preimage _
  have hu : Smooth (sp(u)) := he.symm ▸ inferInstanceAs (Smooth (b ≫ q))
  obtain ⟨B,l,z,n,g,hl,hz,hg,hv₁⟩ := refine_params u
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hu) v
  have eq : (sp(l) ≫ b ≫ r) ≫ p = sp(l.comp u) ≫ j := by
    rw [spec_comp,he,Category.assoc,Category.assoc,Category.assoc,Category.assoc]
    exact congrArg (fun f => sp(l) ≫ b ≫ f) pullback.condition
  refine ⟨B,sp(l) ≫ b ≫ r,l.comp u,z,n,g,inferInstance,?_,eq,?_,hg,hv₁⟩
  · rw [← Category.assoc,eq,Category.assoc,hj]
    exact Spec.map_algHom_comp_map_algebraMap (l.comp u)
  · have h : sp(v) ≫ b = w.val := (hi v).symm.trans (congrArg Subtype.val hv)
    rw [← Category.assoc,← spec_comp,hz,← Category.assoc,h]
    exact pullback.lift_fst _ _ _

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
