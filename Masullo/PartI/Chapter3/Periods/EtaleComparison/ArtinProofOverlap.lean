module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofAffine
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofAnalyticLift
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import Masullo.PartI.Chapter3.Periods.BettiFiniteness_Compact

/-!
# Analytic families on overlaps of affine open charts

Choose a common affine chart on the fibre product at the given point.
The transition to it is an étale inverse branch, and the transition
out is evaluation of regular functions.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem branch {A R : Type} [CommRing A] [CommRing R] [Algebra ℂ A] [Algebra ℂ R]
    (u : A →ₐ[ℂ] R) [hu₀ : Etale (sp(u))] (x : E) (f : E → P(A)) (z : P(R))
    (hz : z.comp u = f x) (h : ∀ a, AnalyticAt ℂ (fun w => f w a) x) :
    ∃ g : E → P(R), (∀ᶠ w in 𝓝 x, (g w).comp u = f w) ∧
      ∀ a, AnalyticAt ℂ (fun w => g w a) x := by
  have hu : u.toRingHom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    hu₀
  obtain ⟨e,he,heq⟩ := affine_etale u hu z
  have hx : f x ∈ e.target := by rw [← hz,show z.comp u = e z from congrFun heq _]; exact e.map_source he
  have hf : ContinuousAt f x :=
    TauCeti.PointTopology.isEmbedding_coeFn.isInducing.continuousAt_iff.mpr
      (continuousAt_pi.mpr fun a => (h a).continuousAt)
  let g := e.symm ∘ f
  have hg : ContinuousAt g x := (e.continuousAt_symm hx).comp hf
  have hr : ∀ᶠ w in 𝓝 x, (g w).comp u = f w := by
    filter_upwards [hf (e.open_target.mem_nhds hx)] with w hw
    exact (congrFun heq _).trans (e.right_inv hw)
  refine ⟨g,hr,fun a => analytic_etale _ hu (fun w => (g w).toRingHom) x ?_ ?_ a⟩
  · intro b
    exact (h b).congr (hr.mono fun w hw => (DFunLike.congr_fun hw b).symm)
  · exact fun b => (TauCeti.PointTopology.continuous_eval b).continuousAt.comp hg

/-- Analytic dependence in one affine chart implies the same in any
other affine chart containing the central point. -/
theorem analytic_overlap {X : Scheme.{0}} (t : X ⟶ pt)
    {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (j : Spec (.of A) ⟶ X) (k : Spec (.of B) ⟶ X) [IsOpenImmersion j] [IsOpenImmersion k]
    (hj : j ≫ t = aS(A)) (hk : k ≫ t = aS(B))
    (x : E) (f : E → P(A)) (z : P(B)) (hz : sp(f x) ≫ j = sp(z) ≫ k)
    (h : ∀ a, AnalyticAt ℂ (fun w => f w a) x) :
    ∃ g : E → P(B), (∀ᶠ w in 𝓝 x, sp(g w) ≫ k = sp(f w) ≫ j) ∧
      ∀ a, AnalyticAt ℂ (fun w => g w a) x := by
  let l := pullback.fst j k
  let r := pullback.snd j k
  let q : C(l ≫ aS(A)) := ⟨pullback.lift _ _ hz, by
    rw [pullback.lift_fst_assoc]
    exact (Spec.map_algHom_comp_map_algebraMap (f x)).trans (show aS(ℂ) = 𝟙 pt from Spec.map_eq_id.mpr (by ext; rfl))⟩
  obtain ⟨R,b,hb,hbo,i,hi,_,v,hv⟩ := exists_complexPointChart _ q
  have h₁ : (b ≫ l) ≫ aS(A) = aS(R) := (Category.assoc ..).trans hb
  have h₂ : (b ≫ r) ≫ aS(B) = aS(R) := by
    rw [← hk,← Category.assoc,Category.assoc b r k,show r ≫ k = l ≫ j from pullback.condition.symm,← Category.assoc,
      Category.assoc,hj,h₁]
  let u := (Spec.homEquivAlgHom ⟨b ≫ l,h₁⟩ : A →ₐ[ℂ] R)
  let w := (Spec.homEquivAlgHom ⟨b ≫ r,h₂⟩ : B →ₐ[ℂ] R)
  have eu : sp(u) = b ≫ l := Spec.map_preimage _
  have ew : sp(w) = b ≫ r := Spec.map_preimage _
  have : Etale (sp(u)) := eu.symm ▸ inferInstanceAs (Etale (b ≫ l))
  have ev : sp(v) ≫ b = q.val := (hi v).symm.trans (congrArg Subtype.val hv)
  have hx : v.comp u = f x := by
    apply spec_inj
    rw [spec_comp,eu,← Category.assoc,ev]
    exact pullback.lift_fst _ _ _
  obtain ⟨g,hg,ha⟩ := branch u x f v hx h
  refine ⟨fun a => (g a).comp w,?_,fun a => ha (w a)⟩
  filter_upwards [hg] with a he
  rw [← he,spec_comp,spec_comp,ew,eu,Category.assoc,Category.assoc,Category.assoc,Category.assoc]
  exact congrArg (fun m => sp(g a) ≫ b ≫ m) pullback.condition.symm

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
