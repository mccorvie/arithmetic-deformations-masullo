module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofParameters
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofTransitions
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofEuclidean
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# A compatible atlas along a complex fibre

Each chart is made over the same affine open in the base. Its inverse
has analytic point evaluations and its vertical coordinates are regular
functions, as required for the transition calculation.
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
local notation "V(" d ")" => (Fin d → ℂ)

variable {X Y : Scheme.{0}} (p : X ⟶ Y) (t : Y ⟶ pt) (A : CommAlgCat.{0} ℂ)
  (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j]
  (l : P(A) → C(t))
local notation "π" => pointMap p (t := t) rfl

/-- A relative chart with a prescribed chart in the base. -/
theorem relative_atlas (hl : IsOpenEmbedding l) {d : ℕ} (b : OpenPartialHomeomorph P(A) V(d))
    [Smooth p] (hj : j ≫ t = aS(A)) (el : ∀ z, (l z).val = sp(z) ≫ j)
    (hb : ∀ w ∈ b.target, ∀ a, AnalyticAt ℂ (fun z => b.symm z a) w)
    (a : P(A)) (ha : a ∈ b.source) (x : C(p ≫ t)) (hx : (π) x = l a) :
    ∃ (n : ℕ) (c : OpenPartialHomeomorph C(p ≫ t) (V(d) × V(n))),
      x ∈ c.source ∧ Adapted (π) (b.lift_openEmbedding hl) c ∧ RegularChart (p ≫ t) c := by
  have eq : x.val ≫ p = sp(a) ≫ j :=
    (pointMap_apply p rfl x).symm.trans ((congrArg Subtype.val hx).trans (el a))
  obtain ⟨R,k,u,z,n,g,hko,hk,hu,hz,hg,he⟩ := relative_params p t A j hj x a eq
  have hza : z.comp u = a := by
    apply spec_inj
    apply (cancel_mono j).mp
    rw [spec_comp,Category.assoc,← hu,← Category.assoc,hz,eq]
  obtain ⟨e,hez,hes,he₁,he₂,hev⟩ := relative_coordinates g hg u he b hb z (hza.symm ▸ ha)
  obtain ⟨i,hi,ei⟩ := affine_chart (p ≫ t) k hk
  let c := e.lift_openEmbedding hi
  have hix : i z = x := Subtype.ext ((ei z).trans hz)
  refine ⟨n,c,⟨z,hez,hix⟩,?_,R,k,hko,hk,e.symm,fun j => g (MvPolynomial.X j),?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    have hvp : (π) (i v) = l (v.comp u) := by
      apply Subtype.ext
      rw [pointMap_apply,ei,el,spec_comp,Category.assoc,hu,Category.assoc]
    rw [hvp]
    refine ⟨⟨_,hes _ hv,rfl⟩,?_⟩
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply,he₁]
  · intro w hw
    refine ⟨ei _,fun j => ?_,hev w hw⟩
    exact (congrArg (fun u => u.2 j) (e.right_inv hw).symm).trans (he₂ _ j)

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
