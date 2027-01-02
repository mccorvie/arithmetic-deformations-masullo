module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofConnected
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSmoothLine
import Masullo.PartI.Chapter3.Periods.BettiFiniteness_Compact
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension

/-!
# Connectedness of the complex fibres in an elementary fibration

Affine charts have the evaluation topology. Any two such nonempty
charts in an integral scheme have a common complex point. For the open
curve in a compactification, nonemptiness follows from the different
relative dimensions of the boundary and the compactification.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits AlgebraicGeometry Topology
open Masullo.ADI.Scholze EtaleToClassicalSite
open scoped TauCeti.PointTopology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "C(" s ")" => complexPointSpace s
local notation "sp(" x ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom x))

section
variable {U S : Scheme.{0}} (p : S ⟶ pt) [SmoothOfRelativeDimension 1 p]

private theorem smooth_open (j : U ⟶ S) [IsOpenImmersion j] :
    SmoothOfRelativeDimension 1 (j ≫ p) :=
  inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j ≫ p))

private theorem affine_space (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ S)
    [IsOpenImmersion j] (e : j ≫ p = Spec.algebraMap ℂ A) [IsIntegral S]
    [Nonempty (Spec (.of A))] : PreconnectedSpace (A →ₐ[ℂ] ℂ) := by
  have : IsDomain A := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion j)
  have hd := smooth_open p j
  rw [e] at hd
  have : Smooth (Spec.algebraMap ℂ A) := SmoothOfRelativeDimension.smooth 1 _
  have : Algebra.Smooth ℂ A := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp this)
  exact smooth_line ((HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mp hd)

private theorem chart_point (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ S)
    (e : j ≫ p = Spec.algebraMap ℂ A) (q : pt ⟶ Spec (.of A))
    (hq : q ≫ j ≫ p = 𝟙 pt) : ∃ x : A →ₐ[ℂ] ℂ, sp(x) = q := by
  have hi : Spec.algebraMap ℂ ℂ = 𝟙 pt := Spec.map_eq_id.mpr (by ext a; rfl)
  rw [e, ← hi] at hq
  exact ⟨Spec.homEquivAlgHom ⟨q, hq⟩, congrArg Subtype.val
    (Spec.homEquivAlgHom.symm_apply_apply ⟨q, hq⟩)⟩

private theorem meet_charts [IsIntegral S] (A B : CommAlgCat.{0} ℂ)
    (i : Spec (.of A) ⟶ S) (j : Spec (.of B) ⟶ S)
    (hi : i ≫ p = Spec.algebraMap ℂ A) (hj : j ≫ p = Spec.algebraMap ℂ B)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (x : A →ₐ[ℂ] ℂ) (y : B →ₐ[ℂ] ℂ) :
    ∃ (a : A →ₐ[ℂ] ℂ) (b : B →ₐ[ℂ] ℂ), sp(a) ≫ i = sp(b) ≫ j := by
  have hx : Nonempty (Spec (.of A)) := ⟨sp(x) default⟩
  have hy : Nonempty (Spec (.of B)) := ⟨sp(y) default⟩
  obtain ⟨_, ⟨u, hu⟩, ⟨v, hv⟩⟩ := nonempty_preirreducible_inter
    i.isOpenEmbedding.isOpen_range j.isOpenEmbedding.isOpen_range
    (Set.range_nonempty i) (Set.range_nonempty j)
  obtain ⟨w, -, -⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback i j)
    u v (hu.trans hv.symm)
  have : Nonempty (pullback i j : Scheme.{0}) := ⟨w⟩
  have := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨z⟩ := nonempty_complexPointSpace (pullback.fst i j ≫ i ≫ p)
  let k := z.val
  have h : (k ≫ pullback.fst i j) ≫ i ≫ p = 𝟙 pt := by
    rw [Category.assoc]
    exact z.property
  obtain ⟨a, ha⟩ := chart_point p A i hi _ h
  rw [Category.assoc, pullback.condition_assoc, ← Category.assoc] at h
  obtain ⟨b, hb⟩ := chart_point p B j hj _ h
  exact ⟨a, b, by rw [ha, hb, Category.assoc, Category.assoc, pullback.condition]⟩

/-- An integral smooth complex curve has preconnected complex locus.
No properness or projective embedding is needed. -/
theorem preconnected_curve [IsIntegral S] : PreconnectedSpace C(p) := by
  apply preconnectedSpace_iff_clopen.mpr
  intro V hV
  by_cases h : V = ∅
  · exact Or.inl h
  right
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp h
  obtain ⟨A, i, hi, ho, c, hc, ec, a, rfl⟩ := exists_complexPointChart p x
  have : Nonempty (Spec (.of A)) := ⟨sp(a) default⟩
  have := affine_space p A i hi
  apply Set.eq_univ_iff_forall.mpr
  intro y
  obtain ⟨B, j, hj, hp, d, hd, ed, b, rfl⟩ := exists_complexPointChart p y
  have : Nonempty (Spec (.of B)) := ⟨sp(b) default⟩
  have := affine_space p B j hj
  obtain ⟨u, v, e⟩ := meet_charts p A B i j hi hj a b
  have he : c u = d v := Subtype.ext ((hc u).trans (e.trans (hd v).symm))
  have hv : d v ∈ V := he ▸ (isPreconnected_range ec.continuous).subset_isClopen hV
    ⟨_, ⟨a, rfl⟩, hx⟩ (Set.mem_range_self u)
  exact (isPreconnected_range ed.continuous).subset_isClopen hV
    ⟨_, ⟨v, rfl⟩, hv⟩ (Set.mem_range_self b)
end

/-- The open part of an elementary fibration over the complex point is
a nonempty integral smooth curve. -/
theorem elementary_curve {U : Scheme.{0}} (s : U ⟶ pt) (h : IsElementaryFibration s) :
    IsIntegral U ∧ SmoothOfRelativeDimension 1 s := by
  obtain ⟨D, Z, j, p, i, hj, rfl, hp, _, hg, hi, _, he, _, het, _⟩ :=
    h.exists_compactification
  have := SmoothOfRelativeDimension.smooth 1 p
  have : IrreducibleSpace D := GeometricallyIrreducible.irreducibleSpace_of_subsingleton p
  have : IsNormal D := isNormal_of_smooth_over_field p
  have : IsIntegral D := isIntegral_of_irreducibleSpace_of_isReduced _
  have : Nonempty U := by
    by_contra! hu
    have : Surjective i := ⟨fun d => by
      change d ∈ Set.range i.base
      rw [he]
      exact fun ⟨u, _⟩ => isEmptyElim u⟩
    have := isIso_of_isClosedImmersion_of_surjective i
    have : Etale p := by
      rw [← IsIso.inv_hom_id_assoc i p]
      infer_instance
    have : SmoothOfRelativeDimension 0 p := (Etale.iff_smoothOfRelativeDimension_zero p).mp this
    let d : D := Classical.arbitrary _
    have hdim := (fiberDimensionAt_eq_of_smoothOfRelativeDimension p 1 d).symm.trans
      (fiberDimensionAt_eq_of_smoothOfRelativeDimension p 0 d)
    simp at hdim
  exact ⟨isIntegral_of_isOpenImmersion j, smooth_open p j⟩

/-- Connectedness of every complex fibre required by the tower induction. -/
theorem curve_connected : CurveConnected := by
  intro Y p h
  obtain ⟨hu, hp⟩ := elementary_curve p h
  have := SmoothOfRelativeDimension.smooth 1 p
  exact { toPreconnectedSpace := preconnected_curve p, toNonempty := nonempty_complexPointSpace p }

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
