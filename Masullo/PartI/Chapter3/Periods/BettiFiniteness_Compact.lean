module

public import Masullo.AppendixA.SingularComparison.FreeDeRhamCriterion
public import TauCeti.Topology.Algebra.PointTopology.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Analysis.Complex.Basic
import Masullo.PartI.Chapter3.Periods.BettiFiniteness_Compact_Imports

/-!
# The classical topology of complex points

An affine open immersion induces an open embedding for the evaluation topology.
For a separated scheme the diagonal pulls back to a closed subscheme on every
pair of affine charts, so the classical topology is Hausdorff.

Represent a family of complex points by a point over the product of copies of ℂ.
Fix an ultrafilter. Reduce this point to the ultrapower and extend it to
the valuation ring of convergent germs. In an affine chart around the special point
this says that all coordinates converge. A principal open in the spectrum of the
product lets us use that chart for the original family on a set in the ultrafilter.

The overlap and separation arguments adapt Tau Ceti's scheme point topology
files `Charts.lean` and `Separation.lean` to `complexPointSpace`.
Copyright (c) 2026 The Tau Ceti contributors. Released under Apache 2.0.
-/

noncomputable section

namespace Masullo.ADI.Scholze
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped TauCeti.PointTopology

local notation "sp(" x ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom x))

section Charts

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ))

private lemma spec_self : Spec.algebraMap ℂ ℂ = 𝟙 (Spec (.of ℂ)) := by
  apply Spec.map_eq_id.mpr
  ext z
  rfl

private lemma sp_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] (x : A →ₐ[ℂ] B) (y : B →ₐ[ℂ] C) :
    sp(y.comp x) = sp(y) ≫ sp(x) := by
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, CommRingCat.ofHom_comp, Spec.map_comp]

private lemma sp_injective {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    {x y : A →ₐ[ℂ] B} (h : sp(x) = sp(y)) : x = y := by
  exact AlgHom.ext fun a ↦ congrArg (fun φ ↦ φ.hom a) (Spec.map_injective h)

/-- If a morphism from an affine scheme lands in an affine open, read its coordinates
as an algebra map. The source need not be local. -/
private lemma factor_chart {R : Type} [CommRing R] [Algebra ℂ R]
    (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ X)
    (hj : j ≫ f = Spec.algebraMap ℂ A) [IsOpenImmersion j]
    (p : Spec (.of R) ⟶ X) (hp : p ≫ f = Spec.algebraMap ℂ R)
    (hs : Set.range p ⊆ Set.range j) :
    ∃ x : A →ₐ[ℂ] R, sp(x) ≫ j = p := by
  let q := IsOpenImmersion.lift j p hs
  have hq : q ≫ j = p := IsOpenImmersion.lift_fac _ _ _
  have he : q ≫ Spec.algebraMap ℂ A = Spec.algebraMap ℂ R := by
    rw [← hj, ← Category.assoc, hq, hp]
  refine ⟨Spec.homEquivAlgHom ⟨q, he⟩, ?_⟩
  have h : sp(Spec.homEquivAlgHom (R := ℂ) (A := A) (B := R) ⟨q, he⟩) = q :=
    congrArg Subtype.val (Spec.homEquivAlgHom.symm_apply_apply ⟨q, he⟩)
  rw [h, hq]

private lemma local_chart {R : Type} [CommRing R] [Algebra ℂ R] [IsLocalRing R]
    (p : Spec (.of R) ⟶ X) (hp : p ≫ f = Spec.algebraMap ℂ R) :
    ∃ (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ X), j ≫ f = Spec.algebraMap ℂ A ∧
      IsOpenImmersion j ∧ ∃ x : A →ₐ[ℂ] R, sp(x) ≫ j = p := by
  obtain ⟨B, j, hj, z, hz⟩ := X.exists_Spec_apply_eq (p (IsLocalRing.closedPoint R))
  let : Algebra ℂ B := (Spec.preimage (j ≫ f)).hom.toAlgebra
  have hb : j ≫ f = Spec.algebraMap ℂ B := (Spec.map_preimage (j ≫ f)).symm
  refine ⟨CommAlgCat.of ℂ B, j, hb, hj, factor_chart f (CommAlgCat.of ℂ B) j hb p hp ?_⟩
  rintro _ ⟨w, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint w).map p.continuous).mem_open
    j.opensRange.isOpen ⟨z, hz⟩

private def chartPoint (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ X)
    (hj : j ≫ f = Spec.algebraMap ℂ A) (x : A →ₐ[ℂ] ℂ) : complexPointSpace f :=
  ⟨sp(x) ≫ j, by
    rw [Category.assoc, hj]
    exact (Spec.map_algHom_comp_map_algebraMap x).trans spec_self⟩

private lemma chartPoint_val (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ X)
    (hj : j ≫ f = Spec.algebraMap ℂ A) (x : A →ₐ[ℂ] ℂ) :
    (chartPoint f A j hj x).val = sp(x) ≫ j := rfl

private lemma chart_cover (p : complexPointSpace f) :
    ∃ (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ X) (hj : j ≫ f = Spec.algebraMap ℂ A),
      IsOpenImmersion j ∧ p ∈ Set.range (chartPoint f A j hj) := by
  obtain ⟨A, j, hj, ho, x, hx⟩ := local_chart f p.val (p.property.trans spec_self.symm)
  exact ⟨A, j, hj, ho, x, Subtype.ext hx⟩

private lemma continuous_chartPoint (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ X)
    (hj : j ≫ f = Spec.algebraMap ℂ A) [ho : IsOpenImmersion j] :
    Continuous (chartPoint f A j hj) := by
  let α := CommRingCat.ofHom (algebraMap ℂ A)
  let := TopologicalSpace.induced (affineComplexEval α) Pi.topologicalSpace
  let c : ComplexPointSet (Spec.map α) → complexPointSpace f :=
    fun p ↦ ⟨p.val ≫ j, by rw [Category.assoc, hj, p.property]⟩
  have hc : Continuous c := continuous_iff_coinduced_le.mpr
    (le_iSup_of_le (.of A) (le_iSup_of_le α (le_iSup_of_le j
      (le_iSup_of_le hj (le_iSup_of_le ho le_rfl)))))
  let b : (A →ₐ[ℂ] ℂ) → ComplexPointSet (Spec.map α) :=
    fun x ↦ ⟨sp(x), (Spec.map_algHom_comp_map_algebraMap x).trans spec_self⟩
  have hb : Continuous b := by
    apply continuous_induced_rng.mpr
    refine TauCeti.PointTopology.isEmbedding_coeFn.continuous.congr fun x ↦ ?_
    funext a
    change x a = (Spec.preimage sp(x)).hom a
    rw [Spec.preimage_map]
    rfl
  exact hc.comp hb

private lemma isOpen_of_charts (s : Set (complexPointSpace f))
    (h : ∀ (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ X)
      (hj : j ≫ f = Spec.algebraMap ℂ A) [IsOpenImmersion j],
      IsOpen (chartPoint f A j hj ⁻¹' s)) : IsOpen s := by
  refine isOpen_iSup_iff.mpr fun A ↦ isOpen_iSup_iff.mpr fun α ↦ isOpen_iSup_iff.mpr
    fun j ↦ isOpen_iSup_iff.mpr fun hj ↦ isOpen_iSup_iff.mpr fun _ ↦ isOpen_coinduced.mpr ?_
  let : Algebra ℂ A := α.hom.toAlgebra
  let B := CommAlgCat.of ℂ A
  let := TopologicalSpace.induced (affineComplexEval α) Pi.topologicalSpace
  let b : ComplexPointSet (Spec.map α) → (B →ₐ[ℂ] ℂ) :=
    fun p ↦ Spec.homEquivAlgHom ⟨p.val, p.property.trans spec_self.symm⟩
  have hb : Continuous b := by
    apply TauCeti.PointTopology.isEmbedding_coeFn.isInducing.continuous_iff.mpr
    exact (continuous_induced_dom (f := affineComplexEval α)).congr fun _ ↦ rfl
  convert (h B j hj).preimage hb using 1
  ext p
  apply Iff.of_eq
  apply congrArg (· ∈ s)
  apply Subtype.ext
  rw [chartPoint_val]
  exact congrArg (· ≫ j) (Spec.map_preimage p.val).symm

/-- Around a point in the overlap, refine the second chart to a principal open
mapping to the first. Restriction along the localization is open on complex points. -/
private lemma open_overlap (A B : CommAlgCat.{0} ℂ) (i : Spec (.of A) ⟶ X)
    (j : Spec (.of B) ⟶ X) (hi : i ≫ f = Spec.algebraMap ℂ A)
    (hj : j ≫ f = Spec.algebraMap ℂ B) [IsOpenImmersion i]
    (s : Set (A →ₐ[ℂ] ℂ)) (hs : IsOpen s) :
    IsOpen (chartPoint f B j hj ⁻¹' (chartPoint f A i hi '' s)) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro x ⟨a, ha, he⟩
  let q := (IsLocalRing.closedPoint ℂ).comap x.toRingHom
  have hq : q ∈ j ⁻¹ᵁ i.opensRange := by
    have h : (chartPoint f B j hj x).val (IsLocalRing.closedPoint ℂ) ∈ i.opensRange := by
      rw [← he, chartPoint_val]
      exact Set.mem_range_self _
    exact h
  obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, hb, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hq (j ⁻¹ᵁ i.opensRange).isOpen
  let l := IsScalarTower.toAlgHom ℂ B (Localization.Away b)
  obtain ⟨d, hd⟩ := factor_chart f A i hi (sp(l) ≫ j)
    (by rw [Category.assoc, hj]; exact Spec.map_algHom_comp_map_algebraMap l) (by
      rintro _ ⟨z, rfl⟩
      exact hsub ((PrimeSpectrum.localization_away_comap_range (Localization.Away b) b).le ⟨z, rfl⟩))
  let v := fun y : Localization.Away b →ₐ[ℂ] ℂ ↦ y.comp l
  have hv : IsOpenEmbedding v := TauCeti.PointTopology.isOpenEmbedding_localization b
    IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℂ)).isOpen_range
  have hcomm (y : Localization.Away b →ₐ[ℂ] ℂ) :
      chartPoint f A i hi (y.comp d) = chartPoint f B j hj (v y) := by
    apply Subtype.ext
    dsimp only [v]
    rw [chartPoint_val, chartPoint_val, sp_comp, sp_comp, Category.assoc, hd, Category.assoc]
  refine ⟨v '' ((fun y ↦ y.comp d) ⁻¹' s), ?_,
    hv.isOpenMap _ (hs.preimage (TauCeti.PointTopology.continuous_comap d)), ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hy, hcomm y⟩
  · have hx : x ∈ Set.range v := by
      rw [IsLocalization.Away.range_comp_toAlgHom b]
      exact IsLocalRing.notMem_maximalIdeal.mp ((PrimeSpectrum.mem_basicOpen b q).mp hb)
    obtain ⟨y, hy⟩ := hx
    refine ⟨y, ?_, hy⟩
    have eq : y.comp d = a := by
      apply sp_injective
      apply (cancel_mono i).mp
      have e := hcomm y
      rw [hy, ← he] at e
      exact congrArg Subtype.val e
    exact Set.mem_preimage.mpr (eq.symm ▸ ha)

private lemma open_chart (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ X)
    (hj : j ≫ f = Spec.algebraMap ℂ A) [IsOpenImmersion j] :
    IsOpenEmbedding (chartPoint f A j hj) := by
  refine .of_continuous_injective_isOpenMap (continuous_chartPoint f A j hj) ?_ ?_
  · exact fun _ _ h ↦ sp_injective ((cancel_mono j).mp (congrArg Subtype.val h))
  · exact fun s hs ↦ isOpen_of_charts f _ fun B i hi _ ↦ open_overlap f A B j i hj hi s hs

/-- Each complex point has an open chart with the evaluation topology on algebra maps. -/
public theorem exists_complexPointChart (p : complexPointSpace f) :
    ∃ (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ X), j ≫ f = Spec.algebraMap ℂ A ∧
      IsOpenImmersion j ∧ ∃ c : (A →ₐ[ℂ] ℂ) → complexPointSpace f,
        (∀ x, (c x).val = sp(x) ≫ j) ∧ IsOpenEmbedding c ∧ p ∈ Set.range c := by
  obtain ⟨A, j, hj, ho, hp⟩ := chart_cover f p
  exact ⟨A, j, hj, ho, _, chartPoint_val f A j hj, open_chart f A j hj, hp⟩

end Charts

section Separation

open CategoryTheory.Limits
open scoped TensorProduct

/-- Complex points factoring through a closed immersion into an affine scheme
are cut out by the vanishing of the defining ideal. -/
private lemma closed_factorizations {A : Type} [CommRing A] [Algebra ℂ A]
    {Z : Scheme.{0}} (q : Z ⟶ Spec (.of A)) [IsClosedImmersion q] :
    IsClosed {x : A →ₐ[ℂ] ℂ | ∃ y : Spec (.of ℂ) ⟶ Z, y ≫ q = sp(x)} := by
  obtain ⟨I, e, hq⟩ := (IsClosedImmersion.Spec_iff (f := q)).mp inferInstance
  have hc : IsClosed {x : A →ₐ[ℂ] ℂ | ∀ a ∈ I, x a = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
      isClosed_eq (TauCeti.PointTopology.continuous_eval a) continuous_const
  convert hc using 1
  ext x
  constructor
  · rintro ⟨y, hy⟩ a ha
    rw [hq, ← Category.assoc] at hy
    have h := congrArg Spec.preimage hy
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at h
    have h' := congrArg (fun φ ↦ φ.hom a) h.symm
    exact h'.trans (by
      change (Spec.preimage (y ≫ e.hom)).hom (Ideal.Quotient.mk I a) = _
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero])
  · intro hx
    refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I x.toRingHom hx)) ≫ e.inv, ?_⟩
    rw [hq, Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp]
    rfl

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [IsSeparated f]

/-- Pull back the diagonal to the product of the two affine charts. -/
private lemma closed_chart_eq (A B : CommAlgCat.{0} ℂ) (i : Spec (.of A) ⟶ X)
    (j : Spec (.of B) ⟶ X) (hi : i ≫ f = Spec.algebraMap ℂ A)
    (hj : j ≫ f = Spec.algebraMap ℂ B) :
    IsClosed {p : (A →ₐ[ℂ] ℂ) × (B →ₐ[ℂ] ℂ) |
      chartPoint f A i hi p.1 = chartPoint f B j hj p.2} := by
  let e : pullback (i ≫ f) (j ≫ f) ≅ Spec (.of (A ⊗[ℂ] B)) :=
    pullback.congrHom hi hj ≪≫ pullbackSpecIso ℂ A B
  let q := pullback.mapDesc i j f ≫ e.hom
  apply (TauCeti.PointTopology.tensorProductHomeomorph ℂ A B ℂ).isClosed_preimage.mp
  convert closed_factorizations q using 1
  ext x
  let t := sp(x) ≫ e.inv
  have ht₁ : t ≫ pullback.fst _ _ = sp(x.comp Algebra.TensorProduct.includeLeft) := by
    rw [sp_comp]
    simp [t, e]
    rfl
  have ht₂ : t ≫ pullback.snd _ _ = sp(x.comp Algebra.TensorProduct.includeRight) := by
    rw [sp_comp]
    simp [t, e]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq,
    TauCeti.PointTopology.tensorProductHomeomorph_apply_fst,
    TauCeti.PointTopology.tensorProductHomeomorph_apply_snd]
  have heq (a b : complexPointSpace f) : a = b ↔ a.val = b.val := Subtype.ext_iff
  rw [heq, chartPoint_val, chartPoint_val, ← ht₁, ← ht₂]
  constructor
  · intro h
    refine ⟨pullback.lift _ _ h, ?_⟩
    dsimp only [q]
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    apply pullback.hom_ext <;> simp [t]
  · rintro ⟨y, hy⟩
    have ht : t = y ≫ pullback.mapDesc i j f := by
      dsimp only [t]
      rw [← hy]
      simp [q]
    rw [ht]
    simp [pullback.condition]

/-- The classical topology of a separated complex scheme is Hausdorff. -/
public theorem t2Space_complexPointSpace : T2Space (complexPointSpace f) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨A, i, hi, _, a, rfl⟩ := chart_cover f x
  obtain ⟨B, j, hj, _, b, rfl⟩ := chart_cover f y
  have ho := (closed_chart_eq f A B i j hi hj).isOpen_compl
  obtain ⟨s, t, hs, ht, ha, hb, hst⟩ := isOpen_prod_iff.mp ho a b hxy
  refine ⟨_, _, (open_chart f A i hi).isOpenMap _ hs, (open_chart f B j hj).isOpenMap _ ht,
    ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a', ha', rfl⟩ ⟨b', hb', he⟩
  exact hst (show (a', b') ∈ s ×ˢ t from ⟨ha', hb'⟩) he.symm

end Separation

section Germs

variable {ι : Type} (u : Ultrafilter ι)

private theorem bounded_limit (a : ι → ℂ) (ha : ∀ᶠ i in u, ‖a i‖ ≤ 1) :
    ∃ c : ℂ, Tendsto a u (𝓝 c) := by
  have h : Metric.closedBall (0 : ℂ) 1 ∈ u.map a := by
    change ∀ᶠ i in u, a i ∈ Metric.closedBall (0 : ℂ) 1
    simpa only [Metric.mem_closedBall, dist_zero_right] using ha
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ h
  exact ⟨c, by rwa [Ultrafilter.coe_map] at hc⟩

/-- The finite elements of the ultrapower are exactly the convergent germs. -/
private def convergent : ValuationSubring (Germ (u : Filter ι) ℂ) where
  carrier := {x | ∃ c : ℂ, x.Tendsto (𝓝 c)}
  one_mem' := ⟨1, (tendsto_const_nhds (x := (1 : ℂ)) (f := (u : Filter ι))).germ_tendsto⟩
  zero_mem' := ⟨0, (tendsto_const_nhds (x := (0 : ℂ)) (f := (u : Filter ι))).germ_tendsto⟩
  mul_mem' := by
    intro x y
    induction x, y using Germ.inductionOn₂ with
    | _ a b =>
      rintro ⟨c, hc⟩ ⟨d, hd⟩
      exact ⟨c * d, ((Germ.coe_tendsto.mp hc).mul (Germ.coe_tendsto.mp hd)).germ_tendsto⟩
  add_mem' := by
    intro x y
    induction x, y using Germ.inductionOn₂ with
    | _ a b =>
      rintro ⟨c, hc⟩ ⟨d, hd⟩
      exact ⟨c + d, ((Germ.coe_tendsto.mp hc).add (Germ.coe_tendsto.mp hd)).germ_tendsto⟩
  neg_mem' := by
    intro x
    induction x using Germ.inductionOn with
    | _ a =>
      rintro ⟨c, hc⟩
      exact ⟨-c, (Germ.coe_tendsto.mp hc).neg.germ_tendsto⟩
  mem_or_inv_mem' := by
    intro x
    induction x using Germ.inductionOn with
    | _ a =>
      rcases u.em (fun i ↦ ‖a i‖ ≤ 1) with h | h
      · obtain ⟨c, hc⟩ := bounded_limit u a h
        exact Or.inl ⟨c, hc.germ_tendsto⟩
      · have hh : ∀ᶠ i in u, ‖(a i)⁻¹‖ ≤ 1 :=
          h.mono fun i hi ↦ by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge hi)
        obtain ⟨c, hc⟩ := bounded_limit u (fun i ↦ (a i)⁻¹) hh
        exact Or.inr ⟨c, hc.germ_tendsto⟩

private theorem affine_limit (A : CommAlgCat.{0} ℂ) (b : A →ₐ[ℂ] (ι → ℂ))
    (h : ∀ a, (Germ.ofFun (b a) : Germ (u : Filter ι) ℂ) ∈ convergent u) :
    ∃ x : A →ₐ[ℂ] ℂ,
      Tendsto (fun i ↦ (Pi.evalAlgHom ℂ (fun _ : ι ↦ ℂ) i).comp b) u (𝓝 x) := by
  have ht : ∀ a, ∃ c, Tendsto (b a) u (𝓝 c) := fun a ↦ h a
  choose c hc using ht
  have he := TauCeti.PointTopology.isClosedEmbedding_eval_generators
    (R := ℂ) (k := ℂ) (a := id (α := A)) (by simp)
  let y := fun i ↦ (Pi.evalAlgHom ℂ (fun _ : ι ↦ ℂ) i).comp b
  have hy : Tendsto (fun i a ↦ y i a) u (𝓝 c) := tendsto_pi_nhds.mpr hc
  obtain ⟨x, rfl⟩ := he.isClosed_range.mem_of_tendsto hy
    (Eventually.of_forall fun i ↦ ⟨y i, rfl⟩)
  exact ⟨x, he.isInducing.tendsto_nhds_iff.mpr hy⟩

end Germs

local notation "ev(" i ")" => Pi.evalAlgHom ℂ (fun _ ↦ ℂ) i

section Families

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) {ι : Type}

/-- A family of complex points gives a point over the product of copies of ℂ.
Check the equation over the base on each coordinate. -/
private lemma represent_family [QuasiCompact f] (y : ι → complexPointSpace f) :
    ∃ p : Spec (.of (ι → ℂ)) ⟶ X, p ≫ f = Spec.algebraMap ℂ (ι → ℂ) ∧
      ∀ i : ι, sp(ev(i)) ≫ p = (y i).val := by
  let := QuasiCompact.compactSpace_of_compactSpace f
  let R := fun _ : ι ↦ CommRingCat.of ℂ
  obtain ⟨p, hp⟩ := pointsPi_surjective R X (fun i ↦ (y i).val)
  have h (i : ι) : sp(ev(i)) ≫ p = (y i).val := congrFun hp i
  refine ⟨p, pointsPi_injective R _ ?_, h⟩
  funext i
  change sp(ev(i)) ≫ p ≫ f = sp(ev(i)) ≫ Spec.algebraMap ℂ (ι → ℂ)
  rw [← Category.assoc, h, (y i).property]
  exact ((Spec.map_algHom_comp_map_algebraMap ev(i)).trans spec_self).symm

/-- A valuative lift has an affine chart over the valuation ring. -/
private lemma valuation_chart [IsProper f] {K : Type} [Field K] [Algebra ℂ K]
    (V : ValuationSubring K) [Algebra ℂ V] (v : V →ₐ[ℂ] K) (hv : v.toRingHom = algebraMap V K)
    (p : Spec (.of K) ⟶ X) (hp : p ≫ f = Spec.algebraMap ℂ K) :
    ∃ (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ X), j ≫ f = Spec.algebraMap ℂ A ∧
      IsOpenImmersion j ∧ ∃ b : A →ₐ[ℂ] V, sp(v.comp b) ≫ j = p := by
  have h : ValuativeCriterion.Existence f := by
    have h' : UniversallyClosed f := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h'
    exact h'.1
  let s : ValuativeCommSq f :=
    { R := V
      K := K
      i₁ := p
      i₂ := Spec.algebraMap ℂ V
      commSq := ⟨by rw [hp, ← hv]; exact (Spec.map_algHom_comp_map_algebraMap v).symm⟩ }
  obtain ⟨l, hl, hl'⟩ := (h s).exists_lift
  obtain ⟨A, j, hj, hj', b, hb⟩ := local_chart f l hl'
  refine ⟨A, j, hj, hj', b, ?_⟩
  rw [sp_comp, Category.assoc, hb, hv]
  exact hl

end Families

section Reindex

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {ι : Type} {u : Ultrafilter ι}

/-- On a principal open containing the ultrafilter point, reindex outside a large
set so that the defining function becomes a unit in the whole product ring. -/
private lemma reindex (b : ι → ℂ) (hb : Germ.ofFun b ≠ (0 : Germ (u : Filter ι) ℂ)) :
    ∃ r : ι → ι, (∀ᶠ i in u, r i = i) ∧ IsUnit (b ∘ r) := by
  classical
  have h := (u.em (fun i ↦ b i = 0)).resolve_left fun h ↦ hb (Germ.coe_eq.mpr h)
  obtain ⟨i₀, h₀⟩ := h.exists
  refine ⟨fun i ↦ if b i = 0 then i₀ else i, h.mono fun i hi ↦ ite_eq_right hi, ?_⟩
  apply Pi.isUnit_iff.mpr
  intro i
  rw [isUnit_iff_ne_zero, Function.comp_apply]
  split
  · exact h₀
  · assumption

/-- Pull the chart back to the product spectrum. A basic open around the germ
suffices to put the entire reindexed family in that chart without changing the germ. -/
private lemma reindex_chart [Algebra ℂ (Germ (u : Filter ι) ℂ)]
    (π : (ι → ℂ) →ₐ[ℂ] Germ (u : Filter ι) ℂ) (hπ : ∀ a, π a = Germ.ofFun a)
    (p : Spec (.of (ι → ℂ)) ⟶ X) (hp : p ≫ f = Spec.algebraMap ℂ (ι → ℂ))
    (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ X)
    (hj : j ≫ f = Spec.algebraMap ℂ A) [IsOpenImmersion j]
    (x : A →ₐ[ℂ] Germ (u : Filter ι) ℂ) (hx : sp(x) ≫ j = sp(π) ≫ p) :
    ∃ b : A →ₐ[ℂ] (ι → ℂ), π.comp b = x ∧
      ∀ᶠ i in u, sp(ev(i).comp b) ≫ j = sp(ev(i)) ≫ p := by
  let q := (IsLocalRing.closedPoint (Germ (u : Filter ι) ℂ)).comap π.toRingHom
  have hq : q ∈ p ⁻¹ᵁ j.opensRange := by
    change (sp(π) ≫ p) (IsLocalRing.closedPoint (Germ (u : Filter ι) ℂ)) ∈ j.opensRange
    rw [← hx]
    exact Set.mem_range_self _
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha, ha'⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hq (p ⁻¹ᵁ j.opensRange).isOpen
  have hn : IsUnit (π a) :=
    IsLocalRing.notMem_maximalIdeal.mp ((PrimeSpectrum.mem_basicOpen a q).mp ha)
  rw [hπ] at hn
  obtain ⟨r, hr, hr'⟩ := reindex a hn.ne_zero
  let ρ : (ι → ℂ) →ₐ[ℂ] (ι → ℂ) := AlgHom.pi fun i ↦ ev(r i)
  have hρ : π.comp ρ = π := by
    ext g
    rw [AlgHom.comp_apply, hπ, hπ]
    exact Germ.coe_eq.mpr (hr.mono fun i h ↦ congrArg g h)
  have hs : Set.range (sp(ρ) ≫ p) ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    apply ha'
    exact (PrimeSpectrum.mem_basicOpen a _).mpr
      (show ρ a ∉ (z : PrimeSpectrum (ι → ℂ)).asIdeal from
        fun h ↦ z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hr'))
  obtain ⟨b, hb⟩ := factor_chart f A j hj (sp(ρ) ≫ p)
    (by rw [Category.assoc, hp]; exact Spec.map_algHom_comp_map_algebraMap ρ) hs
  refine ⟨b, sp_injective ((cancel_mono j).mp ?_), hr.mono fun i hi ↦ ?_⟩
  · rw [sp_comp, Category.assoc, hb, ← Category.assoc, ← sp_comp, hρ, hx]
  · rw [sp_comp, Category.assoc, hb, ← Category.assoc, ← sp_comp]
    have he : ev(i).comp ρ = ev(i) := by
      change ev(r i) = ev(i)
      rw [hi]
    rw [he]

end Reindex

section Proper

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ))

private lemma family_limit [IsProper f] {ι : Type} (u : Ultrafilter ι)
    (y : ι → complexPointSpace f) : ∃ l, Tendsto y u (𝓝 l) := by
  obtain ⟨p, hp, hy⟩ := represent_family f y
  let c := (Germ.coeRingHom (u : Filter ι)).comp (Pi.constRingHom ι ℂ)
  let : Algebra ℂ (Germ (u : Filter ι) ℂ) := c.toAlgebra
  let π : (ι → ℂ) →ₐ[ℂ] Germ (u : Filter ι) ℂ :=
    { Germ.coeRingHom _ with commutes' := fun _ ↦ rfl }
  let V := convergent u
  let e : ℂ →+* V := c.codRestrict V fun z ↦
    ⟨z, (tendsto_const_nhds (x := z) (f := (u : Filter ι))).germ_tendsto⟩
  let : Algebra ℂ V := e.toAlgebra
  let v : V →ₐ[ℂ] Germ (u : Filter ι) ℂ := { V.subtype with commutes' := fun _ ↦ rfl }
  obtain ⟨A, j, hj, hj', x, hx⟩ := valuation_chart f V v rfl (sp(π) ≫ p)
    (by rw [Category.assoc, hp]; exact Spec.map_algHom_comp_map_algebraMap π)
  obtain ⟨b, hb, hb'⟩ := reindex_chart π (fun _ ↦ rfl) p hp A j hj _ hx
  have hm (a : A) : Germ.ofFun (b a) ∈ V := by
    change π.comp b a ∈ V
    rw [hb]
    exact (x a).property
  obtain ⟨l, hl⟩ := affine_limit u A b hm
  refine ⟨chartPoint f A j hj l, ((continuous_chartPoint f A j hj).continuousAt.tendsto.comp
    hl).congr' ?_⟩
  exact hb'.mono fun i hi ↦ Subtype.ext (hi.trans (hy i))

/-- Complex points of a proper scheme are compact in the chart topology.
The valuative criterion is applied to the ring of convergent germs at an ultrafilter. -/
public theorem compactSpace_complexPointSpace [IsProper f] : CompactSpace (complexPointSpace f) := by
  constructor
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro u _
  obtain ⟨l, hl⟩ := family_limit f u id
  exact ⟨l, Set.mem_univ _, by simpa only [Tendsto, map_id] using hl⟩

end Proper
end Masullo.ADI.Scholze
