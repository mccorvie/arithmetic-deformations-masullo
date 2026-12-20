module

public import Masullo.PartIV.Chapter1.GluingFixed
public import Masullo.PartIV.Chapter1.GluingRows
import Masullo.PartIV.Chapter1.GluingCompatibility_Imports

/-! Complete IV.1.5.1 (2026-12-13), arcs, the special fibre and Lemma IV.1.5.1.1 (pp. 388–389). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}
variable {C : HorizontalComparison M}

open LocalChart

/-- Paper: Complete IV.1.5.1, p. 388. Evaluation at a field-valued
endpoint of a chart, with the resulting normalized rank-one point. -/
structure ChartEndpoint {v : ChartPlace H} (W : IntegralLocalTest M v.w)
    (Z : TestOverX M) (ρ : ℝ) where
  field : RankOneFieldTest Z
  map : W.toTestOverX ⟶ Z
  point : RankOneSpectrum W.test (W.pt.coord 1) ρ
  norm : ∀ a, point.seminorm a =
    normalizedSpectralNorm Z.test (Z.pt.coord 1) ρ (map.hom.toRingHom a)

section

private theorem chart_spectrum_nonempty (U : TestOverX M) [Nontrivial U.test.carrier]
    (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Nonempty (RankOneSpectrum U.test (U.pt.coord 1) ρ) := by
  by_contra! h
  have hz := (normalizedSpectralNorm_spec U.test _ hu (U.pt.isTopologicallyNilpotent 1)
    ρ hρ hρ').2.2.2.2.2.2.1 1
  exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))

private theorem field_spectral_eq {U : TestOverX M} (hf : RankOneFieldTest U)
    (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ) (a : U.test.carrier) :
    normalizedSpectralNorm U.test (U.pt.coord 1) ρ a = x.seminorm a := by
  let := hf.1.toField
  have hplus (z : RankOneSpectrum U.test (U.pt.coord 1) ρ) (b : U.test.carrier)
      (hb : z.seminorm b < 1) : b ∈ U.test.plus := by
    by_cases h : b = 0
    · exact h.symm ▸ U.test.plus.zero_mem
    refine (hf.2.2 b).resolve_right fun hi ↦ ?_
    rw [Ring.inverse_eq_inv] at hi
    have hc := (mul_le_of_le_one_right (apply_nonneg z.seminorm b)
      (z.le_one_on_plus _ hi)).trans_lt hb
    rw [← map_mul, mul_inv_cancel₀ h, map_one] at hc
    exact (lt_irrefl 1) hc
  have hlt (z w : RankOneSpectrum U.test (U.pt.coord 1) ρ) (b : U.test.carrier)
      (hb : z.seminorm b < 1) : w.seminorm b < 1 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hρ hb
    have h := w.le_one_on_plus _ (hplus z (b ^ n / U.pt.coord 1) (by
      rw [map_div₀, map_pow, z.normalized, div_lt_one hρ]
      exact hn))
    rw [map_div₀, map_pow, w.normalized, div_le_one hρ] at h
    by_contra! hn
    exact hρ'.not_ge ((one_le_pow₀ hn).trans h)
  let abv (z : RankOneSpectrum U.test (U.pt.coord 1) ρ) : AbsoluteValue U.test.carrier ℝ :=
    MulRingNorm.toAbsoluteValue
      { z.seminorm with
        eq_zero_of_map_eq_zero' := fun b hb ↦ by
          by_contra h
          exact ((isUnit_iff_ne_zero.mpr h).map z.seminorm).ne_zero hb }
  have he (y : RankOneSpectrum U.test (U.pt.coord 1) ρ) : abv y = abv x := by
    have heq : (abv y).IsEquiv (abv x) :=
      AbsoluteValue.isEquiv_iff_lt_one_iff.mpr (fun b ↦ ⟨hlt y x b, hlt x y b⟩)
    exact heq.eq_of_apply_eq hu.ne_zero (y.normalized.trans_ne hρ'.ne)
      (y.normalized.trans x.normalized.symm)
  have : Nonempty (RankOneSpectrum U.test (U.pt.coord 1) ρ) := ⟨x⟩
  rw [normalizedSpectralNorm, show Set.range (fun y : RankOneSpectrum U.test (U.pt.coord 1) ρ ↦
      y.seminorm a) = {x.seminorm a} from
    Set.range_eq_singleton_iff.mpr (fun y ↦ DFunLike.congr_fun (he y) a), csSup_singleton]

private theorem chart_endpoint_nonempty {w : ChartPlace H} (W : IntegralLocalTest M w.w)
    {Z : TestOverX M} (φ : W.toTestOverX ⟶ Z) (hf : RankOneFieldTest Z)
    (hu : IsUnit (Z.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Nonempty (ChartEndpoint (v := w) W Z ρ) := by
  have := hf.1.nontrivial
  obtain ⟨x⟩ := chart_spectrum_nonempty Z hu hρ hρ'
  let f := φ.hom.toRingHom
  let p : MulRingSeminorm W.test.carrier :=
    { toFun := fun a ↦ x.seminorm (f a)
      map_zero' := by rw [map_zero, map_zero]
      add_le' := fun a b ↦ by rw [map_add]; exact map_add_le_add x.seminorm _ _
      neg' := fun a ↦ by rw [map_neg, map_neg_eq_map]
      map_one' := by rw [map_one, map_one]
      map_mul' := fun a b ↦ by rw [map_mul, map_mul] }
  let q : RankOneSpectrum W.test (W.pt.coord 1) ρ :=
    ⟨p, x.continuous_seminorm.comp φ.hom.continuous_toRingHom,
      fun a ha ↦ x.le_one_on_plus _ (φ.hom.map_mem_plus a ha),
      (congrArg x.seminorm (congrArg (fun p ↦ p.coord 1) φ.map_pt)).trans x.normalized⟩
  exact ⟨⟨hf, φ, q, fun a ↦ (field_spectral_eq hf hu hρ hρ' x (f a)).symm⟩⟩

end

section

private theorem iso_ext_tmul {R A S E : Type*} [CommRing R] [CommRing A] [CommRing S]
    [CommRing E] [Algebra R A] [Algebra R S] [Algebra A E]
    {f g : (A ⊗[R] S) ≃ₐ[A] E} (h : ∀ s, f (1 ⊗ₜ[R] s) = g (1 ⊗ₜ[R] s)) : f = g := by
  refine AlgEquiv.ext fun x ↦ TensorProduct.inductionOn x ?_ ?_
  · intro a s
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, h]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]

private theorem chart_local_iso (P : C.Normalization) (v : ChartPlace H)
    (W : IntegralLocalTest M v.w) :
    letI := W.test.algebraMapB.toAlgebra
    letI := W.toV.toAlgebra
    ∃ e : (W.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[W.test.carrier]
        (C.Y.cover.alg W.toTestOverX).obj,
      ∀ s, e (1 ⊗ₜ[𝓞 H] s) =
        C.integralIso v W (1 ⊗ₜ[v.w.adicCompletionIntegers H] P.atPlace v s) := by
  let V := v.w.adicCompletionIntegers H
  let := W.test.algebraMapB.toAlgebra
  let := W.toV.toAlgebra
  have : IsScalarTower (𝓞 H) V W.test.carrier := IsScalarTower.of_algebraMap_eq
    fun b ↦ (RingHom.congr_fun W.commutes b).symm
  obtain ⟨e, he, _⟩ := P.baseChange v
  refine ⟨(Algebra.TensorProduct.cancelBaseChange (𝓞 H) V W.test.carrier W.test.carrier
    P.P.V.unop.obj).symm.trans ((Algebra.TensorProduct.congr
      (AlgEquiv.refl : W.test.carrier ≃ₐ[W.test.carrier] W.test.carrier) e).trans
        (C.integralIso v W)), fun s ↦ ?_⟩
  simp only [AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    Algebra.TensorProduct.congr_apply]
  rw [Algebra.TensorProduct.map_tmul]
  exact congrArg (fun y ↦ C.integralIso v W (1 ⊗ₜ[V] y)) (he s)

private theorem isom_points_map (P : C.Normalization) {U Z : TestOverX M} (φ : U ⟶ Z)
    (a : (P.J U).alg.obj →ₐ[U.test.carrier] U.test.carrier) (s : P.P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    letI := Z.test.algebraMapB.toAlgebra
    letI := φ.hom.toRingHom.toAlgebra
    C.Y.cover.pullbackMap φ ((P.J U).points (𝟙 U) a (1 ⊗ₜ[𝓞 H] s)) =
      (P.J U).points φ ((Algebra.ofId U.test.carrier Z.test.carrier).comp a)
        (1 ⊗ₜ[𝓞 H] s) := by
  let := U.test.algebraMapB.toAlgebra
  let := Z.test.algebraMapB.toAlgebra
  let := φ.hom.toRingHom.toAlgebra
  let j := P.J U
  let ψ := Algebra.ofId U.test.carrier Z.test.carrier
  let β := baseChangeHom M φ (C.Y.cover.pullbackMap φ) (C.Y.cover.pullbackMap_algebraMap φ)
  let α : (U.test.carrier ⊗[U.test.carrier] (C.Y.cover.alg U).obj) →ₐ[U.test.carrier]
      (C.Y.cover.alg U).obj :=
    baseChangeHom M (𝟙 U) (C.Y.cover.pullbackMap (𝟙 U)) (C.Y.cover.pullbackMap_algebraMap (𝟙 U))
  have h (z : U.test.carrier ⊗[U.test.carrier] (C.Y.cover.alg U).obj) :
      C.Y.cover.pullbackMap φ (α z) =
        β (Algebra.TensorProduct.map ψ (AlgHom.id _ (C.Y.cover.alg U).obj) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul b x =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      show C.Y.cover.pullbackMap φ
          (algebraMap U.test.carrier (C.Y.cover.alg U).obj b * C.Y.cover.pullbackMap (𝟙 U) x) =
        algebraMap Z.test.carrier (C.Y.cover.alg Z).obj (φ.hom.toRingHom b) *
          C.Y.cover.pullbackMap φ x
      rw [map_mul, C.Y.cover.pullbackMap_id, RingHom.id_apply]
      exact congrArg (· * C.Y.cover.pullbackMap φ x)
        (RingHom.congr_fun (C.Y.cover.pullbackMap_algebraMap φ) b)
    | add x y hx hy => simp only [map_add, hx, hy]
  exact (congrArg (C.Y.cover.pullbackMap φ) (j.points_spec (𝟙 U) a s)).trans
    ((h _).trans ((congrArg β (j.natural ψ a s)).trans (j.points_spec φ (ψ.comp a) s).symm))

end

section

private theorem chart_agreement_idempotent (P : C.Normalization) (v : ChartPlace H)
    (W : IntegralLocalTest M v.w)
    (e : letI := W.test.algebraMapB.toAlgebra
         (W.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[W.test.carrier]
           (C.Y.cover.alg W.toTestOverX).obj) :
    ∃ d : W.test.carrier, IsIdempotentElem d ∧
      ∀ {Z : TestOverX M} (φ : W.toTestOverX ⟶ Z) (hf : RankOneFieldTest Z),
        letI := W.test.algebraMapB.toAlgebra
        letI := Z.test.algebraMapB.toAlgebra
        (∀ s : P.P.V.unop.obj, C.Y.cover.pullbackMap φ (e (1 ⊗ₜ[𝓞 H] s)) =
          P.prescribed Z hf (1 ⊗ₜ[𝓞 H] s)) ↔ φ.hom.toRingHom d = 1 := by
  let U := W.toTestOverX
  let := U.test.algebraMapB.toAlgebra
  obtain ⟨f, hf⟩ := chart_local_iso P v W
  let j := P.J U
  let a : j.alg.obj →ₐ[U.test.carrier] U.test.carrier := (j.points (𝟙 U)).symm e
  let b : j.alg.obj →ₐ[U.test.carrier] U.test.carrier := (j.points (𝟙 U)).symm f
  have : Algebra.FormallyUnramified U.test.carrier j.alg.obj := inferInstance
  let d := Algebra.FormallyUnramified.equalizerIdempotent a b
  refine ⟨d, Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent a b, ?_⟩
  intro Z φ hZ
  let := Z.test.algebraMapB.toAlgebra
  let := φ.hom.toRingHom.toAlgebra
  let ψ := Algebra.ofId U.test.carrier Z.test.carrier
  let W' : IntegralLocalTest M v.w :=
    ⟨Z, φ.hom.toRingHom.comp W.toV, φ.hom.continuous_toRingHom.comp W.continuous_toV,
      fun z ↦ φ.hom.map_mem_plus _ (W.map_plus z),
      by rw [RingHom.comp_assoc, W.commutes, φ.hom.commutes]⟩
  have hb (s : P.P.V.unop.obj) :
      C.Y.cover.pullbackMap φ (f (1 ⊗ₜ[𝓞 H] s)) = P.prescribed Z hZ (1 ⊗ₜ[𝓞 H] s) := by
    refine (congrArg (C.Y.cover.pullbackMap φ) (hf s)).trans ?_
    refine ((C.integralIso_spec v).natural (W := W) (Z := W') ⟨φ, rfl⟩ 1
      (P.atPlace v s)).trans ?_
    rw [map_one]
    exact (P.prescribed_spec.local_eq v W' hZ s).symm
  have ha' (s : P.P.V.unop.obj) := isom_points_map P (U := U) φ a s
  have hb' (s : P.P.V.unop.obj) := isom_points_map P (U := U) φ b s
  simp only [a, b, Equiv.apply_symm_apply, j] at ha' hb'
  have heval : (∀ s : P.P.V.unop.obj,
      C.Y.cover.pullbackMap φ (e (1 ⊗ₜ[𝓞 H] s)) = P.prescribed Z hZ (1 ⊗ₜ[𝓞 H] s)) ↔
      ψ.comp a = ψ.comp b := by
    constructor
    · intro he
      apply (j.points φ).injective
      exact iso_ext_tmul fun s ↦ (ha' s).symm.trans ((he s).trans ((hb s).symm.trans (hb' s)))
    · intro he s
      exact (ha' s).trans ((congrArg (fun k ↦ j.points φ k (1 ⊗ₜ[𝓞 H] s)) he).trans
        ((hb' s).symm.trans (hb s)))
  rw [heval, ← Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff, ←
    Algebra.FormallyUnramified.map_equalizerIdempotent a b ψ]
  rfl

private theorem idempotent_value_clopen {U : TestOverX M} (d : U.test.carrier)
    (hd : IsIdempotentElem d) :
    IsClopen {x : RankOneSpectrum U.test (U.pt.coord 1) ρ | x.seminorm d = 1} := by
  have hc : Continuous fun x : RankOneSpectrum U.test (U.pt.coord 1) ρ ↦ x.seminorm d :=
    (continuous_apply d).comp continuous_induced_dom
  refine ⟨isClosed_eq hc continuous_const, ?_⟩
  have he : {x : RankOneSpectrum U.test (U.pt.coord 1) ρ | x.seminorm d = 1} =
      {x | x.seminorm d = 0}ᶜ := by
    ext x
    exact ⟨fun h₁ h₀ ↦ zero_ne_one (h₀.symm.trans h₁),
      fun h₀ ↦ (IsIdempotentElem.eq_zero_or_one (hd.map x.seminorm)).resolve_left h₀⟩
  rw [he]
  exact (isClosed_eq hc continuous_const).isOpen_compl

private theorem endpoint_idempotent {v : ChartPlace H} {W : IntegralLocalTest M v.w}
    {Z : TestOverX M} (x : ChartEndpoint (v := v) W Z ρ) (hu : IsUnit (Z.pt.coord 1))
    (hρ : 0 < ρ) (hρ' : ρ < 1) (d : W.test.carrier) (hd : IsIdempotentElem d) :
    x.map.hom.toRingHom d = 1 ↔ x.point.seminorm d = 1 := by
  let := x.field.1.toField
  obtain ⟨z⟩ := chart_spectrum_nonempty Z hu hρ hρ'
  rw [x.norm, field_spectral_eq x.field hu hρ hρ' z]
  rcases IsIdempotentElem.eq_zero_or_one (hd.map x.map.hom.toRingHom) with h | h
  · simp only [h, map_zero, zero_ne_one]
  · simp only [h, map_one]

private theorem tail_agrees_iff {P : C.Normalization} {A : AdmissibleFamily M ρ}
    (t : P.Tail A) (i : ℕ) (hi : t.start ≤ i) (hf : RankOneFieldTest (A.member i)) :
    t.Agrees i ↔ ∀ s : P.P.V.unop.obj,
      letI := (A.member i).test.algebraMapB.toAlgebra
      t.atIndex i hi (1 ⊗ₜ[𝓞 H] s) = P.prescribed (A.member i) hf (1 ⊗ₜ[𝓞 H] s) := by
  let := (A.member i).test.algebraMapB.toAlgebra
  exact ⟨fun ⟨_, _, h⟩ s ↦ DFunLike.congr_fun h _, fun h ↦ ⟨hi, hf, iso_ext_tmul h⟩⟩

end

/-- Paper: Complete IV.1.5.1, pp. 388–389. Compare an arbitrary
section on a local chart with the prescription from the integral model.
Both sections exist on this chart before global gluing. -/
theorem chart_agreement_clopen (P : C.Normalization) (v : ChartPlace H)
    (W : IntegralLocalTest M v.w) (hu : IsUnit (W.pt.coord 1))
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (e : letI := W.test.algebraMapB.toAlgebra
         (W.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[W.test.carrier]
           (C.Y.cover.alg W.toTestOverX).obj) :
    IsClopen {x : RankOneSpectrum W.test (W.pt.coord 1) ρ | ∀ s : P.P.V.unop.obj,
      letI := W.test.algebraMapB.toAlgebra
      letI := (W.toTestOverX.atRankOne x hρ hρ').test.algebraMapB.toAlgebra
      C.Y.cover.pullbackMap (W.toTestOverX.toRankOne x hρ hρ') (e (1 ⊗ₜ[𝓞 H] s)) =
        P.prescribedAt W.toTestOverX x hρ hρ' (1 ⊗ₜ[𝓞 H] s)} := by
  obtain ⟨d, hd, hde⟩ := chart_agreement_idempotent P v W e
  convert idempotent_value_clopen (U := W.toTestOverX) (ρ := ρ) d hd using 1
  ext x
  refine (hde (W.toTestOverX.toRankOne x hρ hρ')
    (W.toTestOverX.atRankOne_isFieldTest x hρ hρ')).trans ?_
  have he : (W.toTestOverX.toRankOne x hρ hρ').hom.toRingHom = x.residueMap :=
    x.residueFieldTestHom_toRingHom hρ hρ'
  rw [he]
  let n : x.CompletedResidueField → ℝ := fun a ↦ ‖a‖
  have hn := x.norm_residueMap d
  have h1 : n 1 = 1 := (congrArg n (map_one x.residueMap)).symm.trans
    ((x.norm_residueMap 1).trans (map_one x.seminorm))
  refine ⟨fun h ↦ hn.symm.trans ((congrArg n h).trans h1),
    fun h ↦ (IsIdempotentElem.eq_zero_or_one (hd.map x.residueMap)).resolve_left fun h0 ↦ ?_⟩
  have hz := (congrArg n h0).trans (show n 0 = 0 from norm_zero)
  exact zero_ne_one (hz.symm.trans (hn.trans h))

section

private theorem product_norm_le_iff (A : AdmissibleFamily M ρ)
    (f : BoundedProduct A) (r : ℝ) :
    BoundedProduct.norm A f ≤ r ↔ ∀ i, A.memberNorm i (f.val i) ≤ r := by
  obtain ⟨s, hs⟩ := f.property
  exact (csSup_le_iff ⟨s, Set.forall_mem_range.mpr hs⟩ (Set.range_nonempty _)).trans Set.forall_mem_range

private theorem member_norm_nonneg (A : AdmissibleFamily M ρ) (i : ℕ)
    (a : (A.member i).test.carrier) : 0 ≤ A.memberNorm i a :=
  Real.iSup_nonneg fun x ↦ apply_nonneg x.seminorm a

private theorem product_norm_nonneg (A : AdmissibleFamily M ρ) (f : BoundedProduct A) :
    0 ≤ BoundedProduct.norm A f :=
  (member_norm_nonneg A 0 _).trans ((product_norm_le_iff A f _).mp le_rfl 0)

private theorem quotient_norm_le (A : AdmissibleFamily M ρ) (f : BoundedProduct A) :
    quotientNorm A (Ideal.Quotient.mk (vanishingIdeal A) f) ≤ BoundedProduct.norm A f :=
  csInf_le ⟨0, fun _ ⟨g, _, he⟩ ↦ he.symm ▸ product_norm_nonneg A g⟩ ⟨f, rfl, rfl⟩

private theorem product_norm_mul_le (A : AdmissibleFamily M ρ) (f g : BoundedProduct A) :
    BoundedProduct.norm A (f * g) ≤ BoundedProduct.norm A f * BoundedProduct.norm A g := by
  refine (product_norm_le_iff A _ _).mpr fun i ↦ ?_
  have h := normalizedSpectralNorm_spec _ _ (A.isUnit_h i)
    ((A.member i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁
  exact (h.2.2.2.1 _ _).trans (mul_le_mul
    ((product_norm_le_iff A f _).mp le_rfl i) ((product_norm_le_iff A g _).mp le_rfl i)
    (member_norm_nonneg A i _) (product_norm_nonneg A f))

private theorem horizontal_boundary_isometric (A : AdmissibleFamily M ρ)
    (φ : HorizontalField H →+* (BoundedProduct A ⧸ vanishingIdeal A))
    (h : ∀ x, quotientNorm A (φ x) ≤ horizontalNorm H ρ x) (x : HorizontalField H) :
    quotientNorm A (φ x) = horizontalNorm H ρ x := by
  have h1 : quotientNorm A 1 = 1 := by
    simpa only [map_one, horizontalNorm, one_ne_zero, ite_false, HahnSeries.order_one, zpow_zero]
      using (familyBoundaryMap_spec A).2.2.1 1
  refine le_antisymm (h x) ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (φ x)
  refine le_csInf ⟨_, y, hy, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  by_cases hx : x = 0
  · rw [horizontalNorm, ite_eq_left hx]
    exact product_norm_nonneg A f
  have hmul (g : BoundedProduct A) (hg : Ideal.Quotient.mk (vanishingIdeal A) g = φ x⁻¹) :
      1 ≤ BoundedProduct.norm A f * BoundedProduct.norm A g := by
    have hu := quotient_norm_le A (f * g)
    rw [map_mul, hf, hg, ← map_mul, mul_inv_cancel₀ hx, map_one, h1] at hu
    exact hu.trans (product_norm_mul_le A f g)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (φ x⁻¹)
  have hf₀ : 0 < BoundedProduct.norm A f :=
    lt_of_le_of_ne (product_norm_nonneg A f) (fun he ↦ by
      have hu := hmul z hz
      rw [← he, zero_mul] at hu
      exact one_pos.not_ge hu)
  have hq : (BoundedProduct.norm A f)⁻¹ ≤ quotientNorm A (φ x⁻¹) := by
    refine le_csInf ⟨_, z, hz, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    exact (inv_le_iff_one_le_mul₀ hf₀).mpr (by rw [mul_comm]; exact hmul g hg)
  have hnorm : horizontalNorm H ρ x⁻¹ = (horizontalNorm H ρ x)⁻¹ := by
    have hne : HorizontalField.toLaurentSeries H x ≠ 0 := (map_ne_zero _).mpr hx
    have horder := HahnSeries.order_mul (inv_ne_zero hne) hne
    rw [inv_mul_cancel₀ hne, HahnSeries.order_one] at horder
    rw [horizontalNorm, horizontalNorm, ite_eq_right (inv_ne_zero hx), ite_eq_right hx, map_inv₀,
      eq_neg_of_add_eq_zero_left horder.symm, zpow_neg]
  have h' := hq.trans (h x⁻¹)
  rw [hnorm] at h'
  exact (inv_le_inv₀ hf₀ (by rw [horizontalNorm, ite_eq_right hx]; exact zpow_pos A.hρ₀ _)).mp h'

private theorem family_map_of_contractions (A B : AdmissibleFamily M ρ)
    (φ : ∀ i, A.member i ⟶ B.member i)
    (hφ : ∀ i a, B.memberNorm i ((φ i).hom.toRingHom a) ≤ A.memberNorm i a) :
    ∃ Φ : FamilyHom A B, (∀ i, Φ.memberHom i = (φ i).hom) ∧
      Φ.boundaryMap = RingHom.id _ ∧ Continuous Φ.toRingHom := by
  let q : BoundedProduct A →+* BoundedProduct B :=
    { toFun := fun x ↦ ⟨fun i ↦ (φ i).hom.toRingHom (x.val i), BoundedProduct.norm A x,
        fun i ↦ (hφ i _).trans ((product_norm_le_iff A x _).mp le_rfl i)⟩
      map_zero' := Subtype.ext (funext fun i ↦ map_zero (φ i).hom.toRingHom)
      map_one' := Subtype.ext (funext fun i ↦ map_one (φ i).hom.toRingHom)
      map_add' := fun x y ↦ Subtype.ext (funext fun i ↦ map_add (φ i).hom.toRingHom (x.val i) (y.val i))
      map_mul' := fun x y ↦ Subtype.ext (funext fun i ↦ map_mul (φ i).hom.toRingHom (x.val i) (y.val i)) }
  have hq (x : BoundedProduct A) : BoundedProduct.norm B (q x) ≤ BoundedProduct.norm A x :=
    (product_norm_le_iff B _ _).mpr fun i ↦
      (hφ i _).trans ((product_norm_le_iff A x _).mp le_rfl i)
  have hi (x : BoundedProduct A) (hx : x ∈ vanishingIdeal A) : q x ∈ vanishingIdeal B :=
    squeeze_zero (fun i ↦ member_norm_nonneg B i ((q x).val i)) (fun i ↦ hφ i (x.val i)) hx
  let Q := Ideal.Quotient.lift (vanishingIdeal A) ((Ideal.Quotient.mk (vanishingIdeal B)).comp q)
    (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hi x hx))
  have hm (x : BoundedProduct A) : Q (Ideal.Quotient.mk (vanishingIdeal A) x) =
      Ideal.Quotient.mk (vanishingIdeal B) (q x) := Ideal.Quotient.lift_mk _ _ _
  let ψ := Q.comp (familyBoundaryMap A)
  have hle (y : HorizontalField H) : quotientNorm B (ψ y) ≤ horizontalNorm H ρ y := by
    rw [← (familyBoundaryMap_spec A).2.2.1 y]
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (familyBoundaryMap A y)
    refine le_csInf ⟨_, f, hf, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have he : ψ y = Ideal.Quotient.mk (vanishingIdeal B) (q x) :=
      (congrArg Q hx).symm.trans (hm x)
    exact (congrArg (quotientNorm B) he).le.trans ((quotient_norm_le B (q x)).trans (hq x))
  have he : ψ = familyBoundaryMap B := by
    refine (existsUnique_familyBoundaryMap B).unique
      ⟨?_, ?_, horizontal_boundary_isometric B ψ hle⟩
      ⟨(familyBoundaryMap_spec B).1, (familyBoundaryMap_spec B).2.1, (familyBoundaryMap_spec B).2.2.1⟩
    · dsimp only [ψ, RingHom.comp_apply]
      rw [(familyBoundaryMap_spec A).1, hm]
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (funext fun i ↦
        congrArg (fun z ↦ z.coord 1) (φ i).map_pt))
    · intro b
      dsimp only [ψ, RingHom.comp_apply]
      rw [(familyBoundaryMap_spec A).2.1, hm]
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (funext fun i ↦
        RingHom.congr_fun (φ i).hom.commutes b))
  have hb (f : FamilyTestRing A) :
      familyBoundaryMap B ((familyTestToHorizontal A).toRingHom f) =
        Ideal.Quotient.mk (vanishingIdeal B) (q f.val) :=
    (congrFun (congrArg DFunLike.coe he.symm) _).trans
      ((congrArg Q ((familyTestToHorizontal_spec A).1 f)).trans (hm f.val))
  let f : FamilyTestRing A →+* FamilyTestRing B :=
    (q.comp (familyTestSubring A).subtype).codRestrict (familyTestSubring B)
      (fun x ↦ ⟨_, hb x⟩)
  refine ⟨⟨f, fun i ↦ (φ i).hom, RingHom.id _, continuous_id, fun _ _ ↦ rfl,
    RingHom.ext fun x ↦ (familyBoundaryMap_spec B).2.2.2
      (((familyTestToHorizontal_spec B).1 (f x)).trans (hb x).symm)⟩,
    fun _ ↦ rfl, rfl, ?_⟩
  let : MetricSpace (FamilyTestRing A) := inferInstanceAs (MetricSpace (familyTestSubring A))
  let : MetricSpace (FamilyTestRing B) := inferInstanceAs (MetricSpace (familyTestSubring B))
  apply (LipschitzWith.of_dist_le_mul (K := 1) (f := f) fun x y ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul]
  show BoundedProduct.norm B (q x.val - q y.val) ≤ BoundedProduct.norm A (x.val - y.val)
  rw [← map_sub]
  exact hq _

end
/-- Paper: Complete IV.1.5.1, pp. 388–389. Evaluate a family of charts
at both ends. On each chart the equality locus of the two sections of J
is clopen, so equality crosses any connected subset joining the ends. -/
theorem agreement_across_charts {A B : AdmissibleFamily M ρ}
    (v : ℕ → ChartPlace H) (hv : Function.Injective (fun i ↦ (v i).p))
    (W : ∀ i, IntegralLocalTest M (v i).w) (hu : ∀ i, IsUnit ((W i).pt.coord 1))
    (x : ∀ i, ChartEndpoint (v := v i) (W i) (A.member i) ρ)
    (y : ∀ i, ChartEndpoint (v := v i) (W i) (B.member i) ρ)
    (h : ∀ i, ∃ K, IsConnected K ∧ (x i).point ∈ K ∧ (y i).point ∈ K)
    {P : C.Normalization} (s : P.Tail A) (t : P.Tail B) :
    ∀ᶠ i in cofinite, s.Agrees i ↔ t.Agrees i := by
  have hn (i : ℕ) : Nontrivial (W i).test.carrier :=
    have := (x i).field.1.nontrivial
    (x i).map.hom.toRingHom.domain_nontrivial
  obtain ⟨D, hD, _, _⟩ := distinct_admissible v hv W hn hu A.hρ₀ A.hρ₁
  let E : AdmissibleFamily M ρ := .realize _ ⟨D, hD⟩
  have hcontract (i : ℕ) (a : (W i).test.carrier)
      (z : RankOneSpectrum (W i).test ((W i).pt.coord 1) ρ) : z.seminorm a ≤ E.memberNorm i a :=
    le_csSup ((normalizedSpectralNorm_spec _ _ (hu i)
      ((W i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁).1 a) ⟨z, rfl⟩
  obtain ⟨Φ, hΦ, hbΦ, hcΦ⟩ := family_map_of_contractions E A (fun i ↦ (x i).map)
    (fun i a ↦ (le_of_eq ((x i).norm a).symm).trans (hcontract i a (x i).point))
  obtain ⟨Ψ, hΨ, hbΨ, hcΨ⟩ := family_map_of_contractions E B (fun i ↦ (y i).map)
    (fun i a ↦ (le_of_eq ((y i).norm a).symm).trans (hcontract i a (y i).point))
  let r := P.chosenTail E
  filter_upwards [r.evaluate s (fun i ↦ (x i).map) Φ hΦ hbΦ hcΦ,
    r.evaluate t (fun i ↦ (y i).map) Ψ hΨ hbΨ hcΨ] with i hs ht
  obtain ⟨hr, hs, he₁⟩ := hs
  obtain ⟨_, ht, he₂⟩ := ht
  obtain ⟨d, hd, hde⟩ := chart_agreement_idempotent P (v i) (W i) (r.atIndex i hr)
  have hx : s.Agrees i ↔ (x i).point.seminorm d = 1 := by
    rw [tail_agrees_iff s i hs (x i).field, ← endpoint_idempotent (x i) (A.isUnit_h i) A.hρ₀ A.hρ₁ d hd,
      ← hde (x i).map (x i).field]
    exact ⟨fun hs b ↦ (he₁ b).trans (hs b), fun hs b ↦ (he₁ b).symm.trans (hs b)⟩
  have hy : t.Agrees i ↔ (y i).point.seminorm d = 1 := by
    rw [tail_agrees_iff t i ht (y i).field, ← endpoint_idempotent (y i) (B.isUnit_h i) B.hρ₀ B.hρ₁ d hd,
      ← hde (y i).map (y i).field]
    exact ⟨fun ht b ↦ (he₂ b).trans (ht b), fun ht b ↦ (he₂ b).symm.trans (ht b)⟩
  rw [hx, hy]
  obtain ⟨K, hK, hxK, hyK⟩ := h i
  have hc : IsClopen {z : RankOneSpectrum (W i).test ((W i).pt.coord 1) ρ | z.seminorm d = 1} :=
    idempotent_value_clopen (U := (W i).toTestOverX) d hd
  exact ⟨fun hx ↦ hK.isPreconnected.subset_isClopen hc ⟨_, hxK, hx⟩ hyK,
    fun hy ↦ hK.isPreconnected.subset_isClopen hc ⟨_, hyK, hy⟩ hxK⟩

namespace PrimeRows

variable {v : ℕ → ChartPlace H} (D : PrimeRows M ρ v)

/-- Paper: Complete IV.1.5.1, p. 388. The original mixed points extended
to the complete algebraically closed fields carrying the yᵢ. -/
structure Enlargement (A : AdmissibleFamily M ρ) where
  closed : ∀ i, letI := (D.field i).1.toField
                IsAlgClosed (D.y i).test.carrier
  x : AdmissibleFamily M ρ
  same : ∀ i, (x.member i).test = (D.y i).test
  extend : ∀ i, A.member i ⟶ x.member i
  field : ∀ i, RankOneFieldTest (x.member i)

section SmallPoint

-- The division and completion arguments here adapt the private torsion construction
-- in LocalChartTorsion. The input coordinate here is prescribed and nonzero.
private theorem complete_closure {K : Type u} [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] :
    ∃ (E : Type u) (_ : NormedField E) (_ : IsUltrametricDist E) (_ : CompleteSpace E)
      (_ : IsAlgClosed E) (ι : K →+* E), ∀ a, ‖ι a‖ = ‖a‖ := by
  let A := AlgebraicClosure K
  let : NormedField A := spectralNorm.normedField K A
  let : NormedAlgebra K A := spectralNorm.normedAlgebra K A
  have : IsUltrametricDist A :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := K) (L := A))
  let E := UniformSpace.Completion A
  let ι := (algebraMap A E).comp (algebraMap K A)
  have hi (a) : ‖ι a‖ = ‖a‖ := by rw [RingHom.comp_apply, norm_algebraMap', norm_algebraMap']
  have : CharZero E := (RingHom.charZero_iff ι.injective).mp inferInstance
  let : NontriviallyNormedField E :=
    { (inferInstance : NormedField E) with
      non_trivial := by
        obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := K)
        exact ⟨ι x, hx.trans_eq (hi x).symm⟩ }
  have : IsUltrametricDist E := IsUltrametricDist.of_normedAlgebra A
  have : IsAlgClosed E := IsAlgClosed.of_denseRange (K := A) UniformSpace.Completion.denseRange_coe
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, ι, hi⟩

variable {L : Type u} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]

/-- A positive-degree distinguished polynomial has a root in its disc.
The coefficient estimate is the root bound of Tau Ceti, PowerSeries/RootBound. -/
private theorem distinguished_root {r : ℝ} (hr : 0 < r) {s : ℕ} (hs : s ≠ 0)
    {f : PowerSeries L} (hd : TauCeti.PowerSeries.IsDistinguished r s f)
    (hf : f.IsRestricted r) : ∃ x : L, ‖x‖ ≤ r ∧ f.evalAt x = 0 := by
  obtain ⟨e, P, he, hm, heq⟩ := hd.exists_isUnit_isMonicOfDegree_mul_eq
    hd.coeff_ne_zero.isUnit hr hf
  have hP := TauCeti.PowerSeries.IsDistinguished.of_isUnit_mul
    (g := (P : PowerSeries L)) (heq.symm ▸ hd) hr he
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P (fun h ↦ hs (hm.natDegree_eq.symm.trans
    (Polynomial.natDegree_eq_of_degree_eq_some h)))
  obtain ⟨i, hi, hxi⟩ := hm.monic.exists_apply_pow_le_apply_coeff_of_eval_eq_zero norm_nonneg
    norm_mul_le (MulHomClass.isPowMul normHom) IsUltrametricDist.isNonarchimedean_norm hx
  rw [hm.natDegree_eq] at hi hxi
  have hcoeff : ‖P.coeff i‖ * r ^ i ≤ r ^ s := by
    have h := PowerSeries.le_gaussNorm norm r (P : PowerSeries L) hP.hasGaussNorm i
    rw [← hP.norm_coeff_mul_pow_eq, Polynomial.coeff_coe, Polynomial.coeff_coe,
      ← hm.natDegree_eq, Polynomial.coeff_natDegree, hm.monic, norm_one, one_mul] at h
    rwa [hm.natDegree_eq] at h
  have hxr : ‖x‖ ≤ r := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le (Nat.sub_ne_zero_of_lt hi)).mp
    apply (mul_le_mul_iff_left₀ (pow_pos hr i)).mp
    rw [← pow_add, Nat.sub_add_cancel hi.le]
    exact (mul_le_mul_of_nonneg_right hxi (pow_nonneg hr.le i)).trans hcoeff
  refine ⟨x, hxr, ?_⟩
  have her : (e : PowerSeries L).IsRestricted r := e.property
  rw [← heq, her.evalAt_mul (TauCeti.PowerSeries.isRestricted_polynomial P) hxr,
    PowerSeries.evalAt_coe, Polynomial.coe_aeval_eq_eval, hx, mul_zero]

/-- Choose a closed disc of radius less than one on which a unit coefficient
dominates the constant term. Preparation then gives a positive-degree factor. -/
private theorem small_series_root (a : ℕ → L) (ha : ∀ i, ‖a i‖ ≤ 1) (h₀ : ‖a 0‖ < 1)
    (h₁ : ∃ i, ‖a i‖ = 1) :
    ∃ x : L, ‖x‖ < 1 ∧ HasSum (fun i ↦ a i * x ^ i) 0 := by
  obtain ⟨i, hi⟩ := h₁
  have hc : Continuous (fun r : ℝ ↦ r ^ i) := continuous_id.pow i
  have hnear : ∀ᶠ r : ℝ in nhds 1, ‖a 0‖ < r ^ i :=
    (hc.tendsto 1).eventually (lt_mem_nhds (by simpa only [one_pow] using h₀))
  have hpos : ∀ᶠ r : ℝ in nhds 1, 0 < r := Ioi_mem_nhds zero_lt_one
  have hlt : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), r < 1 := self_mem_nhdsWithin
  obtain ⟨r, hr, hr', hri⟩ := (hlt.and ((hpos.and hnear).filter_mono nhdsWithin_le_nhds)).exists
  let P := PowerSeries.mk a
  have hP : P ≠ 0 := by
    intro h
    have hh : a i = 0 := (PowerSeries.coeff_mk i a).symm.trans
      ((congrArg (PowerSeries.coeff i) h).trans (map_zero _))
    rw [hh, norm_zero] at hi
    exact zero_ne_one hi
  have hres : P.IsRestricted r := by
    rw [PowerSeries.isRestricted_iff']
    simp only [P, PowerSeries.coeff_mk]
    exact squeeze_zero (fun j ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr'.le _))
      (fun j ↦ mul_le_of_le_one_left (pow_nonneg hr'.le _) (ha j))
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr'.le hr)
  obtain ⟨s, hs⟩ := TauCeti.PowerSeries.exists_isDistinguished hr' hres hP
  have hs₀ : s ≠ 0 := by
    intro h
    have hle := PowerSeries.le_gaussNorm norm r P hs.hasGaussNorm i
    rw [← hs.norm_coeff_mul_pow_eq, h, pow_zero, mul_one] at hle
    simp only [P, PowerSeries.coeff_mk, hi, one_mul] at hle
    exact hri.not_ge hle
  obtain ⟨x, hx, he⟩ := distinguished_root hr' hs₀ hs hres
  refine ⟨x, hx.trans_lt hr, ?_⟩
  have h := hres.hasSum_evalAt hx
  rw [he] at h
  simpa only [P, PowerSeries.coeff_mk, smul_eq_mul] using h

-- Choose divisions successively at factorial indices, then restrict to every divisor.
private theorem compatible_divisions {E : Type*} (d : ℕ → E → E)
    (hm : ∀ n m x, d (n * m) x = d n (d m x))
    (hs : ∀ n, 0 < n → Function.Surjective (d n)) (x : E) :
    ∃ y : ℕ+ → E, (∀ n m : ℕ+, y n = d m.val (y (n * m))) ∧ y 1 = x := by
  choose u hu using fun (n : ℕ) (e : E) ↦ hs (n + 1) (Nat.succ_pos n) e
  let z := Nat.rec (motive := fun _ ↦ E) x u
  have step (n : ℕ) : d (n + 1) (z (n + 1)) = z n := hu n (z n)
  let a (n : ℕ) := n.factorial
  have ha (n : ℕ+) : (n : ℕ) ∣ a n := Nat.dvd_factorial n.pos le_rfl
  let y (n : ℕ+) := d (a n / n) (z n)
  have hy (n : ℕ+) (k : ℕ) (hk : n.val ≤ k) (m : ℕ) (he : n.val * m = a k) :
      y n = d m (z k) := by
    induction k, hk using Nat.le_induction generalizing m with
    | base =>
      have h : a n / n.val = m := by rw [← he, Nat.mul_div_cancel_left _ n.pos]
      exact congrArg (fun t ↦ d t (z n)) h
    | succ k hk ih =>
      have e : a (k + 1) = a k * (k + 1) := by
        dsimp only [a]
        rw [Nat.factorial_succ]
        ac_rfl
      have hd : n.val ∣ a k := Nat.dvd_factorial n.pos hk
      obtain ⟨q, hq⟩ := hd
      have hm' : m = q * (k + 1) := Nat.eq_of_mul_eq_mul_left n.pos (by
        rw [he, e, hq, mul_assoc])
      rw [hm', hm, step, ih q hq.symm]
  refine ⟨y, fun n m ↦ ?_, ?_⟩
  · have h := hy n (n * m).val (Nat.le_mul_of_pos_right _ m.pos)
      (m.val * (a (n * m).val / (n * m).val)) (by
        rw [← mul_assoc, ← PNat.mul_coe, Nat.mul_div_cancel' (ha (n * m))])
    rw [hm] at h
    exact h
  · simp only [y, a, PNat.val_ofNat, Nat.div_one, Nat.factorial_one]
    exact step 0

private theorem nil_norm_lt_one {x : L} (hx : IsTopologicallyNilpotent x) : ‖x‖ < 1 := by
  obtain ⟨n, hn⟩ := (hx.eventually_mem (Metric.ball_mem_nhds (0 : L) zero_lt_one)).exists
  rw [Metric.mem_ball, dist_zero_right, norm_pow] at hn
  exact lt_of_not_ge fun h ↦ hn.not_ge (one_le_pow₀ h)

private def divisionAction (M : IntegralModel c) (S : UniformTateTest (𝓞 H)) (n : ℕ)
    (x : {y : S.carrier // IsTopologicallyNilpotent y}) :
    {y : S.carrier // IsTopologicallyNilpotent y} :=
  ⟨S.evalFormalEndo (M.action.act (n : 𝓞 F)) x.val x.property,
    S.evalFormalEndo_isTopologicallyNilpotent _ _ _⟩

private theorem division_mul (S : UniformTateTest (𝓞 H)) (n m : ℕ)
    (x : {y : S.carrier // IsTopologicallyNilpotent y}) :
    divisionAction M S (n * m) x = divisionAction M S n (divisionAction M S m x) := by
  apply Subtype.ext
  dsimp only [divisionAction]
  rw [Nat.cast_mul, M.action.act_mul, S.evalFormalEndo_comp]

private theorem division_surjective (M : IntegralModel c)
    (π : L) (hπ : ‖π‖ < 1) (hπ' : π ≠ 0) (φ : 𝓞 H →+* L) (hφ : ∀ b, ‖φ b‖ ≤ 1)
    (n : ℕ) (hn : ∃ i, ‖φ (PowerSeries.coeff i (M.action.act (n : 𝓞 F)).toPowerSeries)‖ = 1) :
    Function.Surjective (divisionAction M (normedFieldTest L π hπ hπ' φ hφ) n) := by
  let S := normedFieldTest L π hπ hπ' φ hφ
  let e := M.action.act (n : 𝓞 F)
  let b (i : ℕ) := φ (PowerSeries.coeff i e.toPowerSeries)
  have h0 : b 0 = 0 := by
    dsimp only [b]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      e.zero_constantCoeff, map_zero]
  intro y
  let t : L := y.val
  let a (i : ℕ) : L := if i = 0 then -t else b i
  have hy : ‖t‖ < 1 := nil_norm_lt_one (x := t) y.property
  have ha : ‖a 0‖ < 1 := by simpa only [a, ite_true, norm_neg] using hy
  have hb (i) : ‖a i‖ ≤ 1 := by
    by_cases h : i = 0
    · subst i; exact ha.le
    · simp only [a, ite_eq_right h]; exact hφ _
  obtain ⟨j, hj⟩ : ∃ j, ‖b j‖ = 1 := hn
  have hj' : j ≠ 0 := fun h ↦ by rw [h, h0, norm_zero] at hj; exact zero_ne_one hj
  obtain ⟨x, hx, hs⟩ := small_series_root a hb ha ⟨j, by simp only [a, ite_eq_right hj', hj]⟩
  have hx' : IsTopologicallyNilpotent x := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
  refine ⟨⟨x, hx'⟩, Subtype.ext ?_⟩
  have ht : HasSum (fun i ↦ b i * x ^ i) t := by
    rw [← hasSum_nat_add_iff' 1] at hs ⊢
    simpa only [a, Finset.sum_range_one, Nat.succ_ne_zero, ite_false, ite_true,
      pow_zero, mul_one, zero_sub, neg_neg, h0, sub_zero] using hs
  exact (S.hasSum_evalFormalEndo e x hx').unique ht

-- A unit of the coefficient valuation ring still has norm one in any bounded
-- extension. This avoids imposing a specific normalization on the local field.
private theorem norm_of_local_unit {w : ChartPlace H} (ι : w.w.adicCompletion H →+* L)
    (hi : ∀ a ∈ w.w.adicCompletionIntegers H, ‖ι a‖ ≤ 1)
    {b : 𝓞 H} (hb : IsUnit (algebraMap (𝓞 H) (w.w.adicCompletionIntegers H) b)) :
    ‖ι (algebraMap (𝓞 H) (w.w.adicCompletion H) b)‖ = 1 := by
  let f := ι.comp (w.w.adicCompletionIntegers H).subtype
  have h (a : w.w.adicCompletionIntegers H) : ‖f a‖ ≤ 1 := hi a a.property
  refine le_antisymm (h (algebraMap (𝓞 H) (w.w.adicCompletionIntegers H) b)) ?_
  have hh := mul_le_of_le_one_right (norm_nonneg (f (hb.unit : w.w.adicCompletionIntegers H)))
    (h ↑hb.unit⁻¹)
  rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one] at hh
  exact hh

private theorem prime_coefficient (w : ChartPlace H) (M : IntegralModel c) :
    ∃ j, IsUnit (algebraMap (𝓞 H) (w.w.adicCompletionIntegers H)
      (PowerSeries.coeff j (M.action.act (w.p : 𝓞 F)).toPowerSeries)) := by
  let q := w.w.under (𝓞 F)
  obtain ⟨s⟩ := localGround_nonempty g (v := q) (w := w.w) ⟨rfl⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (q.adicCompletionIntegers F)
  obtain ⟨r, u, _, _, _, hu, he⟩ := divisionStep_height w M q s ϖ hϖ
  let j := w.p ^ r
  have hj : 0 < j := pow_pos w.prime.pos _
  have hb : IsLocalRing.residue _ (PowerSeries.coeff j (divisionStep w M)) =
      PowerSeries.coeff 1 u := by
    rw [← PowerSeries.coeff_map, he, PowerSeries.coeff_subst_X_pow hj.ne', ite_eq_left dvd_rfl,
      Nat.div_self hj, Algebra.algebraMap_self_apply]
  rw [divisionStep, localDiscMap, PowerSeries.coeff_map] at hb
  refine ⟨j, IsLocalRing.notMem_maximalIdeal.mp ?_⟩
  rw [← IsLocalRing.residue_eq_zero_iff, hb]
  exact hu.ne_zero

private theorem all_divisions (w : ChartPlace H) (M : IntegralModel c)
    (ι : w.w.adicCompletion H →+* L) (hi : ∀ a ∈ w.w.adicCompletionIntegers H, ‖ι a‖ ≤ 1)
    (π : L) (hπ : ‖π‖ < 1) (hπ' : π ≠ 0)
    (φ : 𝓞 H →+* L) (hφ : ∀ b, ‖φ b‖ ≤ 1)
    (he : ι.comp (algebraMap (𝓞 H) (w.w.adicCompletion H)) = φ)
    (m : ℕ) (hm : 0 < m) :
    Function.Surjective (divisionAction M (normedFieldTest L π hπ hπ' φ hφ) m) := by
  have hu (b : 𝓞 H) (hb : IsUnit (algebraMap (𝓞 H) (w.w.adicCompletionIntegers H) b)) :
      ‖φ b‖ = 1 := by
    rw [← he]
    exact norm_of_local_unit (w := w) ι hi hb
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hd : w.p ∣ m
    · obtain ⟨k, rfl⟩ := hd
      have hk : 0 < k := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at hm; omega)
      have hs := ih k (by simpa only [one_mul] using
        Nat.mul_lt_mul_of_pos_right w.prime.one_lt hk) hk
      obtain ⟨j, hj⟩ := prime_coefficient w M
      have hp := division_surjective M π hπ hπ' φ hφ w.p ⟨j, hu _ hj⟩
      intro y
      obtain ⟨z, rfl⟩ := hp y
      obtain ⟨x, rfl⟩ := hs z
      exact ⟨x, division_mul _ _ _ _⟩
    · apply division_surjective
      refine ⟨1, hu _ ?_⟩
      have : Fact w.p.Prime := ⟨w.prime⟩
      rw [M.action.coeff_one_act, map_natCast, map_natCast]
      exact w.w.isUnit_natCast_adicCompletionIntegers w.p w.above hd

-- Prescribing p² makes the point punctured already at the first coordinate.
private theorem square_tower (w : ChartPlace H) (M : IntegralModel c)
    (ι : w.w.adicCompletion H →+* L) (hi : ∀ a ∈ w.w.adicCompletionIntegers H, ‖ι a‖ ≤ 1)
    (hp : ‖(w.p : L)‖ < 1) (hp' : (w.p : L) ≠ 0)
    (φ : 𝓞 H →+* L) (hφ : ∀ b, ‖φ b‖ ≤ 1)
    (he : ι.comp (algebraMap (𝓞 H) (w.w.adicCompletion H)) = φ) :
    let S := normedFieldTest L _ hp hp' φ hφ
    ∃ y : PuncturedTowerPoint M.action S, y.coord 1 = (w.p : S.carrier) ^ 2 := by
  intro S
  have hn : IsTopologicallyNilpotent ((w.p : L) ^ 2) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hp (by decide))
  let t : {x : S.carrier // IsTopologicallyNilpotent x} := ⟨(w.p : L) ^ 2, hn⟩
  obtain ⟨y, hy, hy₁⟩ := compatible_divisions (divisionAction M S) (division_mul S)
    (all_divisions w M ι hi _ hp hp' φ hφ he) t
  have hu : IsUnit (y 1).val := by
    rw [hy₁]
    exact hp'.isUnit.pow 2
  exact ⟨⟨fun n ↦ (y n).val, fun n ↦ (y n).property, fun n m ↦ congrArg Subtype.val (hy n m),
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self 1)) hu⟩,
    congrArg Subtype.val hy₁⟩

-- On the smaller disc the linear term strictly dominates all other terms of [p].
private theorem norm_prime_step (S : UniformTateTest (𝓞 H)) {t : S.carrier}
    (z : RankOneSpectrum S t ρ) (p : ℕ) (hp : z.seminorm (p : S.carrier) < 1)
    (y : S.carrier) (hy : IsTopologicallyNilpotent y) (h₀ : 0 < z.seminorm y)
    (hlt : z.seminorm y < z.seminorm (p : S.carrier)) :
    z.seminorm (S.evalFormalEndo (M.action.act (p : 𝓞 F)) y hy) =
      z.seminorm (p : S.carrier) * z.seminorm y := by
  let a := M.action.act (p : 𝓞 F)
  let f := fun k : ℕ ↦ S.algebraMapB (PowerSeries.coeff k a.toPowerSeries) * y ^ k
  have h1 : z.seminorm (f 1) = z.seminorm (p : S.carrier) * z.seminorm y := by
    simp only [f, a, M.action.coeff_one_act, map_natCast, pow_one, map_mul]
  have he : ∀ᶠ s : Finset ℕ in atTop, z.seminorm (∑ k ∈ s, f k) =
      z.seminorm (p : S.carrier) * z.seminorm y := by
    filter_upwards [eventually_ge_atTop ({1} : Finset ℕ)] with s hs
    have hm : 1 ∈ s := hs (Finset.mem_singleton_self _)
    refine (z.isNonarchimedean.apply_sum_eq_of_lt f (fun _ ↦ map_neg_eq_map _ _) hm ?_).trans h1
    intro j _ hj
    rw [h1]
    by_cases hj₀ : j = 0
    · subst j
      simpa only [f, PowerSeries.coeff_zero_eq_constantCoeff_apply, a.zero_constantCoeff,
        map_zero, zero_mul] using mul_pos (h₀.trans hlt) h₀
    simp only [f, map_mul, map_pow]
    calc
      _ ≤ z.seminorm y ^ j :=
        mul_le_of_le_one_left (pow_nonneg h₀.le _) (z.le_one_on_plus _ (S.map_mem_plus _))
      _ ≤ z.seminorm y ^ 2 := pow_le_pow_of_le_one h₀.le (hlt.trans hp).le (by omega)
      _ < _ := by rw [sq]; exact mul_lt_mul_of_pos_right hlt h₀
  exact tendsto_nhds_unique ((z.continuous_seminorm.tendsto _).comp (S.hasSum_evalFormalEndo a y hy))
    (tendsto_const_nhds.congr' (he.mono fun _ h ↦ h.symm))

private theorem square_bounds {S : UniformTateTest (𝓞 H)} {t : S.carrier}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (p : ℕ) (ht : t = (p : S.carrier) ^ 2)
    (z : RankOneSpectrum S t ρ) :
    ρ < z.seminorm (p : S.carrier) ∧ z.seminorm (p : S.carrier) < 1 := by
  have he : z.seminorm (p : S.carrier) ^ 2 = ρ := by rw [← map_pow, ← ht, z.normalized]
  have hp : z.seminorm (p : S.carrier) < 1 :=
    lt_of_not_ge fun h ↦ hρ'.not_ge (he ▸ one_le_pow₀ h)
  have hp₀ : 0 < z.seminorm (p : S.carrier) :=
    (apply_nonneg z.seminorm _).lt_of_ne fun h ↦ by
      rw [← h, zero_pow (by decide : 2 ≠ 0)] at he
      exact hρ.ne he
  exact ⟨he.symm.trans_lt (pow_lt_self_of_lt_one₀ hp₀ hp (by decide)), hp⟩

-- Every [p]-iterate stays nonzero and strictly below |p|, excluding logarithm zeros.
private theorem square_log_unit (w : ChartPlace H) (W : LocalTestOverX M w.w)
    (hf : IsField W.test.carrier) (ht : W.pt.coord 1 = (w.p : W.test.carrier) ^ 2)
    (hρ : 0 < ρ) (hρ' : ρ < 1) : IsUnit (evalIdealLog W (W.pt.coord 1)) := by
  let := hf.toField
  have hu : IsUnit (W.pt.coord 1) := by
    rw [ht, ← map_natCast W.toH]
    exact ((Nat.cast_ne_zero.mpr w.prime.ne_zero : (w.p : H) ≠ 0).isUnit.map W.toH).pow 2
  obtain ⟨z⟩ := chart_spectrum_nonempty W.toTestOverX hu hρ hρ'
  obtain ⟨hlt, hp⟩ := square_bounds hρ hρ' w.p ht z
  let p := pUnit F w.p w.prime
  have hm : algebraMap (𝓞 F) F (w.p : 𝓞 F) = (1 : ℕ+) * (p : F) := by
    simp only [p, map_natCast, PNat.val_ofNat, Nat.cast_one, one_mul, pUnit, Units.val_mk0]
  have h (j : ℕ) : 0 < z.seminorm ((p ^ j • W.pt).coord 1) ∧
      z.seminorm ((p ^ j • W.pt).coord 1) < z.seminorm (w.p : W.test.carrier) := by
    induction j with
    | zero => simpa only [pow_zero, one_smul, z.normalized] using And.intro hρ hlt
    | succ j ih =>
      let x := p ^ j • W.pt
      have he : ((p ^ (j + 1)) • W.pt).coord 1 =
          W.test.evalFormalEndo (M.action.act (w.p : 𝓞 F)) (x.coord 1) (x.isTopologicallyNilpotent 1) := by
        rw [pow_succ', mul_smul]
        simpa only [one_mul] using scalarAct_coord_of_mul_eq M W.test x p hm 1
      rw [he, norm_prime_step W.test z w.p hp _ _ ih.1 ih.2]
      exact ⟨mul_pos (hρ.trans hlt) ih.1, (mul_le_of_le_one_left ih.1.le hp.le).trans_lt ih.2⟩
  refine isUnit_iff_ne_zero.mpr fun hz ↦ ?_
  obtain ⟨j, hj⟩ := torsion_of_log_zero w W hf hz
  exact (h j).1.ne' ((congrArg z.seminorm hj).trans (map_zero _))

private theorem closed_extension {w : HeightOneSpectrum (𝓞 H)} (W : LocalTestOverX M w)
    (hf : RankOneFieldTest W.toTestOverX) (hu : IsUnit (W.pt.coord 1))
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ (E : Type u) (_ : NormedField E) (_ : IsUltrametricDist E) (_ : CompleteSpace E)
      (_ : IsAlgClosed E) (f : W.test.carrier →+* E),
      Continuous f ∧ ∀ a ∈ W.test.plus, ‖f a‖ ≤ 1 := by
  have := hf.1.nontrivial
  obtain ⟨z⟩ := chart_spectrum_nonempty W.toTestOverX hu hρ hρ'
  let K := z.CompletedResidueField
  have hn : ∃ t : K, 1 < ‖t‖ :=
    ⟨(z.residueMap (W.pt.coord 1))⁻¹, by
      rw [norm_inv, z.norm_residueMap, z.normalized]
      exact (one_lt_inv₀ hρ).mpr hρ'⟩
  let _ : NontriviallyNormedField K := .mk hn
  have : IsUltrametricDist K := z.isUltrametricDist_completedResidueField
  have : CharZero K := (RingHom.charZero_iff (z.residueMap.comp W.toH).injective).mp inferInstance
  obtain ⟨E, _, _, _, _, ι, hi⟩ := complete_closure (K := K)
  have hc : Continuous ι := (Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, ← map_sub, hi, dist_eq_norm]).continuous
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, ι.comp z.residueMap,
    hc.comp z.continuous_residueMap, fun a ha ↦ ?_⟩
  rw [RingHom.comp_apply, hi, z.norm_residueMap]
  exact z.le_one_on_plus a ha

private theorem normed_test_field (π : L) (hπ : ‖π‖ < 1) (hπ' : π ≠ 0)
    (φ : 𝓞 H →+* L) (hφ : ∀ b, ‖φ b‖ ≤ 1)
    (y : PuncturedTowerPoint M.action (normedFieldTest L π hπ hπ' φ hφ)) :
    RankOneFieldTest (M := M) ⟨normedFieldTest L π hπ hπ' φ hφ, y⟩ := by
  refine ⟨Field.toIsField L, ?_, ?_⟩
  · apply SetLike.ext
    intro a
    exact (Huber.mem_powerBoundedSubring.trans
      (Huber.isPowerBounded_iff_norm_le_one (K := L) (x := a))).symm
  · suffices ∀ a : L, ‖a‖ ≤ 1 ∨ ‖Ring.inverse a‖ ≤ 1 from this
    intro a
    rcases le_or_gt ‖a‖ 1 with ha | ha
    · exact Or.inl ha
    · rw [Ring.inverse_eq_inv, norm_inv]
      exact Or.inr (inv_lt_one_of_one_lt₀ ha).le

private theorem enlarge_member (w : ChartPlace H) (U : TestOverX M)
    (hf : RankOneFieldTest U) (hu : IsUnit (U.pt.coord 1))
    (hm : ∃ W : LocalTestOverX M w.w, W.toTestOverX = U) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ (Y : InvertibleLogTest M w.w) (fy : RankOneFieldTest Y.toTestOverX) (_ : U.test ⟶ Y.test),
      (letI := fy.1.toField; IsAlgClosed Y.test.carrier) ∧
      Y.pt.coord 1 = (w.p : Y.test.carrier) ^ 2 := by
  obtain ⟨W, rfl⟩ := hm
  obtain ⟨E, nE, _, _, hE, f, hc, hb⟩ := closed_extension W hf hu hρ hρ'
  let ι := f.comp W.toK
  have hi : Continuous ι := hc.comp W.continuous_toK
  have hι (a) (ha : a ∈ w.w.adicCompletionIntegers H) : ‖ι a‖ ≤ 1 :=
    hb _ (W.toK_map_plus a ha)
  have hp : ‖(w.p : E)‖ < 1 := by
    have hv := (w.w.valuedAdicCompletion_eq_valuation (K := H) (w.p : 𝓞 H)).trans_lt
      ((w.w.valuation_lt_one_iff_mem (K := H) _).mpr w.above)
    have hn : IsTopologicallyNilpotent (algebraMap (𝓞 H) (w.w.adicCompletion H) (w.p : 𝓞 H)) :=
      Valued.tendsto_zero_pow_of_v_lt_one hv
    exact nil_norm_lt_one (by simpa only [map_natCast] using hn.map hi)
  have hp' : (w.p : E) ≠ 0 := by
    rw [← map_natCast ι]
    exact (map_ne_zero_iff _ ι.injective).mpr (Nat.cast_ne_zero.mpr w.prime.ne_zero)
  let φ := f.comp W.test.algebraMapB
  have hφ (b) : ‖φ b‖ ≤ 1 := hb _ (W.test.map_mem_plus b)
  have he : ι.comp (algebraMap (𝓞 H) (w.w.adicCompletion H)) = φ := by
    dsimp only [ι]
    rw [RingHom.comp_assoc, W.toK_comp_algebraMapB]
  let S := normedFieldTest E _ hp hp' φ hφ
  obtain ⟨y, hy⟩ := square_tower w M ι hι hp hp' φ hφ he
  let Z : LocalTestOverX M w.w := ⟨⟨S, y⟩, ι, hi, hι, he⟩
  have hz : RankOneFieldTest Z.toTestOverX := normed_test_field _ hp hp' φ hφ y
  let Y : InvertibleLogTest M w.w :=
    ⟨Z, hz.1.nontrivial, square_log_unit w Z hz.1 hy hρ hρ'⟩
  refine ⟨Y, hz, ⟨f, hc, hb, rfl⟩, ?_, hy⟩
  -- Splitting depends only on the ring, even when the field is rebuilt from IsField.
  exact @IsAlgClosed.mk Y.test.carrier hz.1.toField (@IsAlgClosed.splits E nE.toField hE)

end SmallPoint

/-- Paper: Complete IV.1.5.1, p. 388. Enlarge and choose a small
non-torsion point and its compatible division coordinates on each field. -/
theorem enlarge (A : AdmissibleFamily M ρ) (hv : Function.Injective (fun i ↦ (v i).p))
    (hf : ∀ i, RankOneFieldTest (A.member i))
    (hm : ∀ i, ∃ W : LocalTestOverX M (v i).w, W.toTestOverX = A.member i) :
    ∃ D : PrimeRows M ρ v, Nonempty (D.Enlargement A) ∧
      ∀ i, ∀ z : RankOneSpectrum (D.y i).test ((D.y i).pt.coord 1) ρ,
        ρ < z.seminorm ((v i).p : (D.y i).test.carrier) := by
  choose Y fy φ hclosed hs using fun i ↦
    enlarge_member (v i) (A.member i) (hf i) (A.isUnit_h i) (hm i) A.hρ₀ A.hρ₁
  let D : PrimeRows M ρ v := ⟨A.hρ₀, A.hρ₁, hv, Y, fy⟩
  let X (i : ℕ) : IntegralLocalTest M (v i).w :=
    { (Y i).toLocalTestOverX.integral with pt := (A.member i).pt.map (φ i) }
  have hu (i : ℕ) : IsUnit ((X i).pt.coord 1) := (A.isUnit_h i).map (φ i).toRingHom
  obtain ⟨B, hB, _, _⟩ := distinct_admissible v hv X (fun i ↦ (fy i).1.nontrivial) hu A.hρ₀ A.hρ₁
  let x : AdmissibleFamily M ρ := .realize (fun i ↦ (X i).toTestOverX) ⟨B, hB⟩
  exact ⟨D, ⟨⟨hclosed, x, fun _ ↦ rfl, fun i ↦ ⟨φ i, rfl⟩, fy⟩⟩,
    fun i z ↦ (square_bounds A.hρ₀ A.hρ₁ (v i).p (hs i) z).1⟩

section Arc

/- Complete IV.1.5.1, pp. 388–389. We construct the two branches of the arc
on the ordinary root tower before transporting them to division coordinates.
At each finite level polynomial splitting determines the Gauss seminorm,
and the radius at level zero parametrizes the whole branch. Compactness
gives simultaneous representatives at all levels. This implements the
disc argument of IV.1.4.2.1 (p. 386) directly, without passing to the tilt. -/

/-- Analytic input on the ordinary p-power root disc. Neither the formal
group nor any coordinate on the division tower occurs in this statement. -/
private def RootDiscArc : Prop :=
  ∀ {B : Type u} [CommRing B] (K : UniformTateTest B) (hf : IsField K.carrier)
    (_ : K.plus = Huber.powerBoundedSubring K.carrier)
    (_ : ∀ x : K.carrier, x ∈ K.plus ∨ Ring.inverse x ∈ K.plus)
    (_ : letI := hf.toField; IsAlgClosed K.carrier)
    (p : ℕ) (_ : p.Prime) (a b : ℕ → K.carrier)
    (_ : Huber.IsPseudoUniformizer (a 0)) (_ : Huber.IsPseudoUniformizer (b 0))
    (_ : ∀ i, a (i + 1) ^ p = a i) (_ : ∀ i, b (i + 1) ^ p = b i)
    (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < 1),
    ∃ (S : UniformTateTest B) (ι : K ⟶ S) (t : ℕ → S.carrier) (x y : S ⟶ K),
      ι ≫ x = 𝟙 K ∧ ι ≫ y = 𝟙 K ∧
      (∀ n, IsTopologicallyNilpotent (t n)) ∧
      (∀ n, t (n + 1) ^ p = t n) ∧
      (∀ n, x.toRingHom (t n) = a n) ∧ (∀ n, y.toRingHom (t n) = b n) ∧
      ∀ h : S.carrier, IsTopologicallyNilpotent h →
        IsUnit (x.toRingHom h) → IsUnit (y.toRingHom h) →
        ∃ (W : UniformTateTest B) (q : S ⟶ W) (f g : W ⟶ K)
          (r s : RankOneSpectrum W (q.toRingHom h) ρ),
          IsUnit (q.toRingHom h) ∧ q ≫ f = x ∧ q ≫ g = y ∧
          (∀ z, r.seminorm z = normalizedSpectralNorm K (x.toRingHom h) ρ (f.toRingHom z)) ∧
          (∀ z, s.seminorm z = normalizedSpectralNorm K (y.toRingHom h) ρ (g.toRingHom z)) ∧
          Nonempty (Path r s)

section Disc
open scoped ENNReal
open Polynomial
variable {L J : Type u} [NontriviallyNormedField L] [IsUltrametricDist L] [IsAlgClosed L]
local notation "Fns" J:max L:max => lp (fun _ : J ↦ L) ∞

-- Work in bounded functions throughout. An ultrafilter gives a multiplicative
-- seminorm even before restricting to the closed algebra of disc functions.
private def discConst (J : Type u) : L →+* Fns J L where
  toFun a := ⟨fun _ ↦ a, memℓp_infty_iff.mpr ⟨‖a‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def discEval (j : J) : Fns J L →+* L where
  toFun f := f j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def boundedNorm (f : Fns J L) (j : J) : Set.Icc (0 : ℝ) ‖f‖ :=
  ⟨‖f j‖, norm_nonneg _, lp.norm_apply_le_norm ENNReal.top_ne_zero f j⟩

private theorem disc_limit (q : Ultrafilter J) (f : Fns J L) :
    Tendsto (fun j ↦ ‖discEval j f‖) q
      (𝓝 (Ultrafilter.extend (boundedNorm f) q).val) := by
  have h := ((continuous_ultrafilter_extend (boundedNorm f)).subtypeVal.tendsto q).comp
    q.tendsto_pure_self
  simp only [Function.comp_def, ultrafilter_extend_pure] at h
  exact h

private def discVal (q : Ultrafilter J) : MulRingSeminorm (Fns J L) where
  toFun f := (Ultrafilter.extend (boundedNorm f) q).val
  map_zero' := tendsto_nhds_unique (disc_limit q 0) (by
    simp only [map_zero, norm_zero]; exact tendsto_const_nhds)
  map_one' := tendsto_nhds_unique (disc_limit q 1) (by
    simp only [map_one, norm_one]; exact tendsto_const_nhds)
  map_mul' f g := tendsto_nhds_unique (disc_limit q (f * g)) (by
    simp only [map_mul, norm_mul]; exact (disc_limit q f).mul (disc_limit q g))
  neg' f := tendsto_nhds_unique (disc_limit q (-f)) (by
    simp only [map_neg, norm_neg]; exact disc_limit q f)
  add_le' f g := le_of_tendsto_of_tendsto (disc_limit q (f + g))
    ((disc_limit q f).add (disc_limit q g))
    (Eventually.of_forall fun j ↦ by dsimp only; rw [map_add]; exact norm_add_le _ _)

private theorem discVal_limit (q : Ultrafilter J) (f : Fns J L) :
    Tendsto (fun j ↦ ‖discEval j f‖) q (𝓝 (discVal q f)) := disc_limit q f

private theorem discVal_le (q : Ultrafilter J) (f : Fns J L) : discVal q f ≤ ‖f‖ :=
  (Ultrafilter.extend (boundedNorm f) q).property.2

private theorem discVal_continuous (q : Ultrafilter J) :
    Continuous (discVal q : Fns J L → ℝ) := by
  suffices LipschitzWith 1 (discVal q : Fns J L → ℝ) from this.continuous
  exact LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa only [Real.norm_eq_abs, dist_eq_norm, NNReal.coe_one, one_mul] using
      (abs_sub_map_le_sub (discVal q) a b).trans (discVal_le q _)

private theorem discVal_eval (f : Fns J L) : Continuous fun q ↦ discVal q f :=
  (continuous_ultrafilter_extend (boundedNorm f)).subtypeVal

private theorem discVal_ultra (q : Ultrafilter J) (f g : Fns J L) :
    discVal q (f + g) ≤ max (discVal q f) (discVal q g) :=
  le_of_tendsto_of_tendsto (discVal_limit q _) ((discVal_limit q f).max (discVal_limit q g))
    (Eventually.of_forall fun j ↦ by dsimp only; rw [map_add]; exact IsUltrametricDist.norm_add_le_max _ _)

private theorem discVal_const (q : Ultrafilter J) (a : L) : discVal q (discConst J a) = ‖a‖ :=
  tendsto_nhds_unique (discVal_limit q _) (tendsto_const_nhds (x := ‖a‖))

private theorem discVal_pure (j : J) (f : Fns J L) : discVal (pure j) f = ‖discEval j f‖ :=
  congrArg Subtype.val (ultrafilter_extend_pure (boundedNorm f) j)

private def discGauss (t : Fns J L) (a : L) (q : Ultrafilter J) : Prop :=
  ∀ b : L, discVal q (t - discConst J b) = max (discVal q (t - discConst J a)) ‖a - b‖

private theorem discGauss_closed (t : Fns J L) (a : L) :
    IsClosed {q | discGauss t a q} := by
  simp only [discGauss, Set.ofPred_forall]
  exact isClosed_iInter fun b ↦ isClosed_eq (discVal_eval _)
    ((discVal_eval _).max continuous_const)

private theorem discGauss_pure (t : Fns J L) (j : J) :
    discGauss t (discEval j t) (pure j) := by
  intro b
  rw [discVal_pure, discVal_pure, map_sub, map_sub]
  have he (x : L) : discEval j (discConst J x) = x := rfl
  rw [he, he, sub_self, norm_zero, max_eq_right (norm_nonneg _)]

-- Approach a radius from below. Every fixed exceptional distance is
-- eventually avoided, so a single limit works for all linear factors.
private theorem discGauss_exists (t : Fns J L) (a : L) {s : ℝ} (hs : 0 ≤ s)
    (hl : ∀ z : L, ‖z‖ ≤ s → ∃ j, discEval j t = a + z) :
    ∃ q, discGauss t a q ∧ discVal q (t - discConst J a) = s := by
  rcases hs.eq_or_lt with rfl | hs'
  · obtain ⟨j, hj⟩ := hl 0 (norm_zero.le)
    rw [add_zero] at hj
    subst a
    refine ⟨pure j, discGauss_pure t j, ?_⟩
    rw [discVal_pure, map_sub, show discEval j (discConst J (discEval j t)) = discEval j t from rfl,
      sub_self, norm_zero]
  have h (x : ℝ) : ∃ j, x < s → x < ‖discEval j t - a‖ ∧ ‖discEval j t - a‖ < s := by
    by_cases hx : x < s
    · obtain ⟨z, hz, hz'⟩ := NormedField.exists_lt_norm_lt_of_isAlgClosed L
        (le_max_left 0 x) (max_lt hs' hx)
      obtain ⟨j, hj⟩ := hl z hz'.le
      exact ⟨j, fun _ ↦ by rw [hj, add_sub_cancel_left]; exact ⟨(le_max_right _ _).trans_lt hz, hz'⟩⟩
    · exact ⟨(hl 0 (norm_zero.trans_le hs)).choose, fun h ↦ (hx h).elim⟩
  choose j hj using h
  let q := (Ultrafilter.of (𝓝[<] s)).map j
  have he : ∀ᶠ x in 𝓝[<] s, x < s := self_mem_nhdsWithin
  have hq : Tendsto (fun i ↦ ‖discEval i t - a‖) q (𝓝 s) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    refine Tendsto.mono_left (tendsto_order.mpr ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩)
      (Ultrafilter.of_le _)
    · filter_upwards [he, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with x hx hx'
      exact lt_trans hx' (hj x hx).1
    · exact he.mono fun x hx ↦ (hj x hx).2.trans hr
  have ha : discVal q (t - discConst J a) = s := by
    apply tendsto_nhds_unique (discVal_limit q _)
    simp only [map_sub]
    exact hq
  refine ⟨q, fun b ↦ ?_, ha⟩
  rw [ha]
  apply tendsto_nhds_unique (discVal_limit q _)
  refine (hq.max tendsto_const_nhds).congr' ?_
  have hne : ∀ᶠ i in (q : Filter J), ‖discEval i t - a‖ ≠ ‖a - b‖ := by
    rcases lt_or_ge ‖a - b‖ s with hb | hb
    · exact (hq.eventually (lt_mem_nhds hb)).mono fun _ h ↦ ne_of_gt h
    · rw [Ultrafilter.coe_map, eventually_map]
      exact (he.filter_mono (Ultrafilter.of_le _)).mono fun x hx ↦ ((hj x hx).2.trans_le hb).ne
  filter_upwards [hne] with i hi
  rw [map_sub]
  exact (IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub _ _ _ hi).symm

private theorem discVal_poly {t f : Fns J L} (P : L[X])
    (hf : ∀ j, discEval j f = P.eval (discEval j t)) (q : Ultrafilter J) :
    discVal q f = ‖P.leadingCoeff‖ *
      (P.roots.map fun c ↦ discVal q (t - discConst J c)).prod := by
  have he : f = discConst J P.leadingCoeff * (P.roots.map fun c ↦ t - discConst J c).prod := by
    apply Subtype.ext
    funext j
    suffices discEval j f = discEval j
        (discConst J P.leadingCoeff * (P.roots.map fun c ↦ t - discConst J c).prod) from this
    rw [hf, (IsAlgClosed.splits P).eval_eq_prod_roots, map_mul, map_multiset_prod,
      Multiset.map_map]
    simp only [Function.comp_def, map_sub]
    rfl
  rw [he, map_mul, discVal_const, map_multiset_prod, Multiset.map_map]
  rfl

private theorem discGauss_dominates {t f : Fns J L} {q : Ultrafilter J} {a : L}
    (hq : discGauss t a q) (P : L[X]) (hf : ∀ j, discEval j f = P.eval (discEval j t)) :
    ‖P.eval a‖ ≤ discVal q f := by
  rw [discVal_poly P hf, (IsAlgClosed.splits P).eval_eq_prod_roots, norm_mul,
    Multiset.norm_prod, Multiset.map_map]
  exact mul_le_mul_of_nonneg_left (Multiset.prod_map_le_prod_map₀ _ _
    (fun _ _ ↦ norm_nonneg _) fun b _ ↦ (le_max_right _ _).trans_eq (hq b).symm) (norm_nonneg _)

private theorem discGauss_pow {t : Fns J L} {q : Ultrafilter J} {a : L}
    (hq : discGauss t a q) (n : ℕ) : discGauss (t ^ n) (a ^ n) q := by
  intro b
  have h (c : L) : ‖a ^ n - c‖ ≤ discVal q (t ^ n - discConst J c) := by
    have hp := discGauss_dominates (f := t ^ n - discConst J c) hq (X ^ n - Polynomial.C c)
      (fun j ↦ by rw [map_sub, map_pow, eval_sub, eval_C, eval_pow, eval_X]; rfl)
    rwa [eval_sub, eval_C, eval_pow, eval_X] at hp
  have hu (x y : L) : discVal q (t ^ n - discConst J y) ≤
      max (discVal q (t ^ n - discConst J x)) ‖x - y‖ := by
    have hi := discVal_ultra q (t ^ n - discConst J x) (discConst J (x - y))
    rw [discVal_const, map_sub, sub_add_sub_cancel] at hi
    exact hi
  apply le_antisymm (hu _ _)
  have h' := hu b (a ^ n)
  rw [norm_sub_rev] at h'
  exact max_le (h'.trans (max_le le_rfl (h b))) (h b)

-- The image radius under the power map. The root a contributes the
-- factor s, so the product is strictly increasing even at a multiple root.
private def powerRadius (a : L) (d : ℕ) (s : ℝ) :=
  ((X ^ d - Polynomial.C (a ^ d)).roots.map fun b ↦ max s ‖a - b‖).prod

private theorem powerRadius_root (a : L) {d : ℕ} (hd : d ≠ 0) :
    ∃ m, (X ^ d - Polynomial.C (a ^ d)).roots = a ::ₘ m := by
  apply Multiset.exists_cons_of_mem
  rw [mem_roots (monic_X_pow_sub_C _ hd).ne_zero, IsRoot.def, eval_sub, eval_pow, eval_X,
    eval_C, sub_self]

private theorem powerRadius_strict (a : L) {d : ℕ} (hd : d ≠ 0) :
    StrictMonoOn (powerRadius a d) (Set.Ici 0) := by
  obtain ⟨m, hm⟩ := powerRadius_root a hd
  intro r hr s _ hrs
  have hr' : 0 ≤ r := hr
  have hs := hr'.trans_lt hrs
  simp only [powerRadius, hm, Multiset.map_cons, Multiset.prod_cons, sub_self, norm_zero,
    max_eq_left hr', max_eq_left hs.le]
  rw [mul_comm r, mul_comm s]
  refine mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ?_ hrs hr' ?_
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ hr'.trans (le_max_left _ _))
      fun _ _ ↦ max_le_max hrs.le le_rfl
  · apply Multiset.prod_pos
    intro x hx
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hx
    exact hs.trans_le (le_max_left _ _)

private theorem powerRadius_zero (a : L) {d : ℕ} (hd : d ≠ 0) : powerRadius a d 0 = 0 := by
  obtain ⟨m, hm⟩ := powerRadius_root a hd
  rw [powerRadius, hm, Multiset.map_cons, Multiset.prod_cons, sub_self, norm_zero,
    max_self, zero_mul]

private theorem discNorm_sub (a b : L) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

private theorem powerRadius_outer (a : L) {d : ℕ} (hd : d ≠ 0) {R : ℝ} (ha : ‖a‖ ≤ R) :
    powerRadius a d R = R ^ d := by
  let P := X ^ d - Polynomial.C (a ^ d)
  have h : (P.roots.map fun b ↦ max R ‖a - b‖) = P.roots.map fun _ ↦ R := by
    apply Multiset.map_congr rfl
    intro b hb
    have he : b ^ d = a ^ d := by
      rw [mem_roots (monic_X_pow_sub_C _ hd).ne_zero, IsRoot.def, eval_sub, eval_pow, eval_X,
        eval_C, sub_eq_zero] at hb
      exact hb
    have hn : ‖b‖ = ‖a‖ := by
      rw [← pow_left_inj₀ (norm_nonneg b) (norm_nonneg a) hd, ← norm_pow, ← norm_pow, he]
    exact max_eq_left ((discNorm_sub a b).trans (max_le ha (hn.trans_le ha)))
  have hc : P.roots.card = d := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans
    (natDegree_X_pow_sub_C _)
  exact (congrArg Multiset.prod h).trans (by
    rw [Multiset.map_const', Multiset.prod_replicate, hc])

private theorem discGauss_radius {t : Fns J L} {q : Ultrafilter J} {a : L}
    (hq : discGauss t a q) {d : ℕ} (hd : d ≠ 0) :
    discVal q (t ^ d - discConst J (a ^ d)) =
      powerRadius a d (discVal q (t - discConst J a)) := by
  rw [discVal_poly (t := t) (X ^ d - Polynomial.C (a ^ d))
    (fun j ↦ by rw [map_sub, map_pow, eval_sub, eval_pow, eval_X, eval_C]; rfl),
    (monic_X_pow_sub_C _ hd).leadingCoeff, norm_one, one_mul]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun b _ ↦ hq b)

private theorem discGauss_lift (t : Fns J L) (a : L) {d : ℕ} (hd : d ≠ 0)
    {R : ℝ} (ha : ‖a‖ ≤ R) (hl : ∀ z : L, ‖z‖ ≤ R → ∃ j, discEval j t = z)
    {r : ℝ} (hr : r ∈ Set.Icc 0 (R ^ d)) :
    ∃ q, discGauss t a q ∧ discVal q (t ^ d - discConst J (a ^ d)) = r := by
  have hc : Continuous (powerRadius a d) :=
    continuous_multiset_prod _ fun _ _ ↦ continuous_id.max continuous_const
  obtain ⟨s, ⟨hs, hs'⟩, he⟩ := intermediate_value_Icc ((norm_nonneg a).trans ha)
    hc.continuousOn (show r ∈ Set.Icc (powerRadius a d 0) (powerRadius a d R) by
      rw [powerRadius_zero a hd, powerRadius_outer a hd ha]; exact hr)
  obtain ⟨q, hq, hqs⟩ := discGauss_exists t a hs fun z hz ↦
    hl _ ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (hz.trans hs')))
  exact ⟨q, hq, by rw [discGauss_radius hq hd, hqs, he]⟩

/-- Bounded coordinates on a set of compatible roots. Each projection
covers its full closed disc, which allows the finite-level construction. -/
private structure RootDisc (J L : Type u) [NontriviallyNormedField L] where
  p : ℕ
  pos : 0 < p
  t : ℕ → Fns J L
  step : ∀ n, t (n + 1) ^ p = t n
  R : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ R n
  small : ∀ n, R n < 1
  pow : ∀ n, R n ^ (p ^ n) = R 0
  bound : ∀ n, ‖t n‖ ≤ R n
  lift : ∀ n (z : L), ‖z‖ ≤ R n → ∃ j, discEval j (t n) = z

private theorem disc_iterate {A : Type*} [Monoid A] {p : ℕ} {t : ℕ → A}
    (ht : ∀ n, t (n + 1) ^ p = t n) (n i : ℕ) : t (n + i) ^ (p ^ i) = t n := by
  induction i with
  | zero => rw [add_zero, pow_zero, pow_one]
  | succ i ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, ht, ih]

private theorem disc_tower {p : ℕ} (hp : 0 < p) (n : ℕ) (z : L) :
    ∃ x : ℕ → L, (∀ i, x (i + 1) ^ p = x i) ∧ x n = z := by
  choose r hr using fun a : L ↦ IsAlgClosed.exists_pow_nat_eq a hp
  induction n with
  | zero =>
    refine ⟨fun i ↦ r^[i] z, fun i ↦ ?_, rfl⟩
    dsimp only
    rw [Function.iterate_succ_apply', hr]
  | succ n ih =>
    obtain ⟨x, hx, h⟩ := ih
    exact ⟨fun i ↦ Nat.casesOn i (x 0 ^ p) x, fun i ↦ by
      cases i with
      | zero => rfl
      | succ i => exact hx i, h⟩

private theorem rootDisc_exists {p : ℕ} (hp : 0 < p) (a b : ℕ → L)
    (ha : ∀ i, a (i + 1) ^ p = a i) (hb : ∀ i, b (i + 1) ^ p = b i)
    (ha₀ : ‖a 0‖ < 1) (hb₀ : ‖b 0‖ < 1) :
    ∃ (J : Type u) (D : RootDisc J L) (j k : J), D.p = p ∧
      (∀ n, discEval j (D.t n) = a n) ∧ ∀ n, discEval k (D.t n) = b n := by
  let R (n : ℕ) := max ‖a n‖ ‖b n‖
  have hR (n) : 0 ≤ R n := (norm_nonneg _).trans (le_max_left _ _)
  have hpow (n) : R n ^ (p ^ n) = R 0 := by
    have h (x : ℕ → L) (hx : ∀ i, x (i + 1) ^ p = x i) : ‖x n‖ ^ (p ^ n) = ‖x 0‖ := by
      simpa only [zero_add, norm_pow] using congrArg norm (disc_iterate hx 0 n)
    rcases le_total ‖a n‖ ‖b n‖ with hle | hle
    · have hle' := pow_le_pow_left₀ (norm_nonneg _) hle (p ^ n)
      rw [h a ha, h b hb] at hle'
      dsimp only [R]
      rw [max_eq_right hle, max_eq_right hle', h b hb]
    · have hle' := pow_le_pow_left₀ (norm_nonneg _) hle (p ^ n)
      rw [h b hb, h a ha] at hle'
      dsimp only [R]
      rw [max_eq_left hle, max_eq_left hle', h a ha]
  have hsmall (n) : R n < 1 := lt_of_not_ge fun h ↦
    (max_lt ha₀ hb₀).not_ge ((one_le_pow₀ h).trans_eq (hpow n))
  let J := {x : ℕ → L // (∀ i, x (i + 1) ^ p = x i) ∧ ‖x 0‖ ≤ R 0}
  have hbound (n) (j : J) : ‖j.val n‖ ≤ R n := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (hR n) (pow_ne_zero n hp.ne'), ← norm_pow,
      hpow, show j.val n ^ (p ^ n) = j.val 0 by
        simpa only [zero_add] using disc_iterate j.property.1 0 n]
    exact j.property.2
  let t (n : ℕ) : Fns J L := ⟨fun j ↦ j.val n, memℓp_infty_iff.mpr
    ⟨R n, by rintro _ ⟨j, rfl⟩; exact hbound n j⟩⟩
  have hl (n) (z : L) (hz : ‖z‖ ≤ R n) : ∃ j, discEval j (t n) = z := by
    obtain ⟨x, hx, he⟩ := disc_tower hp n z
    have h := pow_le_pow_left₀ (norm_nonneg _) hz (p ^ n)
    rw [hpow, ← norm_pow, ← he,
      show x n ^ (p ^ n) = x 0 by simpa only [zero_add] using disc_iterate hx 0 n] at h
    exact ⟨⟨x, hx, h⟩, he⟩
  exact ⟨J, ⟨p, hp, t, fun n ↦ lp.ext (funext fun j ↦ j.property.1 n), R, hR, hsmall,
    hpow, fun n ↦ lp.norm_le_of_forall_le (hR n) (hbound n), hl⟩, ⟨a, ha, le_max_left _ _⟩,
    ⟨b, hb, le_max_right _ _⟩, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

namespace RootDisc

private theorem t_pow (D : RootDisc J L) (n : ℕ) : D.t n ^ (D.p ^ n) = D.t 0 := by
  simpa only [zero_add] using disc_iterate D.step 0 n

private theorem center_le (D : RootDisc J L) (j : J) (n : ℕ) : ‖discEval j (D.t n)‖ ≤ D.R n :=
  (lp.norm_apply_le_norm ENNReal.top_ne_zero (D.t n) j).trans (D.bound n)

private def onBranch (D : RootDisc J L) (j : J) (q : Ultrafilter J) :=
  ∀ n, discGauss (D.t n) (discEval j (D.t n)) q

private def radius (D : RootDisc J L) (j : J) (q : Ultrafilter J) (n : ℕ) :=
  discVal q (D.t n - discConst J (discEval j (D.t n)))

-- The closed conditions at successive levels are nested by discGauss_pow.
-- Each finite stage realizes the prescribed radius at level zero.
private theorem branch_exists (D : RootDisc J L) (j : J) (r : Set.Icc 0 (D.R 0)) :
    ∃ q, D.onBranch j q ∧ D.radius j q 0 = r.val := by
  let s (n : ℕ) := {q | discGauss (D.t n) (discEval j (D.t n)) q ∧ D.radius j q 0 = r.val}
  have closed (n) : IsClosed (s n) :=
    (discGauss_closed _ _).inter (isClosed_eq (discVal_eval _) continuous_const)
  have sub (n) : s (n + 1) ⊆ s n := by
    rintro q ⟨hq, hr⟩
    have h := discGauss_pow hq D.p
    rw [← map_pow, D.step] at h
    exact ⟨h, hr⟩
  have ne (n) : (s n).Nonempty := by
    obtain ⟨q, hq, hr⟩ := discGauss_lift (D.t n) _ (pow_ne_zero n D.pos.ne')
      (D.center_le j n) (D.lift n) (r := r.val) (by rw [D.pow]; exact r.property)
    rw [← map_pow, D.t_pow] at hr
    exact ⟨q, hq, hr⟩
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s sub ne (closed 0).isCompact closed
  exact ⟨q, fun n ↦ (Set.mem_iInter.mp hq n).1, (Set.mem_iInter.mp hq 0).2⟩

private theorem radius_pow (D : RootDisc J L) {j : J} {q : Ultrafilter J} (hq : D.onBranch j q) (n : ℕ) :
    powerRadius (discEval j (D.t n)) (D.p ^ n) (D.radius j q n) = D.radius j q 0 := by
  have h := discGauss_radius (hq n) (pow_ne_zero n D.pos.ne')
  rw [← map_pow, D.t_pow] at h
  exact h.symm

private theorem radius_eq (D : RootDisc J L) {j : J} {q u : Ultrafilter J}
    (hq : D.onBranch j q) (hu : D.onBranch j u) (he : D.radius j q 0 = D.radius j u 0)
    (n : ℕ) : D.radius j q n = D.radius j u n :=
  (powerRadius_strict (discEval j (D.t n)) (pow_ne_zero n D.pos.ne')).injOn
    (apply_nonneg (discVal q) _) (apply_nonneg (discVal u) _)
    ((D.radius_pow hq n).trans (he.trans (D.radius_pow hu n).symm))

private theorem outer_value (D : RootDisc J L) {j : J} {q : Ultrafilter J}
    (hq : D.onBranch j q) (he : D.radius j q 0 = D.R 0) (n : ℕ) (b : L) :
    discVal q (D.t n - discConst J b) = max (D.R n) ‖b‖ := by
  have hr : D.radius j q n = D.R n :=
    (powerRadius_strict (discEval j (D.t n)) (pow_ne_zero n D.pos.ne')).injOn
      (apply_nonneg (discVal q) _) (D.nonneg n)
      ((D.radius_pow hq n).trans (he.trans
        ((powerRadius_outer _ (pow_ne_zero n D.pos.ne') (D.center_le j n)).trans (D.pow n)).symm))
  rw [hq n b]
  rw [radius] at hr
  rw [hr]
  have ha := D.center_le j n
  apply le_antisymm
  · exact max_le (le_max_left _ _) ((discNorm_sub _ _).trans (max_le_max ha le_rfl))
  · refine max_le (le_max_left _ _) ?_
    have h := discNorm_sub (discEval j (D.t n)) (discEval j (D.t n) - b)
    rw [sub_sub_cancel] at h
    exact h.trans (max_le_max ha le_rfl)

-- A polynomial in finitely many coordinates is a polynomial at every
-- sufficiently high level. This description is closed under addition.
private def polys (D : RootDisc J L) : Subring (Fns J L) where
  carrier := {f | ∀ᶠ n in atTop, ∃ P : L[X], ∀ j, discEval j f = P.eval (discEval j (D.t n))}
  zero_mem' := Eventually.of_forall fun _ ↦ ⟨0, fun _ ↦ by rw [map_zero, eval_zero]⟩
  one_mem' := Eventually.of_forall fun _ ↦ ⟨1, fun _ ↦ by rw [map_one, eval_one]⟩
  neg_mem' hf := hf.mono fun _ ⟨P, hP⟩ ↦ ⟨-P, fun j ↦ by rw [map_neg, eval_neg, hP]⟩
  add_mem' hf hg := (hf.and hg).mono fun _ ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ ↦
    ⟨P + Q, fun j ↦ by rw [map_add, eval_add, hP, hQ]⟩
  mul_mem' hf hg := (hf.and hg).mono fun _ ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ ↦
    ⟨P * Q, fun j ↦ by rw [map_mul, eval_mul, hP, hQ]⟩

private theorem polys_has_level (D : RootDisc J L) {f : Fns J L} (hf : f ∈ D.polys) :
    ∃ n, ∃ P : L[X], ∀ j, discEval j f = P.eval (discEval j (D.t n)) :=
  Filter.Eventually.exists hf

private theorem const_mem (D : RootDisc J L) (a : L) : discConst J a ∈ D.polys.topologicalClosure :=
  D.polys.le_topologicalClosure (Eventually.of_forall fun _ ↦
    ⟨Polynomial.C a, fun j ↦ by rw [eval_C]; rfl⟩)

private theorem coord_mem (D : RootDisc J L) (n : ℕ) : D.t n ∈ D.polys.topologicalClosure := by
  apply D.polys.le_topologicalClosure
  refine (eventually_ge_atTop n).mono fun m hm ↦ ?_
  obtain ⟨i, rfl⟩ := Nat.le.dest hm
  exact ⟨X ^ (D.p ^ i), fun j ↦ by rw [eval_pow, eval_X, ← map_pow, disc_iterate D.step]⟩

private theorem dominates (D : RootDisc J L) {j : J} {q : Ultrafilter J}
    (hq : D.onBranch j q) {f : Fns J L} (hf : f ∈ D.polys.topologicalClosure) :
    ‖discEval j f‖ ≤ discVal q f := by
  rw [← discVal_pure]
  refine closure_minimal (s := (D.polys : Set (Fns J L))) ?_
    (isClosed_le (discVal_continuous (pure j)) (discVal_continuous q)) hf
  intro g hg
  obtain ⟨n, P, hP⟩ := D.polys_has_level hg
  exact (discVal_pure j g).trans_le ((congrArg norm (hP j)).trans_le
    (discGauss_dominates (hq n) P hP))

private theorem agree (D : RootDisc J L) {q u : Ultrafilter J}
    (h : ∀ n (c : L), discVal q (D.t n - discConst J c) = discVal u (D.t n - discConst J c))
    {f : Fns J L} (hf : f ∈ D.polys.topologicalClosure) : discVal q f = discVal u f := by
  refine closure_minimal (s := (D.polys : Set (Fns J L))) ?_
    (isClosed_eq (discVal_continuous q) (discVal_continuous u)) hf
  intro g hg
  obtain ⟨n, P, hP⟩ := D.polys_has_level hg
  exact (discVal_poly P hP q).trans ((congrArg (fun r ↦ ‖P.leadingCoeff‖ * r)
    (congrArg Multiset.prod (Multiset.map_congr rfl fun b _ ↦ h n b))).trans
      (discVal_poly P hP u).symm)

private theorem same_radius (D : RootDisc J L) {j : J} {q u : Ultrafilter J}
    (hq : D.onBranch j q) (hu : D.onBranch j u) (he : D.radius j q 0 = D.radius j u 0)
    {f : Fns J L} (hf : f ∈ D.polys.topologicalClosure) : discVal q f = discVal u f := by
  apply D.agree _ hf
  intro n b
  rw [hq n b, hu n b]
  exact congrArg (fun x ↦ max x ‖discEval j (D.t n) - b‖) (D.radius_eq hq hu he n)

-- The radius map on the compact space of representatives is a quotient
-- map. A continuous observable constant on its fibres descends to the interval.
private theorem branch_continuous (D : RootDisc J L) (j : J)
    (q : Set.Icc 0 (D.R 0) → Ultrafilter J)
    (hq : ∀ r, D.onBranch j (q r)) (hr : ∀ r, D.radius j (q r) 0 = r.val)
    (f : Fns J L)
    (hf : ∀ v w, D.onBranch j v → D.onBranch j w → D.radius j v 0 = D.radius j w 0 →
      discVal v f = discVal w f) : Continuous fun r ↦ discVal (q r) f := by
  let S := {v | D.onBranch j v} ∩ (fun v ↦ D.radius j v 0) ⁻¹' Set.Icc 0 (D.R 0)
  have hc : Continuous fun v ↦ D.radius j v 0 := discVal_eval _
  have hs : IsClosed S := by
    refine IsClosed.inter ?_ (isClosed_Icc.preimage hc)
    simp only [onBranch, Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ discGauss_closed _ _
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs.isCompact
  let π : S → Set.Icc 0 (D.R 0) := fun v ↦ ⟨D.radius j v.val 0, v.property.2⟩
  have hp : Continuous π := (hc.comp continuous_subtypeVal).subtype_mk _
  have hsur : Function.Surjective π := fun r ↦
    ⟨⟨q r, hq r, by simp only [Set.mem_preimage, hr]; exact r.property⟩, Subtype.ext (hr r)⟩
  rw [(hp.isClosedMap.isQuotientMap hp hsur).continuous_iff]
  exact ((discVal_eval f).comp continuous_subtypeVal).congr fun v ↦
    hf _ _ v.property.1 (hq (π v)) (hr (π v)).symm

end RootDisc

-- The restriction map is implemented by retraction to the closed locus
-- |h| ≥ c. Its target algebra is the uniform closure of the fractions.
private def pullDisc (σ : J → J) : Fns J L →+* Fns J L where
  toFun f := ⟨fun i ↦ f (σ i), memℓp_infty_iff.mpr ⟨‖f‖, by
    rintro _ ⟨i, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero f (σ i)⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def discFractions (A : Subring (Fns J L)) (h : A) (σ : J → J) :
    Subring (Fns J L) where
  carrier := {f | ∃ (n : ℕ) (a : A), f * pullDisc σ h.val ^ n = pullDisc σ a.val}
  zero_mem' := ⟨0, 0, by rw [zero_mul, Subring.coe_zero, map_zero]⟩
  one_mem' := ⟨0, 1, by rw [pow_zero, one_mul, Subring.coe_one, map_one]⟩
  neg_mem' := by
    rintro f ⟨n, a, ha⟩
    exact ⟨n, -a, by rw [neg_mul, ha, Subring.coe_neg, map_neg]⟩
  mul_mem' := by
    rintro f g ⟨n, a, ha⟩ ⟨m, b, hb⟩
    exact ⟨n + m, a * b, by rw [pow_add, mul_mul_mul_comm, ha, hb, Subring.coe_mul, map_mul]⟩
  add_mem' := by
    rintro f g ⟨n, a, ha⟩ ⟨m, b, hb⟩
    refine ⟨n + m, a * h ^ m + b * h ^ n, ?_⟩
    rw [add_mul, pow_add, ← mul_assoc, ha, mul_comm (_ ^ n), ← mul_assoc, hb]
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, map_add, map_mul, map_pow]

private theorem discFractions_mem (A : Subring (Fns J L)) (h : A) (σ : J → J) (a : A) :
    pullDisc σ a.val ∈ (discFractions A h σ).topologicalClosure :=
  (discFractions A h σ).le_topologicalClosure ⟨0, a, by rw [pow_zero, mul_one]⟩

private theorem discFractions_unit (A : Subring (Fns J L)) (h : A) (σ : J → J)
    {c : ℝ} (hc : 0 < c) (hb : ∀ i, c ≤ ‖discEval (σ i) h.val‖) :
    IsUnit (⟨pullDisc σ h.val, discFractions_mem A h σ h⟩ :
      (discFractions A h σ).topologicalClosure) := by
  let f : Fns J L := ⟨fun i ↦ (discEval (σ i) h.val)⁻¹, memℓp_infty_iff.mpr ⟨c⁻¹, by
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [norm_inv]
    exact inv_anti₀ hc (hb i)⟩⟩
  have he : f * pullDisc σ h.val = 1 :=
    lp.ext (funext fun i ↦ inv_mul_cancel₀ (norm_pos_iff.mp (hc.trans_le (hb i))))
  have hm : f ∈ discFractions A h σ :=
    ⟨1, 1, by rw [pow_one, he, Subring.coe_one, map_one]⟩
  exact isUnit_iff_exists_inv.mpr
    ⟨⟨f, (discFractions A h σ).le_topologicalClosure hm⟩,
      Subtype.ext ((mul_comm _ _).trans he)⟩

private theorem discVal_pull {h : Fns J L} {c : ℝ} {σ : J → J}
    (hσ : ∀ i, c ≤ ‖discEval i h‖ → σ i = i)
    {q : Ultrafilter J} (hq : c < discVal q h) (f : Fns J L) :
    discVal q (pullDisc σ f) = discVal q f := by
  apply tendsto_nhds_unique (discVal_limit q _)
  refine (discVal_limit q f).congr' ?_
  filter_upwards [(discVal_limit q h).eventually (lt_mem_nhds hq)] with i hi
  exact congrArg (fun j ↦ ‖discEval j f‖) (hσ i (le_of_lt hi)).symm

private theorem discFractions_agree {A : Subring (Fns J L)} {h : A} {c : ℝ} {σ : J → J}
    (hc : 0 < c) (hσ : ∀ i, c ≤ ‖discEval i h.val‖ → σ i = i)
    {q u : Ultrafilter J} (hq : c < discVal q h.val) (hu : c < discVal u h.val)
    (he : ∀ a ∈ A, discVal q a = discVal u a)
    {f : Fns J L} (hf : f ∈ (discFractions A h σ).topologicalClosure) :
    discVal q f = discVal u f := by
  refine closure_minimal (s := (discFractions A h σ : Set (Fns J L))) ?_
    (isClosed_eq (discVal_continuous q) (discVal_continuous u)) hf
  rintro g ⟨n, a, ha⟩
  have H (v : Ultrafilter J) (hv : c < discVal v h.val) :
      discVal v g * discVal v h.val ^ n = discVal v a.val := by
    have e := congrArg (discVal v) ha
    rwa [map_mul, map_pow, discVal_pull hσ hv, discVal_pull hσ hv] at e
  refine mul_right_cancel₀ (pow_ne_zero n (hc.trans hu).ne') ?_
  rw [← he h.val h.property, H q hq, he a.val a.property, he h.val h.property, H u hu]

-- Descent along the radius quotient is also valid after adjoining the
-- bounded inverse. Each branch dominates evaluation at its own centre.
namespace RootDisc

private theorem join_outer (D : RootDisc J L) {X : Type u} [TopologicalSpace X]
    (W : Subring (Fns J L)) (θ : Ultrafilter J → X)
    (he : ∀ q u, (∀ f ∈ W, discVal q f = discVal u f) → θ q = θ u)
    (hc : ∀ (R : ℝ) (v : Set.Icc 0 R → Ultrafilter J),
      (∀ f ∈ W, Continuous fun r ↦ discVal (v r) f) → Continuous fun r ↦ θ (v r))
    (j : J)
    (hs : ∀ q u, D.onBranch j q → D.onBranch j u → D.radius j q 0 = D.radius j u 0 →
      ∀ f ∈ W, discVal q f = discVal u f) :
    ∃ q, D.onBranch j q ∧ D.radius j q 0 = D.R 0 ∧ Joined (θ (pure j)) (θ q) := by
  choose v hv hr using D.branch_exists j
  have ht := hc _ v fun f hf ↦ D.branch_continuous j v hv hr f
    (fun x y hx hy hxy ↦ hs x y hx hy hxy f hf)
  let a : Set.Icc 0 (D.R 0) := ⟨0, le_rfl, D.nonneg 0⟩
  let b : Set.Icc 0 (D.R 0) := ⟨D.R 0, D.nonneg 0, le_rfl⟩
  have h₀ : D.radius j (pure j) 0 = 0 := by
    rw [radius, discVal_pure, map_sub]
    exact (congrArg norm (sub_self (discEval j (D.t 0)))).trans norm_zero
  have h₁ : θ (pure j) = θ (v a) := he _ _ (hs _ _ (fun n ↦ discGauss_pure (D.t n) j)
    (hv a) (h₀.trans (hr a).symm))
  refine ⟨v b, hv b, hr b, ?_⟩
  rw [h₁]
  have hab : Joined a b := ⟨⟨⟨_, Set.Icc.continuous_convexComb a b⟩,
    Set.Icc.convexComb_zero a b, Set.Icc.convexComb_one a b⟩⟩
  exact hab.map ht

private theorem join_fractions (D : RootDisc J L) {X : Type u} [TopologicalSpace X]
    (h : D.polys.topologicalClosure) {c : ℝ} {σ : J → J} (hc : 0 < c)
    (hσ : ∀ i, c ≤ ‖discEval i h.val‖ → σ i = i)
    (j k : J) (hj : c < ‖discEval j h.val‖) (hk : c < ‖discEval k h.val‖)
    (θ : Ultrafilter J → X)
    (he : ∀ q u, (∀ f ∈ (discFractions D.polys.topologicalClosure h σ).topologicalClosure,
        discVal q f = discVal u f) → θ q = θ u)
    (ht : ∀ (R : ℝ) (v : Set.Icc 0 R → Ultrafilter J),
      (∀ f ∈ (discFractions D.polys.topologicalClosure h σ).topologicalClosure,
        Continuous fun r ↦ discVal (v r) f) → Continuous fun r ↦ θ (v r)) :
    Joined (θ (pure j)) (θ (pure k)) := by
  have hl (i : J) (hi : c < ‖discEval i h.val‖) (q : Ultrafilter J) (hq : D.onBranch i q) :
      c < discVal q h.val := hi.trans_le (D.dominates hq h.property)
  have branch (i : J) (hi : c < ‖discEval i h.val‖) :=
    D.join_outer _ θ he ht i (fun q u hq hu hqu f hf ↦
      discFractions_agree hc hσ (hl i hi q hq) (hl i hi u hu)
        (fun _ hg ↦ D.same_radius hq hu hqu hg) hf)
  obtain ⟨q, hq, hq', h₁⟩ := branch j hj
  obtain ⟨u, hu, hu', h₂⟩ := branch k hk
  have eq : θ q = θ u := he _ _ fun _ hf ↦
    discFractions_agree hc hσ (hl j hj q hq) (hl k hk u hu)
      (fun _ hg ↦ D.agree (fun n b ↦ (D.outer_value hq hq' n b).trans
        (D.outer_value hu hu' n b).symm) hg) hf
  rw [eq] at h₁
  exact h₁.trans h₂.symm

end RootDisc

section ArcField
open Topology

variable {B : Type u} [CommRing B] {K : UniformTateTest B} {ϖ : K.carrier}

private def ArcField (K : UniformTateTest B) :=
  IsField K.carrier ∧ K.plus = Huber.powerBoundedSubring K.carrier ∧
    ∀ x : K.carrier, x ∈ K.plus ∨ Ring.inverse x ∈ K.plus

-- Adapt the residue-field identification of LocalCharts, without a chosen formal group.
/-- The valuation ring condition forces the open unit ball into the plus ring. -/
private theorem arcField_strict (hU : ArcField K) (x : RankOneSpectrum K ϖ ρ)
    {a : K.carrier} (ha : x.seminorm a < 1) : a ∈ K.plus := by
  let := hU.1.toField
  by_cases h : a = 0
  · exact h.symm ▸ K.plus.zero_mem
  refine (hU.2.2 a).resolve_right fun hi ↦ ?_
  rw [Ring.inverse_eq_inv] at hi
  have ht := (mul_le_of_le_one_right (apply_nonneg x.seminorm a)
    (x.le_one_on_plus _ hi)).trans_lt ha
  rw [← map_mul, mul_inv_cancel₀ h, map_one] at ht
  exact lt_irrefl _ ht

/-- Multiplication by one pseudouniformizer puts all powers of a into the open unit ball. -/
private theorem arcField_unitBall (hU : ArcField K) (hϖ : Huber.IsPseudoUniformizer ϖ)
    (hρ' : ρ < 1) (x : RankOneSpectrum K ϖ ρ)
    {a : K.carrier} (ha : x.seminorm a ≤ 1) : a ∈ K.plus := by
  obtain ⟨b, hb⟩ := hϖ.isUnit.exists_left_inv
  have hbd := (Huber.IsUniform.isBounded_powerBoundedSubring
    (A := K.carrier)).subset K.le_powerBounded
  rw [hU.2.1, Huber.mem_powerBoundedSubring, Huber.isPowerBounded_iff]
  refine ((Huber.isBounded_singleton b).mul hbd).subset ?_
  rintro _ ⟨n, rfl⟩
  have hm : ϖ * a ^ n ∈ K.plus := arcField_strict hU x (by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right (apply_nonneg _ _) (pow_le_one₀
      (apply_nonneg x.seminorm a) ha)).trans_lt (x.normalized.trans_lt hρ'))
  exact ⟨b, rfl, _, hm, by simp only [← mul_assoc, hb, one_mul]⟩

private theorem arcField_basis (hU : ArcField K) (hϖ : Huber.IsPseudoUniformizer ϖ)
    (hρ : 0 < ρ) (x : RankOneSpectrum K ϖ ρ) :
    (𝓝 (0 : K.carrier)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | x.seminorm a < ε} := by
  have hbd := (Huber.IsUniform.isBounded_powerBoundedSubring
    (A := K.carrier)).subset K.le_powerBounded
  refine Filter.hasBasis_iff.mpr fun S ↦ ⟨fun hS ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hbd.exists_pow_mul_subset hϖ.isTopologicallyNilpotent hS
    obtain ⟨b, hb⟩ := (hϖ.isUnit.pow n).exists_right_inv
    refine ⟨ρ ^ n, pow_pos hρ _, fun a ha ↦ hn ?_⟩
    have hmul : x.seminorm b * ρ ^ n = 1 := by
      have ht := congrArg x.seminorm hb
      rwa [map_mul, map_pow, x.normalized, mul_comm, map_one] at ht
    have hba : b * a ∈ K.plus := arcField_strict hU x (by
      rw [map_mul, ← hmul]
      exact mul_lt_mul_of_pos_left ha (lt_of_le_of_ne (apply_nonneg _ _) fun hz ↦ by
        rw [← hz, zero_mul] at hmul
        exact zero_ne_one hmul))
    exact ⟨ϖ ^ n, rfl, _, hba, by simp only [← mul_assoc, hb, one_mul]⟩
  · rintro ⟨ε, hε, hS⟩
    exact Filter.mem_of_superset ((isOpen_lt x.continuous_seminorm continuous_const).mem_nhds
      (show x.seminorm 0 < ε by rwa [map_zero])) hS

/-- Fractions lift to the field, so the residue map has dense image. Completeness closes it. -/
private theorem arcField_residueEquiv (hU : ArcField K)
    (hϖ : Huber.IsPseudoUniformizer ϖ) (hρ : 0 < ρ) (x : RankOneSpectrum K ϖ ρ) :
    Topology.IsInducing x.residueMap ∧ Function.Bijective x.residueMap := by
  let := hU.1.toField
  have hi : Topology.IsInducing x.residueMap := by
    apply IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr
    apply (arcField_basis hU hϖ hρ x).eq_of_same_basis
    simpa only [Set.preimage_ofPred_eq, Metric.ball, dist_zero_right, x.norm_residueMap] using
      ((Metric.nhds_basis_ball (x := (0 : x.CompletedResidueField))).comap x.residueMap)
  have hd : DenseRange x.residueMap := by
    let _ : IsDomain (K.carrier ⧸ x.kerIdeal) := x.isDomain_quotientKer
    refine x.denseRange_residueFracMap.mono ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (K.carrier ⧸ x.kerIdeal) z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a / b, by rw [map_div₀, map_div₀, x.residueFracMap_mk, x.residueFracMap_mk]⟩
  have he : IsUniformEmbedding x.residueMap :=
    ⟨AddMonoidHom.isUniformInducing_of_isInducing hi, RingHom.injective _⟩
  refine ⟨hi, he.injective, ?_⟩
  rw [← Set.range_eq_univ, ← hd.closure_range, he.isClosedEmbedding.isClosed_range.closure_eq]

private theorem arcField_model (hU : ArcField K)
    (hclosed : letI := hU.1.toField; IsAlgClosed K.carrier)
    (hϖ : Huber.IsPseudoUniformizer ϖ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ (L : Type u) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L)
      (_ : IsAlgClosed L) (_ : CompleteSpace L) (e : K.carrier ≃+* L),
      Continuous e ∧ Continuous e.symm ∧ ∀ a, a ∈ K.plus ↔ ‖e a‖ ≤ 1 := by
  let := hU.1.toField
  have hn : Nonempty (RankOneSpectrum K ϖ ρ) := by
    by_contra! hempty
    have hz := (normalizedSpectralNorm_spec K ϖ hϖ.isUnit hϖ.isTopologicallyNilpotent
      ρ hρ hρ').2.2.2.2.2.2.1 1
    exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))
  obtain ⟨x⟩ := hn
  obtain ⟨hi, hb⟩ := arcField_residueEquiv hU hϖ hρ x
  let L := x.CompletedResidueField
  let e : K.carrier ≃+* L := RingEquiv.ofBijective x.residueMap hb
  have he (a) : ‖e a‖ = x.seminorm a := x.norm_residueMap a
  have hc : Continuous e.symm := hi.continuous_iff.mpr
    (continuous_id.congr fun a ↦ (e.apply_symm_apply a).symm)
  let _ : NontriviallyNormedField L := .mk ⟨(e ϖ)⁻¹, by
    rw [norm_inv, he, x.normalized]
    exact (one_lt_inv₀ hρ).mpr hρ'⟩
  have : IsUltrametricDist L := x.isUltrametricDist_completedResidueField
  have : IsAlgClosed K.carrier := hclosed
  have : IsAlgClosed L := by
    constructor
    intro P
    have h := (IsAlgClosed.splits (P.map e.symm.toRingHom)).map e.toRingHom
    rw [Polynomial.map_map, show e.toRingHom.comp e.symm.toRingHom = RingHom.id _
      from RingHom.ext e.apply_symm_apply, Polynomial.map_id] at h
    exact h
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, e,
    x.continuous_residueMap, hc, fun a ↦ ?_⟩
  rw [he]
  exact ⟨x.le_one_on_plus a, fun h ↦ arcField_unitBall hU hϖ hρ' x h⟩

end ArcField

section Normalization

variable {B : Type u} [CommRing B] {K : UniformTateTest B}

private theorem arc_point {A : Type u} [CommRing A] (w : K.carrier)
    (φ : K.carrier →+* A) (v : MulRingSeminorm A)
    (hc : Continuous fun x ↦ v (φ x)) (hb : ∀ x ∈ K.plus, v (φ x) ≤ 1)
    (hw : 0 < v (φ w)) (hw' : v (φ w) < 1) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ r : RankOneSpectrum K w ρ, ∀ x, r.seminorm x =
      v (φ x) ^ (Real.log ρ / Real.log (v (φ w))) := by
  let t := Real.log ρ / Real.log (v (φ w))
  have ht : 0 < t := div_pos_of_neg_of_neg (Real.log_neg hρ hρ') (Real.log_neg hw hw')
  let p : MulRingSeminorm K.carrier := {
    toFun x := v (φ x)
    map_zero' := by rw [map_zero, map_zero]
    map_one' := by rw [map_one, map_one]
    map_mul' x y := by rw [map_mul, map_mul]
    neg' x := by rw [map_neg, map_neg_eq_map]
    add_le' x y := by rw [map_add]; exact map_add_le_add v _ _ }
  let x : RankOneSpectrum K w (v (φ w)) := ⟨p, hc, hb, rfl⟩
  have hn (b : K.carrier) := apply_nonneg x.seminorm b
  let f : MulRingSeminorm K.carrier :=
    { toFun b := x.seminorm b ^ t
      map_zero' := by rw [map_zero, Real.zero_rpow ht.ne']
      map_one' := by rw [map_one, Real.one_rpow]
      map_mul' b d := by rw [map_mul, Real.mul_rpow (hn b) (hn d)]
      neg' b := by rw [map_neg_eq_map]
      add_le' b d := by
        refine (Real.rpow_le_rpow (hn _) (x.isNonarchimedean b d) ht.le).trans ?_
        rcases le_total (x.seminorm b) (x.seminorm d) with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (hn _) _)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (hn _) _) }
  have he : v (φ w) ^ t = ρ := by
    dsimp only [t]
    rw [Real.rpow_def_of_pos hw, mul_div_cancel₀ _ (Real.log_neg hw hw').ne, Real.exp_log hρ]
  exact ⟨⟨f, x.continuous_seminorm.rpow_const (fun _ ↦ Or.inr ht.le),
    fun b hb ↦ Real.rpow_le_one (hn b) (x.le_one_on_plus b hb) ht.le, he⟩, fun _ ↦ rfl⟩

private theorem arcField_normalized (hf : ArcField K)
    (e : K.carrier ≃+* L) (hc : Continuous e) (hb : ∀ x, x ∈ K.plus ↔ ‖e x‖ ≤ 1)
    {w : K.carrier} (hw : 0 < ‖e w‖) (hw' : ‖e w‖ < 1)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (a : K.carrier) :
    normalizedSpectralNorm K w ρ a = ‖e a‖ ^ (Real.log ρ / Real.log ‖e w‖) := by
  let := hf.1.toField
  obtain ⟨x, hx⟩ := arc_point (K := K) w e.toRingHom (NormedField.toMulRingNorm L).toMulRingSeminorm
    (continuous_norm.comp hc) (fun b h ↦ (hb b).mp h) hw hw' hρ hρ'
  have hlt (z y : RankOneSpectrum K w ρ) (b : K.carrier) (h : z.seminorm b < 1) :
      y.seminorm b < 1 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hρ h
    have ht := y.le_one_on_plus _ (arcField_strict hf z (a := b ^ n / w) (by
      rw [map_div₀, map_pow, z.normalized, div_lt_one hρ]
      exact hn))
    rw [map_div₀, map_pow, y.normalized, div_le_one hρ] at ht
    exact lt_of_not_ge fun h' ↦ hρ'.not_ge ((one_le_pow₀ h').trans ht)
  let abv (z : RankOneSpectrum K w ρ) : AbsoluteValue K.carrier ℝ :=
    MulRingNorm.toAbsoluteValue
      { z.seminorm with
        eq_zero_of_map_eq_zero' := fun b h ↦ by
          by_contra h'
          exact ((isUnit_iff_ne_zero.mpr h').map z.seminorm).ne_zero h }
  have he (y : RankOneSpectrum K w ρ) : abv y = abv x := by
    have heq : (abv y).IsEquiv (abv x) :=
      AbsoluteValue.isEquiv_iff_lt_one_iff.mpr (fun b ↦ ⟨hlt y x b, hlt x y b⟩)
    have hn : w ≠ 0 := fun h ↦ hw.ne' (by rw [h, map_zero, norm_zero])
    exact heq.eq_of_apply_eq hn (y.normalized.trans_ne hρ'.ne)
      (y.normalized.trans x.normalized.symm)
  have : Nonempty (RankOneSpectrum K w ρ) := ⟨x⟩
  rw [normalizedSpectralNorm, show Set.range (fun y : RankOneSpectrum K w ρ ↦
      y.seminorm a) = {x.seminorm a} from
    Set.range_eq_singleton_iff.mpr (fun y ↦ DFunLike.congr_fun (he y) a), csSup_singleton]
  exact hx a

end Normalization

variable {B : Type u} [CommRing B] {K : UniformTateTest B} [CompleteSpace L]

private structure DiscBase (K : UniformTateTest B) (L : Type u) [NontriviallyNormedField L] where
  field : ArcField K
  e : K.carrier ≃+* L
  forward : Continuous e
  backward : Continuous e.symm
  plus : ∀ a, a ∈ K.plus ↔ ‖e a‖ ≤ 1

/-- The disc algebra and its restriction are closed subrings of the same
bounded function ring, both containing every constant. -/
private structure DiscRing (J L : Type u) [NontriviallyNormedField L] where
  ring : Subring (Fns J L)
  closed : IsClosed (ring : Set (Fns J L))
  constants : ∀ a, discConst J a ∈ ring

namespace DiscRing

private def constHom (A : DiscRing J L) : L →+* A.ring :=
  (discConst J).codRestrict _ A.constants

private def evalHom (A : DiscRing J L) (j : J) : A.ring →+* L :=
  (discEval j).comp A.ring.subtype

private theorem norm_le (A : DiscRing J L) (f : A.ring) {r : ℝ} (hr : 0 ≤ r) :
    ‖f‖ ≤ r ↔ ∀ j, ‖A.evalHom j f‖ ≤ r :=
  ⟨fun h j ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero f.val j).trans h,
    fun h ↦ lp.norm_le_of_forall_le hr h⟩

private theorem norm_pow_mul (A : DiscRing J L) : IsPowMul (‖·‖ : A.ring → ℝ) := by
  intro f n hn
  suffices ‖f.val ^ n‖ = ‖f.val‖ ^ n from this
  rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup,
    Real.iSup_pow_of_ne_zero (fun i ↦ norm_nonneg (f.val i)) (Nat.ne_of_gt hn)]
  congr 1
  funext j
  exact norm_pow (f.val j) n

private theorem ultra (A : DiscRing J L) : IsUltrametricDist A.ring :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    fun f g ↦ (A.norm_le _ ((norm_nonneg f).trans (le_max_left _ _))).2 fun j ↦ by
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (lp.norm_apply_le_norm ENNReal.top_ne_zero f.val j)
          (lp.norm_apply_le_norm ENNReal.top_ne_zero g.val j))

private def unitBall (A : DiscRing J L) : Subring A.ring where
  carrier := {f | ∀ j, ‖A.evalHom j f‖ ≤ 1}
  zero_mem' := fun j ↦ by rw [map_zero, norm_zero]; exact zero_le_one
  one_mem' := fun j ↦ by rw [map_one, norm_one]
  add_mem' hf hg j := by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf j) (hg j))
  neg_mem' hf j := by rw [map_neg, norm_neg]; exact hf j
  mul_mem' hf hg j := by
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg j)).trans (hf j)

private def test (A : DiscRing J L) (E : DiscBase K L) : UniformTateTest B := by
  have : CompleteSpace A.ring := @IsClosed.completeSpace_coe _ _ _ _ A.closed
  have : IsUltrametricDist A.ring := A.ultra
  have hex := NormedField.exists_lt_norm_lt_of_isAlgClosed L (le_refl 0) zero_lt_one
  let a := hex.choose
  have ha : 0 < ‖a‖ := hex.choose_spec.1
  have ha' : ‖a‖ < 1 := hex.choose_spec.2
  have hu : IsUnit (A.constHom a) := (norm_pos_iff.mp ha).isUnit.map A.constHom
  have ht : ‖A.constHom a‖ < 1 :=
    ((A.norm_le _ ha.le).mpr (fun _ ↦ le_rfl)).trans_lt ha'
  have : Huber.IsTateRing A.ring := Huber.IsTateRing.of_isUnit_norm_lt_one hu ht
  have : Huber.IsUniform A.ring :=
    Huber.IsUniform.of_isPowMul (Huber.IsPseudoUniformizer.of_norm_lt_one hu ht) A.norm_pow_mul
  exact
    { carrier := A.ring
      plus := A.unitBall
      isOpen_plus := A.unitBall.toAddSubgroup.isOpen_of_mem_nhds
        (mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun f hf ↦
          (A.norm_le _ zero_le_one).mp (mem_ball_zero_iff.mp hf).le)
      le_powerBounded := fun f hf ↦ Huber.mem_powerBoundedSubring.mpr
        (Huber.IsPowerBounded.of_norm_le_one ((A.norm_le _ zero_le_one).mpr hf))
      isIntegrallyClosed_plus := fun f hf j ↦ by
        let r : A.unitBall →+* normedFieldPlus L :=
          ((A.evalHom j).comp A.unitBall.subtype).codRestrict _ (fun a ↦ a.property j)
        exact normedFieldPlus_isIntegrallyClosed L (A.evalHom j f)
          (IsIntegral.map_of_comp_eq r (A.evalHom j) rfl hf)
      algebraMapB := A.constHom.comp (E.e.toRingHom.comp K.algebraMapB)
      map_mem_plus := fun b _ ↦ (E.plus _).mp (K.map_mem_plus b) }

private def includeField (A : DiscRing J L) (E : DiscBase K L) : K ⟶ A.test E where
  toRingHom := A.constHom.comp E.e.toRingHom
  continuous_toRingHom := by
    have hc : Continuous A.constHom :=
      AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by
        rw [one_mul]; exact (A.norm_le _ (norm_nonneg x)).mpr fun _ ↦ le_rfl
    exact hc.comp E.forward
  map_mem_plus a ha _ := (E.plus a).mp ha
  commutes := rfl

private def specialize (A : DiscRing J L) (E : DiscBase K L) (j : J) : A.test E ⟶ K where
  toRingHom := E.e.symm.toRingHom.comp (A.evalHom j)
  continuous_toRingHom := by
    have hc : Continuous (A.evalHom j) :=
      AddMonoidHomClass.continuous_of_bound _ 1 fun f ↦ by
        rw [one_mul]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero f.val j
    exact E.backward.comp hc
  map_mem_plus f hf := (E.plus _).mpr
    ((congrArg norm (E.e.apply_symm_apply (A.evalHom j f))).trans_le (hf j))
  commutes := RingHom.ext fun b ↦ E.e.symm_apply_apply (K.algebraMapB b)

private theorem split (A : DiscRing J L) (E : DiscBase K L) (j : J) :
    A.includeField E ≫ A.specialize E j = 𝟙 K :=
  UniformTateTest.Hom.ext (RingHom.ext fun a ↦ E.e.symm_apply_apply a)

private theorem point_bounds (W : DiscRing J L) (h : W.ring)
    (hu : IsUnit h) (hn : IsTopologicallyNilpotent h) (q : Ultrafilter J) :
    0 < discVal q h.val ∧ discVal q h.val < 1 := by
  have hh : IsTopologicallyNilpotent h.val := hn.map
    (show Continuous W.ring.subtype from continuous_subtypeVal)
  obtain ⟨n, hn'⟩ := (hh.eventually_mem (Metric.ball_mem_nhds _ zero_lt_one)).exists
  rw [Metric.mem_ball, dist_zero_right] at hn'
  have hl := (discVal_le q (h.val ^ n)).trans_lt hn'
  rw [map_pow] at hl
  exact ⟨lt_of_le_of_ne' (apply_nonneg _ _)
    ((hu.map W.ring.subtype).map (discVal q)).ne_zero,
    lt_of_not_ge fun h' ↦ hl.not_ge (one_le_pow₀ h')⟩

-- Normalize each ultralimit by the value of h. The exponent varies
-- continuously and stays positive, including where another function vanishes.
private theorem points (W : DiscRing J L) (E : DiscBase K L)
    (w : (W.test E).carrier) (hu : IsUnit w) (hn : IsTopologicallyNilpotent w)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ θ : Ultrafilter J → RankOneSpectrum (W.test E) w ρ,
      (∀ j z, (θ (pure j)).seminorm z =
        normalizedSpectralNorm K ((W.specialize E j).toRingHom w) ρ
          ((W.specialize E j).toRingHom z)) ∧
      (∀ q u, (∀ f ∈ W.ring, discVal q f = discVal u f) → θ q = θ u) ∧
      ∀ (R : ℝ) (v : Set.Icc 0 R → Ultrafilter J),
        (∀ f ∈ W.ring, Continuous fun r ↦ discVal (v r) f) → Continuous fun r ↦ θ (v r) := by
  let h : W.ring := w
  have hb := W.point_bounds h hu hn
  choose θ hθ using fun q ↦ arc_point (K := W.test E) w W.ring.subtype (discVal q)
    ((discVal_continuous q).comp continuous_subtypeVal)
    (fun f hf ↦ (discVal_le q _).trans ((W.norm_le _ zero_le_one).mpr hf))
    (hb q).1 (hb q).2 hρ hρ'
  refine ⟨θ, ?_, ?_, ?_⟩
  · intro j z
    have he (f : W.ring) : discVal (pure j) f.val =
        ‖E.e ((W.specialize E j).toRingHom f)‖ :=
      (discVal_pure j _).trans (congrArg norm (E.e.apply_symm_apply (W.evalHom j f))).symm
    have hl := hb (pure j)
    rw [he] at hl
    exact (hθ (pure j) z).trans (by
      rw [arcField_normalized E.field E.e E.forward E.plus hl.1 hl.2 hρ hρ']
      exact congrArg₂ (fun x y : ℝ ↦ x ^ (Real.log ρ / Real.log y)) (he z) (he h))
  · intro q u he
    apply RankOneSpectrum.ext
    exact DFunLike.ext _ _ fun z ↦ (hθ q z).trans ((congrArg₂
      (fun x y : ℝ ↦ x ^ (Real.log ρ / Real.log y))
        (he _ (show W.ring.subtype z ∈ W.ring from Subtype.property z))
        (he _ h.property)).trans (hθ u z).symm)
  · intro R v hv
    refine continuous_induced_rng.mpr (continuous_pi fun z ↦ ?_)
    have hc := hv h.val h.property
    have ht := continuous_const (y := Real.log ρ) |>.div
      (hc.log fun r ↦ (hb (v r)).1.ne') (fun r ↦ (Real.log_neg (hb (v r)).1 (hb (v r)).2).ne)
    have hp := (hv _ (show W.ring.subtype z ∈ W.ring from Subtype.property z)).rpow ht
      (fun r ↦ Or.inr (div_pos_of_neg_of_neg (Real.log_neg hρ hρ')
        (Real.log_neg (hb (v r)).1 (hb (v r)).2)))
    exact hp.congr fun r ↦ (hθ (v r) z).symm

private def cut (A : DiscRing J L) (h : A.ring) (σ : J → J) : DiscRing J L where
  ring := (discFractions A.ring h σ).topologicalClosure
  closed := (discFractions A.ring h σ).isClosed_topologicalClosure
  constants x := discFractions_mem A.ring h σ (A.constHom x)

private def pull (A : DiscRing J L) (h : A.ring) (σ : J → J) :
    A.ring →+* (A.cut h σ).ring :=
  ((pullDisc σ).comp A.ring.subtype).codRestrict _ (discFractions_mem A.ring h σ)

private def restriction (A : DiscRing J L) (E : DiscBase K L) (h : A.ring) (σ : J → J) :
    A.test E ⟶ (A.cut h σ).test E where
  toRingHom := A.pull h σ
  continuous_toRingHom := by
    have hc : Continuous (A.pull h σ) :=
      AddMonoidHomClass.continuous_of_bound _ 1 fun f ↦ by
        rw [one_mul]
        exact ((A.cut h σ).norm_le _ (norm_nonneg f)).mpr fun i ↦
          lp.norm_apply_le_norm ENNReal.top_ne_zero f.val (σ i)
    exact hc
  map_mem_plus _ hf i := hf (σ i)
  commutes := rfl

private theorem restriction_eval (A : DiscRing J L) (E : DiscBase K L) (h : A.ring)
    {σ : J → J} (j : J) (hj : σ j = j) :
    A.restriction E h σ ≫ (A.cut h σ).specialize E j = A.specialize E j :=
  UniformTateTest.Hom.ext (RingHom.ext fun f ↦
    congrArg (fun i ↦ E.e.symm (A.evalHom i f)) hj)

private theorem eval_pos (A : DiscRing J L) (E : DiscBase K L) (h : A.ring) (j : J)
    (hj : IsUnit ((A.specialize E j).toRingHom h)) : 0 < ‖discEval j h.val‖ := by
  have hu := hj.map E.e.toRingHom
  have hu' : IsUnit (E.e (E.e.symm (A.evalHom j h))) := hu
  rw [E.e.apply_symm_apply] at hu'
  exact norm_pos_iff.mpr hu'.ne_zero

end DiscRing

namespace RootDisc

private def algebra (D : RootDisc J L) : DiscRing J L :=
  ⟨D.polys.topologicalClosure, D.polys.isClosed_topologicalClosure, D.const_mem⟩

private theorem localize (D : RootDisc J L) (E : DiscBase K L) (j k : J)
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (h : (D.algebra.test E).carrier) (hn : IsTopologicallyNilpotent h)
    (hj : IsUnit ((D.algebra.specialize E j).toRingHom h))
    (hk : IsUnit ((D.algebra.specialize E k).toRingHom h)) :
    ∃ (W : UniformTateTest B) (q : D.algebra.test E ⟶ W) (f g : W ⟶ K)
      (r s : RankOneSpectrum W (q.toRingHom h) ρ),
      IsUnit (q.toRingHom h) ∧ q ≫ f = D.algebra.specialize E j ∧
      q ≫ g = D.algebra.specialize E k ∧
      (∀ z, r.seminorm z = normalizedSpectralNorm K
        ((D.algebra.specialize E j).toRingHom h) ρ (f.toRingHom z)) ∧
      (∀ z, s.seminorm z = normalizedSpectralNorm K
        ((D.algebra.specialize E k).toRingHom h) ρ (g.toRingHom z)) ∧
      Nonempty (Path r s) := by
  let A := D.algebra
  let a : A.ring := h
  obtain ⟨c, hc, hmin⟩ := exists_between (lt_min (A.eval_pos E a j hj) (A.eval_pos E a k hk))
  obtain ⟨hj', hk'⟩ := lt_min_iff.mp hmin
  let σ (i : J) := if c ≤ ‖discEval i a.val‖ then i else j
  have hσ (i : J) (hi : c ≤ ‖discEval i a.val‖) : σ i = i := ite_eq_left hi
  have hb (i : J) : c ≤ ‖discEval (σ i) a.val‖ := by
    dsimp only [σ]
    split
    · assumption
    · exact hj'.le
  let W := A.cut a σ
  let q := A.restriction E a σ
  have hu : IsUnit (q.toRingHom h) := discFractions_unit A.ring a σ hc hb
  have he (i : J) (hi : c < ‖discEval i a.val‖) : q ≫ W.specialize E i = A.specialize E i :=
    A.restriction_eval E a i (hσ i hi.le)
  obtain ⟨θ, hθ, heq, ht⟩ := W.points E (q.toRingHom h) hu
    (hn.map q.continuous_toRingHom) hρ hρ'
  refine ⟨W.test E, q, W.specialize E j, W.specialize E k, θ (pure j), θ (pure k),
    hu, he j hj', he k hk', ?_, ?_, D.join_fractions a hc hσ j k hj' hk' θ heq ht⟩
  · exact fun z ↦ (hθ j z).trans (congrArg
      (fun f ↦ normalizedSpectralNorm K (UniformTateTest.Hom.toRingHom f h) ρ
        ((W.specialize E j).toRingHom z)) (he j hj'))
  · exact fun z ↦ (hθ k z).trans (congrArg
      (fun f ↦ normalizedSpectralNorm K (UniformTateTest.Hom.toRingHom f h) ρ
        ((W.specialize E k).toRingHom z)) (he k hk'))

end RootDisc

private theorem rootDiscArc_proof : RootDiscArc.{u} := by
  intro B _ K hf hp hv hclosed p hprime a b ha hb ha' hb' ρ hρ hρ'
  have hK : ArcField K := ⟨hf, hp, hv⟩
  obtain ⟨L, _, _, _, _, e, he, he', hplus⟩ := arcField_model hK hclosed ha hρ hρ'
  let E : DiscBase K L := ⟨hK, e, he, he', hplus⟩
  obtain ⟨J, D, j, k, hd, hj, hk⟩ := rootDisc_exists hprime.pos (e ∘ a) (e ∘ b)
    (fun i ↦ by simp only [Function.comp_apply, ← map_pow, ha'])
    (fun i ↦ by simp only [Function.comp_apply, ← map_pow, hb'])
    (nil_norm_lt_one (ha.isTopologicallyNilpotent.map he))
    (nil_norm_lt_one (hb.isTopologicallyNilpotent.map he))
  let A := D.algebra
  let t (n : ℕ) : A.ring := ⟨D.t n, D.coord_mem n⟩
  have hn (n : ℕ) : IsTopologicallyNilpotent (t n) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((D.bound n).trans_lt (D.small n) :
      ‖t n‖ < 1)
  have ht (n : ℕ) : t (n + 1) ^ p = t n := Subtype.ext (by
    rw [Subring.coe_pow, ← hd]
    exact D.step n)
  refine ⟨A.test E, A.includeField E, t, A.specialize E j, A.specialize E k,
    A.split E j, A.split E k, hn, ht, ?_, ?_, D.localize E j k hρ hρ'⟩
  · exact fun n ↦ (congrArg e.symm (hj n)).trans (e.symm_apply_apply (a n))
  · exact fun n ↦ (congrArg e.symm (hk n)).trans (e.symm_apply_apply (b n))

end Disc

-- Adapt the root evaluation and prime-to-p inversion from LocalCompletionGeometry.
-- Here the uniformizer is invertible, so the analytic disc may include t = 0.
section ArcRoots

variable {v₀ : ChartPlace H}

private theorem adic_pair {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {a b : R} (ha : IsAdic (Ideal.span {a})) (hb : IsTopologicallyNilpotent b) :
    IsAdic (Ideal.span {b, a}) := by
  rw [Ideal.span_insert, isAdic_iff]
  constructor
  · intro n
    apply ((Ideal.span {b} ⊔ Ideal.span {a} : Ideal R) ^ n).toAddSubgroup.isOpen_of_mem_nhds
      (g := 0)
    exact Filter.mem_of_superset (ha.hasBasis_nhds_zero.mem_of_mem (i := n) trivial)
      (Ideal.pow_right_mono le_sup_right n)
  · intro U hU
    obtain ⟨n, _, hn⟩ := ha.hasBasis_nhds_zero.mem_iff.mp hU
    obtain ⟨m, hm⟩ := (hb.eventually_mem (ha.hasBasis_nhds_zero.mem_of_mem (i := n) trivial)).exists
    refine ⟨m + n, Set.Subset.trans ?_ hn⟩
    have hle : (Ideal.span {b} ⊔ Ideal.span {a} : Ideal R) ^ (m + n) ≤
        Ideal.span {a} ^ n := Ideal.sup_pow_add_le_pow_sup_pow.trans
      (sup_le (by rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]; exact hm) le_rfl)
    exact hle

private theorem stage_constant {R : Type*} [CommRing R] (π : R) (f : PowerSeries R)
    (i : ℕ) (b : R) :
    towerStage π f i (PowerSeries.C b) = towerStage π f 0 (PowerSeries.C b) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := towerStage_succ π f i (PowerSeries.C b)
    rw [PowerSeries.subst_C] at h
    exact h.trans ih

private theorem root_stage_pow {R : Type*} [CommRing R] (π : R) {p : ℕ} (hp : p ≠ 0) (i : ℕ) :
    towerStage π (PowerSeries.X ^ p) i PowerSeries.X ^ (p ^ i) =
      towerStage π (PowerSeries.X ^ p) 0 PowerSeries.X := by
  induction i with
  | zero => rw [pow_zero, pow_one]
  | succ i ih =>
    have h := towerStage_succ π (PowerSeries.X ^ p) i PowerSeries.X
    rw [PowerSeries.subst_X (PowerSeries.HasSubst.X_pow hp), map_pow] at h
    rw [pow_succ', pow_mul, h, ih]

private theorem parameter_tower_map_ideal (T : TowerParameter v₀ M) :
    (towerIdeal v₀.π (PowerSeries.X ^ v₀.p)).map T.equiv.toRingHom =
      towerIdeal v₀.π (divisionStep v₀ M) := by
  let b := towerStage v₀.π (divisionStep v₀ M) 0 (PowerSeries.C v₀.π)
  let h := towerStage v₀.π (divisionStep v₀ M) 0 PowerSeries.X
  let t := T.equiv (towerStage v₀.π (PowerSeries.X ^ v₀.p) 0 PowerSeries.X)
  have hδ : t - h ∈ Ideal.span {b} := T.mod_pi
  rw [towerIdeal, Ideal.map_span, Set.image_pair]
  change Ideal.span {T.equiv (towerStage v₀.π (PowerSeries.X ^ v₀.p) 0 (PowerSeries.C v₀.π)), t} =
    Ideal.span {b, h}
  rw [T.constants]
  have hb₁ : Ideal.span {b} ≤ Ideal.span {b, h} :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hb₂ : Ideal.span {b} ≤ Ideal.span {b, t} :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
    exact sub_add_cancel t h ▸ (Ideal.span {b, h}).add_mem (hb₁ hδ)
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
    exact sub_sub_cancel t h ▸ (Ideal.span {b, t}).sub_mem
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) (hb₂ hδ)

private theorem extend_root_stages {R₀ R : Type u} [CommRing R₀] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [IsLinearTopology R R]
    (π : R₀) {p : ℕ} (hp : p ≠ 0) (E₀ : ℕ → PowerSeries R₀ →+* R)
    (hc : ∀ n b, E₀ n (PowerSeries.C b) = E₀ 0 (PowerSeries.C b))
    (ht : ∀ i, E₀ (i + 1) PowerSeries.X ^ p = E₀ i PowerSeries.X)
    (hn : ∀ i, IsTopologicallyNilpotent (E₀ i PowerSeries.X))
    (J : Ideal R) [IsAdicComplete J R] (hJ : IsAdic J)
    (ha : E₀ 0 (PowerSeries.C π) ∈ J) (hb : E₀ 0 PowerSeries.X ∈ J) :
    ∃ φ : CompletedTower π (PowerSeries.X ^ p) →+* R,
      (∀ i P, φ (towerStage π (PowerSeries.X ^ p) i P) = E₀ i P) ∧
      ∀ U ∈ nhds (0 : R), ∃ n : ℕ, ∀ x ∈ towerIdeal π (PowerSeries.X ^ p) ^ n, φ x ∈ U := by
  let f : PowerSeries R₀ := PowerSeries.X ^ p
  have hf : f.constantCoeff = 0 := by rw [show f = PowerSeries.X ^ p from rfl, map_pow,
    PowerSeries.constantCoeff_X, zero_pow hp]
  let L := (PowerSeries.substAlgHom (R := R₀) (PowerSeries.HasSubst.X_pow (R := R₀) hp)).toRingHom
  have hL (P) : L P = P.subst f := congrFun (PowerSeries.coe_substAlgHom (R := R₀)
    (PowerSeries.HasSubst.X_pow hp)) P
  -- Every stage is used. The extension property needs no extra power condition,
  -- so we take the auxiliary exponent of the chain to be one.
  have C := chart_chain π 1 0 f L L hL (fun _ ↦ rfl)
    (fun b ↦ by rw [hL, PowerSeries.subst_C]; rfl)
    (fun P ↦ by rw [hL, PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hf,
      Algebra.algebraMap_self_apply])
    (fun P ↦ ⟨L P, by rw [pow_one, sub_self]; exact dvd_zero _⟩)
  have step (i : ℕ) (P : PowerSeries R₀) : E₀ (i + 1) (L P) = E₀ i P := by
    rw [hL]
    exact chart_eval_compatible hf (fun b ↦ (hc (i + 1) b).trans (hc i b).symm)
      ((map_pow (E₀ (i + 1)) _ p).trans (ht i)) (hn i) P
  obtain ⟨φ, hφ, he⟩ := C.extend J E₀ step ha hb
  refine ⟨φ, fun i P ↦ by simpa only [Nat.zero_add, mul_one] using he i P, fun U hU ↦ ?_⟩
  obtain ⟨n, _, hn'⟩ := hJ.hasBasis_nhds_zero.mem_iff.mp hU
  refine ⟨n, fun x hx ↦ hn' (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hφ) n ?_)⟩
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hx

private theorem root_evaluation (S : UniformTateTest (𝓞 H))
    (j : v₀.w.adicCompletionIntegers H →+* S.plus) (hj : IsTopologicallyNilpotent (j v₀.π))
    (t : ℕ → S.carrier) (hu : IsUnit (j v₀.π).val) (hn : ∀ n, IsTopologicallyNilpotent (t n))
    (ht : ∀ n, t (n + 1) ^ v₀.p = t n) :
    ∃ φ : CompletedTower v₀.π (PowerSeries.X ^ v₀.p) →+* S.plus,
      (∀ b, φ (towerStage v₀.π (PowerSeries.X ^ v₀.p) 0 (PowerSeries.C b)) = j b) ∧
      (∀ i, (φ (towerStage v₀.π (PowerSeries.X ^ v₀.p) i PowerSeries.X)).val = t i) ∧
      ∀ U ∈ nhds (0 : S.plus), ∃ n : ℕ,
        ∀ x ∈ towerIdeal v₀.π (PowerSeries.X ^ v₀.p) ^ n, φ x ∈ U := by
  choose E₀ hX hC _ using fun n ↦ chart_eval_series_plus S j (hn n)
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have he (n) : IsTopologicallyNilpotent (E₀ n PowerSeries.X) := by
    have eq : E₀ n PowerSeries.X = ⟨t n, S.mem_plus_of_isTopologicallyNilpotent (hn n)⟩ :=
      Subtype.ext (hX n)
    rw [eq]
    exact S.isTopologicallyNilpotent_plus (hn n)
  let J := Ideal.span {j v₀.π, E₀ 0 PowerSeries.X}
  have ha : IsAdic J := by
    dsimp only [J]
    rw [Ideal.span_pair_comm]
    exact adic_pair (S.plus.isAdic_span_singleton_of_isOpen_of_isBounded S.isOpen_plus
      (Huber.IsUniform.isBounded_powerBoundedSubring.subset S.le_powerBounded)
      (Huber.isPseudoUniformizer_iff.mpr ⟨hu, tendsto_subtype_rng.mp hj⟩)
      (j v₀.π).property) (he 0)
  have : IsAdicComplete J S.plus := ha.isAdicComplete_iff.mpr ⟨S.completeSpace_plus, inferInstance⟩
  obtain ⟨φ, hφ, hc⟩ := extend_root_stages v₀.π v₀.prime.ne_zero E₀
    (fun n b ↦ (hC n b).trans (hC 0 b).symm)
    (fun i ↦ Subtype.ext (by rw [Subring.coe_pow, hX, hX, ht])) he J ha
    (by rw [hC]; exact Ideal.subset_span (Set.mem_insert _ _))
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  exact ⟨φ, fun b ↦ (hφ 0 _).trans (hC 0 b),
    fun i ↦ (congrArg Subtype.val (hφ i _)).trans (hX i), hc⟩

section DivisionEvaluation

-- At n = p^i m, invert the action of the prime-to-p part m on coordinate i.
private theorem complete_coordinates {E₀ : Type*} {p : ℕ} (hp : p.Prime) (d : ℕ → E₀ → E₀)
    (h1 : ∀ x, d 1 x = x) (hm : ∀ n m x, d (n * m) x = d n (d m x))
    (hb : ∀ m : ℕ+, Nat.Coprime m p → Function.Bijective (d m))
    (x : ℕ → E₀) (hx : ∀ i, d p (x (i + 1)) = x i) :
    ∃ y : ℕ+ → E₀, (∀ n m : ℕ+, y n = d m (y (n * m))) ∧
      ∀ i, y ⟨p ^ i, pow_pos hp.pos i⟩ = x i := by
  have step (i r₀ : ℕ) : d (p ^ r₀) (x (i + r₀)) = x i := by
    induction r₀ with
    | zero => rw [pow_zero, add_zero, h1]
    | succ r₀ ih => rw [pow_succ, hm, ← add_assoc, hx, ih]
  have h (n : ℕ+) : Function.Bijective (d (ordCompl[p] n.val)) :=
    hb ⟨_, Nat.ordCompl_pos p n.pos.ne'⟩ (Nat.coprime_ordCompl hp n.pos.ne').symm
  choose y hy using fun n : ℕ+ ↦ (h n).surjective (x (n.val.factorization p))
  refine ⟨y, fun n m ↦ (h n).injective ?_, fun i ↦ ?_⟩
  · have he : ordCompl[p] n.val * m.val = p ^ (m.val.factorization p) *
        (ordCompl[p] (n * m).val) := by
      rw [PNat.mul_coe, Nat.ordCompl_mul, mul_left_comm, Nat.ordProj_mul_ordCompl_eq_self]
    rw [hy, ← hm, he, hm, hy, PNat.mul_coe, Nat.factorization_mul n.pos.ne' m.pos.ne',
      Finsupp.add_apply, step]
  · have hpow : d (ordCompl[p] (p ^ i)) (y ⟨p ^ i, pow_pos hp.pos i⟩) =
        x ((p ^ i).factorization p) := hy ⟨p ^ i, pow_pos hp.pos i⟩
    rwa [Nat.ordCompl_self_pow hp, Nat.factorization_pow_self hp, h1] at hpow

variable (S : UniformTateTest (𝓞 H))

private def localAction (M : IntegralModel c) (m : ℕ)
    (x : {y : S.carrier // IsTopologicallyNilpotent y}) :
    {y : S.carrier // IsTopologicallyNilpotent y} :=
  ⟨S.evalFormalEndo (M.action.act (m : 𝓞 F)) x.val x.property,
    S.evalFormalEndo_isTopologicallyNilpotent _ _ _⟩

private theorem apply_localAction (M : IntegralModel c)
    (j : v₀.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v₀.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (E₀ : PowerSeries (v₀.w.adicCompletionIntegers H) →+* S.plus)
    (hC : ∀ b, E₀ (PowerSeries.C b) = j b)
    (hX : IsTopologicallyNilpotent (E₀ PowerSeries.X)) (m : ℕ) :
    (localAction S M m ⟨(E₀ PowerSeries.X).val, tendsto_subtype_rng.mp hX⟩).val =
      (E₀ (localDiscMap v₀.w (M.action.act (m : 𝓞 F)).toPowerSeries)).val := by
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have hn : IsTopologicallyNilpotent (E₀ PowerSeries.X).val := tendsto_subtype_rng.mp hX
  obtain ⟨G, hg, hc, hsum⟩ := chart_eval_series_plus S j hn
  have he : G = E₀ := chart_series_hom_ext_plus
    (RingHom.ext fun b ↦ (hc b).trans (hC b).symm) (Subtype.ext hg) hX
  subst G
  let e := M.action.act (m : 𝓞 F)
  have hs := hsum (localDiscMap v₀.w e.toPowerSeries)
  simp only [localDiscMap, PowerSeries.coeff_map, hj] at hs
  exact (S.hasSum_evalFormalEndo e _ hn).unique hs

private theorem localAction_evaluation (M : IntegralModel c)
    (j : v₀.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v₀.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (m : ℕ+) (x : {y : S.carrier // IsTopologicallyNilpotent y}) :
    ∃ E₀ : PowerSeries (v₀.w.adicCompletionIntegers H) →+* S.plus, (∀ b, E₀ (PowerSeries.C b) = j b) ∧
      (E₀ PowerSeries.X).val = x.val ∧
      (E₀ (localDiscMap v₀.w (M.action.act (m : 𝓞 F)).toPowerSeries)).val =
        (localAction S M m x).val := by
  obtain ⟨E₀, hx, hc, _⟩ := chart_eval_series_plus S j x.property
  have hn : IsTopologicallyNilpotent (E₀ PowerSeries.X) := by
    rw [show E₀ PowerSeries.X = ⟨x.val, S.mem_plus_of_isTopologicallyNilpotent x.property⟩
      from Subtype.ext hx]
    exact S.isTopologicallyNilpotent_plus x.property
  refine ⟨E₀, hc, hx, (apply_localAction S M j hj E₀ hc hn m).symm.trans ?_⟩
  exact congrArg (fun z ↦ (localAction S M m z).val) (Subtype.ext hx)

private theorem inverse_substitution_dvd {R₀ : Type*} [CommRing R₀] {P : PowerSeries R₀}
    (hP : P.constantCoeff = 0) (e : PowerSeries R₀ ≃+* PowerSeries R₀)
    (hsub : ∀ Q, e Q = Q.subst P) : PowerSeries.X ∣ e.symm PowerSeries.X := by
  apply PowerSeries.X_dvd_iff.mpr
  have h := e.apply_symm_apply PowerSeries.X
  rw [hsub] at h
  simpa only [PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hP,
    Algebra.algebraMap_self_apply, PowerSeries.constantCoeff_X] using
      congrArg PowerSeries.constantCoeff h

private theorem primeToP_equiv (M : IntegralModel c)
    (m : ℕ+) (hm : Nat.Coprime m v₀.p) :
    ∃ e : PowerSeries (v₀.w.adicCompletionIntegers H) ≃+* PowerSeries (v₀.w.adicCompletionIntegers H),
      (∀ b, e (PowerSeries.C b) = PowerSeries.C b) ∧
      e PowerSeries.X = localDiscMap v₀.w (M.action.act (m : 𝓞 F)).toPowerSeries ∧
      PowerSeries.X ∣ e.symm PowerSeries.X := by
  let P := localDiscMap v₀.w (M.action.act (m : 𝓞 F)).toPowerSeries
  have hP : P.constantCoeff = 0 := by
    dsimp only [P]
    rw [localDiscMap, PowerSeries.constantCoeff_map,
      (M.action.act _).zero_constantCoeff, map_zero]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hP
  let e := RingEquiv.ofBijective (PowerSeries.substAlgHom (R := (v₀.w.adicCompletionIntegers H)) hs)
    (show Function.Bijective ⇑(PowerSeries.substAlgHom (R := (v₀.w.adicCompletionIntegers H)) hs) by
      rw [PowerSeries.coe_substAlgHom]; exact primeToP_substitution v₀ M m hm)
  have hsub (Q) : e Q = Q.subst P :=
    congrFun (PowerSeries.coe_substAlgHom (R := (v₀.w.adicCompletionIntegers H)) hs) Q
  have hC (b) : e (PowerSeries.C b) = PowerSeries.C b := by rw [hsub, PowerSeries.subst_C]; rfl
  have hX : e PowerSeries.X = P := by rw [hsub, PowerSeries.subst_X hs]
  exact ⟨e, hC, hX, inverse_substitution_dvd hP e hsub⟩

private theorem localAction_bijective (M : IntegralModel c)
    (j : v₀.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v₀.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (m : ℕ+) (hm : Nat.Coprime m v₀.p) : Function.Bijective (localAction S M m) := by
  let P := localDiscMap v₀.w (M.action.act (m : 𝓞 F)).toPowerSeries
  obtain ⟨e, hC, hX, hd⟩ := primeToP_equiv (v₀ := v₀) M m hm
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have eval := localAction_evaluation S M j hj m
  constructor
  · intro x y hxy
    obtain ⟨E₀, hc, hx, he⟩ := eval x
    obtain ⟨G, hc', hy, hg⟩ := eval y
    have hnil : IsTopologicallyNilpotent (G P) := by
      rw [show G P = ⟨_, S.mem_plus_of_isTopologicallyNilpotent (localAction S M m y).property⟩
        from Subtype.ext hg]
      exact S.isTopologicallyNilpotent_plus (localAction S M m y).property
    have heq : E₀.comp e.toRingHom = G.comp e.toRingHom := by
      apply chart_series_hom_ext_plus
      · exact RingHom.ext fun b ↦ by
          simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hC, hc, hc']
      · exact Subtype.ext (by
          simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hX, he, hg, hxy])
      · simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hX] using hnil
    have hx' : E₀ = G := RingHom.ext fun Q ↦ by
      obtain ⟨R, rfl⟩ := e.surjective Q
      exact RingHom.congr_fun heq R
    exact Subtype.ext (hx.symm.trans ((congrArg (fun φ ↦ (φ PowerSeries.X).val) hx').trans hy))
  · intro x
    obtain ⟨E₀, hc, hx, _⟩ := eval x
    let G := E₀.comp e.symm.toRingHom
    have hc' (b) : G (PowerSeries.C b) = j b := by
      exact (congrArg E₀ (e.symm_apply_eq.mpr (hC b).symm)).trans (hc b)
    have hn : IsTopologicallyNilpotent (G PowerSeries.X) := by
      have he : IsTopologicallyNilpotent (E₀ PowerSeries.X) := by
        rw [show E₀ PowerSeries.X = ⟨x.val, S.mem_plus_of_isTopologicallyNilpotent x.property⟩
          from Subtype.ext hx]
        exact S.isTopologicallyNilpotent_plus x.property
      obtain ⟨Q, hQ⟩ := hd
      rw [show G PowerSeries.X = E₀ (e.symm PowerSeries.X) from rfl, hQ, map_mul]
      exact he.mul_right _
    refine ⟨⟨_, tendsto_subtype_rng.mp hn⟩,
      Subtype.ext ((apply_localAction S M j hj G hc' hn m).trans ?_)⟩
    exact (congrArg (fun Q ↦ (E₀ Q).val) (e.symm_apply_eq.mpr hX.symm)).trans hx

end DivisionEvaluation

private structure DiscCoordinates (M : IntegralModel c) (S : UniformTateTest (𝓞 H)) where
  coord : ℕ+ → S.carrier
  nil : ∀ n, IsTopologicallyNilpotent (coord n)
  compat : ∀ n m : ℕ+, coord n =
    S.evalFormalEndo (M.action.act (m : 𝓞 F)) (coord (n * m)) (nil (n * m))

private theorem division_coordinates (M : IntegralModel c)
    (S : UniformTateTest (𝓞 H)) (j : v₀.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v₀.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (φ : CompletedTower v₀.π (divisionStep v₀ M) →+* S.plus)
    (hc : ∀ b, φ (towerStage v₀.π (divisionStep v₀ M) 0 (PowerSeries.C b)) = j b)
    (hφ : ∀ U ∈ nhds (0 : S.plus), ∃ n : ℕ,
      ∀ x ∈ towerIdeal v₀.π (divisionStep v₀ M) ^ n, φ x ∈ U) :
    ∃ pt : DiscCoordinates M S, ∀ i,
      (φ (towerStage v₀.π (divisionStep v₀ M) i PowerSeries.X)).val =
        pt.coord ⟨v₀.p ^ i, pow_pos v₀.prime.pos i⟩ := by
  let f := divisionStep v₀ M
  let E₀ (i) := φ.comp (towerStage v₀.π f i)
  have hC (i b) : E₀ i (PowerSeries.C b) = j b :=
    (congrArg φ (stage_constant v₀.π f i b)).trans (hc b)
  have hn (i) : IsTopologicallyNilpotent (E₀ i PowerSeries.X) := by
    obtain ⟨m, hm⟩ := chart_stage_radical v₀ M i
    apply (isTopologicallyNilpotent_pow_iff (Nat.succ_ne_zero m)).mp
    dsimp only [E₀, RingHom.comp_apply]
    rw [← map_pow]
    apply chart_mem_ideal_nilpotent_eval _ _ hφ
    rw [pow_succ]
    exact Ideal.mul_mem_right _ _ hm
  let x := fun i ↦ (⟨(E₀ i PowerSeries.X).val, tendsto_subtype_rng.mp (hn i)⟩ :
    {y : S.carrier // IsTopologicallyNilpotent y})
  have step (i) : localAction S M v₀.p (x (i + 1)) = x i := by
    have h := towerStage_succ v₀.π f i PowerSeries.X
    have hf : f.constantCoeff = 0 := by
      dsimp only [f, divisionStep, localDiscMap]
      rw [PowerSeries.constantCoeff_map, (M.action.act _).zero_constantCoeff, map_zero]
    rw [PowerSeries.subst_X (.of_constantCoeff_zero' hf)] at h
    exact Subtype.ext ((apply_localAction S M j hj _ (hC _) (hn (i + 1)) v₀.p).trans
      (congrArg (fun z ↦ (φ z).val) h))
  have h1 (y) : localAction S M 1 y = y := by
    apply Subtype.ext
    dsimp only [localAction]
    rw [Nat.cast_one, M.action.act_one, S.evalFormalEndo_id]
  have hmul (n m y) : localAction S M (n * m) y = localAction S M n (localAction S M m y) := by
    apply Subtype.ext
    dsimp only [localAction]
    rw [Nat.cast_mul, M.action.act_mul, S.evalFormalEndo_comp]
  obtain ⟨y, hy, hy'⟩ := complete_coordinates v₀.prime _ h1 hmul
    (localAction_bijective S M j hj) x step
  refine ⟨⟨fun n ↦ (y n).val, fun n ↦ (y n).property,
    fun n m ↦ congrArg Subtype.val (hy n m)⟩, fun i ↦ congrArg Subtype.val (hy' i).symm⟩

private theorem division_of_roots (T : TowerParameter v₀ M) (S : UniformTateTest (𝓞 H))
    (f : v₀.w.adicCompletionIntegers H →+* S.carrier) (hf : Continuous f)
    (hp : ∀ b, f b ∈ S.plus)
    (hc : f.comp (algebraMap (𝓞 H) (v₀.w.adicCompletionIntegers H)) = S.algebraMapB)
    (t : ℕ → S.carrier) (hu : IsUnit (f v₀.π)) (hn : ∀ n, IsTopologicallyNilpotent (t n))
    (ht : ∀ n, t (n + 1) ^ v₀.p = t n) :
    ∃ (pt : DiscCoordinates M S)
      (e : CompletedTower v₀.π (divisionStep v₀ M) →+* S.carrier),
      (∀ b, e (towerStage v₀.π (divisionStep v₀ M) 0 (PowerSeries.C b)) = f b) ∧
      (∀ i, e (towerStage v₀.π (divisionStep v₀ M) i PowerSeries.X) =
        pt.coord ⟨v₀.p ^ i, pow_pos v₀.prime.pos i⟩) ∧
      (∀ i, e (T.equiv (towerStage v₀.π (PowerSeries.X ^ v₀.p) i PowerSeries.X)) = t i) ∧
      ∀ U ∈ nhds (0 : S.carrier), ∃ n : ℕ,
        ∀ x ∈ towerIdeal v₀.π (divisionStep v₀ M) ^ n, e x ∈ U := by
  let j := f.codRestrict S.plus hp
  have hπ : IsTopologicallyNilpotent v₀.π := tendsto_subtype_rng.mpr
    (Valued.tendsto_zero_pow_of_le_exp_neg_one v₀.uniformizer.le)
  obtain ⟨ψ, hC, hX, hψ⟩ := root_evaluation (v₀ := v₀) S j
    (S.isTopologicallyNilpotent_plus (hπ.map hf)) t hu hn ht
  let φ := ψ.comp T.equiv.symm.toRingHom
  have he (a) : φ (T.equiv a) = ψ a := congrArg ψ (T.equiv.symm_apply_apply a)
  have hconst (b) : φ (towerStage v₀.π (divisionStep v₀ M) 0 (PowerSeries.C b)) = j b := by
    rw [← T.constants, he, hC]
  have hmap : (towerIdeal v₀.π (divisionStep v₀ M)).map T.equiv.symm.toRingHom ≤
      towerIdeal v₀.π (PowerSeries.X ^ v₀.p) := by
    rw [← parameter_tower_map_ideal T, Ideal.map_map]
    exact le_of_eq (by rw [show T.equiv.symm.toRingHom.comp T.equiv.toRingHom = RingHom.id _
      from RingHom.ext T.equiv.symm_apply_apply, Ideal.map_id])
  have hcont := chart_continuous_comp _ _ _ _ hmap hψ
  obtain ⟨pt, hpt⟩ := division_coordinates M S j (fun b ↦ RingHom.congr_fun hc b)
    φ hconst hcont
  refine ⟨pt, S.plus.subtype.comp φ, fun b ↦ congrArg Subtype.val (hconst b), hpt,
    fun n ↦ (congrArg Subtype.val (he _)).trans (hX n), fun U hU ↦ ?_⟩
  exact hcont _ (continuous_subtypeVal.continuousAt (x := (0 : S.plus)) |>.preimage_mem_nhds hU)

section RootUniqueness

private theorem eq_of_adic_approximations {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] (I : Ideal R)
    {f g : R →+* S}
    (hf : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ I ^ n, f x ∈ U)
    (hg : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ I ^ n, g x ∈ U)
    {x : R} (a : ℕ → R) (ha : ∀ n : ℕ, x - a n ∈ I ^ n) (he : ∀ n, f (a n) = g (a n)) :
    f x = g x := by
  have limit_of_approximation (φ : R →+* S)
      (hφ : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ I ^ n, φ x ∈ U) :
      Filter.Tendsto (fun n ↦ φ (a n)) Filter.atTop (nhds (φ x)) := by
    have ht : Filter.Tendsto (fun n ↦ φ (x - a n)) Filter.atTop (nhds 0) := by
      intro U hU
      obtain ⟨r₀, hk⟩ := hφ U hU
      exact Filter.mem_map.mpr ((Filter.eventually_ge_atTop r₀).mono fun n hn ↦
        hk _ (Ideal.pow_le_pow_right hn (ha n)))
    simpa only [map_sub, sub_sub_cancel, sub_zero] using ht.const_sub (φ x)
  exact tendsto_nhds_unique (limit_of_approximation f hf)
    ((limit_of_approximation g hg).congr fun n ↦ (he n).symm)

-- Compare truncations within each stage, then approximate in the completed tower.
private theorem root_tower_ext {R₀ S : Type*} [CommRing R₀] [CommRing S] (π : R₀)
    [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] {p : ℕ} (hp : p ≠ 0)
    {φ ψ : CompletedTower π (PowerSeries.X ^ p) →+* S}
    (hφ : ∀ U ∈ nhds (0 : S), ∃ n : ℕ,
      ∀ x ∈ towerIdeal π (PowerSeries.X ^ p) ^ n, φ x ∈ U)
    (hψ : ∀ U ∈ nhds (0 : S), ∃ n : ℕ,
      ∀ x ∈ towerIdeal π (PowerSeries.X ^ p) ^ n, ψ x ∈ U)
    (hC : ∀ b, φ (towerStage π (PowerSeries.X ^ p) 0 (PowerSeries.C b)) =
      ψ (towerStage π (PowerSeries.X ^ p) 0 (PowerSeries.C b)))
    (hX : ∀ n, φ (towerStage π (PowerSeries.X ^ p) n PowerSeries.X) =
      ψ (towerStage π (PowerSeries.X ^ p) n PowerSeries.X)) :
    φ = ψ := by
  let f : PowerSeries R₀ := PowerSeries.X ^ p
  let J := towerIdeal π f
  have hstage (n : ℕ) (P : PowerSeries R₀) : φ (towerStage π f n P) = ψ (towerStage π f n P) := by
    let σ := towerStage π f n
    let a (r₀ : ℕ) := σ (↑(PowerSeries.trunc (p ^ n * r₀) P))
    have hmem (r₀ : ℕ) : σ P - a r₀ ∈ J ^ r₀ := by
      have hdiv : PowerSeries.X ^ (p ^ n * r₀) ∣
          P - (↑(PowerSeries.trunc (p ^ n * r₀) P) : PowerSeries R₀) := by
        apply PowerSeries.X_pow_dvd_iff.mpr
        intro i hi
        rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hi, sub_self]
      have hh := map_dvd σ hdiv
      rw [map_sub, map_pow, pow_mul, root_stage_pow π hp n] at hh
      exact (J ^ r₀).mem_of_dvd hh
        (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _)
    apply eq_of_adic_approximations J hφ hψ a hmem
    intro r₀
    let Pₖ := PowerSeries.trunc (p ^ n * r₀) P
    have hφC : (φ.comp σ).comp PowerSeries.C = (ψ.comp σ).comp PowerSeries.C :=
      RingHom.ext fun b ↦ by
        simp only [RingHom.comp_apply, σ, stage_constant π f n]
        exact hC b
    have ht : (φ.comp σ) PowerSeries.X = (ψ.comp σ) PowerSeries.X := hX n
    change (φ.comp σ) (Pₖ : PowerSeries R₀) = (ψ.comp σ) (Pₖ : PowerSeries R₀)
    simp only [← Polynomial.eval₂_C_X_eq_coe, Polynomial.hom_eval₂, hφC, ht]
  apply RingHom.ext
  intro x
  choose i P hP using chart_stage_approx π f x
  exact eq_of_adic_approximations J hφ hψ (fun n ↦ towerStage π f (i n) (P n)) hP
    (fun n ↦ hstage _ _)

private theorem primeToP_eval_injective (W : IntegralLocalTest M v₀.w)
    (m : ℕ+) (hm : Nat.Coprime m v₀.p) {a b : W.test.carrier}
    (ha : IsTopologicallyNilpotent a) (hb : IsTopologicallyNilpotent b)
    (h : W.test.evalFormalEndo (M.action.act (m : 𝓞 F)) a ha =
      W.test.evalFormalEndo (M.action.act (m : 𝓞 F)) b hb) : a = b := by
  let j := W.toV.codRestrict W.test.plus W.map_plus
  have hbij := localAction_bijective (v₀ := v₀) W.test M j
    (fun b ↦ RingHom.congr_fun W.commutes b) m hm
  have he : localAction W.test M m ⟨a, ha⟩ = localAction W.test M m ⟨b, hb⟩ := Subtype.ext h
  exact congrArg Subtype.val (hbij.injective he)

-- Equality of the root coordinates determines the entire tower evaluation.
-- The prime-to-p part of each division index then acts injectively.
private theorem disc_specialize (T : TowerParameter v₀ M) (S : UniformTateTest (𝓞 H))
    (f : v₀.w.adicCompletionIntegers H →+* S.carrier) (t : ℕ → S.carrier)
    (pt : DiscCoordinates M S) (e : CompletedTower v₀.π (divisionStep v₀ M) →+* S.carrier)
    (hc : ∀ b, e (towerStage v₀.π (divisionStep v₀ M) 0 (PowerSeries.C b)) = f b)
    (hp : ∀ i, e (towerStage v₀.π (divisionStep v₀ M) i PowerSeries.X) =
      pt.coord ⟨v₀.p ^ i, pow_pos v₀.prime.pos i⟩)
    (ht : ∀ i, e (T.equiv (towerStage v₀.π (PowerSeries.X ^ v₀.p) i PowerSeries.X)) = t i)
    (he : ∀ U ∈ nhds (0 : S.carrier), ∃ n : ℕ,
      ∀ x ∈ towerIdeal v₀.π (divisionStep v₀ M) ^ n, e x ∈ U)
    (Z : IntegralLocalTest M v₀.w) (q : S ⟶ Z.test)
    (hq : q.toRingHom.comp f = Z.toV) (hr : ∀ i, q.toRingHom (t i) = T.root Z i)
    (n : ℕ+) : q.toRingHom (pt.coord n) = Z.pt.coord n := by
  let ψ := (existsUnique_towerEvaluation v₀ Z).exists.choose
  have hψ : IsTowerEvaluation v₀ Z ψ := (existsUnique_towerEvaluation v₀ Z).exists.choose_spec
  have hm := (parameter_tower_map_ideal T).le
  have eq : (q.toRingHom.comp e).comp T.equiv.toRingHom = ψ.comp T.equiv.toRingHom := by
    apply root_tower_ext v₀.π v₀.prime.ne_zero
      (chart_continuous_comp _ (q.toRingHom.comp e) _ _ hm (fun U hU ↦ he _
        (q.continuous_toRingHom.continuousAt.preimage_mem_nhds (by rwa [map_zero]))))
      (chart_continuous_comp _ ψ _ _ hm hψ.continuous)
    · intro b
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, T.constants,
        hc, hψ.constants]
      exact RingHom.congr_fun hq b
    · intro i
      exact (congrArg q.toRingHom (ht i)).trans (hr i)
  have hd (i : ℕ) : q.toRingHom (pt.coord ⟨v₀.p ^ i, pow_pos v₀.prime.pos i⟩) =
      Z.pt.coord ⟨v₀.p ^ i, pow_pos v₀.prime.pos i⟩ := by
    rw [← hp, ← hψ.coord]
    obtain ⟨a, ha⟩ := T.equiv.surjective (towerStage v₀.π (divisionStep v₀ M) i PowerSeries.X)
    rw [← ha]
    exact RingHom.congr_fun eq a
  obtain ⟨i, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.pos.ne' v₀.p v₀.prime.ne_one
  let r : ℕ+ := ⟨v₀.p ^ i, pow_pos v₀.prime.pos i⟩
  let m' : ℕ+ := ⟨m, Nat.pos_of_ne_zero (by
    intro h
    rw [h, mul_zero] at hn
    exact n.pos.ne' hn)⟩
  have hrm : r * m' = n := Subtype.ext hn.symm
  apply primeToP_eval_injective Z m' (v₀.prime.coprime_iff_not_dvd.mpr hm).symm
    ((pt.nil n).map q.continuous_toRingHom) (Z.pt.isTopologicallyNilpotent n)
  have hW := pt.compat r m'
  have hY := Z.pt.compat r m'
  rw [hrm] at hW hY
  rw [← UniformTateTest.evalFormalEndo_map q _ _ (pt.nil n), ← hW, ← hY]
  exact hd i

end RootUniqueness
end ArcRoots

section

private theorem arc_pow_divides_plus {B : Type u} [CommRing B]
    (S : UniformTateTest B) {a t : S.carrier}
    (ha : IsTopologicallyNilpotent a) (ht : IsUnit t) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ b ∈ S.plus, a ^ n = t * b := by
  obtain ⟨s, hs⟩ := ht.exists_right_inv
  have hlim : Tendsto (fun n : ℕ ↦ a ^ n * s) atTop (𝓝 0) := by
    simpa only [zero_mul] using ha.mul_const s
  obtain ⟨n, hn, hb⟩ := ((eventually_ge_atTop 2).and
    (hlim.eventually (S.isOpen_plus.mem_nhds S.plus.zero_mem))).exists
  exact ⟨n, hn, a ^ n * s, hb, by rw [mul_left_comm, hs, mul_one]⟩

private theorem arc_uniformizer_ne_zero (w : ChartPlace H) :
    (w.π : w.w.adicCompletion H) ≠ 0 := by
  intro h
  have hv := w.uniformizer
  rw [h, map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm

private theorem arc_side_conditions {w : ChartPlace H}
    (U : LocalTestOverX M w.w) (W : IntegralLocalTest M w.w)
    (hf : RankOneFieldTest U.toTestOverX) (ι : U.test ⟶ W.test) (he : ι.toRingHom.comp U.integral.toV = W.toV)
    (hu : IsUnit (W.pt.coord 1)) :
    ∃ T : TowerParameter w M,
      (∃ (a b : ℚ) (ha : 0 < a) (hab : a < b), Factors T W (.mixed a b ha hab)) ∧
      (∃ d : U.test.carrier, d ≠ 0 ∧
        ∃ b ∈ W.test.plus, ι.toRingHom d = W.pt.coord 1 * b) := by
  obtain ⟨T⟩ := towerParameter_nonempty (v := w) M
  let π := U.toK (w.π : w.w.adicCompletion H)
  have hπ₀ := arc_uniformizer_ne_zero w
  have hπU : IsUnit π := hπ₀.isUnit.map U.toK
  have hπK : IsTopologicallyNilpotent (w.π : w.w.adicCompletion H) :=
    Valued.tendsto_zero_pow_of_le_exp_neg_one w.uniformizer.le
  have hπ : IsTopologicallyNilpotent π := hπK.map U.continuous_toK
  have heπ : ι.toRingHom π = W.toV w.π := RingHom.congr_fun he w.π
  have hπW : IsUnit (W.toV w.π) := heπ ▸ hπU.map ι.toRingHom
  have hπnil : IsTopologicallyNilpotent (W.toV w.π) := heπ ▸ hπ.map ι.continuous_toRingHom
  have ht := T.punctured W
  obtain ⟨n, hn, b, hb, hbn⟩ := arc_pow_divides_plus W.test hπnil ht.isUnit
  obtain ⟨m, hm, d, hd, hdm⟩ := arc_pow_divides_plus W.test ht.isTopologicallyNilpotent hπW
  have hn₀ : 0 < n := by omega
  have hn₁ : 1 < (n : ℚ) := by exact_mod_cast (show 1 < n by omega)
  have hm₁ : 1 < (m : ℚ) := by exact_mod_cast (show 1 < m by omega)
  refine ⟨T, ⟨(n : ℚ)⁻¹, m, inv_pos.mpr (zero_lt_one.trans hn₁),
    (inv_lt_one_of_one_lt₀ hn₁).trans hm₁, hπW, ⟨b, hb, ?_⟩, ⟨d, hd, ?_⟩⟩, ?_⟩
  · simpa only [Rat.inv_natCast_den_of_pos hn₀, Rat.inv_natCast_num_of_pos hn₀,
      Int.toNat_one, pow_one] using hbn
  · simpa only [Rat.den_natCast, Rat.num_natCast, Int.toNat_natCast, pow_one] using hdm
  obtain ⟨k, _, b, hb, hk⟩ := arc_pow_divides_plus W.test hπnil hu
  refine ⟨π ^ k, ?_, b, hb, ?_⟩
  · have : Nontrivial U.test.carrier := hf.1.nontrivial
    exact (hπU.pow k).ne_zero
  · rw [map_pow, heπ, hk]

end

/-- The local geometric input: a common chart over an algebraically closed
coefficient test, with the two evaluations joined inside the h-unit locus. -/
private def LocalArcInput (M : IntegralModel c) (ρ : ℝ) : Prop :=
  ∀ (w : ChartPlace H) (U : LocalTestOverX M w.w)
    (hf : RankOneFieldTest U.toTestOverX)
    (_ : letI := hf.1.toField; IsAlgClosed U.test.carrier)
    (Z₀ Z₁ : TestOverX M) (e₀ : Z₀.test = U.test) (e₁ : Z₁.test = U.test),
    IsUnit (Z₀.pt.coord 1) → IsUnit (Z₁.pt.coord 1) → 0 < ρ → ρ < 1 →
    ∃ (W : IntegralLocalTest M w.w)
      (x : ChartEndpoint (v := w) W Z₀ ρ) (y : ChartEndpoint (v := w) W Z₁ ρ)
      (ι : U.test ⟶ W.test),
      IsUnit (W.pt.coord 1) ∧
      ι.toRingHom.comp U.integral.toV = W.toV ∧
      ι ≫ x.map.hom = eqToHom e₀.symm ∧
      ι ≫ y.map.hom = eqToHom e₁.symm ∧
      Nonempty (Path x.point y.point)

section

private theorem arc_split {B : Type u} [CommRing B] {K S : UniformTateTest B}
    {ι : K ⟶ S} {x : S ⟶ K} (hx : ι ≫ x = 𝟙 K) {V : Type u} [CommRing V]
    (f : V →+* K.carrier) : x.toRingHom.comp (ι.toRingHom.comp f) = f := by
  have h : x.toRingHom.comp ι.toRingHom = RingHom.id _ :=
    congrArg UniformTateTest.Hom.toRingHom hx
  rw [← RingHom.comp_assoc, h, RingHom.id_comp]

private theorem arc_map_disc {S W : UniformTateTest (𝓞 H)}
    (pt : DiscCoordinates M S) (q : S ⟶ W) (hu : IsUnit (q.toRingHom (pt.coord 1))) :
    ∃ y : PuncturedTowerPoint M.action W, ∀ n, y.coord n = q.toRingHom (pt.coord n) := by
  refine ⟨⟨fun n ↦ q.toRingHom (pt.coord n), fun n ↦ (pt.nil n).map q.continuous_toRingHom,
    fun n m ↦ ?_, Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self 1)) hu⟩,
    fun _ ↦ rfl⟩
  exact (congrArg q.toRingHom (pt.compat n m)).trans
    (UniformTateTest.evalFormalEndo_map q _ _ (pt.nil (n * m)))

private theorem arc_composite_map {K S W : UniformTateTest (𝓞 H)}
    (q : S ⟶ W) (f : W ⟶ K) (x : S ⟶ K) (hx : q ≫ f = x)
    (d : DiscCoordinates M S) (b : PuncturedTowerPoint M.action W)
    (hb : ∀ n, b.coord n = q.toRingHom (d.coord n))
    (c₀ : PuncturedTowerPoint M.action K) (hc : ∀ n, x.toRingHom (d.coord n) = c₀.coord n) :
    b.map f = c₀ := by
  subst x
  apply PuncturedTowerPoint.ext
  funext n
  rw [PuncturedTowerPoint.map_coord, hb]
  exact hc n

private theorem local_of_disc (hdisc : RootDiscArc.{u}) : LocalArcInput M ρ := by
  intro w U hf hclosed Z₀ Z₁ e₀ e₁ hu₀ hu₁ hρ hρ'
  obtain ⟨K, a⟩ := Z₀
  obtain ⟨L, b⟩ := Z₁
  dsimp only at e₀ e₁
  subst K
  subst L
  let Z : IntegralLocalTest M w.w := { U.integral with pt := a }
  let Y : IntegralLocalTest M w.w := { U.integral with pt := b }
  obtain ⟨T⟩ := towerParameter_nonempty (v := w) M
  obtain ⟨S, ι, t, x, y, hx, hy, hn, ht, hx', hy', loc⟩ := hdisc U.test hf.1 hf.2.1 hf.2.2
    hclosed w.p w.prime (T.root Z) (T.root Y) (T.punctured Z) (T.punctured Y)
    (T.root_pow Z) (T.root_pow Y) ρ hρ hρ'
  let j := ι.toRingHom.comp U.integral.toV
  have hπ := arc_uniformizer_ne_zero w
  have hj : j.comp (algebraMap (𝓞 H) (w.w.adicCompletionIntegers H)) = S.algebraMapB := by
    exact RingHom.ext fun b ↦
      (congrArg ι.toRingHom (RingHom.congr_fun U.integral.commutes b)).trans
        (RingHom.congr_fun ι.commutes b)
  obtain ⟨d, e, hC, hd, he, hc⟩ := division_of_roots T S j
    (ι.continuous_toRingHom.comp U.integral.continuous_toV)
    (fun z ↦ ι.map_mem_plus _ (U.integral.map_plus z)) hj t
    ((hπ.isUnit.map U.toK).map ι.toRingHom) hn ht
  have ex := disc_specialize T S j t d e hC hd he hc Z x (arc_split hx U.integral.toV) hx'
  have ey := disc_specialize T S j t d e hC hd he hc Y y (arc_split hy U.integral.toV) hy'
  obtain ⟨W, q, f, k, r, s, hu, hqf, hqk, hr, hs, path⟩ :=
    loc (d.coord 1) (d.nil 1) ((ex 1).symm ▸ hu₀) ((ey 1).symm ▸ hu₁)
  obtain ⟨z, hz⟩ := arc_map_disc d q hu
  let R : IntegralLocalTest M w.w := ⟨⟨W, z⟩, q.toRingHom.comp j,
    q.continuous_toRingHom.comp (ι.continuous_toRingHom.comp U.integral.continuous_toV),
    fun a ↦ q.map_mem_plus _ (ι.map_mem_plus _ (U.integral.map_plus a)), by
      rw [RingHom.comp_assoc, hj, q.commutes]⟩
  have branch : ∃ (r' s' : RankOneSpectrum W (z.coord 1) ρ),
      (∀ u, r'.seminorm u = normalizedSpectralNorm U.test (a.coord 1) ρ (f.toRingHom u)) ∧
      (∀ u, s'.seminorm u = normalizedSpectralNorm U.test (b.coord 1) ρ (k.toRingHom u)) ∧
      Nonempty (Path r' s') := by
    rw [hz]
    refine ⟨r, s, ?_, ?_, path⟩
    · exact fun u ↦ (hr u).trans (congrArg
        (fun v ↦ normalizedSpectralNorm U.test v ρ (f.toRingHom u)) (ex 1))
    · exact fun u ↦ (hs u).trans (congrArg
        (fun v ↦ normalizedSpectralNorm U.test v ρ (k.toRingHom u)) (ey 1))
  obtain ⟨r', s', hr', hs', hp⟩ := branch
  have hunit : IsUnit (z.coord 1) := (hz 1).symm ▸ hu
  refine ⟨R, ⟨hf, ⟨f, arc_composite_map q f x hqf d z hz a ex⟩, r', hr'⟩,
    ⟨hf, ⟨k, arc_composite_map q k y hqk d z hz b ey⟩, s', hs'⟩, ι ≫ q,
    hunit, rfl, ?_, ?_, hp⟩
  · exact (Category.assoc ι q f).trans ((congrArg (ι ≫ ·) hqf).trans hx)
  · exact (Category.assoc ι q k).trans ((congrArg (ι ≫ ·) hqk).trans hy)

end

end Arc

/-- Paper: Complete IV.1.5.1, p. 388. The geometric arc lies in a
closed t-band intersected with a positive lower bound on h from the
value group. Both endpoints are evaluated on the indicated field tests. -/
theorem arc {A : AdmissibleFamily M ρ} (E : D.Enlargement A) (j : ℕ → ℕ) (i : ℕ) :
    ∃ (T : TowerParameter (v i) M) (W : IntegralLocalTest M (v i).w)
      (x : ChartEndpoint (v := v i) W (E.x.member i) ρ)
      (y : ChartEndpoint (v := v i) W ((D.diagonal j).member i) ρ)
      (ι : (D.y i).test ⟶ W.test),
      IsUnit (W.pt.coord 1) ∧
      (∃ (a b : ℚ) (ha : 0 < a) (hab : a < b), Factors T W (.mixed a b ha hab)) ∧
      (∃ d : (D.y i).test.carrier, d ≠ 0 ∧
        ∃ b ∈ W.test.plus, ι.toRingHom d = W.pt.coord 1 * b) ∧
      ι.toRingHom.comp (D.y i).toLocalTestOverX.integral.toV = W.toV ∧
      ι ≫ x.map.hom = eqToHom (E.same i).symm ∧
      ι ≫ y.map.hom = 𝟙 (D.y i).test ∧
      Nonempty (Path x.point y.point) := by
  obtain ⟨W, x, y, ι, hu, hcoeff, hx, hy, hpath⟩ := local_of_disc (M := M) (ρ := ρ) rootDiscArc_proof
    (v i) (D.y i).toLocalTestOverX (D.field i) (E.closed i)
    (E.x.member i) ((D.diagonal j).member i) (E.same i) rfl
    (E.x.isUnit_h i) ((D.diagonal j).isUnit_h i) D.pos D.lt
  obtain ⟨T, hband, hb⟩ := arc_side_conditions (D.y i).toLocalTestOverX W (D.field i) ι hcoeff hu
  exact ⟨T, W, x, y, ι, hu, hband, hb, hcoeff, hx, hy, hpath⟩

end PrimeRows

namespace HorizontalComparison.Normalization.Tail

variable {P : C.Normalization} {A : AdmissibleFamily M ρ}
variable (v : ℕ → ChartPlace H)

/-- Paper: Complete Lemma IV.1.5.1.1, pp. 388–389. The mixed case
uses only admissibility, so it also applies to auxiliary mixed points
chosen independently in the integral charts. -/
theorem distinct_mixed (hv : Function.Injective (fun i ↦ (v i).p))
    (hf : ∀ i, RankOneFieldTest (A.member i))
    (hm : ∀ i, ∃ W : LocalTestOverX M (v i).w, W.toTestOverX = A.member i)
    (t : P.Tail A) : ∀ᶠ i in cofinite, t.Agrees i := by
  obtain ⟨D, ⟨E⟩, _⟩ := PrimeRows.enlarge A hv hf hm
  obtain ⟨j, hj⟩ := D.select (P.chosenTail D.outer)
  let s := P.chosenTail E.x
  let r := P.chosenTail (D.diagonal j)
  choose T W x y ι harc using fun i ↦ D.arc E j i
  have hu (i : ℕ) : IsUnit ((W i).pt.coord 1) := (harc i).1
  have hk (i : ℕ) : ∃ K, IsConnected K ∧ (x i).point ∈ K ∧ (y i).point ∈ K := by
    obtain ⟨_, _, _, _, _, _, ⟨p⟩⟩ := harc i
    exact ⟨Set.range p, isConnected_range p.continuous, ⟨0, p.source⟩, ⟨1, p.target⟩⟩
  filter_upwards [t.agrees_map s E.extend hf E.field,
    agreement_across_charts v hv W hu x y hk s r, hj r] with i hts hsr hi
  exact hts.mpr (hsr.mpr hi.2)

section

private theorem tower_eval_power_bounded {v : ChartPlace H} (W : IntegralLocalTest M v.w)
    {f : CompletedTower v.π (divisionStep v M) →+* W.test.carrier} (hf : IsTowerEvaluation v W f)
    {t : CompletedTower v.π (divisionStep v M)}
    (ht : t ∈ towerIdeal v.π (divisionStep v M)) (hu : IsUnit (f t))
    (a : CompletedTower v.π (divisionStep v M)) : Huber.IsPowerBounded (f a) := by
  obtain ⟨n, hn⟩ := hf.continuous _ (W.test.isOpen_plus.mem_nhds W.test.plus.zero_mem)
  obtain ⟨b, hb⟩ := (hu.pow n).exists_left_inv
  have hbd := (Huber.IsUniform.isBounded_powerBoundedSubring (A := W.test.carrier)).subset
    W.test.le_powerBounded
  refine Huber.isPowerBounded_iff.mpr (((Huber.isBounded_singleton b).mul hbd).subset ?_)
  rintro _ ⟨k, rfl⟩
  have hmem := hn _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ht n) :
    t ^ n * a ^ k ∈ towerIdeal v.π (divisionStep v M) ^ n)
  rw [map_mul, map_pow, map_pow] at hmem
  exact ⟨b, rfl, _, hmem, show b * (f t ^ n * f a ^ k) = f a ^ k by rw [← mul_assoc, hb, one_mul]⟩

private theorem integral_chart_coordinate {w : ChartPlace H} {T : TowerParameter w M}
    {N : ℕ} {hN : 1 < N} {L : LaurentChart (baseField w) (.integral N hN)}
    (z : ChartPoint T L) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ a : z.testOverV.test.carrier, IsTopologicallyNilpotent a ∧
      z.testOverV.pt.coord 1 = T.root z.testOverV 0 * (1 - a) := by
  let W := z.testOverV
  let f := divisionStep w M
  let I := towerIdeal w.π f
  let t₀ := T.equiv (towerStage w.π (PowerSeries.X ^ w.p) 0 PowerSeries.X)
  let h₀ := towerStage w.π f 0 PowerSeries.X
  let π₀ := towerStage w.π f 0 (PowerSeries.C w.π)
  let φ := (existsUnique_towerEvaluation w W).exists.choose
  have hφ : IsTowerEvaluation w W φ := (existsUnique_towerEvaluation w W).exists.choose_spec
  have ht : Huber.IsPseudoUniformizer (φ t₀) := T.punctured W
  have hπ₀ : π₀ ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hh₀ : h₀ ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hspan : Ideal.span {π₀} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hπ₀
  have hdiff : t₀ - h₀ ∈ I := hspan T.mod_pi
  have ht₀ : t₀ ∈ I := sub_add_cancel t₀ h₀ ▸ I.add_mem hdiff hh₀
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp T.mod_pi
  have hd := congrArg φ hb
  have hcoord : φ h₀ = W.pt.coord 1 := by
    have hindex : (⟨w.p ^ 0, pow_pos w.prime.pos 0⟩ : ℕ+) = 1 := PNat.eq (pow_zero _)
    exact (hφ.coord 0).trans (congrArg W.pt.coord hindex)
  rw [map_sub, map_mul, hcoord, show φ π₀ = W.toV w.π from hφ.constants w.π] at hd
  obtain ⟨d, hdinv⟩ := (ht.isUnit.pow N).exists_right_inv
  let a := d * W.toV w.π
  have hπ' : W.toV w.π = (φ t₀) ^ N * a := by
    dsimp only [a]
    rw [← mul_assoc, hdinv, one_mul]
  rw [hπ'] at hd
  let b₀ := a * (φ t₀) ^ (N - 1)
  let r := ρ ^ (N - 1)
  have hr : 0 ≤ r := pow_nonneg hρ.le _
  have hr' : r < 1 := pow_lt_one₀ hρ.le hρ' (by omega)
  have hle (x : RankOneSpectrum W.test (φ t₀) ρ) : x.seminorm b₀ ≤ r := by
    have hband := (z.radii ht hρ hρ' x).2.2.2.2
    have hπnorm := congrArg x.seminorm hπ'
    rw [map_mul, map_pow, x.normalized] at hπnorm
    have ha : x.seminorm a ≤ 1 := (mul_le_mul_iff_right₀ (pow_pos hρ N)).mp
      (by rw [← hπnorm, mul_one]; exact hband.trans_eq (congrArg (· ^ N) x.normalized))
    show x.seminorm (a * (φ t₀) ^ (N - 1)) ≤ r
    rw [map_mul, map_pow, x.normalized]
    exact mul_le_of_le_one_left hr ha
  have hnil : IsTopologicallyNilpotent b₀ := by
    intro U hU
    obtain ⟨ε, hε, hsub⟩ := (normalizedSpectralNorm_spec W.test _ ht.isUnit
      ht.isTopologicallyNilpotent ρ hρ hρ').2.2.2.2.2.2.2 U |>.mp hU
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr'
    refine Filter.mem_map.mpr ((hlim.eventually_mem (Iio_mem_nhds hε)).mono fun n hn ↦ hsub ?_)
    have hnorm : normalizedSpectralNorm W.test (φ t₀) ρ (b₀ ^ n) ≤ r ^ n :=
      Real.iSup_le (fun x ↦ by rw [map_pow]; exact pow_le_pow_left₀ (apply_nonneg x.seminorm _) (hle x) n)
        (pow_nonneg hr n)
    exact hnorm.trans_lt hn
  let q := φ b * b₀
  refine ⟨q, (tower_eval_power_bounded W hφ ht₀ ht.isUnit b).isTopologicallyNilpotent_mul hnil, ?_⟩
  have hN' : N - 1 + 1 = N := by omega
  show W.pt.coord 1 = φ t₀ * (1 - q)
  calc
    W.pt.coord 1 = φ t₀ - ((φ t₀) ^ N * a * φ b) :=
      eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp hd).symm)
    _ = φ t₀ * (1 - q) := by
      have hp : (φ t₀) ^ N = (φ t₀) ^ (N - 1) * φ t₀ :=
        (congrArg (fun k : ℕ ↦ (φ t₀) ^ k) hN'.symm).trans (pow_succ _ _)
      rw [hp, mul_sub, mul_one]
      dsimp only [q, b₀]
      congr 1
      ac_rfl

private theorem seminorm_one_sub_of_topologicallyNilpotent {U : TestOverX M}
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ) {a : U.test.carrier}
    (ha : IsTopologicallyNilpotent a) : x.seminorm (1 - a) = 1 := by
  have h : Tendsto (fun n : ℕ ↦ x.seminorm a ^ n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, map_pow] using (x.continuous_seminorm.tendsto 0).comp ha
  obtain ⟨n, hn⟩ := (h.eventually_mem (Iio_mem_nhds zero_lt_one)).exists
  have ha' : x.seminorm a < 1 := lt_of_not_ge fun he ↦ (not_lt_of_ge (one_le_pow₀ he)) hn
  refine le_antisymm ?_ ?_
  · simpa only [← sub_eq_add_neg, map_one, map_neg_eq_map, max_eq_left ha'.le]
      using x.isNonarchimedean 1 (-a)
  · have h := x.isNonarchimedean (1 - a) a
    rw [sub_add_cancel, map_one, le_max_iff] at h
    exact h.resolve_right ha'.not_ge

end

section

variable {B : Type u} [CommRing B] {S : UniformTateTest B} {ϖ : S.carrier}

private theorem spectrum_domain_connected [IsDomain S.carrier] (hu : Huber.IsPseudoUniformizer ϖ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) : ConnectedSpace (RankOneSpectrum S ϖ ρ) := by
  classical
  let A := S.carrier
  let E := A × A
  have : Algebra.Etale A E := Algebra.Etale.of_equiv (A := Fin 2 → A)
    (AlgEquiv.ofCommutes (RingEquiv.piFinTwo fun _ ↦ A) fun _ ↦ rfl)
  refine connectedSpace_iff_clopen.mpr ⟨?_, fun V hV ↦ ?_⟩
  · by_contra! h
    have hz := (normalizedSpectralNorm_spec S ϖ hu.isUnit hu.isTopologicallyNilpotent
      ρ hρ hρ').2.2.2.2.2.2.1 1
    exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))
  let π₀ : E →ₐ[A] A := AlgHom.fst A A A
  let π₁ : E →ₐ[A] A := AlgHom.snd A A A
  let e₀ : E := (1, 0)
  let e₁ : E := (0, 1)
  have he₀ : IsIdempotentElem e₀ := Prod.ext (one_mul _) (zero_mul _)
  have he₁ : IsIdempotentElem e₁ := Prod.ext (zero_mul _) (one_mul _)
  let X := RankOneSpectrum S ϖ ρ
  let Y := RankOneSpectrumOver S ϖ ρ E
  let base (y : Y) : X :=
    ⟨{ toFun := fun a ↦ y.seminorm (algebraMap A E a)
       map_zero' := by rw [map_zero, map_zero]
       add_le' := fun a b ↦ by rw [map_add]; exact map_add_le_add y.seminorm _ _
       neg' := fun a ↦ by rw [map_neg, map_neg_eq_map]
       map_one' := by rw [map_one, map_one]
       map_mul' := fun a b ↦ by rw [map_mul, map_mul] },
      y.continuous_comap, y.le_one_on_plus, y.normalized⟩
  have hc : Continuous base := continuous_induced_rng.mpr (continuous_pi fun a ↦
    (continuous_apply (algebraMap A E a)).comp continuous_induced_dom)
  let point (x : X) (π : E →ₐ[A] A) :
      letI := x.residueMap.toAlgebra
      E →ₐ[A] x.CompletedResidueField :=
    letI := x.residueMap.toAlgebra
    (Algebra.ofId A x.CompletedResidueField).comp π
  have hp (x : X) (π : E →ₐ[A] A) (e : E) :
      (x.liftPoint (point x π)).seminorm e = x.seminorm (π e) :=
    (x.liftPoint_seminorm (point x π) e).trans (x.norm_residueMap (π e))
  have hbase (x : X) (π : E →ₐ[A] A) : base (x.liftPoint (point x π)) = x :=
    RankOneSpectrum.ext (DFunLike.ext _ _ fun a ↦
      (hp x π (algebraMap A E a)).trans (congrArg x.seminorm (π.commutes a)))
  have hs (π : E →ₐ[A] A) (e : E) (he : ∀ a : E, e * a = e * algebraMap A E (π a))
      (y : Y) (hy : y.seminorm e = 1) : RankOneSpectrum.liftPoint (base y) (point (base y) π) = y := by
    refine RankOneSpectrumOver.ext (DFunLike.ext _ _ fun a ↦ (hp _ _ _).trans ?_)
    have h := congrArg y.seminorm (he a)
    rw [map_mul, map_mul, hy, one_mul, one_mul] at h
    exact h.symm
  have hm₀ (a : E) : e₀ * a = e₀ * algebraMap A E (π₀ a) :=
    Prod.ext rfl ((zero_mul a.2).trans (zero_mul a.1).symm)
  have hm₁ (a : E) : e₁ * a = e₁ * algebraMap A E (π₁ a) :=
    Prod.ext ((zero_mul a.1).trans (zero_mul a.2).symm) rfl
  let σ (x : X) := point x (if x ∈ V then π₀ else π₁)
  have hcl (e : E) (he : IsIdempotentElem e) : IsClopen {y : Y | y.seminorm e = 1} := by
    have h : Continuous fun y : Y ↦ y.seminorm e := (continuous_apply e).comp continuous_induced_dom
    refine ⟨isClosed_eq h continuous_const, ?_⟩
    have hcompl : {y : Y | y.seminorm e = 1} = {y : Y | y.seminorm e = 0}ᶜ := by
      ext y
      exact ⟨fun h₁ h₀ ↦ zero_ne_one (h₀.symm.trans h₁),
        fun h₀ ↦ (IsIdempotentElem.eq_zero_or_one (he.map y.seminorm)).resolve_left h₀⟩
    rw [hcompl]
    exact (isClosed_eq h continuous_const).isOpen_compl
  have hgraph : RankOneSpectrum.sectionGraph σ =
      (base ⁻¹' V ∩ {y : Y | y.seminorm e₀ = 1}) ∪
      (base ⁻¹' Vᶜ ∩ {y : Y | y.seminorm e₁ = 1}) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ V
      · simp only [σ, ite_eq_left hx]
        exact Or.inl ⟨by simpa only [Set.mem_preimage, hbase] using hx,
          (hp x π₀ e₀).trans (map_one x.seminorm)⟩
      · simp only [σ, ite_eq_right hx]
        exact Or.inr ⟨by simpa only [Set.mem_preimage, Set.mem_compl_iff, hbase] using hx,
          (hp x π₁ e₁).trans (map_one x.seminorm)⟩
    · rintro (⟨hy, he⟩ | ⟨hy, he⟩)
      · have hy' : base y ∈ V := hy
        exact ⟨base y, by simpa only [σ, ite_eq_left hy'] using hs π₀ e₀ hm₀ y he⟩
      · have hy' : base y ∉ V := hy
        exact ⟨base y, by simpa only [σ, ite_eq_right hy'] using hs π₁ e₁ hm₁ y he⟩
  have hg : IsClopen (RankOneSpectrum.sectionGraph σ) := by
    rw [hgraph]
    exact ((hV.preimage hc).inter (hcl e₀ he₀)).union ((hV.compl.preimage hc).inter (hcl e₁ he₁))
  obtain ⟨s, hsec, _⟩ := RankOneSpectrum.existsUnique_section_of_isClopen_graph hu hρ hρ' σ hg
  rcases IsIdempotentElem.eq_zero_or_one (he₀.map s) with h0 | h1
  · left
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have h := hsec x e₀
    rw [h0, map_zero] at h
    have h' : σ x e₀ = 1 := by
      simp only [σ, ite_eq_left hx, point, AlgHom.comp_apply, show π₀ e₀ = 1 from rfl, map_one]
    exact zero_ne_one (h.trans h')
  · right
    refine Set.eq_univ_of_forall fun x ↦ ?_
    by_contra hx
    have h := hsec x e₀
    rw [h1, map_one] at h
    have h' : σ x e₀ = 0 := by
      simp only [σ, ite_eq_right hx, point, AlgHom.comp_apply, show π₁ e₀ = 0 from rfl, map_zero]
    exact one_ne_zero (h.trans h')

end

/-- Paper: Complete IV.1.5.1, p. 389. On U_N, N > 1, h is a unit of
absolute value |t|. The integral chart is a domain with connected spectrum. -/
theorem integral_chart {w : ChartPlace H} {T : TowerParameter w M} {N : ℕ} {hN : 1 < N}
    {L : LaurentChart (baseField w) (.integral N hN)} (z : ChartPoint T L)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    IsUnit (z.pt.coord 1) ∧ IsDomain L.test.carrier ∧
    ConnectedSpace (RankOneSpectrum L.test (z.pt.coord 1) ρ) ∧
    ∀ x : RankOneSpectrum L.test (z.pt.coord 1) ρ,
      x.seminorm (T.root z.testOverV 0) = ρ := by
  obtain ⟨a, ha, he⟩ := integral_chart_coordinate z hρ hρ'
  have hu : IsUnit (z.testOverV.pt.coord 1) := he ▸ ((T.punctured z.testOverV).isUnit.mul ha.isUnit_one_sub)
  have : IsDomain L.test.carrier := L.domain
  refine ⟨hu, L.domain, spectrum_domain_connected
    (Huber.isPseudoUniformizer_iff.mpr ⟨hu, z.pt.isTopologicallyNilpotent 1⟩) hρ hρ', ?_⟩
  intro x
  let y : RankOneSpectrum z.testOverV.test (z.testOverV.pt.coord 1) ρ := x
  have hnorm := seminorm_one_sub_of_topologicallyNilpotent (U := z.testOverV.toTestOverX) y ha
  calc
    x.seminorm (T.root z.testOverV 0) = y.seminorm (T.root z.testOverV 0 * (1 - a)) :=
      ((map_mul y.seminorm _ _).trans
        ((congrArg (y.seminorm (T.root z.testOverV 0) * ·) hnorm).trans (mul_one _))).symm
    _ = y.seminorm (z.testOverV.pt.coord 1) := congrArg y.seminorm he.symm
    _ = ρ := y.normalized

/-- Paper: Complete IV.1.5.1, p. 389. In the chart of a special point
choose a mixed point. The new endpoints constitute an admissible family. -/
theorem mixed_neighbours (hv : Function.Injective (fun i ↦ (v i).p))
    (hf : ∀ i, RankOneFieldTest (A.member i))
    (hs : ∀ i, ∃ W : IntegralLocalTest M (v i).w,
      W.toTestOverX = A.member i ∧ W.toV (v i).π = 0) (N : ℕ) (hN : 1 < N) :
    ∃ B : AdmissibleFamily M ρ, ∀ i,
      (∃ W : LocalTestOverX M (v i).w, W.toTestOverX = B.member i) ∧
      ∃ (T : TowerParameter (v i) M) (L : LaurentChart (baseField (v i)) (.integral N hN))
        (z : ChartPoint T L),
        Nonempty (ChartEndpoint (v := v i) z.testOverV (A.member i) ρ) ∧
        Nonempty (ChartEndpoint (v := v i) z.testOverV (B.member i) ρ) := by
  classical
  have h (i : ℕ) : ∃ (V : LocalTestOverX M (v i).w),
      Nontrivial V.test.carrier ∧ IsUnit (V.pt.coord 1) ∧
      ∃ (T : TowerParameter (v i) M) (L : LaurentChart (baseField (v i)) (.integral N hN))
        (z : ChartPoint T L),
        Nonempty (ChartEndpoint (v := v i) z.testOverV (A.member i) ρ) ∧
        Nonempty (ChartEndpoint (v := v i) z.testOverV V.toTestOverX ρ) := by
    obtain ⟨W, hW, hπ⟩ := hs i
    obtain ⟨T⟩ := towerParameter_nonempty (v := v i) M
    obtain ⟨L⟩ := laurentChart_nonempty (baseField (v i)) (.integral N hN)
    obtain ⟨z⟩ := chartPoint_nonempty T L
    have hfactor : Factors T W (.integral N hN) :=
      ⟨0, W.test.plus.zero_mem, hπ.trans (mul_zero _).symm⟩
    obtain ⟨f⟩ := (z.factor_iff W).mp hfactor
    have hx := chart_endpoint_nonempty z.testOverV (f.toHom ≫ eqToHom hW)
      (hf i) (A.isUnit_h i) A.hρ₀ A.hρ₁
    let X := exhaust L
    let m : {n : ℕ // N < n} := ⟨N + 1, Nat.lt_succ_self N⟩
    obtain ⟨y⟩ := chartPoint_nonempty T (X.mixed m)
    obtain ⟨V, hV, _⟩ := y.mixed
    have he : V.toTestOverX = y.testOverV.toTestOverX := congrArg IntegralLocalTest.toTestOverX hV
    have hr := z.restrict y (X.res m) (X.res_coeff m)
    let f' : z.testOverV.toTestOverX ⟶ y.testOverV.toTestOverX := ⟨X.res m, hr.1⟩
    let φ : z.testOverV.toTestOverX ⟶ V.toTestOverX := f' ≫ eqToHom he.symm
    have hu := (integral_chart z A.hρ₀ A.hρ₁).1
    have hv : IsUnit (V.pt.coord 1) :=
      (congrArg (fun p ↦ p.coord 1) φ.map_pt) ▸ hu.map φ.hom.toRingHom
    have : Nontrivial V.test.carrier := he.symm ▸ (X.mixed m).domain.toNontrivial
    obtain ⟨q⟩ := chart_spectrum_nonempty V.toTestOverX hv A.hρ₀ A.hρ₁
    let ψ := V.toTestOverX.toRankOne q A.hρ₀ A.hρ₁
    let Z : LocalTestOverX M (v i).w :=
      ⟨V.toTestOverX.atRankOne q A.hρ₀ A.hρ₁, ψ.hom.toRingHom.comp V.toK,
        ψ.hom.continuous_toRingHom.comp V.continuous_toK,
        fun b hb ↦ ψ.hom.map_mem_plus _ (V.toK_map_plus b hb),
        by rw [RingHom.comp_assoc, V.toK_comp_algebraMapB, ψ.hom.commutes]⟩
    have hZ := V.toTestOverX.atRankOne_isFieldTest q A.hρ₀ A.hρ₁
    have hz : IsUnit (Z.pt.coord 1) :=
      (congrArg (fun p ↦ p.coord 1) ψ.map_pt) ▸ hv.map ψ.hom.toRingHom
    exact ⟨Z, hZ.1.nontrivial, hz, T, L, z, hx,
      chart_endpoint_nonempty z.testOverV (φ ≫ ψ) hZ hz A.hρ₀ A.hρ₁⟩
  choose V hV using h
  obtain ⟨B, hB, _, _⟩ := distinct_admissible v hv (fun i ↦ (V i).integral)
    (fun i ↦ (hV i).1) (fun i ↦ (hV i).2.1) A.hρ₀ A.hρ₁
  refine ⟨B, fun i ↦ ?_⟩
  have he : (V i).toTestOverX = B.member i := (congrFun hB i).symm
  obtain ⟨T, L, z, hx, hy⟩ := (hV i).2.2
  exact ⟨⟨V i, he⟩, T, L, z, hx, he ▸ hy⟩

/-- Paper: Complete Lemma IV.1.5.1.1, p. 389. Connectedness transfers
agreement from the mixed neighbours to πᵢ = 0. -/
theorem distinct_special (hv : Function.Injective (fun i ↦ (v i).p))
    (hf : ∀ i, RankOneFieldTest (A.member i))
    (hs : ∀ i, ∃ W : IntegralLocalTest M (v i).w,
      W.toTestOverX = A.member i ∧ W.toV (v i).π = 0)
    (t : P.Tail A) : ∀ᶠ i in cofinite, t.Agrees i := by
  obtain ⟨B, hB⟩ := mixed_neighbours v hv hf hs 2 (by decide)
  choose T L z hx hy using fun i ↦ (hB i).2
  let x (i : ℕ) := (hx i).some
  let y (i : ℕ) := (hy i).some
  have hchart (i : ℕ) := integral_chart (z i) A.hρ₀ A.hρ₁
  have hk (i : ℕ) : ∃ K, IsConnected K ∧ (x i).point ∈ K ∧ (y i).point ∈ K := by
    have : ConnectedSpace (RankOneSpectrum (z i).testOverV.test
        ((z i).testOverV.pt.coord 1) ρ) := (hchart i).2.2.1
    exact ⟨Set.univ, isConnected_univ, Set.mem_univ _, Set.mem_univ _⟩
  let s := P.chosenTail B
  filter_upwards [agreement_across_charts v hv (fun i ↦ (z i).testOverV)
      (fun i ↦ (hchart i).1) x y hk t s,
    distinct_mixed v hv (fun i ↦ (y i).field) (fun i ↦ (hB i).1) s] with i hts hi
  exact hts.mpr hi

end HorizontalComparison.Normalization.Tail

/-- Paper: Complete IV.1.5.1, p. 389. Combine the two subfamilies,
including the possibility that either is finite. -/
theorem cofinite_two_kinds (kind good : ℕ → Prop)
    (first : ∀ σ : ℕ → ℕ, StrictMono σ → (∀ i, kind (σ i)) → ∀ᶠ i in cofinite, good (σ i))
    (second : ∀ σ : ℕ → ℕ, StrictMono σ → (∀ i, ¬ kind (σ i)) → ∀ᶠ i in cofinite, good (σ i)) :
    ∀ᶠ i in cofinite, good i := by
  classical
  have hfinite (p : ℕ → Prop)
      (h : ∀ σ : ℕ → ℕ, StrictMono σ → (∀ i, p (σ i)) → ∀ᶠ i in cofinite, good (σ i)) :
      {i | p i ∧ ¬ good i}.Finite := by
    by_contra! hinf
    let σ := Nat.nth fun i ↦ p i ∧ ¬ good i
    have hm (i : ℕ) := Nat.nth_mem_of_infinite hinf i
    obtain ⟨i, hi⟩ := (h σ (Nat.nth_strictMono hinf) (fun i ↦ (hm i).1)).exists
    exact (hm i).2 hi
  filter_upwards [(hfinite kind first).eventually_cofinite_notMem,
    (hfinite (fun i ↦ ¬ kind i) second).eventually_cofinite_notMem] with i h₁ h₂
  by_contra hg
  by_cases hk : kind i
  · exact h₁ ⟨hk, hg⟩
  · exact h₂ ⟨hk, hg⟩

section

private theorem agrees_subfamily {P : C.Normalization} {A : AdmissibleFamily M ρ}
    (t : P.Tail A) (σ : ℕ → ℕ) (hσ : Tendsto σ cofinite cofinite)
    (s : P.Tail (A.subfamily σ hσ)) : ∀ᶠ i in cofinite, t.Agrees (σ i) ↔ s.Agrees i := by
  filter_upwards [t.subfamily σ hσ s] with i hi
  obtain ⟨ht, hs, he⟩ := hi
  exact ⟨fun ⟨_, hf, ha⟩ ↦ ⟨hs, hf, he.symm.trans ha⟩,
    fun ⟨_, hf, ha⟩ ↦ ⟨ht, hf, he.trans ha⟩⟩

private theorem approach_field {U : TestOverX M} (X : Approach U ρ) (i : ℕ) :
    RankOneFieldTest (X.family.member i) :=
  U.atRankOne_isFieldTest (X.x i) X.pos X.lt

private theorem integral_center_lt_one {U : TestOverX M} {w : HeightOneSpectrum (𝓞 H)}
    (W : IntegralLocalTest M w) (hW : W.toTestOverX = U)
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ) (b : 𝓞 H) (hb : b ∈ w.asIdeal) :
    x.seminorm (U.test.algebraMapB b) < 1 := by
  subst U
  let V := w.adicCompletionIntegers H
  let a := algebraMap (𝓞 H) V b
  have ha : a ∈ IsLocalRing.maximalIdeal V := by
    rw [← w.under_maximalIdeal_adicCompletionIntegers (K := H)] at hb
    exact hb
  have ht : IsTopologicallyNilpotent a := by
    intro S hS
    obtain ⟨n, hn⟩ := w.exists_maximalIdeal_pow_subset_of_mem_nhds (K := H) hS
    exact Filter.mem_map.mpr ((Filter.eventually_ge_atTop n).mono fun k hk ↦
      hn (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow ha k)))
  have hnil : IsTopologicallyNilpotent (W.test.algebraMapB b) :=
    (show W.toV a = W.test.algebraMapB b from RingHom.congr_fun W.commutes b) ▸
      ht.map W.continuous_toV
  have h : Tendsto (fun n : ℕ ↦ x.seminorm (W.test.algebraMapB b) ^ n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, map_pow] using (x.continuous_seminorm.tendsto 0).comp hnil
  obtain ⟨n, hn⟩ := (h.eventually_mem (Iio_mem_nhds zero_lt_one)).exists
  exact lt_of_not_ge fun he ↦ (not_lt_of_ge (one_le_pow₀ he)) hn

private theorem approach_integral {U : TestOverX M} (X : Approach U ρ) (i : ℕ)
    (z : ChartPlace H) (hz : X.over i z) :
    ∃ W : IntegralLocalTest M z.w, W.toTestOverX = X.family.member i := by
  let Z := X.family.member i
  have hf := approach_field X i
  have := hf.1.nontrivial
  obtain ⟨x⟩ := chart_spectrum_nonempty Z (X.family.isUnit_h i) X.pos X.lt
  have hn (b : 𝓞 H) : x.seminorm (Z.test.algebraMapB b) = (X.x i).seminorm (U.test.algebraMapB b) :=
    (field_spectral_eq hf (X.family.isUnit_h i) X.pos X.lt x _).symm.trans
      (X.memberNorm i (U.test.algebraMapB b))
  rcases hf.cases with hφ | ⟨w, W, hW⟩
  · obtain ⟨φ⟩ := hφ
    exfalso
    apply X.vertical i
    intro b hb
    let a := algebraMap (𝓞 H) H b
    let k : H →+* (horizontalTestObj M).test.carrier := algebraMap H (HorizontalField H)
    have ha : a ≠ 0 := (IsFractionRing.injective (𝓞 H) H).ne hb
    have hplus : k a⁻¹ ∈ (horizontalTestObj M).test.plus := ⟨PowerSeries.C a⁻¹, trivial, rfl⟩
    have he : φ.hom.toRingHom (k a) = Z.test.algebraMapB b := RingHom.congr_fun φ.hom.commutes b
    rw [← hn]
    refine (x.le_one_on_plus _ (Z.test.map_mem_plus b)).antisymm ?_
    rw [← he]
    have h := mul_le_of_le_one_right (apply_nonneg x.seminorm (φ.hom.toRingHom (k a)))
      (x.le_one_on_plus _ (φ.hom.map_mem_plus _ hplus))
    rwa [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one, map_one] at h
  · have he : w.w = z.w := HeightOneSpectrum.ext (w.w.isMaximal.eq_of_le z.w.isMaximal.ne_top
      fun b hb ↦ (hz b).mpr ((hn b) ▸ integral_center_lt_one W hW x b hb))
    revert W
    generalize w.w = w₀ at he ⊢
    intro W hW
    subst w₀
    exact ⟨W, hW⟩

private theorem local_of_uniformizer_ne_zero {w : ChartPlace H} (W : IntegralLocalTest M w.w)
    (hf : RankOneFieldTest W.toTestOverX) (hπ : W.toV w.π ≠ 0) :
    ∃ V : LocalTestOverX M w.w, V.toTestOverX = W.toTestOverX := by
  let := hf.1.toField
  have hu := isUnit_iff_ne_zero.mpr hπ
  let V := (w.w.adicCompletionIntegers H).toSubring
  let : Algebra V (w.w.adicCompletion H) := Algebra.ofSubsemiring V
  have hV : IsOpen (V : Set (w.w.adicCompletion H)) := Valued.isOpen_valuationSubring _
  have hv : (w.π : w.w.adicCompletion H) ≠ 0 := by
    intro h
    have hv := w.uniformizer
    rw [h, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  have : IsLocalization.Away (w.π : V) (w.w.adicCompletion H) :=
    V.isLocalizationAway_of_isOpen hV _ (Valued.tendsto_zero_pow_of_le_exp_neg_one w.uniformizer.le)
      hv.isUnit
  let f : w.w.adicCompletion H →+* W.test.carrier :=
    IsLocalization.Away.lift (S := w.w.adicCompletion H) (w.π : V) hu
  have he (b : V) : f b = W.toV b := IsLocalization.Away.lift_eq w.π hu b
  have hcont : Continuous f := by
    apply continuous_of_continuousAt_zero f
    have hm : Filter.map (fun b : V ↦ (b : w.w.adicCompletion H)) (𝓝 0) = 𝓝 0 :=
      hV.isOpenEmbedding_subtypeVal.map_nhds_eq (0 : V)
    rw [ContinuousAt, ← hm, Filter.tendsto_map'_iff]
    simpa only [Function.comp_def, he, map_zero] using W.continuous_toV.tendsto 0
  refine ⟨⟨W.toTestOverX, f, hcont, fun b hb ↦ ?_, RingHom.ext fun b ↦ ?_⟩, rfl⟩
  · rw [he (⟨b, hb⟩ : V)]
    exact W.map_plus _
  · exact (he (algebraMap (𝓞 H) (w.w.adicCompletionIntegers H) b)).trans
      (RingHom.congr_fun W.commutes b)

end

/-- Paper: Complete Lemma IV.1.5.1.1, p. 389. The varying-prime branch
with both kinds of points on the original test. -/
theorem Approach.compatible_distinct {U : TestOverX M} (X : Approach U ρ)
    (v : ℕ → ChartPlace H) (hv : Function.Injective (fun i ↦ (v i).p))
    (hc : ∀ i, X.over i (v i)) {P : C.Normalization} (t : P.Tail X.family) :
    ∀ᶠ i in cofinite, t.Agrees i := by
  choose W hW using fun i ↦ approach_integral X i (v i) (hc i)
  let mixed (i : ℕ) := (W i).toV (v i).π ≠ 0
  have hm (i : ℕ) (hi : mixed i) :
      ∃ V : LocalTestOverX M (v i).w, V.toTestOverX = X.family.member i := by
    obtain ⟨V, hV⟩ := local_of_uniformizer_ne_zero (W i) ((hW i).symm ▸ approach_field X i) hi
    exact ⟨V, hV.trans (hW i)⟩
  apply cofinite_two_kinds mixed
  · intro σ hσ hs
    let hco := hσ.injective.tendsto_cofinite
    let s := P.chosenTail (X.family.subfamily σ hco)
    filter_upwards [agrees_subfamily t σ hco s,
      HorizontalComparison.Normalization.Tail.distinct_mixed (v ∘ σ) (hv.comp hσ.injective)
        (fun i ↦ approach_field X (σ i)) (fun i ↦ hm (σ i) (hs i)) s] with i hi hagree
    exact hi.mpr hagree
  · intro σ hσ hs
    let hco := hσ.injective.tendsto_cofinite
    let s := P.chosenTail (X.family.subfamily σ hco)
    filter_upwards [agrees_subfamily t σ hco s,
      HorizontalComparison.Normalization.Tail.distinct_special (v ∘ σ) (hv.comp hσ.injective)
        (fun i ↦ approach_field X (σ i))
        (fun i ↦ ⟨W (σ i), hW (σ i), not_ne_iff.mp (hs i)⟩) s] with i hi hagree
    exact hi.mpr hagree

/-- Paper: Complete Lemma IV.1.5.1.1 (iv:compat), p. 388. For every
sequence on the fixed affinoid with |h| = ρ and |b| tending to one for
each nonzero b, every extension from the fixed horizontal identification
agrees with the prescription outside a finite set of original indices. -/
theorem compatible_with_family_test (P : C.Normalization) {U : TestOverX M}
    (X : Approach U ρ) (t : P.Tail X.family) :
    ∀ᶠ i in cofinite, ∃ hi : t.start ≤ i,
      t.atIndex i hi = P.prescribedAt U (X.x i) X.pos X.lt := by
  let subseq (σ : ℕ → ℕ) (hσ : Tendsto σ cofinite cofinite) : Approach U ρ :=
    ⟨X.pos, X.lt, X.unit, fun i ↦ X.x (σ i), fun i ↦ X.vertical (σ i),
      fun b hb ↦ (X.constants b hb).comp hσ⟩
  have hagree : ∀ᶠ i in cofinite, t.Agrees i := by
    apply X.cofinite_of_branches
    · intro σ hσ v hv
      let hco := hσ.injective.tendsto_cofinite
      let Y := subseq σ hco
      let s := P.chosenTail Y.family
      filter_upwards [agrees_subfamily t σ hco s, Y.compatible_fixed v hv s] with i hi h
      exact hi.mpr h
    · intro σ hσ v hv hc
      let hco := hσ.injective.tendsto_cofinite
      let Y := subseq σ hco
      let s := P.chosenTail Y.family
      filter_upwards [agrees_subfamily t σ hco s, Y.compatible_distinct v hv hc s] with i hi h
      exact hi.mpr h
  filter_upwards [hagree] with i hi
  obtain ⟨ht, _, h⟩ := hi
  exact ⟨ht, h⟩

end Masullo.PartIV.Chapter1
