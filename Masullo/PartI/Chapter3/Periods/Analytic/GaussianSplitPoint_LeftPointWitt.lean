module
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightGL2
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_Left_PointSite
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Coefficients
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperObjectwiseComparison
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftPointWitt_Imports

/-!
# The Witt ring of the point model and split-point Witt evaluations

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104; BMS Theorem 5.7; BS Theorem 17.2.

* `isIso_rigidBase_pointModel`: the structural map `rigidBase` from the formal generic fibre of
  `pointModel c` to `Spa(C, 𝒪[C])` is an isomorphism. This is the identification compatible
  with the structural scalars `Specialization.scalars`. `pointRigidIso` (task 2474) gives an
  isomorphism between the same spaces, but nothing public relates it to these scalars.
* `pointModel_proEtale_sieve`: on the pro-étale site of the point model, every covering sieve
  contains every arrow out of the terminal object. It is transported from `ground_point_sieve`
  along base change by `pointRigidIso c`.
* `pointModelWittEquiv`: `A_inf ≃+* WSh(⊤)` on the point model, given by `wittBase`
  (`pointModelWittEquiv_apply`).
* `sectionWittEval`: for a model `D` of `Y` over `𝒪[C]` and a section `x` of `Y`, the
  evaluation `WSh_D(⊤) →+* A_inf` at `x`. It pulls back along the formal map of `x`
  (`wittChange`) and then applies `pointModelWittEquiv⁻¹`. It retracts `formalWittBase`
  (`sectionWittEval_wittBase`). Every global square root `z` of `-1` gives `I` with
  `I * I = -1` and `eval (z * s) = I * eval s` (`sectionWittEval_ratio`, and
  `splitWittEval_gaussian` at the two Gaussian split points).
* `no_gaussian_descent_of_left_mod3_ratios_of_equiv`: the `GL₂(𝔽₃)` obstruction for any single
  `T₃`-linear comparison `T₃ ⊗ Q₀ ≃ formalH⁰`. `..._objectwise` instantiates it with
  `properQToFormalObjectwise`, so `c5` no longer needs a `LocalizedQ d`.

Not done here: the comparison of `sectionWittEval` at the split points with `wittPointPlus` /
`wittPointMinus` on Kummer classes, and a global Witt section `z` with `z * z = -1` built from the
coordinate of `ℤ[1/2][i]`.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry (Scheme Spec IsProper)
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Masullo.Foundations.PrismaticSite
open ProEtale AnalyticSite Analytification AOmega AOmega.GaussianSplit
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section PairHomHelper

/-- Any ring homomorphism `B →+* 𝒪[c.C]` induces a continuous Huber-pair morphism
`GenericRing p B → (Analytification.base c.C)` inverting `p`. -/
private def pairHomOfModelHom {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    {B : Type} [CommRing B] (f₀ : B →+* 𝒪[c.C]) :
    Huber.Pair.Hom (GenericRing.pair p.val B) (Analytification.base c.C) := by
  have : CharZero c.C := charZero_of_injective_algebraMap (algebraMap ℚ_[p.val] c.C).injective
  have hp_ne : ((p.val : 𝒪[c.C]) : c.C) ≠ 0 := by
    rw [Subring.coe_natCast]
    exact Nat.cast_ne_zero.mpr p.property.ne_zero
  have hp_unit : IsUnit (((𝒪[c.C]).subtype.comp f₀) (p.val : B)) := by
    rw [RingHom.comp_apply, map_natCast]
    exact isUnit_iff_ne_zero.mpr hp_ne
  let f : GenericRing p.val B →+* c.C :=
    IsLocalization.Away.lift (S := GenericRing p.val B) (x := (p.val : B)) hp_unit
  have hf_alg : ∀ b : B, f (algebraMap B (GenericRing p.val B) b) = (f₀ b : c.C) := fun b =>
    IsLocalization.Away.lift_eq (x := (p.val : B)) hp_unit b
  have hcont : Continuous f := by
    apply continuous_of_continuousAt_zero f.toAddMonoidHom
    rw [ContinuousAt, map_zero, Filter.tendsto_def]
    intro s hs
    rw [Metric.mem_nhds_iff] at hs
    obtain ⟨ε, hε, hball⟩ := hs
    have hnorm_lt : ‖(p.val : c.C)‖ < 1 :=
      (isPseudoUniformizer_iff_norm_lt_one.mp (Period.pseudo c)).2
    have hnorm_nn : 0 ≤ ‖(p.val : c.C)‖ := norm_nonneg _
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hnorm_lt
    refine (GenericRing.basis p.val B).mem_iff.mpr ⟨n, trivial, ?_⟩
    intro x hx
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    obtain ⟨b, rfl⟩ := mem_awayNhd.mp hx
    change ‖f (algebraMap B (GenericRing p.val B) ((p.val : B) ^ n * b))‖ < ε
    rw [map_mul, map_pow, map_mul, map_pow, hf_alg, hf_alg, map_natCast, Subring.coe_natCast,
      norm_mul, norm_pow]
    have hb : ‖(f₀ b : c.C)‖ ≤ 1 := by
      have hv := (f₀ b).property
      change NormedField.valuation (f₀ b : c.C) ≤ 1 at hv
      rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one] at hv
      exact hv
    calc ‖(p.val : c.C)‖ ^ n * ‖(f₀ b : c.C)‖
        ≤ ‖(p.val : c.C)‖ ^ n * 1 := mul_le_mul_of_nonneg_left hb (pow_nonneg hnorm_nn n)
      _ = ‖(p.val : c.C)‖ ^ n := mul_one _
      _ < ε := hn
  have hplus : ∀ x ∈ (GenericRing.pair p.val B).plus,
      f x ∈ (Analytification.base c.C).plus := by
    intro x hx
    rw [Analytification.base_plus]
    have hint : IsIntegral (GenericRing.presentation p.val B).ringOfDefinition x := hx
    obtain ⟨P, hP_monic, hP_eval⟩ := hint
    let g : (GenericRing.presentation p.val B).ringOfDefinition →+* 𝒪[c.C] :=
      { toFun := fun r =>
          ⟨f r.val, by
            have hr : r.val ∈ (algebraMap B (GenericRing p.val B)).range := by
              rw [← GenericRing.presentation_ring p.val B]
              exact r.property
            obtain ⟨b, hb⟩ := hr
            rw [← hb, hf_alg]
            exact (f₀ b).property⟩
        map_one' := Subtype.ext (map_one f)
        map_mul' := fun a b => Subtype.ext (map_mul f a.val b.val)
        map_zero' := Subtype.ext (map_zero f)
        map_add' := fun a b => Subtype.ext (map_add f a.val b.val) }
    have hIntC : IsIntegral 𝒪[c.C] (f x) := by
      refine ⟨P.map g, hP_monic.map g, ?_⟩
      rw [Polynomial.eval₂_map]
      have heq : (algebraMap 𝒪[c.C] c.C).comp g =
          f.comp (GenericRing.presentation p.val B).ringOfDefinition.subtype := by
        ext r; rfl
      rw [heq, ← Polynomial.hom_eval₂]
      exact (congrArg f hP_eval).trans (map_zero f)
    have hIC := (Analytification.base c.C).isRingOfIntegralElements.isIntegrallyClosedIn
    rw [Analytification.base_plus] at hIC
    obtain ⟨y, hy⟩ := hIC.isIntegral_iff.mp hIntC
    rw [← hy]
    exact y.property
  exact
    { toRingHom := f
      continuous_toRingHom := hcont
      map_mem_plus := hplus }

private theorem pairHomOfModelHom_apply {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    {B : Type} [CommRing B] (f₀ : B →+* 𝒪[c.C]) (b : B) :
    (pairHomOfModelHom c f₀).toRingHom (algebraMap B (GenericRing p.val B) b) = (f₀ b : c.C) := by
  have : CharZero c.C := charZero_of_injective_algebraMap (algebraMap ℚ_[p.val] c.C).injective
  have hp_unit : IsUnit (((𝒪[c.C]).subtype.comp f₀) (p.val : B)) := by
    rw [RingHom.comp_apply, map_natCast]
    exact isUnit_iff_ne_zero.mpr (by
      rw [Subring.coe_subtype, Subring.coe_natCast]
      exact Nat.cast_ne_zero.mpr p.property.ne_zero)
  exact IsLocalization.Away.lift_eq (x := (p.val : B)) hp_unit b

end PairHomHelper

section PointModelIso

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]

private def zAlg : smoothZ.FullSubcategory :=
  ⟨CommRingCat.of ℤ, by
    change Algebra.Smooth ℤ ℤ
    infer_instance⟩

private def zTensorEquiv : (𝒪[c.C] ⊗[ℤ] (zAlg.obj : Type)) ≃+* 𝒪[c.C] :=
  (Algebra.TensorProduct.rid ℤ 𝒪[c.C] 𝒪[c.C]).toRingEquiv

private def zModelEquiv :
    CommAlgCat.carrier ((qTarget (.period c)).obj zAlg) ≃+* 𝒪[c.C] := by
  letI : IsAdicComplete (Ideal.span {(l.val : 𝒪[c.C])}) 𝒪[c.C] := c.adic
  let R := (𝒪[c.C] ⊗[ℤ] (zAlg.obj : Type))
  let I : Ideal R := Ideal.span {(l.val : R)}
  let J : Ideal 𝒪[c.C] := Ideal.span {(l.val : 𝒪[c.C])}
  let e₁ : R ≃+* 𝒪[c.C] := zTensorEquiv c
  have hI : Ideal.map e₁.toRingHom I = J := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hI' : Ideal.map e₁.symm.toRingHom J = I := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hHaus : IsHausdorff I R := ⟨fun x h => e₁.injective (by
    rw [map_zero]
    exact IsHausdorff.haus' (I := J) (e₁ x) (fun n => by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      have hx := SModEq.zero.mp (h n)
      rw [smul_eq_mul, Ideal.mul_top] at hx
      have hm := Ideal.mem_map_of_mem e₁.toRingHom hx
      rwa [Ideal.map_pow, hI] at hm))⟩
  have hPrec : IsPrecomplete I R := ⟨fun f hf => by
    obtain ⟨y, hy⟩ := IsPrecomplete.prec' (I := J) (fun n => e₁ (f n)) (fun {m n} hmn => by
      rw [SModEq.sub_mem, ← map_sub, smul_eq_mul, Ideal.mul_top]
      have h := SModEq.sub_mem.mp (hf hmn)
      rw [smul_eq_mul, Ideal.mul_top] at h
      have hm := Ideal.mem_map_of_mem e₁.toRingHom h
      rwa [Ideal.map_pow, hI] at hm)
    refine ⟨e₁.symm y, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have h := SModEq.sub_mem.mp (hy n)
    rw [smul_eq_mul, Ideal.mul_top] at h
    have h' : e₁ (f n - e₁.symm y) ∈ J ^ n := by rwa [map_sub, e₁.apply_symm_apply]
    have hm := Ideal.mem_map_of_mem e₁.symm.toRingHom h'
    rw [Ideal.map_pow, hI'] at hm
    change e₁.symm (e₁ (f n - e₁.symm y)) ∈ I ^ n at hm
    rwa [e₁.symm_apply_apply] at hm⟩
  haveI : IsHausdorff I R := hHaus
  haveI : IsPrecomplete I R := hPrec
  haveI : IsAdicComplete I R := {}
  have hbij : Function.Bijective (algebraMap R (AdicCompletion I R)) :=
    (AdicCompletion.of_bijective_iff (I := I) (M := R)).mpr inferInstance
  exact (RingEquiv.ofBijective (algebraMap R (AdicCompletion I R)) hbij).symm.trans e₁

private theorem zModelEquiv_symm_apply (x : 𝒪[c.C]) :
    (zModelEquiv c).symm x =
      affineGeneric.modelTensor c zAlg (algebraMap 𝒪[c.C] (𝒪[c.C] ⊗[ℤ] (zAlg.obj : Type)) x) := by
  rfl

private theorem fixedBase_eq_tiltedBase :
    FixedCech.affineGenericBase c zAlg = TiltedCech.affineGenericBase c zAlg := by
  apply (AdicSpace.ofPairHomEquiv (Analytification.ground c.C).sheaf
    (Period.test c zAlg).sheaf).injective
  apply Huber.Pair.Hom.ext
  let f₁ : c.C →+* (Period.test c zAlg).R :=
    (AdicSpace.ofPairHomEquiv (Analytification.ground c.C).sheaf
      (Period.test c zAlg).sheaf (FixedCech.affineGenericBase c zAlg)).toRingHom
  let f₂ : c.C →+* (Period.test c zAlg).R :=
    (AdicSpace.ofPairHomEquiv (Analytification.ground c.C).sheaf
      (Period.test c zAlg).sheaf (TiltedCech.affineGenericBase c zAlg)).toRingHom
  change f₁ = f₂
  apply IsLocalization.ringHom_ext (nonZeroDivisors 𝒪[c.C])
  apply RingHom.ext
  intro x
  have hpull (f : affineGeneric c zAlg ⟶ (Analytification.ground c.C).space) :
      (AdicSpace.ofPairHomEquiv (Analytification.ground c.C).sheaf (Period.test c zAlg).sheaf f).toRingHom x.val =
        (chartFunctions (affineChart c zAlg)).hom
          (show (affineGeneric c zAlg).obj.plusSubring ⊤ from
            (adicPlus.map f.op).hom (Specialization.groundScalars c.C x)).val := by
    let φ := Test.pull (B := Period.test c zAlg) (C := Analytification.ground c.C) f
    have h := chartFunctions_naturality (A := TiltedCech.groundChart c.C)
      (B := affineChart c zAlg) φ
    have e : comapOfPair (TiltedCech.groundChart c.C).sheaf (affineChart c zAlg).sheaf φ = f :=
      Test.map_pull (B := Period.test c zAlg) (C := Analytification.ground c.C) f
    rw [e] at h
    let x₀ : (Analytification.ground c.C).space.obj.plusSubring ⊤ :=
      Specialization.groundScalars c.C x
    have hval := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x₀.val
    simp only at hval
    have hgc : (chartFunctions (TiltedCech.groundChart c.C)).hom x₀.val = x.val :=
      TiltedCech.groundCoordinate_eq_val c x
    change (chartFunctions (affineChart c zAlg)).hom ((globalFunctions.map f.op).hom x₀.val) =
      φ.toRingHom ((chartFunctions (TiltedCech.groundChart c.C)).hom x₀.val) at hval
    rw [hgc] at hval
    change φ.toRingHom x.val = _
    rw [← hval]
    exact congrArg (chartFunctions (affineChart c zAlg)).hom (adicPlus_val f x₀).symm
  have h1 : (adicPlus.map (FixedCech.affineGenericBase c zAlg).op).hom.comp
      (Specialization.groundScalars c.C) = GlobalComparison.affineGenericScalars c zAlg := by
    dsimp only [FixedCech.affineGenericBase]
    rw [op_comp, Functor.map_comp, CommRingCat.hom_comp, RingHom.comp_assoc,
      ← Specialization.scalars_eq (smoothModel c zAlg),
      ← GlobalComparison.smoothModelRigidIso_scalars c zAlg, ← RingHom.comp_assoc,
      ← CommRingCat.hom_comp, ← Functor.map_comp, ← op_comp, Iso.inv_hom_id, op_id,
      CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_comp]
  have h2 : (adicPlus.map (TiltedCech.affineGenericBase c zAlg).op).hom.comp
      (Specialization.groundScalars c.C) = GlobalComparison.affineGenericScalars c zAlg :=
    (GlobalComparison.affineGenericScalars_coordinate c zAlg).symm
  change f₁ x.val = f₂ x.val
  dsimp only [f₁, f₂]
  have h1x := RingHom.congr_fun (h1.trans h2.symm) x
  exact (hpull (FixedCech.affineGenericBase c zAlg)).trans
    ((congrArg (fun u : (affineGeneric c zAlg).obj.plusSubring ⊤ =>
      (chartFunctions (affineChart c zAlg)).hom u.val) h1x).trans
      (hpull (TiltedCech.affineGenericBase c zAlg)).symm)

private theorem isIso_affineGenericBase_zAlg :
    IsIso (FixedCech.affineGenericBase c zAlg) := by
  rw [fixedBase_eq_tiltedBase c]
  let X := affineGeneric c zAlg
  let G := (Analytification.ground c.C).space
  let b : X ⟶ G := TiltedCech.affineGenericBase c zAlg
  let eM := zModelEquiv c
  let ψ_pair : Huber.Pair.Hom (GenericRing.pair l.val
      (CommAlgCat.carrier ((qTarget (.period c)).obj zAlg))) (Analytification.base c.C) :=
    pairHomOfModelHom c eM.toRingHom
  let g : G ⟶ X :=
    (AdicSpace.ofPairHomEquiv (Period.test c zAlg).sheaf (Analytification.ground c.C).sheaf).symm
      ψ_pair
  let φ_pair : Huber.Pair.Hom (Analytification.base c.C)
      (GenericRing.pair l.val (CommAlgCat.carrier ((qTarget (.period c)).obj zAlg))) :=
    AdicSpace.ofPairHomEquiv (Analytification.ground c.C).sheaf (Period.test c zAlg).sheaf b
  have hφ_O : ∀ x : 𝒪[c.C],
      φ_pair.toRingHom x.val = affineGeneric.coefficient c zAlg (eM.symm x) := by
    intro x
    let D := Period.coordinates c zAlg
    let R := 𝒪[c.C] ⊗[ℤ] (zAlg.obj : Type)
    have h := D.P.projection_apply (D.iso.inv ≫ D.P.incl 0) x.val
    rw [Presentation.functions_incl, ← D.M.scalar] at h
    have he := congrArg (fun u => (Test.pull D.iso.inv).toRingHom u)
      (D.iso_apply (algebraMap 𝒪[c.C] R x))
    have e := Test.pull_comp D.iso.inv D.iso.hom
    rw [Iso.inv_hom_id] at e
    have ee := (congrArg Pair.Hom.toRingHom e.symm).trans (Test.pull_id (Period.test c zAlg))
    rw [Pair.Hom.toRingHom_comp] at ee
    have hfin := DFunLike.congr_fun ee
      (affineGeneric.coefficient c zAlg (affineGeneric.modelTensor c zAlg (algebraMap 𝒪[c.C] R x)))
    exact (h.trans (he.symm.trans hfin)).trans
      (congrArg (affineGeneric.coefficient c zAlg) (zModelEquiv_symm_apply c x).symm)
  have hcomp1 : ψ_pair.comp φ_pair = Huber.Pair.Hom.id _ := by
    apply Huber.Pair.Hom.ext
    apply IsLocalization.ringHom_ext (nonZeroDivisors 𝒪[c.C])
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_id,
      RingHom.id_apply]
    change ψ_pair.toRingHom (φ_pair.toRingHom x.val) = x.val
    rw [hφ_O, affineGeneric.coefficient, pairHomOfModelHom_apply]
    change ((eM (eM.symm x) : 𝒪[c.C]) : c.C) = x.val
    rw [eM.apply_symm_apply]
  have hcomp2 : φ_pair.comp ψ_pair = Huber.Pair.Hom.id _ := by
    apply Huber.Pair.Hom.ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (l.val :
      CommAlgCat.carrier ((qTarget (.period c)).obj zAlg)))
    apply RingHom.ext
    intro m
    simp only [RingHom.comp_apply, Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_id,
      RingHom.id_apply]
    rw [pairHomOfModelHom_apply, hφ_O]
    change affineGeneric.coefficient c zAlg (eM.symm (eM m)) = _
    rw [eM.symm_apply_apply]
    rfl
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply (AdicSpace.ofPairHomEquiv (Period.test c zAlg).sheaf
      (Period.test c zAlg).sheaf).injective
    erw [AdicSpace.ofPairHomEquiv_comp, AdicSpace.ofPairHomEquiv_id]
    have hψ : AdicSpace.ofPairHomEquiv (Period.test c zAlg).sheaf
        (Analytification.ground c.C).sheaf g = ψ_pair :=
      Equiv.apply_symm_apply _ _
    erw [hψ]
    exact hcomp2
  · apply (AdicSpace.ofPairHomEquiv (Analytification.ground c.C).sheaf
      (Analytification.ground c.C).sheaf).injective
    erw [AdicSpace.ofPairHomEquiv_comp, AdicSpace.ofPairHomEquiv_id]
    have hψ : AdicSpace.ofPairHomEquiv (Period.test c zAlg).sheaf
        (Analytification.ground c.C).sheaf g = ψ_pair :=
      Equiv.apply_symm_apply _ _
    erw [hψ]
    exact hcomp1

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The structural map `rigidBase` from the formal generic
fibre of the one-chart model `pointModel c` of `Spf 𝒪[C]` to the ground affinoid
`Spa(C, 𝒪[C])` is an isomorphism. The proof compares `pointModel c` with the smooth model of
`ℤ` over `𝒪[C]`, whose affine generic fibre is identified with the ground affinoid by an explicit
inverse pair morphism. -/
theorem isIso_rigidBase_pointModel :
    IsIso (Specialization.rigidBase (pointModel c)) := by
  let eR : CommRingCat.of 𝒪[c.C] ≅ CommRingCat.of (𝒪[c.C] ⊗[ℤ] (zAlg.obj : Type)) :=
    (zTensorEquiv c).symm.toCommRingCatIso
  let eS : Spec (CommRingCat.of 𝒪[c.C]) ≅
      Spec (CommRingCat.of (𝒪[c.C] ⊗[ℤ] (zAlg.obj : Type))) :=
    { hom := Spec.map eR.inv
      inv := Spec.map eR.hom
      hom_inv_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id] }
  have hover : eS.hom ≫ Analytification.sp (algebraMap 𝒪[c.C] (𝒪[c.C] ⊗[ℤ] zAlg.obj)) =
      𝟙 (Spec (CommRingCat.of 𝒪[c.C])) := by
    change Spec.map (CommRingCat.ofHom (zTensorEquiv c).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap 𝒪[c.C] (𝒪[c.C] ⊗[ℤ] zAlg.obj))) = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hc : (zTensorEquiv c).toRingHom.comp (algebraMap 𝒪[c.C] (𝒪[c.C] ⊗[ℤ] zAlg.obj)) =
        RingHom.id 𝒪[c.C] := by
      apply RingHom.ext
      intro a
      change (Algebra.TensorProduct.rid ℤ 𝒪[c.C] 𝒪[c.C]) (a ⊗ₜ[ℤ] (1 : ℤ)) = a
      simp only [Algebra.TensorProduct.rid_tmul, one_smul]
    rw [hc, CommRingCat.ofHom_id, Spec.map_id]
  have hover_inv : eS.inv ≫ 𝟙 (Spec (CommRingCat.of 𝒪[c.C])) =
      Analytification.sp (algebraMap 𝒪[c.C] (𝒪[c.C] ⊗[ℤ] zAlg.obj)) := by
    rw [Category.comp_id]
    have h := congrArg (eS.inv ≫ ·) hover
    rw [Iso.inv_hom_id_assoc, Category.comp_id] at h
    exact h.symm
  have hprop_z : IsProper (Analytification.sp (algebraMap 𝒪[c.C] (𝒪[c.C] ⊗[ℤ] zAlg.obj))) := by
    rw [← hover_inv, Category.comp_id]
    infer_instance
  let m₁ : (pointModel c).rigid ⟶ (smoothModel c zAlg).rigid :=
    formalMap (pointModel c) (smoothModel c zAlg) eS.hom hover
  let m₂ : (smoothModel c zAlg).rigid ⟶ (pointModel c).rigid :=
    formalMap (smoothModel c zAlg) (pointModel c) eS.inv hover_inv
  have hfm_id : ∀ {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)
      (f : Y ⟶ Y) (hf : f ≫ p = p), f = 𝟙 Y → formalMap D D f hf = 𝟙 D.rigid := by
    rintro _ _ D _ hf rfl
    exact formalMap_id D
  have h12 : m₁ ≫ m₂ = 𝟙 (pointModel c).rigid :=
    (formalMap_comp (pointModel c) (smoothModel c zAlg) (pointModel c)
      eS.hom eS.inv hover hover_inv).trans (hfm_id _ _ _ eS.hom_inv_id)
  have h21 : m₂ ≫ m₁ = 𝟙 (smoothModel c zAlg).rigid :=
    (formalMap_comp (smoothModel c zAlg) (pointModel c) (smoothModel c zAlg)
      eS.inv eS.hom hover_inv hover).trans (hfm_id _ _ _ eS.inv_hom_id)
  have : IsIso m₁ := ⟨⟨m₂, h12, h21⟩⟩
  have : IsIso (FixedCech.affineGenericBase c zAlg) := isIso_affineGenericBase_zAlg c
  have hfac : m₁ ≫ (GlobalComparison.smoothModelRigidIso c zAlg).hom ≫
      FixedCech.affineGenericBase c zAlg =
      Specialization.rigidBase (pointModel c) := by
    dsimp only [FixedCech.affineGenericBase, m₁]
    rw [Iso.hom_inv_id_assoc, formalMap_eq_map]
    exact Specialization.rigidBase_natural (pointModel c) (smoothModel c zAlg) eS.hom hover
  rw [← hfac]
  infer_instance

/-- The structural rigid-fibre isomorphism `rigidBase` of `pointModel c`. -/
private def pointModelRigidIso :
    (pointModel c).rigid ≅ (Analytification.ground c.C).space :=
  have := isIso_rigidBase_pointModel c
  asIso (Specialization.rigidBase (pointModel c))

private theorem pointModelRigidIso_scalars :
    (adicPlus.map (pointModelRigidIso c).hom.op).hom.comp (Specialization.groundScalars c.C) =
      Specialization.scalars (pointModel c) :=
  (Specialization.scalars_eq (pointModel c)).symm

end PointModelIso

section PointModelSieve

private def postComp {X Y : AdicSpace.{0}} (e : X ≅ Y) :
    AnalyticEtale X ⥤ AnalyticEtale Y where
  obj U := AnalyticEtale.mk (U.π ≫ e.hom)
    (MorphismProperty.RespectsIso.postcomp _ e.hom _ U.etale)
  map {U V} f := AnalyticEtale.homMk ((AnalyticEtale.toAdic X).map f) (by
    change (AnalyticEtale.toAdic X).map f ≫ V.π ≫ e.hom = U.π ≫ e.hom
    erw [← Category.assoc, AnalyticEtale.w])
  map_id U := by
    apply (AnalyticEtale.toAdic Y).map_injective
    erw [AnalyticEtale.map_homMk, CategoryTheory.Functor.map_id]
  map_comp f g := by
    apply (AnalyticEtale.toAdic Y).map_injective
    exact (AnalyticEtale.toAdic X).map_comp f g

private def postCompFullyFaithful {X Y : AdicSpace.{0}} (e : X ≅ Y) :
    (postComp e).FullyFaithful where
  preimage {U V} g := AnalyticEtale.homMk ((AnalyticEtale.toAdic Y).map g) (by
    have hw : (AnalyticEtale.toAdic Y).map g ≫ (V.π ≫ e.hom) = U.π ≫ e.hom :=
      AnalyticEtale.w g
    change ((AnalyticEtale.toAdic Y).map g ≫ V.π) ≫ e.hom = U.π ≫ e.hom at hw
    exact (cancel_mono e.hom).mp hw)
  map_preimage g := by
    apply (AnalyticEtale.toAdic Y).map_injective
    dsimp only [postComp]
    erw [AnalyticEtale.map_homMk, AnalyticEtale.map_homMk]
  preimage_map f := by
    apply (AnalyticEtale.toAdic X).map_injective
    dsimp only [postComp]
    erw [AnalyticEtale.map_homMk, AnalyticEtale.map_homMk]

private def baseChangeIsoPostComp {X Y : AdicSpace.{0}} (e : X ≅ Y)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    AnalyticEtale.baseChange e.inv hY ≅ postComp e :=
  NatIso.ofComponents
    (fun U =>
      { hom := AnalyticEtale.homMk (AnalyticEtale.proj e.inv hY U) (by
          change AnalyticEtale.proj e.inv hY U ≫ U.π ≫ e.hom =
            (AnalyticEtale.changeObj e.inv hY U).π
          rw [← cancel_mono e.inv, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          exact (AnalyticEtale.changeSquare e.inv hY U).w.symm)
        inv := AnalyticEtale.homMk
          ((AnalyticEtale.changeSquare e.inv hY U).lift (U.π ≫ e.hom) (𝟙 _) (by
            change (U.π ≫ e.hom) ≫ e.inv = 𝟙 _ ≫ U.π
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]))
          (IsPullback.lift_fst _ _ _ _)
        hom_inv_id := by
          apply (AnalyticEtale.toAdic Y).map_injective
          apply (AnalyticEtale.changeSquare e.inv hY U).hom_ext
          · erw [Functor.map_comp, AnalyticEtale.map_homMk, AnalyticEtale.map_homMk,
              Category.assoc, IsPullback.lift_fst, CategoryTheory.Functor.map_id, Category.id_comp]
            erw [← cancel_mono e.inv, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
            exact (AnalyticEtale.changeSquare e.inv hY U).w.symm
          · erw [Functor.map_comp, AnalyticEtale.map_homMk, AnalyticEtale.map_homMk,
              Category.assoc, IsPullback.lift_snd, Category.comp_id]
        inv_hom_id := by
          apply (AnalyticEtale.toAdic Y).map_injective
          erw [Functor.map_comp, AnalyticEtale.map_homMk, AnalyticEtale.map_homMk,
            IsPullback.lift_snd, CategoryTheory.Functor.map_id] })
    (fun {U V} a => by
      apply (AnalyticEtale.toAdic Y).map_injective
      refine ((AnalyticEtale.toAdic Y).map_comp ((AnalyticEtale.baseChange e.inv hY).map a)
        _).trans ?_
      refine Eq.trans ?_ ((AnalyticEtale.toAdic Y).map_comp _ ((postComp e).map a)).symm
      exact AnalyticEtale.baseChange_proj e.inv hY a)

private theorem proMap_hom_bijective_of_const {C E : Type 1} [Category.{0} C] [Category.{0} E]
    {F : C ⥤ E} (hF : F.FullyFaithful) (A : C) (Y : Pro C) :
    Function.Bijective (fun f : (constPro C).obj A ⟶ Y => (Pro.map F).map f) := by
  let G : C ⥤ Pro E := F ⋙ constPro E
  let qObj (a : CostructuredArrow yoneda (Pro.stages Y)) : Y ⟶ (constPro C).obj a.left.unop :=
    (Ind.inclusion.fullyFaithful.preimage
      (Ind.yonedaCompInclusion.hom.app a.left ≫ a.hom)).op
  have hq_inc (a : CostructuredArrow yoneda (Pro.stages Y)) :
      (Ind.inclusion Cᵒᵖ).map (qObj a).unop = Ind.yonedaCompInclusion.hom.app a.left ≫ a.hom :=
    Ind.inclusion.fullyFaithful.map_preimage _
  have hq_π (a : CostructuredArrow yoneda (Pro.stages Y)) :
      (Pro.map F).map (qObj a) ≫ (Pro.extendConst G).hom.app a.left.unop =
        limit.π (Pro.diagram G Y) (op a) := by
    let aId : CostructuredArrow yoneda (Pro.stages ((constPro C).obj a.left.unop)) :=
      CostructuredArrow.mk (Ind.yonedaCompInclusion.inv.app a.left)
    refine (Pro.extend_map_π G (qObj a) (op aId)).trans ?_
    let p : (yoneda.obj a.left ⟶ Pro.stages Y) →
        (limit (Pro.diagram G Y) ⟶ G.obj a.left.unop) := fun t =>
      limit.π (Pro.diagram G Y) (op (CostructuredArrow.mk t))
    exact congrArg p
      (a₁ := Ind.yonedaCompInclusion.inv.app a.left ≫ (Ind.inclusion Cᵒᵖ).map (qObj a).unop)
      (a₂ := a.hom) (by erw [hq_inc, Iso.inv_hom_id_app_assoc])
  have hformula (f : (constPro C).obj A ⟶ Y) (a : CostructuredArrow yoneda (Pro.stages Y)) :
      (Pro.map F).map f ≫ limit.π (Pro.diagram G Y) (op a) =
        (Pro.extendConst G).hom.app A ≫
          (constPro E).map (F.map ((constProFullyFaithful C).preimage (f ≫ qObj a))) := by
    have h1 : (Pro.map F).map f ≫ limit.π (Pro.diagram G Y) (op a) =
        (Pro.map F).map (f ≫ qObj a) ≫ (Pro.extendConst G).hom.app a.left.unop := by
      rw [← hq_π a]
      erw [← Category.assoc, ← (Pro.map F).map_comp]
      rfl
    let u := (constProFullyFaithful C).preimage (f ≫ qObj a)
    have hpre : f ≫ qObj a = (constPro C).map u := ((constProFullyFaithful C).map_preimage _).symm
    exact h1.trans
      ((congrArg (fun m => (Pro.map F).map m ≫ (Pro.extendConst G).hom.app a.left.unop) hpre).trans
        ((Pro.extendConst G).hom.naturality u))
  constructor
  · intro f₁ f₂ hEq
    have hqeq (a : CostructuredArrow yoneda (Pro.stages Y)) :
        a.hom ≫ (Ind.inclusion Cᵒᵖ).map f₁.unop = a.hom ≫ (Ind.inclusion Cᵒᵖ).map f₂.unop := by
      have h1 := congrArg (fun u => u ≫ limit.π (Pro.diagram G Y) (op a)) hEq
      dsimp only at h1
      erw [hformula f₁ a, hformula f₂ a] at h1
      have h2 := (cancel_epi ((Pro.extendConst G).hom.app A)).mp h1
      have h3 := (constProFullyFaithful E).map_injective h2
      have h4 := hF.map_injective h3
      have h5 : f₁ ≫ qObj a = f₂ ≫ qObj a := by
        rw [← (constProFullyFaithful C).map_preimage (f₁ ≫ qObj a),
          ← (constProFullyFaithful C).map_preimage (f₂ ≫ qObj a), h4]
      have h6 := congrArg (fun m : (constPro C).obj A ⟶ (constPro C).obj a.left.unop =>
        (Ind.inclusion Cᵒᵖ).map m.unop) h5
      erw [unop_comp, Functor.map_comp, Functor.map_comp, hq_inc, Category.assoc,
        Category.assoc] at h6
      exact (cancel_epi (Ind.yonedaCompInclusion.hom.app a.left)).mp h6
    apply Quiver.Hom.unop_inj
    apply Ind.inclusion.fullyFaithful.map_injective
    apply NatTrans.ext
    funext B
    apply ConcreteCategory.hom_ext
    intro x
    let a : CostructuredArrow yoneda (Pro.stages Y) :=
      CostructuredArrow.mk (yonedaEquiv.symm x)
    have h := congrArg (fun τ => (τ.app B) (𝟙 B.unop)) (hqeq a)
    change ((Ind.inclusion Cᵒᵖ).map f₁.unop).app B ((yonedaEquiv.symm x).app B (𝟙 B.unop)) =
      ((Ind.inclusion Cᵒᵖ).map f₂.unop).app B ((yonedaEquiv.symm x).app B (𝟙 B.unop)) at h
    have hyx : (yonedaEquiv.symm x).app B (𝟙 B.unop) = x := by
      have h1 : (yonedaEquiv.symm x).app B (𝟙 B.unop) = yonedaEquiv (yonedaEquiv.symm x) := rfl
      rw [h1, Equiv.apply_symm_apply]
    rwa [hyx] at h
  · intro g
    let ψ (a : CostructuredArrow yoneda (Pro.stages Y)) : A ⟶ a.left.unop :=
      hF.preimage ((constProFullyFaithful E).preimage
        ((Pro.extendConst G).inv.app A ≫ g ≫ limit.π (Pro.diagram G Y) (op a)))
    have hψ_spec (a : CostructuredArrow yoneda (Pro.stages Y)) :
        (Pro.extendConst G).hom.app A ≫ (constPro E).map (F.map (ψ a)) =
          g ≫ limit.π (Pro.diagram G Y) (op a) := by
      dsimp only [ψ]
      rw [hF.map_preimage, (constProFullyFaithful E).map_preimage]
      exact Iso.hom_inv_id_app_assoc (Pro.extendConst G) A _
    have hψ_nat {a b : CostructuredArrow yoneda (Pro.stages Y)} (t : a ⟶ b) :
        ψ b ≫ t.left.unop = ψ a := by
      apply hF.map_injective
      apply (constProFullyFaithful E).map_injective
      apply (cancel_epi ((Pro.extendConst G).hom.app A)).mp
      rw [F.map_comp, (constPro E).map_comp, ← Category.assoc, hψ_spec b, hψ_spec a]
      erw [Category.assoc]
      exact congrArg (g ≫ ·) (limit.w (Pro.diagram G Y) t.op)
    let η : Pro.stages Y ⟶ yoneda.obj (op A) :=
      { app := fun B => TypeCat.ofHom (fun x => (ψ (CostructuredArrow.mk (yonedaEquiv.symm x))).op)
        naturality := fun {B B'} k => by
          apply ConcreteCategory.hom_ext
          intro x
          change (ψ (CostructuredArrow.mk (yonedaEquiv.symm ((Pro.stages Y).map k x)))).op =
            k.unop ≫ (ψ (CostructuredArrow.mk (yonedaEquiv.symm x))).op
          let a : CostructuredArrow yoneda (Pro.stages Y) :=
            CostructuredArrow.mk (yonedaEquiv.symm ((Pro.stages Y).map k x))
          let b : CostructuredArrow yoneda (Pro.stages Y) :=
            CostructuredArrow.mk (yonedaEquiv.symm x)
          let t : a ⟶ b := CostructuredArrow.homMk k.unop (by
            apply yonedaEquiv.injective
            change ((yonedaEquiv.symm x).app B') (𝟙 B'.unop ≫ k.unop) =
              yonedaEquiv (yonedaEquiv.symm ((Pro.stages Y).map k x))
            rw [Category.id_comp, Equiv.apply_symm_apply]
            have hnat := congrArg (fun φ => φ (𝟙 B.unop)) ((yonedaEquiv.symm x).naturality k)
            have hyx : (yonedaEquiv.symm x).app B (𝟙 B.unop) = x := by
              have h1 : (yonedaEquiv.symm x).app B (𝟙 B.unop) = yonedaEquiv (yonedaEquiv.symm x) := rfl
              rw [h1, Equiv.apply_symm_apply]
            change ((yonedaEquiv.symm x).app B') (k.unop ≫ 𝟙 B.unop) =
              ((Pro.stages Y).map k) ((yonedaEquiv.symm x).app B (𝟙 B.unop)) at hnat
            rw [hyx, Category.comp_id] at hnat
            exact hnat)
          exact congrArg Quiver.Hom.op (hψ_nat t).symm }
    let f : (constPro C).obj A ⟶ Y :=
      (Ind.inclusion.fullyFaithful.preimage (η ≫ Ind.yonedaCompInclusion.inv.app (op A))).op
    have hf_inc : (Ind.inclusion Cᵒᵖ).map f.unop = η ≫ Ind.yonedaCompInclusion.inv.app (op A) :=
      Ind.inclusion.fullyFaithful.map_preimage _
    refine ⟨f, ?_⟩
    apply limit.hom_ext
    intro aop
    obtain ⟨a⟩ := aop
    dsimp only
    erw [hformula f a, ← hψ_spec a]
    congr 3
    apply (constProFullyFaithful C).map_injective
    rw [(constProFullyFaithful C).map_preimage]
    apply Quiver.Hom.unop_inj
    apply Ind.inclusion.fullyFaithful.map_injective
    erw [unop_comp, Functor.map_comp, hq_inc, hf_inc, Category.assoc]
    have hηa : a.hom ≫ η = yoneda.map (ψ a).op := by
      apply yonedaEquiv.injective
      change η.app (op a.left) (yonedaEquiv a.hom) = 𝟙 a.left ≫ (ψ a).op
      rw [Category.id_comp]
      cases a with
      | mk left right hom =>
        cases right
        change (ψ (CostructuredArrow.mk (yonedaEquiv.symm (yonedaEquiv hom)))).op =
          (ψ (CostructuredArrow.mk hom)).op
        rw [Equiv.symm_apply_apply]
    erw [← Category.assoc a.hom, hηa]
    have hnat := congrArg (· ≫ Ind.yonedaCompInclusion.inv.app (op A))
      (Ind.yonedaCompInclusion.hom.naturality (ψ a).op).symm
    rw [Category.assoc ((Ind.yoneda ⋙ Ind.inclusion Cᵒᵖ).map (ψ a).op),
      Iso.hom_inv_id_app, Category.comp_id] at hnat
    exact hnat

/-- Paper: Complete I.3.5.3.2 c5, p. 104. Every pro-étale covering sieve on the formal generic
fibre of `pointModel c` contains every morphism out of the terminal constant pro-object. The
statement is transported from the ground affinoid (`ground_point_sieve`) along the base change
by `pointRigidIso c`, which is fully faithful on maps out of constant pro-objects. -/
theorem pointModel_proEtale_sieve {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) :
    let hP := rigid_analytic (pointModel c)
    letI := AnalyticEtale.finiteLimits hP
    let SP := ProEtale.analyticData (pointModel c).rigid hP
    ∀ (U : (ProEtale.objects SP).FullSubcategory) (R : Sieve U),
      R ∈ ProEtaleSite SP U →
      ∀ u : (ProEtale.ν SP).obj (⊤_ AnalyticEtale (pointModel c).rigid) ⟶ U, R u := by
  dsimp only
  let hP := rigid_analytic (pointModel c)
  let hG := ground_isLocallyNoetherianAnalytic c.C
  let := AnalyticEtale.finiteLimits hP
  let := AnalyticEtale.finiteLimits hG
  let SP := ProEtale.analyticData (pointModel c).rigid hP
  let SG := ProEtale.analyticData (Analytification.ground c.C).space hG
  let e := pointRigidIso c
  let m := e.inv
  let F := proChange m hP hG
  let topP := (ProEtale.ν SP).obj (⊤_ AnalyticEtale (pointModel c).rigid)
  let topG := (ProEtale.ν SG).obj (AnalyticEtale.base hG)
  have htG : IsTerminal topG :=
    IsTerminal.isTerminalObj (ProEtale.ν SG) _ (AnalyticEtale.baseIsTerminal hG)
  have htFP : IsTerminal (F.obj topP) := by
    have hpost : IsTerminal ((postComp e).obj (⊤_ AnalyticEtale (pointModel c).rigid)) :=
      IsTerminal.ofUniqueHom
        (fun W => AnalyticEtale.homMk
          ((AnalyticEtale.toAdic (pointModel c).rigid).map
            (terminal.from ((postComp e.symm).obj W)))
          (by
            have hw := AnalyticEtale.w (terminal.from ((postComp e.symm).obj W))
            change (AnalyticEtale.toAdic (pointModel c).rigid).map
              (terminal.from ((postComp e.symm).obj W)) ≫
              (⊤_ AnalyticEtale (pointModel c).rigid).π = W.π ≫ e.inv at hw
            change (AnalyticEtale.toAdic (pointModel c).rigid).map
              (terminal.from ((postComp e.symm).obj W)) ≫
              ((⊤_ AnalyticEtale (pointModel c).rigid).π ≫ e.hom) = W.π
            rw [← Category.assoc, hw]
            erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]))
        (fun W f => by
          apply (AnalyticEtale.toAdic (Analytification.ground c.C).space).map_injective
          let f' : (postComp e.symm).obj W ⟶ ⊤_ AnalyticEtale (pointModel c).rigid :=
            AnalyticEtale.homMk ((AnalyticEtale.toAdic (Analytification.ground c.C).space).map f) (by
              have hw : (AnalyticEtale.toAdic (Analytification.ground c.C).space).map f ≫
                  ((⊤_ AnalyticEtale (pointModel c).rigid).π ≫ e.hom) = W.π :=
                AnalyticEtale.w f
              change (AnalyticEtale.toAdic (Analytification.ground c.C).space).map f ≫
                (⊤_ AnalyticEtale (pointModel c).rigid).π = W.π ≫ e.inv
              erw [← hw, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id])
          have h1 : f' = terminal.from ((postComp e.symm).obj W) := terminal.hom_ext _ _
          have h2 := congrArg (AnalyticEtale.toAdic (pointModel c).rigid).map h1
          exact h2)
    have hbase : IsTerminal ((AnalyticEtale.baseChange m hG).obj
        (⊤_ AnalyticEtale (pointModel c).rigid)) :=
      hpost.ofIso ((baseChangeIsoPostComp e hG).app (⊤_ AnalyticEtale (pointModel c).rigid)).symm
    exact (IsTerminal.isTerminalObj (ProEtale.ν SG) _ hbase).ofIso
      ((νChange m hP hG).app (⊤_ AnalyticEtale (pointModel c).rigid)).symm
  let ι : topG ≅ F.obj topP :=
    { hom := htFP.from topG
      inv := htG.from (F.obj topP)
      hom_inv_id := htG.hom_ext _ _
      inv_hom_id := htFP.hom_ext _ _ }
  let hBaseFF : (AnalyticEtale.baseChange m hG).FullyFaithful :=
    (postCompFullyFaithful e).ofIso (baseChangeIsoPostComp e hG).symm
  intro U R hR u
  have hR' : Sieve.functorPushforward F R ∈ ProEtaleSite SG (F.obj U) :=
    (proChange_coverPreserving m hP hG).cover_preserve hR
  have hmem := ground_point_sieve c (F.obj U) (Sieve.functorPushforward F R) hR' (ι.hom ≫ F.map u)
  obtain ⟨W, f, g, hfR, hgf⟩ := hmem
  have hbijW := proMap_hom_bijective_of_const hBaseFF (⊤_ AnalyticEtale (pointModel c).rigid) W.obj
  have hbijU := proMap_hom_bijective_of_const hBaseFF (⊤_ AnalyticEtale (pointModel c).rigid) U.obj
  let g' : (Pro.map (AnalyticEtale.baseChange m hG)).obj
      ((constPro (AnalyticEtale (pointModel c).rigid)).obj (⊤_ AnalyticEtale (pointModel c).rigid)) ⟶
      (Pro.map (AnalyticEtale.baseChange m hG)).obj W.obj := (ι.inv ≫ g).hom
  obtain ⟨h, hh⟩ := hbijW.2 g'
  let h' : topP ⟶ W := ObjectProperty.homMk h
  have hEq : F.map (h' ≫ f) = F.map u := by
    erw [F.map_comp]
    apply ObjectProperty.hom_ext
    change (Pro.map (AnalyticEtale.baseChange m hG)).map h ≫ (F.map f).hom = (F.map u).hom
    have hh' : (Pro.map (AnalyticEtale.baseChange m hG)).map h = g' := hh
    rw [hh']
    change ((ι.inv ≫ g) ≫ F.map f).hom = (F.map u).hom
    have key : ι.inv ≫ g ≫ F.map f = F.map u := by
      have h0 := congrArg (ι.inv ≫ ·) hgf
      erw [Iso.inv_hom_id_assoc] at h0
      exact h0.symm
    exact congrArg (fun k => k.hom) ((Category.assoc ι.inv g (F.map f)).trans key)
  have hcomp : h' ≫ f = u := by
    apply ObjectProperty.hom_ext
    exact hbijU.1 (congrArg (fun k => k.hom) hEq)
  rw [← hcomp]
  exact R.downward_closed hfR h'

end PointModelSieve

section PointModelWitt

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]

private theorem exists_p_root_O (x : 𝒪[c.C]) : ∃ y : 𝒪[c.C], y ^ l.val = x := by
  have hp_pos : 0 < l.val := l.property.pos
  let f : Polynomial c.C := Polynomial.X ^ l.val - Polynomial.C x.val
  have hdeg : f.degree ≠ 0 := by
    have h1 : f.degree = (l.val : WithBot ℕ) := by
      have : f = Polynomial.X ^ l.val + Polynomial.C (-x.val) := by
        simp only [f, sub_eq_add_neg, map_neg]
      rw [this, Polynomial.degree_X_pow_add_C hp_pos]
    rw [h1]
    exact_mod_cast hp_pos.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f hdeg
  have hrpow : r ^ l.val = x.val := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hr
    exact hr
  have hmem : r ∈ 𝒪[c.C] := by
    rw [Valuation.mem_integer_iff]
    by_contra hgt
    push Not at hgt
    have hpow : (1 : NNReal) < (Valued.v r : NNReal) ^ l.val := one_lt_pow₀ hgt hp_pos.ne'
    rw [← map_pow, hrpow] at hpow
    exact not_lt_of_ge ((Valuation.mem_integer_iff _ x.val).mp x.property) hpow
  exact ⟨⟨r, hmem⟩, Subtype.ext hrpow⟩

private def pRootSeq (a : 𝒪[c.C]) : ℕ → 𝒪[c.C]
  | 0 => a
  | k + 1 => (exists_p_root_O c (pRootSeq a k)).choose

private theorem pRootSeq_succ (a : 𝒪[c.C]) (k : ℕ) :
    (pRootSeq c a (k + 1)) ^ l.val = pRootSeq c a k :=
  (exists_p_root_O c (pRootSeq c a k)).choose_spec

private theorem preTilt_coeff_surjective (n : ℕ) :
    Function.Surjective (PreTilt.coeff (O := 𝒪[c.C]) (p := l.val) n) := by
  intro x
  let mk : 𝒪[c.C] →+* ModP 𝒪[c.C] l.val := Ideal.Quotient.mk (Ideal.span {(l.val : 𝒪[c.C])})
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  let seq : ℕ → ModP 𝒪[c.C] l.val := fun k =>
    if n ≤ k then mk (pRootSeq c a (k - n))
    else mk (a ^ (l.val ^ (n - k)))
  have hcompat : ∀ k : ℕ, seq (k + 1) ^ l.val = seq k := by
    intro k
    dsimp only [seq]
    split_ifs with h2 h1 h1
    · rw [← map_pow]
      have hsub : k + 1 - n = (k - n) + 1 := by omega
      rw [hsub, pRootSeq_succ]
    · rw [← map_pow]
      have hsub0 : k + 1 - n = 0 := by omega
      have hsub1 : n - k = 1 := by omega
      rw [hsub0, hsub1, pow_one]
      rfl
    · omega
    · rw [← map_pow, ← pow_mul]
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ]
  refine ⟨⟨seq, hcompat⟩, ?_⟩
  change seq n = mk a
  dsimp only [seq]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, pRootSeq]

private def pointModelIntegralEquiv :
    let hP := rigid_analytic (pointModel c)
    letI := AnalyticEtale.finiteLimits hP
    let SP := ProEtale.analyticData (pointModel c).rigid hP
    𝒪[c.C] ≃+* (integralPresheaf SP (analyticPlus (pointModel c).rigid)).obj
      (op ((ProEtale.ν SP).obj (⊤_ AnalyticEtale (pointModel c).rigid))) := by
  let hP := rigid_analytic (pointModel c)
  letI := AnalyticEtale.finiteLimits hP
  let P := (pointModel c).rigid
  let SP := ProEtale.analyticData P hP
  let V := ⊤_ (AnalyticEtale P)
  let topP := (ProEtale.ν SP).obj V
  have hV_iso : V ≅ AnalyticEtale.base hP :=
    terminalIsTerminal.uniqueUpToIso (AnalyticEtale.baseIsTerminal hP)
  have hV_π : (AnalyticEtale.toAdic P).map hV_iso.hom = V.π := by
    have hw := AnalyticEtale.w hV_iso.hom
    change (AnalyticEtale.toAdic P).map hV_iso.hom ≫ 𝟙 P = V.π at hw
    erw [Category.comp_id] at hw
    exact hw
  haveI : IsIso V.π := by
    rw [← hV_π]
    exact Functor.map_isIso (AnalyticEtale.toAdic P) hV_iso.hom
  let iso1 : adicPlus.obj (op (Analytification.ground c.C).space) ≅ adicPlus.obj (op P) :=
    adicPlus.mapIso (pointModelRigidIso c).op
  let iso2 : adicPlus.obj (op P) ≅ (analyticPlus P).obj (op V) :=
    adicPlus.mapIso (asIso V.π).op
  let iso3 : (analyticPlus P).obj (op V) ≅ (integralPresheaf SP (analyticPlus P)).obj (op topP) :=
    ((Pro.extendConst (analyticPlus P).rightOp).app V).unop
  exact (groundPlusEquiv c).trans ((iso1.trans (iso2.trans iso3)).commRingCatIsoToRingEquiv)

private theorem pointModelIntegralEquiv_eq_integralBase :
    let hP := rigid_analytic (pointModel c)
    letI := AnalyticEtale.finiteLimits hP
    let SP := ProEtale.analyticData (pointModel c).rigid hP
    (pointModelIntegralEquiv c).toRingHom =
      ((integralBase SP (analyticPlus (pointModel c).rigid) c
          (analyticScalars c (Specialization.scalars (pointModel c)) hP)).app
        (op ((ProEtale.ν SP).obj (⊤_ AnalyticEtale (pointModel c).rigid)))).hom := by
  let hP := rigid_analytic (pointModel c)
  let := AnalyticEtale.finiteLimits hP
  let P := (pointModel c).rigid
  let SP := ProEtale.analyticData P hP
  let V := ⊤_ (AnalyticEtale P)
  let topP := (ProEtale.ν SP).obj V
  apply RingHom.ext
  intro r
  have hbase := integralBase_app SP (analyticPlus P) c
    (analyticScalars c (Specialization.scalars (pointModel c)) hP) (op topP)
  have hterm : (IsTerminal.isTerminalObj (ProEtale.ν SP) _
      (terminalIsTerminal (C := AnalyticEtale P))).from topP = 𝟙 topP :=
    (IsTerminal.isTerminalObj (ProEtale.ν SP) _ terminalIsTerminal).hom_ext _ _
  have hr : ((integralBase SP (analyticPlus P) c
      (analyticScalars c (Specialization.scalars (pointModel c)) hP)).app (op topP)).hom r =
      ((Pro.atConstant (analyticPlus P).rightOp V).unop).hom
        ((adicPlus.map V.π.op).hom (Specialization.scalars (pointModel c) r)) := by
    erw [hbase, hterm, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  rw [hr, ← pointModelRigidIso_scalars c, RingHom.comp_apply, ← groundPlusEquiv_apply c]
  rfl

private def pointModelModPEquiv :
    let hP := rigid_analytic (pointModel c)
    letI := AnalyticEtale.finiteLimits hP
    let SP := ProEtale.analyticData (pointModel c).rigid hP
    ModP 𝒪[c.C] l.val ≃+*
      ModP ((integralPresheaf SP (analyticPlus (pointModel c).rigid)).obj
        (op ((ProEtale.ν SP).obj (⊤_ AnalyticEtale (pointModel c).rigid)))) l.val :=
  letI := AnalyticEtale.finiteLimits (rigid_analytic (pointModel c))
  let e := pointModelIntegralEquiv c
  { toFun := ModP.map l.val e.toRingHom
    invFun := ModP.map l.val e.symm.toRingHom
    left_inv := fun x => by
      rw [← RingHom.comp_apply, ← ModP.map_comp]
      have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
        RingHom.ext fun a => e.symm_apply_apply a
      rw [h, ModP.map_id, RingHom.id_apply]
    right_inv := fun x => by
      rw [← RingHom.comp_apply, ← ModP.map_comp]
      have h : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
        RingHom.ext fun a => e.apply_symm_apply a
      rw [h, ModP.map_id, RingHom.id_apply]
    map_mul' := fun a b => map_mul (ModP.map l.val e.toRingHom) a b
    map_add' := fun a b => map_add (ModP.map l.val e.toRingHom) a b }

private def pointModelTiltEquiv :
    let hP := rigid_analytic (pointModel c)
    letI := AnalyticEtale.finiteLimits hP
    let SP := ProEtale.analyticData (pointModel c).rigid hP
    PreTilt 𝒪[c.C] l.val ≃+* (analyticTilted hP l.val).obj.obj
      (op ((ProEtale.ν SP).obj (⊤_ AnalyticEtale (pointModel c).rigid))) :=
  let hP := rigid_analytic (pointModel c)
  letI := AnalyticEtale.finiteLimits hP
  let P := (pointModel c).rigid
  let SP := ProEtale.analyticData P hP
  let Qop := op ((ProEtale.ν SP).obj (⊤_ AnalyticEtale P))
  let tMap : PreTilt 𝒪[c.C] l.val →+* (analyticTilted hP l.val).obj.obj Qop :=
    ((tiltBase SP (analyticPlus P) c
      (analyticScalars c (Specialization.scalars (pointModel c)) hP)).app Qop).hom.comp
      ULift.ringEquiv.symm.toRingHom
  RingEquiv.ofBijective tMap (by
    have hpoint := pointModel_proEtale_sieve c
    let P_mod : (ProEtale.objects SP).FullSubcategoryᵒᵖ ⥤ CommRingCat.{1} :=
      (integralPresheaf SP (analyticPlus P) ⋙ reduction l.val) ⋙ liftRing
    have hIsoSheaf : IsIso ((toSheafify (ProEtaleSite SP) P_mod).app Qop) :=
      isIso_toSheafify_app_of_point (ProEtaleSite SP)
        ((ProEtale.ν SP).obj (⊤_ AnalyticEtale P)) hpoint P_mod
    have hring := pointModelIntegralEquiv_eq_integralBase c
    let eMod := pointModelModPEquiv c
    let Φ : ModP 𝒪[c.C] l.val ≃+*
        ((onSections SP (analyticPlus P)).obj (reduction l.val)).obj.obj Qop :=
      eMod.trans (ULift.ringEquiv.symm.trans
        (@asIso _ _ _ _ ((toSheafify (ProEtaleSite SP) P_mod).app Qop)
          hIsoSheaf).commRingCatIsoToRingEquiv)
    have hΦ_eq : ∀ u : ModP 𝒪[c.C] l.val, Φ u =
        ((toSheafify (ProEtaleSite SP) P_mod).app Qop).hom
          (ULift.up (ModP.map l.val ((integralBase SP (analyticPlus P) c
            (analyticScalars c (Specialization.scalars (pointModel c)) hP)).app Qop).hom u)) := by
      intro u
      change ((toSheafify (ProEtaleSite SP) P_mod).app Qop).hom
        (ULift.up (ModP.map l.val (pointModelIntegralEquiv c).toRingHom u)) = _
      rw [hring]
    have hproj (n : ℕ) (z : PreTilt 𝒪[c.C] l.val) :
        ((limit.π (tiltTower SP (analyticPlus P) l.val) (op n)).hom.app Qop).hom (tMap z) =
          Φ (PreTilt.coeff n z) := by
      rw [hΦ_eq]
      exact tiltBase_proj SP (analyticPlus P) c
        (analyticScalars c (Specialization.scalars (pointModel c)) hP) Qop z n
    have hfrob : ∀ u : ModP 𝒪[c.C] l.val,
        (((onSections SP (analyticPlus P)).map (specialFrob l.val)).hom.app Qop).hom (Φ u) =
          Φ (u ^ l.val) := by
      intro u
      obtain ⟨z, hz⟩ := preTilt_coeff_surjective c 1 u
      have hw := limit.w (tiltTower SP (analyticPlus P) l.val) (homOfLE (Nat.le_succ 0)).op
      have happ := congrArg (fun f : (analyticTilted hP l.val) ⟶ _ =>
        (f.hom.app Qop).hom (tMap z)) hw
      change (((onSections SP (analyticPlus P)).map (specialFrob l.val)).hom.app Qop).hom
          (((limit.π (tiltTower SP (analyticPlus P) l.val) (op 1)).hom.app Qop).hom (tMap z)) =
        ((limit.π (tiltTower SP (analyticPlus P) l.val) (op 0)).hom.app Qop).hom (tMap z) at happ
      rw [hproj 1 z, hproj 0 z, ← PreTilt.coeff_pow_p z 0, hz] at happ
      exact happ
    constructor
    · intro z₁ z₂ hz
      apply PreTilt.ext
      intro n
      apply Φ.injective
      rw [← hproj n z₁, ← hproj n z₂]
      exact congrArg _ hz
    · intro y
      let seq : ℕ → ModP 𝒪[c.C] l.val := fun n =>
        Φ.symm (((limit.π (tiltTower SP (analyticPlus P) l.val) (op n)).hom.app Qop).hom y)
      have hcompat : ∀ n : ℕ, seq (n + 1) ^ l.val = seq n := by
        intro n
        apply Φ.injective
        rw [← hfrob (seq (n + 1))]
        dsimp only [seq]
        erw [Φ.apply_symm_apply, Φ.apply_symm_apply]
        have hw := limit.w (tiltTower SP (analyticPlus P) l.val) (homOfLE (Nat.le_succ n)).op
        have hstep : (tiltTower SP (analyticPlus P) l.val).map (homOfLE (Nat.le_succ n)).op =
            (onSections SP (analyticPlus P)).map (specialFrob l.val) :=
          Functor.ofOpSequence_map_homOfLE_succ _ n
        rw [hstep] at hw
        exact congrArg (fun f : (analyticTilted hP l.val) ⟶ _ => (f.hom.app Qop).hom y) hw
      refine ⟨⟨seq, hcompat⟩, ?_⟩
      apply Concrete.isLimit_ext _ (isLimitOfPreserves
        (sheafToPresheaf (ProEtaleSite SP) CommRingCat.{1} ⋙ (evaluation _ _).obj Qop)
        (limit.isLimit (tiltTower SP (analyticPlus P) l.val)))
      rintro ⟨n⟩
      change ((limit.π (tiltTower SP (analyticPlus P) l.val) (op n)).hom.app Qop).hom
          (tMap ⟨seq, hcompat⟩) =
        ((limit.π (tiltTower SP (analyticPlus P) l.val) (op n)).hom.app Qop).hom y
      exact (hproj n ⟨seq, hcompat⟩).trans (Φ.apply_symm_apply _))

/-- Paper: Complete I.3.5.3.2 c5, p. 104. Global-section Witt ring isomorphism on `pointModel c`:
`Ainf c ≃+* WSh_{pointModel c}(⊤)`. -/
def pointModelWittEquiv :
    let hP := rigid_analytic (pointModel c)
    letI := AnalyticEtale.finiteLimits hP
    let SP := ProEtale.analyticData (pointModel c).rigid hP
    Ainf c ≃+* (analyticWitt hP l.val).obj.obj
      (op ((ProEtale.ν SP).obj (⊤_ AnalyticEtale (pointModel c).rigid))) :=
  let hP := rigid_analytic (pointModel c)
  letI := AnalyticEtale.finiteLimits hP
  let P := (pointModel c).rigid
  let SP := ProEtale.analyticData P hP
  let Qop := op ((ProEtale.ν SP).obj (⊤_ AnalyticEtale P))
  let eTilt := pointModelTiltEquiv c
  RingEquiv.ofBijective
    (((wittBase SP (analyticPlus P) c
      (analyticScalars c (Specialization.scalars (pointModel c)) hP)).app Qop).hom.comp
      ULift.ringEquiv.symm.toRingHom)
    (by
      have heq : (((wittBase SP (analyticPlus P) c
            (analyticScalars c (Specialization.scalars (pointModel c)) hP)).app Qop).hom.comp
            ULift.ringEquiv.symm.toRingHom : Ainf c →+* _) =
          WittVector.map eTilt.toRingHom := by
        apply RingHom.ext
        intro w
        apply WittVector.ext
        intro i
        exact wittBase_coeff SP (analyticPlus P) c
          (analyticScalars c (Specialization.scalars (pointModel c)) hP) Qop w i
      rw [heq]
      exact ⟨WittVector.map_injective _ eTilt.injective,
        WittVector.map_surjective _ eTilt.surjective⟩)

/-- `pointModelWittEquiv c` evaluates via `wittBase` at the terminal pro-étale object. -/
theorem pointModelWittEquiv_apply (w : Ainf c) :
    let hP := rigid_analytic (pointModel c)
    letI := AnalyticEtale.finiteLimits hP
    let SP := ProEtale.analyticData (pointModel c).rigid hP
    pointModelWittEquiv c w =
      ((wittBase SP (analyticPlus (pointModel c).rigid) c
          (analyticScalars c (Specialization.scalars (pointModel c)) hP)).app
        (op ((ProEtale.ν SP).obj (⊤_ AnalyticEtale (pointModel c).rigid)))).hom
        (ULift.up w) := by
  rfl

end PointModelWitt

section SectionWittEval

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)

variable [PeriodPair c] {Y : Scheme.{0}} {a : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
  (D : ModelCover a)

/-- The terminal pro-étale object pulled back along any morphism into a rigid generic fibre. -/
private def pulledTop {X : AdicSpace.{0}} (m : (pointModel c).rigid ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) :
    letI := AnalyticEtale.finiteLimits hX
    letI := AnalyticEtale.finiteLimits (rigid_analytic (pointModel c))
    IsTerminal ((proChange m hX (rigid_analytic (pointModel c))).obj
      ((ProEtale.ν (ProEtale.analyticData X hX)).obj (⊤_ AnalyticEtale X))) :=
  letI := AnalyticEtale.finiteLimits hX
  let hP := rigid_analytic (pointModel c)
  letI := AnalyticEtale.finiteLimits hP
  haveI := AnalyticEtale.baseChange_preservesFiniteLimits m hX hP
  (IsTerminal.isTerminalObj (ProEtale.ν (ProEtale.analyticData (pointModel c).rigid hP)) _
    (IsTerminal.isTerminalObj (AnalyticEtale.baseChange m hP) _ terminalIsTerminal)).ofIso
    ((νChange m hX hP).app (⊤_ AnalyticEtale X)).symm

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The evaluation of global sections of the analytic Witt
sheaf of a model `D` of `Y` over `𝒪[C]` at a section `x : Spec 𝒪[C] ⟶ Y`: pull back along the
formal map `(pointModel c).rigid ⟶ D.rigid` of `x` (`wittChange`), restrict to the terminal object
of the point, and read the value in `A_inf` by `pointModelWittEquiv`. -/
def sectionWittEval (x : Spec (CommRingCat.of 𝒪[c.C]) ⟶ Y)
    (hx : x ≫ a = 𝟙 (Spec (CommRingCat.of 𝒪[c.C]))) :
    letI := AnalyticEtale.finiteLimits (rigid_analytic D)
    (analyticWitt (rigid_analytic D) l.val).obj.obj
      (op ((ProEtale.ν (ProEtale.analyticData D.rigid (rigid_analytic D))).obj
        (⊤_ AnalyticEtale D.rigid))) →+* Ainf c :=
  let hD := rigid_analytic D
  let hP := rigid_analytic (pointModel c)
  letI := AnalyticEtale.finiteLimits hD
  letI := AnalyticEtale.finiteLimits hP
  let m := formalMap (pointModel c) D x hx
  let topD := (ProEtale.ν (ProEtale.analyticData D.rigid hD)).obj (⊤_ AnalyticEtale D.rigid)
  let topP := (ProEtale.ν (ProEtale.analyticData (pointModel c).rigid hP)).obj
    (⊤_ AnalyticEtale (pointModel c).rigid)
  (pointModelWittEquiv c).symm.toRingHom.comp
    (((analyticWitt hP l.val).obj.map ((pulledTop c m hD).from topP).op).hom.comp
      ((wittChange m hD hP l.val).hom.app (op topD)).hom)

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The section evaluation is a retraction of the structural
`A_inf`-algebra map `formalWittBase`: it sends the image of `w : A_inf` back to `w`. -/
theorem sectionWittEval_wittBase (x : Spec (CommRingCat.of 𝒪[c.C]) ⟶ Y)
    (hx : x ≫ a = 𝟙 (Spec (CommRingCat.of 𝒪[c.C]))) (w : Ainf c) :
    letI := AnalyticEtale.finiteLimits (rigid_analytic D)
    sectionWittEval c D x hx (((formalWittBase c D).app
      (op ((ProEtale.ν (ProEtale.analyticData D.rigid (rigid_analytic D))).obj
        (⊤_ AnalyticEtale D.rigid)))).hom (ULift.up w)) = w := by
  let hD := rigid_analytic D
  let hP := rigid_analytic (pointModel c)
  let := AnalyticEtale.finiteLimits hD
  let := AnalyticEtale.finiteLimits hP
  let m := formalMap (pointModel c) D x hx
  let SP := ProEtale.analyticData (pointModel c).rigid hP
  let topD := (ProEtale.ν (ProEtale.analyticData D.rigid hD)).obj (⊤_ AnalyticEtale D.rigid)
  let topP := (ProEtale.ν SP).obj (⊤_ AnalyticEtale (pointModel c).rigid)
  have h1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (PullbackClosure.wittChange_base c (pointModel c) D x hx) (op topD))
    (ULift.up w)
  have h2 := ConcreteCategory.congr_hom
    ((formalWittBase c (pointModel c)).naturality ((pulledTop c m hD).from topP).op) (ULift.up w)
  change (pointModelWittEquiv c).symm
      (((analyticWitt hP l.val).obj.map ((pulledTop c m hD).from topP).op).hom
        (((wittChange m hD hP l.val).hom.app (op topD)).hom
          (((formalWittBase c D).app (op topD)).hom (ULift.up w)))) = w
  erw [h1, ← h2]
  apply (pointModelWittEquiv c).injective
  rw [RingEquiv.apply_symm_apply, pointModelWittEquiv_apply]
  rfl

/-- Paper: Complete I.3.5.3.2 c5, p. 104. A global Witt section `z` with `z * z = -1` evaluates at
any section of the model to a square root `I` of `-1` in `A_inf`, and every product `z * s`
evaluates to `I` times the value of `s`. -/
theorem sectionWittEval_ratio (x : Spec (CommRingCat.of 𝒪[c.C]) ⟶ Y)
    (hx : x ≫ a = 𝟙 (Spec (CommRingCat.of 𝒪[c.C])))
    (z s : letI := AnalyticEtale.finiteLimits (rigid_analytic D)
      (analyticWitt (rigid_analytic D) l.val).obj.obj
        (op ((ProEtale.ν (ProEtale.analyticData D.rigid (rigid_analytic D))).obj
          (⊤_ AnalyticEtale D.rigid))))
    (hz : z * z = -1) :
    sectionWittEval c D x hx z * sectionWittEval c D x hx z = -1 ∧
      sectionWittEval c D x hx (z * s) =
        sectionWittEval c D x hx z * sectionWittEval c D x hx s := by
  refine ⟨?_, map_mul _ _ _⟩
  rw [← map_mul, hz, map_neg, map_one]

end SectionWittEval

section GaussianSplitWitt

open EtaleComparison AOmega.InvertMu

local notation "O₃" => 𝒪[ℂ_[3]]
local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

local instance leftPointWittGaussPrime : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

variable (d : PeriodData 2 three)


/-- Paper: Complete I.3.5.3.2 c5, p. 104. At each split point `z ↦ r` (`r² = -1`) of the integral
model of the Gaussian scheme over `𝒪[ℂ₃]`, the split-point Witt evaluation
`sectionWittEval (cyclo d) (model d gaussian.hom gs) (splitPoint d r hr)` is a retraction of the
`A_inf`-structure, and it sends every global Witt section `z` with `z * z = -1` to a square root
`I` of `-1` in `A_inf` with `eval (z * s) = I * eval s` for all `s`; in particular
`eval z = I * eval 1`. -/
theorem splitWittEval_gaussian [PeriodPair (cyclo d)] (r : O₃) (hr : r ^ 2 + 1 = 0) :
    letI := AnalyticEtale.finiteLimits (rigid_analytic (model d gaussian.hom gs))
    (∀ w : Ainf (cyclo d), sectionWittEval (cyclo d) (model d gaussian.hom gs)
      (splitPoint d r hr) (splitPoint_over d r hr)
        (((formalWittBase (cyclo d) (model d gaussian.hom gs)).app
          (op ((ProEtale.ν (ProEtale.analyticData (model d gaussian.hom gs).rigid
            (rigid_analytic (model d gaussian.hom gs)))).obj
              (⊤_ AnalyticEtale (model d gaussian.hom gs).rigid)))).hom (ULift.up w)) = w) ∧
    ∀ z : (analyticWitt (rigid_analytic (model d gaussian.hom gs)) (three).val).obj.obj
        (op ((ProEtale.ν (ProEtale.analyticData (model d gaussian.hom gs).rigid
          (rigid_analytic (model d gaussian.hom gs)))).obj
            (⊤_ AnalyticEtale (model d gaussian.hom gs).rigid))), z * z = -1 →
      ∃ I : Ainf (cyclo d), I * I = -1 ∧
        ∀ s : (analyticWitt (rigid_analytic (model d gaussian.hom gs)) (three).val).obj.obj
          (op ((ProEtale.ν (ProEtale.analyticData (model d gaussian.hom gs).rigid
            (rigid_analytic (model d gaussian.hom gs)))).obj
              (⊤_ AnalyticEtale (model d gaussian.hom gs).rigid))),
        sectionWittEval (cyclo d) (model d gaussian.hom gs) (splitPoint d r hr)
            (splitPoint_over d r hr) (z * s) =
          I * sectionWittEval (cyclo d) (model d gaussian.hom gs) (splitPoint d r hr)
            (splitPoint_over d r hr) s :=
  ⟨sectionWittEval_wittBase (cyclo d) _ _ _, fun z hz => ⟨_,
    (sectionWittEval_ratio (cyclo d) _ _ _ z 1 hz).1,
    fun s => (sectionWittEval_ratio (cyclo d) _ _ _ z s hz).2⟩⟩

end GaussianSplitWitt

section DescentOfEquiv

open EtaleComparison
open Masullo.ADI.Scholze (bettiCoh)
open AOmega.InvertMu

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0
local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

local instance leftPointWittPrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

variable (d : PeriodData 2 three)

local instance leftPointWittW : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local notation "M₃" => T₃ ⧸ Ideal.span {(3 : T₃)}
local instance leftPointWittPeriod : Algebra L₂ T₃ := d.toTp.toAlgebra

/-- Paper: Complete I.3.5.3.2 c5, p. 104; SGA 4 XVI Thm. 4.1, Sch1 Thm. 9.3, BMS Thm. 5.7. The
Gaussian descent obstruction for any single `T₃`-linear comparison
`φ : T₃ ⊗[L₂] Q₀ ≃ formalH⁰` in place of a natural family `LocalizedQ d`. If the two canonical
mod-`3` split-point evaluations send `φ (1 ⊗ z)` to a square root of `-1` times `φ (1 ⊗ 1)`, then
there is no `L₂`-linear descent `a : Q₀ ≃ V₀` through the Betti leg. -/
theorem no_gaussian_descent_of_left_mod3_ratios_of_equiv (e : Embeddings three)
    (φ : (T₃ ⊗[L₂] Q₀) ≃ₗ[T₃] formalH d gaussian.hom gs gp 0)
    (hq₁ : ∃ I₁ : M₃, I₁ * I₁ = -1 ∧
      pointSplitEvalPlus d e (φ (1 ⊗ₜ gaussianZ)) =
        I₁ * pointSplitEvalPlus d e (φ (1 ⊗ₜ gaussianQOne)))
    (hq₂ : ∃ I₂ : M₃, I₂ * I₂ = -1 ∧
      pointSplitEvalMinus d e (φ (1 ⊗ₜ gaussianZ)) =
        I₂ * pointSplitEvalMinus d e (φ (1 ⊗ₜ gaussianQOne))) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀,
      gaussianImage d (unconditionalRealization d) e (a x) = φ (1 ⊗ₜ x) :=
  no_gaussian_descent_of_left_mod3_ratios_map d e (fun x ↦ φ (1 ⊗ₜ x)) hq₁ hq₂

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Thm. 17.2, SGA 4 XVI Thm. 4.1, Sch1 Thm. 9.3,
BMS Thm. 5.7. The Gaussian descent obstruction for the unconditional objectwise comparison
`properQToFormalObjectwise` at the Gaussian scheme in degree `0`. It needs no natural family
`LocalizedQ d`. -/
theorem no_gaussian_descent_of_left_mod3_ratios_objectwise (e : Embeddings three)
    (hq₁ : ∃ I₁ : M₃, I₁ * I₁ = -1 ∧
      pointSplitEvalPlus d e (properQToFormalObjectwise d gaussian.hom gs gp 0 (1 ⊗ₜ gaussianZ)) =
        I₁ * pointSplitEvalPlus d e
          (properQToFormalObjectwise d gaussian.hom gs gp 0 (1 ⊗ₜ gaussianQOne)))
    (hq₂ : ∃ I₂ : M₃, I₂ * I₂ = -1 ∧
      pointSplitEvalMinus d e (properQToFormalObjectwise d gaussian.hom gs gp 0 (1 ⊗ₜ gaussianZ)) =
        I₂ * pointSplitEvalMinus d e
          (properQToFormalObjectwise d gaussian.hom gs gp 0 (1 ⊗ₜ gaussianQOne))) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀,
      gaussianImage d (unconditionalRealization d) e (a x) =
        properQToFormalObjectwise d gaussian.hom gs gp 0 (1 ⊗ₜ x) :=
  no_gaussian_descent_of_left_mod3_ratios_of_equiv d e
    (properQToFormalObjectwise d gaussian.hom gs gp 0) hq₁ hq₂

end DescentOfEquiv

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
