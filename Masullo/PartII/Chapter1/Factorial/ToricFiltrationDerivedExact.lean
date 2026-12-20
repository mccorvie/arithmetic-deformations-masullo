module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedFibre
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import Masullo.PartII.Chapter1.Factorial.ToricFiltrationDerivedExact_Imports

/-! Complete, Part II, Chapter 1. Theorem II.1.4.2.1 (p. 148), `2:thm:fac-toric`.

The derived-to-ordinary scalar-extension comparison computes the underlying complex of
each derived reduction. The degree-zero comparisons retain the polynomial-algebra structure,
the inclusion of each factorial ideal, and the ring structure of its quotient.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.Toric

open CategoryTheory CochainComplex.DerivedExtensionScalars
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] (G : Prism A) (r : ℕ+)

local notation "A₀" => A ⧸ G.I
-- Lift the variable labels to the universe of the coefficients for the existing fibre comparison.
local notation "Vars" => ULift (Fin r.val)
local notation "P" => MvPolynomial Vars A
local notation "P₀" => MvPolynomial Vars A₀

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The zero-section presentation of (II.1.4.2.1). -/
@[expose] def zeroSection : Presentation G A₀ (ULift.{u} (Fin r.val)) where
  finite := inferInstance
  gen := fun _ => 0
  adjoin := Subsingleton.elim _ _
  smooth := inferInstance

local notation "U" => zeroSection G r
local notation "D" => Crystalline.DividedPowerEnvelope.object (Presentation.pdEnvelope U)
local notation "Jfac" => Masullo.System.level (Presentation.pdLevels U)

section

private theorem sw332_47_ker_constantCoeff (B : Type u) [CommRing B] (σ : Type u) :
    RingHom.ker (MvPolynomial.constantCoeff (σ := σ) (R := B)) = MvPolynomial.idealOfVars σ B := by
  classical
  rw [MvPolynomial.idealOfVars, ← Set.image_univ, MvPolynomial.span_X_image_eq_ker_aeval_ite_mem]
  simp only [Set.compl_univ, Set.mem_empty_iff_false, ite_false]
  apply SetLike.ext
  intro p
  simp only [RingHom.mem_ker, MvPolynomial.aeval_zero']
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    exact MvPolynomial.C_injective σ B (h.trans (map_zero _).symm)

end

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The presenting ideal is the sum of the extended
base ideal and the variable ideal. -/
theorem zeroSection_K : (U).K = G.I.map (algebraMap A P) ⊔ MvPolynomial.idealOfVars Vars A := by
  let c : P →+* A := MvPolynomial.constantCoeff
  have hmap : (G.I.map (algebraMap A P)).map c = G.I := by
    rw [Ideal.map_map, show c.comp (algebraMap A P) = RingHom.id A from
      RingHom.ext fun a => MvPolynomial.constantCoeff_C Vars a, Ideal.map_id]
  change RingHom.ker (MvPolynomial.eval₂Hom (Ideal.Quotient.mk G.I) (fun _ : Vars => 0)) = _
  rw [MvPolynomial.eval₂Hom_zero', ← RingHom.comap_ker, Ideal.mk_ker]
  change G.I.comap c = _
  rw [← sw332_47_ker_constantCoeff A Vars, RingHom.ker_eq_comap_bot]
  calc
    G.I.comap c = ((G.I.map (algebraMap A P)).map c).comap c := congrArg (Ideal.comap c) hmap.symm
    _ = _ := Ideal.comap_map_of_surjective c (fun a => ⟨MvPolynomial.C a,
      MvPolynomial.constantCoeff_C Vars a⟩) (G.I.map (algebraMap A P))

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The special-fibre presenting ideal is the variable
ideal, so the ordinary envelope of this presentation is the divided power polynomial algebra. -/
theorem zeroSection_baseKernel : (U).baseKernel = MvPolynomial.idealOfVars Vars A₀ := by
  change RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id A₀) (fun _ : Vars => 0)) = _
  rw [MvPolynomial.eval₂Hom_zero', RingHom.id_comp, sw332_47_ker_constantCoeff]

variable {G} (N : Normalized G)

local notation "L" => Localization (Algebra.algebraMapSubmonoid P N.denoms)
local notation "F" => adams N Vars Choice.primePower (Presentation.K U)

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The ideal `F≥n` is the intersection of `F`
with the extension of the nth power of the variable ideal to `S⁻¹P`. -/
def variableOrder (n : ℕ) : Ideal F :=
  ((MvPolynomial.idealOfVars Vars A ^ n).map (algebraMap P L)).comap
    (Subalgebra.val F).toRingHom

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. Membership in `F≥n` is tested in `S⁻¹P`. -/
theorem variableOrder_def (n : ℕ) : variableOrder r N n =
    ((MvPolynomial.idealOfVars Vars A ^ n).map (algebraMap P L)).comap
      (Subalgebra.val F).toRingHom := by rfl

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The level `Filₙ` uses the scalar factorial
ideal from every order, multiplied by `F≥n`. -/
def variableLevel (n : ℕ) : Ideal F :=
  (factorialIdeal G n).map (algebraMap A F) * variableOrder r N n

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The defining product for the variable level. -/
theorem variableLevel_def (n : ℕ) : variableLevel r N n =
    (factorialIdeal G n).map (algebraMap A F) * variableOrder r N n := by rfl

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The variable levels decrease with the index. -/
theorem variableLevel_antitone : Antitone (variableLevel r N) := by
  intro m n h
  apply mul_le_mul'
  · exact Ideal.map_mono (G.factorialIdeal_antitone h)
  · exact Ideal.comap_mono (Ideal.map_mono (Ideal.pow_le_pow_right h))

local notation "Fil" => variableLevel r N

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The inclusion used for scalar extension is
the inclusion of the variable level, viewed as an `A`-linear map. -/
def levelInclusion (n : ℕ) : Fil n →ₗ[A] F := ((Fil n).subtype).restrictScalars A

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The level inclusion takes the underlying fraction. -/
theorem levelInclusion_apply (n : ℕ) (x : Fil n) : levelInclusion r N n x = (x : F) := by rfl

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The reduction map on the uncompleted zero-section
Adams algebra is the polynomial-compatible reduction of Lemma II.1.3.3.1. -/
def reduction : (U).Reduction N .primePower := Classical.choice ((U).exists_reduction N .primePower)

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The reduction is taken from the canonical
reduction of the presentation. -/
theorem reduction_def : reduction r N = Classical.choice ((U).exists_reduction N .primePower) :=
  by rfl

local notation "ρ" => reduction r N
local notation "reduceTensor" => Presentation.Reduction.tensorEquiv N Choice.primePower ρ
local notation "comparison" M =>
  NatTrans.app (TotalDerivedExtensionScalars.comparison
    (totalDerivedExtensionScalars (Ideal.Quotient.mk G.I)))
    (Functor.obj (CochainComplex.singleFunctor (ModuleCat A) 0) (ModuleCat.of A M))

section

private theorem tfd338_comparison_of_small {B C : Type u} [CommRing B] [CommRing C]
    (f : B →+* C) (K : CochainComplex (ModuleCat.{u} B) ℤ)
    (h : IsIso ((totalDerivedExtensionScalars.{u,u,0} f).comparison.app K)) :
    IsIso ((totalDerivedExtensionScalars.{u,u,u} f).comparison.app K) := by
  let W := HomologicalComplex.quasiIso (ModuleCat.{u} B) (ComplexShape.up ℤ)
  let S := totalDerivedExtensionScalars.{u,u,0} f
  let T := totalDerivedExtensionScalars.{u,u,u} f
  let e := S.functor.leftDerivedLift S.comparison W T.functor T.comparison
  have : IsIso e := (Functor.isLeftDerivedFunctor_iff_isIso_leftDerivedLift
    S.functor S.comparison W T.functor T.comparison).mp T.isLeftDerived
  have he : e.app (DerivedCategory.Q.obj K) ≫ S.comparison.app K = T.comparison.app K :=
    Functor.leftDerived_fac_app S.functor S.comparison W T.functor T.comparison K
  exact he ▸ IsIso.comp_isIso' (NatIso.isIso_app_of_isIso e (DerivedCategory.Q.obj K)) h

end

/-- Paper: Complete Theorem II.1.4.2.1, p. 148 (clause 1). The uncompleted `F` has derived
reduction in degree zero, and its ordinary comparison with `D` respects the `A₀[T]`-algebra
structures. The scalar extension of `ρ` fixes the underlying map of the isomorphism. -/
theorem derived_envelope :
    IsIso (comparison F) ∧
      (letI : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
       letI : Algebra P₀ D := (U).pdEnvelope.algebraMap.toRingHom.toAlgebra
       letI : Algebra P₀ (A₀ ⊗[A] F) :=
         (MvPolynomial.eval₂Hom (algebraMap A₀ (A₀ ⊗[A] F)) fun i : Vars =>
           (1 : A₀) ⊗ₜ[A] (algebraMap P F (MvPolynomial.X i))).toAlgebra
       ∃! e : (A₀ ⊗[A] F) ≃ₐ[P₀] D, ∀ z, e z = reduceTensor z) := by
  refine ⟨tfd338_comparison_of_small _ _
    (Presentation.reductionComparison_isIso («U» := U) N Choice.primePower), ?_⟩
  let _ : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
  let _ : Algebra P₀ D := (U).pdEnvelope.algebraMap.toRingHom.toAlgebra
  let _ : Algebra P₀ (A₀ ⊗[A] F) :=
    (MvPolynomial.eval₂Hom (algebraMap A₀ (A₀ ⊗[A] F)) fun i : Vars =>
      (1 : A₀) ⊗ₜ[A] (algebraMap P F (MvPolynomial.X i))).toAlgebra
  have h : (reduceTensor).toRingEquiv.toRingHom.comp (algebraMap P₀ (A₀ ⊗[A] F)) =
      algebraMap P₀ D := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change reduceTensor (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C a)) =
        (U).pdEnvelope.algebraMap.toRingHom (MvPolynomial.C a)
      rw [MvPolynomial.eval₂Hom_C, (reduceTensor).commutes]
      exact (RingHom.congr_fun (U).pdEnvelope.algebraMap_comp a).symm
    · intro i
      change reduceTensor (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X i)) =
        (U).pdEnvelope.algebraMap.toRingHom (MvPolynomial.X i)
      rw [MvPolynomial.eval₂Hom_X']
      exact (Presentation.Reduction.tensorEquiv_one_tmul N Choice.primePower (ρ) _).trans
        (((ρ).base (MvPolynomial.X i)).trans (congrArg _ (MvPolynomial.map_X _ _)))
  let e : (A₀ ⊗[A] F) ≃ₐ[P₀] D :=
    AlgEquiv.ofCommutes (reduceTensor).toRingEquiv (RingHom.congr_fun h)
  exact ⟨e, fun _ => rfl, fun e' he' => AlgEquiv.ext he'⟩

section

open scoped Pointwise

private theorem tfd338_variableOrder_le_order (n : ℕ) :
    variableOrder r N n ≤ (U).order N Choice.primePower n := by
  rw [variableOrder_def, Presentation.order, Presentation.eta, ← RingHom.comap_ker]
  apply Ideal.comap_mono
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  have hK : MvPolynomial.idealOfVars Vars A ≤ (U).K := by
    rw [zeroSection_K]
    exact le_sup_right
  have hxK : x ∈ (U).K ^ n := Ideal.pow_right_mono hK n hx
  rw [Ideal.mem_comap, RingHom.mem_ker, (U).tau_algebraMap, Presentation.polyJet,
    RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hxK, map_zero]

private theorem tfd338_level_map_le (n : ℕ) : (Fil n).map (ρ).hom ≤ Jfac n := by
  have hlevel : Fil n ≤ (U).weighted N Choice.primePower n := by
    rw [variableLevel_def, Presentation.weighted_eq]
    exact Ideal.mul_mono_right (tfd338_variableOrder_le_order r N n)
  have hscalar : (ρ).hom (algebraMap A F (N.b n)) = (n.factorial : D) := by
    rw [Presentation.Reduction.hom_algebraMap, N.mk_b]
    exact map_natCast (U).pdEnvelope.structureMap.toRingHom _
  have h := (Ideal.map_mono (f := (ρ).hom) hlevel).trans
    ((ρ).weighted_map_le N Choice.primePower n)
  rw [hscalar] at h
  rw [(U).pdLevels_level]
  exact h.trans ((Submodule.ideal_span_singleton_smul _ _).le)

private theorem tfd338_one_tmul_surjective {M : Type u} [AddCommGroup M] [Module A M] :
    Function.Surjective (fun m : M => (1 : A₀) ⊗ₜ[A] m) := by
  intro z
  let e := TensorProduct.quotTensorEquivQuotSMul M G.I
  obtain ⟨m, hm⟩ := Submodule.mkQ_surjective _ (e z)
  exact ⟨m, e.injective ((TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul G.I m).trans hm)⟩

end

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The reduction of the inclusion of `Filₙ`
lands in the factorial divided power ideal. -/
theorem levelComparison_mem (n : ℕ) (z : A₀ ⊗[A] Fil n) :
    letI : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
    reduceTensor ((levelInclusion r N n).baseChange A₀ z) ∈ Jfac n := by
  let _ : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
  obtain ⟨x, rfl⟩ := tfd338_one_tmul_surjective (G := G) z
  rw [LinearMap.baseChange_tmul, Presentation.Reduction.tensorEquiv_one_tmul, levelInclusion_apply]
  exact tfd338_level_map_le r N n (Ideal.mem_map_of_mem _ x.property)

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The canonical level map is the base change of
the inclusion followed by reduction, with its codomain restricted to `n! J^[n]`. -/
def levelComparison (n : ℕ) :
    letI : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
    (A₀ ⊗[A] Fil n) →ₗ[A₀] Jfac n :=
  letI : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
  ((reduceTensor).toLinearMap.comp ((levelInclusion r N n).baseChange A₀)).codRestrict
    ((Jfac n).restrictScalars A₀) (levelComparison_mem r N n)

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The level map followed by inclusion into `D`
is the reduction of the inclusion into `F`. -/
theorem levelComparison_apply (n : ℕ) (z : A₀ ⊗[A] Fil n) :
    letI : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
    (levelComparison r N n z : D) =
      reduceTensor ((levelInclusion r N n).baseChange A₀ z) := by rfl

section

open scoped Pointwise

include N in
private theorem tfd342_comparison_of_regular (M : Type u) [AddCommGroup M] [Module A M]
    (hM : ∀ h : A, IsLeftRegular h → G.I = Ideal.span {h} → IsSMulRegular M h) :
    IsIso (comparison M) := by
  let K := (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A M)
  apply tfd338_comparison_of_small (Ideal.Quotient.mk G.I) K
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · let q := Ideal.Quotient.mk G.I
    let W := totalDerivedExtensionScalars.{u,u,0} q
    have hq : q.Flat := RingHom.Flat.of_bijective
      ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.mk_ker.trans hI),
        Ideal.Quotient.mk_surjective⟩
    let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hq
    let : (ModuleCat.extendScalars.{u,u,u} q).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj q).isLeftAdjoint
    let : (ModuleCat.extendScalars.{u,u,u} q).Additive :=
      (ModuleCat.extendRestrictScalarsAdj q).left_adjoint_additive
    have : (ModuleCat.extendScalars.{u,u,u} q).PreservesHomology :=
      Functor.preservesHomologyOfExact _
    have hinv : (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)).IsInvertedBy
        (extensionOfScalarsComplexGeneral.{u,0,u} q) := by
      intro X Y f hf
      have : QuasiIso f := hf
      exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
        (HomologicalComplex.quasiIso_map_of_preservesHomology f (ModuleCat.extendScalars q))
    have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts W.functor W.comparison hinv
    exact NatIso.isIso_app_of_isIso _ _
  · refine Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular G.I h hI
      (isLeftRegular_iff_isRegular.mp hh) K fun i => ?_
    by_cases hi : i = 0
    · subst i
      let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of A M)
      exact (e.toLinearEquiv.isSMulRegular_congr h).mpr (hM h hh hI)
    · have := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of A M) i hi)
      exact fun _ _ _ => Subsingleton.elim _ _

private theorem tfd342_fraction_regular {h : A} (hh : IsLeftRegular h) :
    IsSMulRegular F h := by
  have hL := Module.Flat.isSMulRegular_of_isRegular (M := L)
    (isLeftRegular_iff_isRegular.mp hh)
  intro x y hxy
  exact Subtype.ext (hL (congrArg Subtype.val hxy))

private theorem tfd342_order_saturated (n : ℕ) {h : A} (hh : IsLeftRegular h) {x : F}
    (hx : algebraMap A F h * x ∈ variableOrder r N n) :
    x ∈ variableOrder r N n := by
  let S := Algebra.algebraMapSubmonoid P N.denoms
  let J := MvPolynomial.idealOfVars Vars A ^ n
  have hx' : algebraMap P L (MvPolynomial.C h) * (x : L) ∈ J.map (algebraMap P L) := hx
  rw [variableOrder_def]
  change (x : L) ∈ J.map (algebraMap P L)
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.mk'_surjective S (x : L)
  rw [← hs, IsLocalization.mul_mk'_eq_mk'_of_mul] at hx'
  rw [← hs, IsLocalization.mk'_mem_map_algebraMap_iff S L]
  obtain ⟨d, hd, hdx⟩ := (IsLocalization.mk'_mem_map_algebraMap_iff S L J _ _).mp hx'
  refine ⟨d, hd, (MvPolynomial.mem_pow_idealOfVars_iff' n _).mpr ?_⟩
  intro α hα
  have hz := (MvPolynomial.mem_pow_idealOfVars_iff' n _).mp hdx α hα
  rw [mul_left_comm, MvPolynomial.coeff_C_mul] at hz
  exact hh (hz.trans (mul_zero h).symm)

private theorem tfd342_ker_span {h : A} (hI : G.I = Ideal.span {h}) :
    RingHom.ker (ρ).hom = Ideal.span {algebraMap A F h} := by
  rw [(ρ).ker, congrArg (Ideal.map (algebraMap A F)) hI, Ideal.map_span,
    Set.image_singleton]

private theorem tfd342_level_saturated (n : ℕ) {h : A} (hh : IsLeftRegular h)
    (hI : G.I = Ideal.span {h}) {x : F} (hx : algebraMap A F h * x ∈ Fil n) :
    x ∈ Fil n := by
  let b := algebraMap A F (N.b n)
  have hFil : Fil n = Ideal.span {b} * variableOrder r N n := by
    rw [variableLevel_def, N.factorialIdeal_eq, Ideal.map_span, Set.image_singleton]
  rw [hFil, Ideal.mem_span_singleton_mul] at hx ⊢
  obtain ⟨y, hy, he⟩ := hx
  have hzero := congrArg (ρ).hom he
  have hb : (ρ).hom b = (n.factorial : D) := by
    rw [Presentation.Reduction.hom_algebraMap, N.mk_b]
    exact map_natCast (U).pdEnvelope.structureMap.toRingHom _
  have hhzero : (ρ).hom (algebraMap A F h) = 0 :=
    RingHom.mem_ker.mp (tfd342_ker_span r N hI ▸ Ideal.subset_span (Set.mem_singleton _))
  rw [map_mul, map_mul, hb, hhzero, zero_mul] at hzero
  have hflat : Module.Flat ℤ D := (PrimeReduction.presentation_flat U N).1
  have hfac : IsSMulRegular D (n.factorial : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero (by exact_mod_cast n.factorial_ne_zero))
  have hy0 : (ρ).hom y = 0 := hfac (by
    simpa only [zsmul_eq_mul, Int.cast_natCast, mul_zero] using hzero)
  have hyker := RingHom.mem_ker.mpr hy0
  rw [tfd342_ker_span r N hI, Ideal.mem_span_singleton] at hyker
  obtain ⟨z, hz⟩ := hyker
  have hz' : algebraMap A F h * z = y := hz.symm
  refine ⟨z, tfd342_order_saturated r N n hh (hz'.symm ▸ hy), ?_⟩
  apply tfd342_fraction_regular r N hh
  simp only [Algebra.smul_def]
  rw [mul_left_comm, hz', he]

private theorem tfd342_regular_quotient {B : Type u} [CommRing B] [Algebra A B]
    (H : Ideal B) (h : A)
    (hsat : ∀ x : B, algebraMap A B h * x ∈ H → x ∈ H) :
    IsSMulRegular (B ⧸ H) h := by
  intro q q' hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q'
  let π : B →+* B ⧸ H := Ideal.Quotient.mk H
  have hs (a : B) : π (algebraMap A B h * a) = h • π a := by
    rw [map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply A B (B ⧸ H)]
    rfl
  have hsub : π (algebraMap A B h * (x - y)) = 0 := by
    rw [hs, map_sub, smul_sub, sub_eq_zero]
    exact hq
  have hmem := hsat (x - y) (Ideal.Quotient.eq_zero_iff_mem.mp hsub)
  exact sub_eq_zero.mp ((map_sub π x y).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hmem))

end

section

open DividedPowers
variable {C : Type*} [CommRing C] {I : Ideal C}

-- Test ideal membership after clearing a denominator prime to each prime.
private theorem tfd_mem_of_local (H : Ideal C) (x : C)
    (h : ∀ p : Nat.Primes, ∃ k : ℕ, ¬p.val ∣ k ∧ (k : C) * x ∈ H) : x ∈ H := by
  let J : Ideal ℤ := (H.restrictScalars ℤ).comap (LinearMap.toSpanSingleton ℤ C x)
  let a := Submodule.IsPrincipal.generator J
  have he := Ideal.span_singleton_generator J
  by_contra hn
  have hu : ¬ IsUnit a := fun ha => hn (by
    have h1 : (1 : ℤ) ∈ J := J.eq_top_of_isUnit_mem
      (Submodule.IsPrincipal.generator_mem J) ha ▸ Submodule.mem_top
    change (1 : ℤ) • x ∈ H at h1
    rwa [one_smul] at h1)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
    (fun h => hu (Int.isUnit_iff_natAbs_eq.mpr h))
  obtain ⟨k, hk, hx⟩ := h ⟨p, hp⟩
  have hJ : (k : ℤ) ∈ J := by
    change (k : ℤ) • x ∈ H
    simpa only [zsmul_eq_mul, Int.cast_natCast] using hx
  exact hk (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd.mpr hd).trans
    (Ideal.mem_span_singleton.mp (he.symm ▸ hJ))))

-- The prime-to-p coefficients in the divided power identities preserve the
-- degree bound. Q records the elements for which we can take the next division.
private theorem tfd_local_dpow (γ : DividedPowers I) (p : Nat.Primes)
    (J : ℕ → Ideal C) (h0 : J 0 = ⊤) (hmul : ∀ i j, J i * J j ≤ J (i+j))
    (Q : ℕ → C → Prop) (hQ : ∀ m x, Q m x → x ∈ J m)
    (hstep : ∀ m x, Q m x → x ∈ I →
      Q (m * p.val) (((p.val-1).factorial : C) * γ.dpow p.val x))
    (n m : ℕ) (x : C) (hx : Q m x) (hi : x ∈ I) :
    ∃ k : ℕ, ¬p.val ∣ k ∧ (k : C) * γ.dpow n x ∈ J (m * n) := by
  induction n using Nat.strong_induction_on generalizing m x with
  | ind n ih =>
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · rw [Nat.mul_zero, h0]
      exact ⟨1, p.property.not_dvd_one, Submodule.mem_top⟩
    by_cases hd : p.val ∣ n
    · obtain ⟨a, ha⟩ := hd
      have hlt : a < n := by nlinarith [p.property.one_lt]
      let c := (p.val-1).factorial
      have hc : ¬ p.val ∣ c := by
        rw [Nat.Prime.dvd_factorial p.property]
        have := p.property.pos
        omega
      have hb : ¬ p.val ∣ c ^ a * Nat.uniformBell a p.val :=
        fun h => (p.property.dvd_mul.mp h).elim
          (fun h => hc (p.property.dvd_of_dvd_pow h)) (uniformBell_not_dvd p.property)
      obtain ⟨k, hk, h⟩ := ih a hlt _ _ (hstep m x hx hi)
        (I.mul_mem_left _ (γ.dpow_mem p.property.ne_zero hi))
      refine ⟨k * (c ^ a * Nat.uniformBell a p.val),
        fun h => (p.property.dvd_mul.mp h).elim hk hb, ?_⟩
      rw [γ.dpow_mul (γ.dpow_mem p.property.ne_zero hi), γ.dpow_comp p.property.ne_zero hi] at h
      simpa only [ha, c, Nat.mul_comm a p.val, Nat.cast_mul, Nat.cast_pow, mul_assoc] using h
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      obtain ⟨k, hk, h⟩ := ih a (Nat.lt_succ_self a) m x hx hi
      refine ⟨k * (a+1), fun h => (p.property.dvd_mul.mp h).elim hk hd, ?_⟩
      have he := γ.mul_dpow (m := 1) (n := a) hi
      rw [γ.dpow_one hi, add_comm 1 a, Nat.choose_one_right] at he
      rw [Nat.cast_mul, mul_assoc, ← he, mul_left_comm, Nat.mul_succ, add_comm (m * a)]
      exact hmul _ _ (Ideal.mul_mem_mul (hQ m x hx) h)

-- Carry a lift of φ(x)/p along with x. Testing all specializations killing I
-- allows precomposition with φ without descending δ to the special fibre.
private theorem tfd_filtered_divisions [HasUniqueDiv C] (γ : DividedPowers I)
    {B W : Type*} [CommRing B] [CommRing W] (p : Nat.Primes)
    (e : B →+* W) (H : Ideal W) (φ : B →+* B) (δ : B → B)
    (hδ : ∀ x, φ x = x ^ p.val + p.val * δ x)
    (hdeg : ∀ m x, e x ∈ H ^ m → e (δ x) ∈ H ^ (m * p.val))
    (T : Set (B →+* C)) (ht : ∀ t ∈ T, t.comp φ ∈ T) (q : B →+* C) (hq : q ∈ T)
    (J : ℕ → Ideal C) (h0 : J 0 = ⊤) (hmul : ∀ i j, J i * J j ≤ J (i+j))
    (hJ : ∀ m x, e x ∈ H ^ m → q x ∈ J m)
    (x b : B) (hx : e x ∈ H) (hb : e b ∈ H ^ p.val)
    (hφ : ∀ t ∈ T, t (φ x) = p.val * t b) (hi : q x ∈ I) (n : ℕ) :
    ∃ k : ℕ, ¬p.val ∣ k ∧ (k : C) * γ.dpow n (q x) ∈ J n := by
  let Q := fun (m : ℕ) (z : C) => ∃ y d : B, q y = z ∧ e y ∈ H ^ m ∧
    e d ∈ H ^ (m * p.val) ∧ ∀ t ∈ T, t (φ y) = p.val * t d
  have hQ : ∀ m z, Q m z → z ∈ J m := by
    rintro m _ ⟨y, _, rfl, hy, _⟩
    exact hJ m y hy
  have hinit : Q 1 (q x) := ⟨x, b, rfl, by rwa [pow_one], by rwa [one_mul], hφ⟩
  suffices ∃ k : ℕ, ¬p.val ∣ k ∧ (k : C) * γ.dpow n (q x) ∈ J (1 * n) by
    rwa [one_mul] at this
  refine tfd_local_dpow γ p J h0 hmul Q hQ ?_ n 1 _ hinit hi
  rintro m _ ⟨y, d, rfl, hy, hd, he⟩ hI
  let v := d - δ y
  have hv (t) (h : t ∈ T) : (p.val : C) * t v = t y ^ p.val := by
    have h' := he t h
    rw [hδ, map_add, map_pow, map_mul, map_natCast] at h'
    rw [map_sub, mul_sub, ← h', add_sub_cancel_right]
  refine ⟨v, (p.val : B) ^ (p.val-2) * d ^ p.val, ?_, ?_, ?_, ?_⟩
  · apply nsmul_right_injective p.property.ne_zero
    simp only [nsmul_eq_mul, hv q hq]
    rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_factorial_pred p.property.ne_zero,
      γ.factorial_mul_dpow_eq_pow hI]
  · rw [map_sub]
    exact (H ^ (m * p.val)).sub_mem hd (hdeg m y hy)
  · rw [map_mul, map_pow, map_pow, pow_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hd _)
  · intro t h
    apply nsmul_right_injective p.property.ne_zero
    simp only [nsmul_eq_mul, map_mul, map_pow, map_natCast]
    have h' : (p.val : C) * t (φ v) = t (φ y) ^ p.val := hv _ (ht t h)
    rw [h', he t h, mul_pow, ← mul_assoc, ← mul_assoc, ← pow_two, ← pow_add]
    rw [Nat.add_sub_of_le p.property.two_le]

end

section

open Crystalline DividedPowers

-- The PD ideal of the envelope over the zero PD base is generated, as an
-- ordinary ideal, by the positive divided powers of the equations.
private theorem tfd_envelope_ideal {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {B : Type u} [CommRing B] {i : K →+* B} {M : Ideal B} {hle : K.ideal.map i ≤ M}
    (E : DividedPowerEnvelope K i M hle) {S : Set E.object}
    (hS : M.map E.algebraMap.toRingHom = Ideal.span S) :
    E.object.ideal = Ideal.span {y | ∃ (n : ℕ) (_ : n ≠ 0) (x : E.object) (_ : x ∈ S),
      y = E.object.dividedPowers.dpow n x} := by
  classical
  have hs : S ⊆ E.object.ideal := Ideal.span_le.mp (hS ▸ E.algebraMap.ideal_comp)
  let H := SubDPIdeal.span E.object.dividedPowers S
  have he := SubDPIdeal.span_carrier_eq_dpow_span E.object.dividedPowers hs
  rw [← he]
  have hH : IsSubDPIdeal E.object.dividedPowers H.carrier := ⟨H.isSubideal, H.dpow_mem⟩
  let T := DividedPowerRing.of E.object H.carrier (hH.dividedPowers E.object.dividedPowers)
  have hM : M.map E.algebraMap.toRingHom ≤ H.carrier := by
    rw [hS, Ideal.span_le]
    intro x hx
    rw [show H.carrier = _ from he]
    exact Ideal.subset_span ⟨1, one_ne_zero, x, hx, (E.object.dividedPowers.dpow_one (hs hx)).symm⟩
  obtain ⟨v, hv⟩ := PrimeReduction.pd_lift_bot hK E T E.algebraMap.toRingHom hM
  let incl : DPMorphism T.dividedPowers E.object.dividedPowers := .mk' (hH.isDPMorphism _)
  have hid : incl.comp v = DPMorphism.id _ := by
    apply envelopeHom_ext E _ _ _ _ hv
    apply DPMorphism.ext
    funext x
    change v.toRingHom (E.structureMap.toRingHom x) = E.structureMap.toRingHom x
    rw [← E.algebraMap_comp]
    exact RingHom.congr_fun hv (i x)
  refine le_antisymm (fun x hx => ?_) H.isSubideal
  have hx' := v.ideal_comp (Ideal.mem_map_of_mem v.toRingHom hx)
  have h : v.toRingHom x = x := RingHom.congr_fun (congrArg DPMorphism.toRingHom hid) x
  exact h ▸ hx'

private theorem tfd_filtration_le {C : Type*} [CommRing C] {I : Ideal C}
    (γ : DividedPowers I) {S : Set C} (hs : S ⊆ I)
    (he : I = Ideal.span {y | ∃ (n : ℕ) (_ : n ≠ 0) (x : C) (_ : x ∈ S), y = γ.dpow n x})
    (J : ℕ → Ideal C) (h0 : J 0 = ⊤) (hmul : ∀ i j, J i * J j ≤ J (i+j))
    (hanti : Antitone J) (hgen : ∀ x ∈ S, ∀ k, γ.dpow k x ∈ J k) (n : ℕ) :
    γ.pdFiltration n ≤ J n := by
  have : SetLike.GradedMonoid J := {
    one_mem := by rw [h0]; exact Submodule.mem_top
    mul_mem := fun _ _ _ _ ha hb => hmul _ _ (Ideal.mul_mem_mul ha hb) }
  rw [γ.pdFiltration_le_iff_of_eq_span he]
  intro l hl hn
  apply hanti hn
  refine SetLike.list_prod_map_mem_graded (A := J) l Prod.fst
    (fun p => γ.dpow p.1 p.2) ?_
  intro a ha
  obtain ⟨k, hk, x, hx, heq⟩ := hl a ha
  rw [heq, γ.dpow_comp hk (hs hx)]
  exact Ideal.mul_mem_left _ _ (hanti (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk))
    (hgen x hx _))

end

section

open PrimeReduction

local notation "V" => MvPolynomial.idealOfVars Vars A

private theorem tfd_image_zero : (variableOrder r N 0).map (ρ).hom = ⊤ := by
  rw [variableOrder_def, pow_zero, Ideal.one_eq_top, Ideal.map_top, Ideal.comap_top, Ideal.map_top]

private theorem tfd_image_mul (i j : ℕ) :
    (variableOrder r N i).map (ρ).hom * (variableOrder r N j).map (ρ).hom ≤
      (variableOrder r N (i+j)).map (ρ).hom := by
  rw [← Ideal.map_mul]
  apply Ideal.map_mono
  rw [variableOrder_def, variableOrder_def, variableOrder_def, pow_add, Ideal.map_mul]
  exact Ideal.le_comap_mul _

variable (p : Nat.Primes)
local notation "W" => Localization (Algebra.algebraMapSubmonoid P (N.primeDenoms p))
local notation "Fp" => primeFractions N Vars p (Presentation.K U)
local notation "H" => Ideal.map (algebraMap P W) V
local notation "g" => prime_to_fraction N Vars (Presentation.K U) p

-- Both summands in pδ(z) have order at least mp when z has order m.
private theorem tfd_delta_order (m : ℕ) (z : W) (hz : z ∈ H ^ m) :
    primeDelta N Vars p z ∈ H ^ (m * p.val) := by
  let φ := primePhi N Vars p
  have hφ : (H).map φ ≤ H ^ p.val := by
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap, MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change primePhi N Vars p (algebraMap P W (MvPolynomial.X i)) ∈ H ^ p.val
    rw [primePhi_algebraMap, polyPsi_X, map_pow]
    exact Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i))) _
  have hpow : (H ^ m).map φ ≤ H ^ (m * p.val) := by
    rw [Ideal.map_pow, Nat.mul_comm, pow_mul]
    exact Ideal.pow_right_mono hφ _
  have hz' : z ^ p.val ∈ H ^ (m * p.val) := by
    rw [pow_mul]
    exact Ideal.pow_mem_pow hz _
  exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (hpow (Ideal.mem_map_of_mem φ hz)) hz')

private theorem tfd_prime_ops :
    ∃ (φ : Fp →+* Fp) (δ : Fp → Fp),
      (∀ x, φ x = x ^ p.val + p.val * δ x) ∧
      (∀ m (x : Fp), (x : W) ∈ H ^ m → (δ x : W) ∈ H ^ (m * p.val)) ∧
      ∀ a : P, φ (algebraMap P Fp a) =
        algebraMap P Fp (polyPsi G Vars p.val p.property.ne_zero a) := by
  have hd (x : Fp) : primeDelta N Vars p x ∈ Fp :=
    Algebra.mem_sInf.mpr fun B hB => hB.2 x ((show Fp ≤ B from sInf_le hB) x.property)
  let δ : Fp → Fp := fun x => ⟨_, hd x⟩
  let φ := ((primePhi N Vars p).comp (Subalgebra.val Fp).toRingHom).codRestrict
    (Subalgebra.toSubring Fp) (fun x => by
      change primePhi N Vars p x ∈ Fp
      rw [primePhi_eq]
      exact Subalgebra.add_mem _ (Subalgebra.pow_mem _ x.property _)
        (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) (hd x)))
  exact ⟨φ, δ, fun x => Subtype.ext (primePhi_eq N Vars p x),
    fun m x => tfd_delta_order r N p m x, fun a => Subtype.ext (primePhi_algebraMap N Vars p a)⟩

private theorem tfd_prime_generator (i : ULift.{u} (Fin r.val)) :
    ∃ b : Fp, (b : W) ∈ H ^ p.val ∧
      algebraMap P Fp (algebraMap A P (N.d p.val)) * b =
        algebraMap P Fp (polyPsi G Vars p.val p.property.ne_zero (MvPolynomial.X i)) := by
  let x : P := MvPolynomial.X i
  have hx : x ∈ V := Ideal.subset_span (Set.mem_range_self i)
  have hK : x ∈ (U).K := by rw [zeroSection_K]; exact Ideal.mem_sup_right hx
  have hb : primeFraction N Vars p x ∈ Fp :=
    Algebra.mem_sInf.mpr fun _ hB => hB.1 x hK
  have he := mul_primeFraction N Vars p x
  refine ⟨⟨_, hb⟩, ?_, Subtype.ext he⟩
  have hu : IsUnit (algebraMap P W (algebraMap A P (N.d p.val))) :=
    IsLocalization.map_units W
      (⟨_, primeDenom_mem N Vars p⟩ : Algebra.algebraMapSubmonoid P (N.primeDenoms p))
  have hm : algebraMap P W (algebraMap A P (N.d p.val)) * primeFraction N Vars p x ∈
      H ^ p.val := by
    rw [he, polyPsi_X, map_pow]
    exact Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hx) _
  have h := Ideal.mul_mem_left _ (↑hu.unit⁻¹ : W) hm
  rwa [← mul_assoc, IsUnit.val_inv_mul, one_mul] at h

private theorem tfd_prime_order (m : ℕ) (x : Fp) (hx : (x : W) ∈ H ^ m) :
    (ρ).hom ((g) x) ∈ (variableOrder r N m).map (ρ).hom := by
  apply Ideal.mem_map_of_mem
  rw [variableOrder_def]
  rw [← Ideal.map_pow] at hx
  have h := Ideal.mem_map_of_mem (primeInclude N Vars p).toRingHom hx
  have he : (primeInclude N (ULift.{u} (Fin r.val)) p).toRingHom.comp (algebraMap P W) =
      algebraMap P L :=
    RingHom.ext (primeInclude N Vars p).commutes
  rw [Ideal.map_map, he] at h
  exact h

private theorem tfd_variable_dpow (i : ULift.{u} (Fin r.val)) (n : ℕ) :
    ∃ k : ℕ, ¬p.val ∣ k ∧ (k : D) * (U).pdEnvelope.object.dividedPowers.dpow n
      ((U).pdEnvelope.algebraMap.toRingHom (MvPolynomial.X i)) ∈ (variableOrder r N n).map (ρ).hom := by
  have hf : Module.Flat ℤ D := (presentation_flat U N).1
  have : HasUniqueDiv D := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  let c := (algebraMap P Fp).comp (algebraMap A P)
  let T : Set (Fp →+* D) := {t | G.I ≤ RingHom.ker (t.comp c)}
  let q := (ρ).hom.comp (g)
  have hq : q ∈ T := by
    intro a ha
    change (ρ).hom ((g) (algebraMap P Fp (algebraMap A P a))) = 0
    rw [prime_to_fraction_coeff]
    exact RingHom.mem_ker.mp ((ρ).ker ▸ Ideal.mem_map_of_mem (algebraMap A F) ha)
  obtain ⟨φ, δ, hδ, hdeg, hpoly⟩ := tfd_prime_ops r N p
  have ht : ∀ t ∈ T, t.comp φ ∈ T := by
    intro t h a ha
    change t (φ (algebraMap P Fp (algebraMap A P a))) = 0
    rw [hpoly, polyPsi_C]
    exact h (N.psi_I p.val p.property.ne_zero (Ideal.mem_map_of_mem _ ha))
  let x := algebraMap P Fp (MvPolynomial.X i)
  have hx : q x = (U).pdEnvelope.algebraMap.toRingHom (MvPolynomial.X i) := by
    exact (congrArg (ρ).hom (prime_to_fraction_coeff N Vars (U).K p (MvPolynomial.X i))).trans
      (((ρ).base (MvPolynomial.X i)).trans (congrArg _ (MvPolynomial.map_X _ _)))
  have hi : q x ∈ (U).pdEnvelope.object.ideal := by
    rw [hx]
    apply (U).pdEnvelope.algebraMap.ideal_comp
    apply Ideal.mem_map_of_mem
    rw [zeroSection_baseKernel]
    exact Ideal.subset_span (Set.mem_range_self i)
  obtain ⟨b, hb, he⟩ := tfd_prime_generator r N p i
  rw [← hx]
  refine tfd_filtered_divisions (U).pdEnvelope.object.dividedPowers p
    (Subalgebra.val Fp).toRingHom H φ δ hδ hdeg T ht q hq (fun j => (variableOrder r N j).map (ρ).hom)
    (tfd_image_zero r N) (tfd_image_mul r N) (tfd_prime_order r N p) x b
    (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i))) hb ?_ hi n
  intro t h
  have hc : t (c (N.d p.val)) = (p.val : D) := by
    have hh := map_d N (t.comp c) h p 0
    rw [Nat.zero_add, pow_one] at hh
    exact hh
  dsimp only [x]
  rw [hpoly, ← he, map_mul]
  exact congrArg (· * t b) hc

private theorem tfd_order_image (n : ℕ) :
    (U).pdEnvelope.object.dividedPowers.pdFiltration n ≤ (variableOrder r N n).map (ρ).hom := by
  let S := (U).pdEnvelope.algebraMap.toRingHom ''
    (Set.range (MvPolynomial.X : ULift.{u} (Fin r.val) → P₀))
  have hs : (U).baseKernel.map (U).pdEnvelope.algebraMap.toRingHom = Ideal.span S := by
    refine (congrArg (Ideal.map (U).pdEnvelope.algebraMap.toRingHom)
      (zeroSection_baseKernel G r)).trans ?_
    exact Ideal.map_span (U).pdEnvelope.algebraMap.toRingHom (Set.range MvPolynomial.X)
  have hS : S ⊆ (U).pdEnvelope.object.ideal :=
    Ideal.span_le.mp (hs ▸ (U).pdEnvelope.algebraMap.ideal_comp)
  refine tfd_filtration_le (U).pdEnvelope.object.dividedPowers hS
    (tfd_envelope_ideal rfl (U).pdEnvelope hs) (fun j => (variableOrder r N j).map (ρ).hom)
    (tfd_image_zero r N) (tfd_image_mul r N) ?_ ?_ n
  · intro i j hij
    apply Ideal.map_mono
    rw [variableOrder_def, variableOrder_def]
    exact Ideal.comap_mono (Ideal.map_mono (Ideal.pow_le_pow_right hij))
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    intro k
    exact tfd_mem_of_local _ _ fun p => tfd_variable_dpow r N p i k

end

section

open scoped Pointwise

private theorem w356_8_level_regular (n : ℕ) {h : A} (hh : IsLeftRegular h) :
    IsSMulRegular (Fil n) h :=
  fun _ _ hxy => Subtype.ext (tfd342_fraction_regular r N hh (congrArg Subtype.val hxy))

private theorem w356_8_level_injective (n : ℕ) :
    letI : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
    Function.Injective (levelComparison r N n) := by
  let _ : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
  apply LinearMap.ker_eq_bot.mp
  -- The quotient-tensor equivalence tests the kernel on elements of the ideal.
  rw [LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨x, rfl⟩ := tfd338_one_tmul_surjective (G := G) z
  have hx : (ρ).hom (x : F) = 0 := by
    have he := congrArg Subtype.val hz
    rw [levelComparison_apply, LinearMap.baseChange_tmul, levelInclusion_apply,
      Presentation.Reduction.tensorEquiv_one_tmul] at he
    exact he
  let e := TensorProduct.quotTensorEquivQuotSMul (Fil n) G.I
  apply e.injective
  rw [e.map_zero]
  change TensorProduct.quotTensorEquivQuotSMul (Fil n) G.I (1 ⊗ₜ[A] x) = 0
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero]
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · have hx0 : (x : F) = 0 := by
      have hm := RingHom.mem_ker.mpr hx
      rw [(ρ).ker] at hm
      have hmap_bot : G.I.map (algebraMap A F) = ⊥ :=
        (congrArg (Ideal.map (algebraMap A F)) hI).trans Ideal.map_bot
      exact Ideal.mem_bot.mp (hmap_bot ▸ hm)
    rw [show x = 0 from Subtype.ext hx0]
    exact Submodule.zero_mem _
  · have hm := RingHom.mem_ker.mpr hx
    rw [tfd342_ker_span r N hI, Ideal.mem_span_singleton] at hm
    obtain ⟨y, hy⟩ := hm
    have hy' : algebraMap A F h * y = x := hy.symm
    have hmem : y ∈ Fil n := tfd342_level_saturated r N n hh hI (hy'.symm ▸ x.property)
    have hz : h • (⟨y, hmem⟩ : Fil n) = x := by
      apply Subtype.ext
      rw [Submodule.coe_smul_of_tower, Algebra.smul_def]
      exact hy'
    have hhI : h ∈ G.I := hI.symm ▸ Ideal.subset_span (Set.mem_singleton h)
    exact hz ▸ Submodule.smul_mem_smul hhI (Submodule.mem_top (x := (⟨y, hmem⟩ : Fil n)))

private theorem w356_8_weighted_image_of_order (n : ℕ)
    (h : (U).pdEnvelope.object.dividedPowers.pdFiltration n ≤ (variableOrder r N n).map (ρ).hom) :
    (Fil n).map (ρ).hom = Jfac n := by
  apply le_antisymm (tfd338_level_map_le r N n)
  have hscalar : (ρ).hom (algebraMap A F (N.b n)) = (n.factorial : D) := by
    rw [Presentation.Reduction.hom_algebraMap, N.mk_b]
    exact map_natCast (U).pdEnvelope.structureMap.toRingHom _
  rw [variableLevel_def, N.factorialIdeal_eq, Ideal.map_span, Set.image_singleton,
    Ideal.map_mul, Ideal.map_span, Set.image_singleton, hscalar, (U).pdLevels_level,
    ← Submodule.ideal_span_singleton_smul]
  exact Ideal.mul_mono_right h

end

/-- Paper: Complete Theorem II.1.4.2.1, p. 148 (clause 2). For every `n`, both derived reductions
of `Filₙ → F` are in degree zero, and the ordinary comparison identifies the arrow with
the inclusion of `n! J^[n]` into `D`. -/
theorem derived_level (n : ℕ) :
    letI : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
    IsIso (comparison (Fil n)) ∧ IsIso (comparison F) ∧
    IsIso (ModuleCat.ofHom (levelComparison r N n)) ∧
    ∀ z : A₀ ⊗[A] Fil n, (levelComparison r N n z : D) =
      reduceTensor ((levelInclusion r N n).baseChange A₀ z) := by
  have hmap := w356_8_weighted_image_of_order r N n (tfd_order_image r N n)
  let _ : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
  refine ⟨tfd342_comparison_of_regular N (Fil n) (fun h hh _ => w356_8_level_regular r N n hh),
    (derived_envelope r N).1, ?_, levelComparison_apply r N n⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨w356_8_level_injective r N n, ?_⟩
  change Function.Surjective (levelComparison r N n)
  intro d
  have hd : (d : D) ∈ (Fil n).map (ρ).hom := by rw [hmap]; exact d.property
  obtain ⟨x, hx, he⟩ := (Ideal.mem_map_iff_of_surjective _ (ρ).surjective).mp
    hd
  refine ⟨(1 : A₀) ⊗ₜ[A] (⟨x, hx⟩ : Fil n), Subtype.ext ?_⟩
  rw [levelComparison_apply, LinearMap.baseChange_tmul, levelInclusion_apply,
    Presentation.Reduction.tensorEquiv_one_tmul]
  exact he

/-- Paper: Complete Theorem II.1.4.2.1, p. 148 (clause 3). The canonical identifications
commute with the inclusions of level `n+1` into level `n`. -/
theorem derived_level_transition (n : ℕ) (z : A₀ ⊗[A] Fil (n + 1)) :
    letI : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
    let inc : Fil (n + 1) →ₗ[A] Fil n :=
      (Submodule.inclusion (variableLevel_antitone r N (Nat.le_succ n))).restrictScalars A
    levelComparison r N n (inc.baseChange A₀ z) =
      Submodule.inclusion ((U).pdLevels.anti (Nat.le_succ n)) (levelComparison r N (n + 1) z) := by
  let _ : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
  let inc : Fil (n + 1) →ₗ[A] Fil n :=
    (Submodule.inclusion (variableLevel_antitone r N (Nat.le_succ n))).restrictScalars A
  have hcomp : (levelInclusion r N n).comp inc = levelInclusion r N (n + 1) :=
    LinearMap.ext fun _ => rfl
  have hz : (levelInclusion r N n).baseChange A₀ (inc.baseChange A₀ z) =
      (levelInclusion r N (n + 1)).baseChange A₀ z := by
    calc
      _ = (((levelInclusion r N n).comp inc).baseChange A₀) z := by
        rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
      _ = _ := by rw [hcomp]
  apply Subtype.ext
  change (levelComparison r N n (inc.baseChange A₀ z) : D) =
    (levelComparison r N (n + 1) z : D)
  rw [levelComparison_apply, levelComparison_apply, hz]

section

private theorem tfd342_tensor_quotient {B C : Type u} [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A₀ C] (H : Ideal B) (J : Ideal C)
    (e : (A₀ ⊗[A] B) ≃ₐ[A₀] C) (f : B →+* C)
    (he : ∀ x : B, e (1 ⊗ₜ[A] x) = f x) (hmap : H.map f = J) :
    ∃! q : (A₀ ⊗[A] (B ⧸ H)) ≃ₐ[A₀] (C ⧸ J),
      ∀ x : B, q (1 ⊗ₜ[A] Ideal.Quotient.mk H x) = Ideal.Quotient.mk J (f x) := by
  let i := (Algebra.TensorProduct.includeRight (R := A) (A := A₀) (B := B)).toRingHom
  have hi : e.toRingEquiv.toRingHom.comp i = f := RingHom.ext he
  have himage : (H.map i).map e.toRingEquiv.toRingHom = J := by
    rw [Ideal.map_map, hi, hmap]
  let eq := Ideal.quotientEquivAlg (H.map i) J e himage.symm
  let q := (Algebra.TensorProduct.tensorQuotientEquiv (R := A) A₀ B A₀ H).trans eq
  have hq (x : B) :
      q (1 ⊗ₜ[A] Ideal.Quotient.mk H x) = Ideal.Quotient.mk J (f x) := by
    have ht := Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul
      (R := A) A₀ B A₀ H (1 : A₀) x
    exact (congrArg eq ht).trans (congrArg (Ideal.Quotient.mk J) (he x))
  refine ⟨q, hq, fun q' hq' => AlgEquiv.ext fun z => ?_⟩
  obtain ⟨y, rfl⟩ := tfd338_one_tmul_surjective (G := G) z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (hq' x).trans (hq x).symm

private theorem tfd342_level_image (n : ℕ)
    (hsurj : letI : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
      Function.Surjective (levelComparison r N n)) :
    (Fil n).map (ρ).hom = Jfac n := by
  let _ : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
  refine le_antisymm (tfd338_level_map_le r N n) fun d hd => ?_
  obtain ⟨z, hz⟩ := hsurj ⟨d, hd⟩
  obtain ⟨x, rfl⟩ := tfd338_one_tmul_surjective (G := G) z
  have hx := congrArg Subtype.val hz
  rw [levelComparison_apply, LinearMap.baseChange_tmul, levelInclusion_apply,
    Presentation.Reduction.tensorEquiv_one_tmul] at hx
  exact (Ideal.mem_map_iff_of_surjective _ (ρ).surjective).mpr ⟨x, x.property, hx⟩

end

/-- Paper: Complete Theorem II.1.4.2.1, p. 148 (clause 4). The derived reduction of each
quotient is the ordinary factorial divided power quotient in degree zero. The isomorphism
is induced by the same reduction of `F`. -/
theorem derived_quotient (n : ℕ) :
    IsIso (comparison (F ⧸ Fil n)) ∧
      (letI : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
       ∃! e : (A₀ ⊗[A] (F ⧸ Fil n)) ≃ₐ[A₀] (D ⧸ Jfac n),
         ∀ x : F, e ((1 : A₀) ⊗ₜ[A] Ideal.Quotient.mk (Fil n) x) =
           Ideal.Quotient.mk (Jfac n) ((ρ).hom x)) := by
  refine ⟨tfd342_comparison_of_regular N (F ⧸ Fil n) (fun h hh hI =>
    tfd342_regular_quotient (Fil n) h (fun _ => tfd342_level_saturated r N n hh hI)), ?_⟩
  let _ : Algebra A₀ D := (U).pdEnvelope.structureMap.toRingHom.toAlgebra
  have hlevel : IsIso (ModuleCat.ofHom (levelComparison r N n)) :=
    (derived_level r N n).2.2.1
  have hsurj : Function.Surjective (levelComparison r N n) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp hlevel).2
  exact tfd342_tensor_quotient (Fil n) (Jfac n) reduceTensor (ρ).hom
    (Presentation.Reduction.tensorEquiv_one_tmul N Choice.primePower (ρ))
    (tfd342_level_image r N n hsurj)

section

private theorem sw332_47_weighted_member {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (b : B) (J : Ideal C) (x : C) (hx : x ∈ J) :
    f b * x ∈ (Ideal.span {b}).map f * J :=
  Ideal.mul_mem_mul (Ideal.mem_map_of_mem f (Ideal.subset_span (Set.mem_singleton b))) hx

private theorem sw332_47_mixed_monomial {G : Prism (Polynomial ℤ)} (N : Normalized G) :
    let Pol := MvPolynomial (ULift.{0} (Fin 2)) (Polynomial ℤ)
    let Frac := adams N (ULift.{0} (Fin 2)) .primePower (zeroSection G 2).K
    let x : Frac := algebraMap Pol Frac (MvPolynomial.X ⟨0⟩ * MvPolynomial.X ⟨1⟩)
    x ≠ 0 ∧ x ∈ variableOrder 2 N 2 ∧
      algebraMap (Polynomial ℤ) Frac (N.b 2) * x ∈ variableLevel 2 N 2 := by
  let Pol := MvPolynomial (ULift.{0} (Fin 2)) (Polynomial ℤ)
  let Frac := adams N (ULift.{0} (Fin 2)) .primePower (zeroSection G 2).K
  let x₀ : Pol := MvPolynomial.X ⟨0⟩
  let x₁ : Pol := MvPolynomial.X ⟨1⟩
  let x : Frac := algebraMap Pol Frac (x₀ * x₁)
  let S := Algebra.algebraMapSubmonoid Pol N.denoms
  have hdenoms : N.denoms ≤ nonZeroDivisors (Polynomial ℤ) := by
    apply Submonoid.closure_le.mpr
    rintro _ (⟨k, hk, rfl⟩ | ⟨n, hn, rfl⟩)
    · exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hk)
    · exact mem_nonZeroDivisors_of_ne_zero (N.regular n hn).ne_zero
  have hS : S ≤ nonZeroDivisors Pol := by
    rintro _ ⟨a, ha, rfl⟩
    apply mem_nonZeroDivisors_of_ne_zero
    intro hz
    exact nonZeroDivisors.ne_zero (hdenoms ha)
      (MvPolynomial.C_injective _ _ (hz.trans (map_zero _).symm))
  have hx0 : x ≠ 0 := by
    intro hz
    have hz' := congrArg (Subalgebra.val Frac) hz
    have hpoly : x₀ * x₁ = 0 :=
      (IsLocalization.to_map_eq_zero_iff (S := Localization S) hS).mp hz'
    exact mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _) hpoly
  let vars : Ideal Pol := MvPolynomial.idealOfVars _ _
  have hvar (i : ULift.{0} (Fin 2)) : (MvPolynomial.X i : Pol) ∈ vars :=
    Ideal.subset_span (Set.mem_range_self i)
  have hprod : x₀ * x₁ ∈ vars ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (hvar ⟨0⟩) (hvar ⟨1⟩)
  have hx : x ∈ variableOrder 2 N 2 := by
    rw [variableOrder_def]
    exact Ideal.mem_map_of_mem (algebraMap Pol (Localization S)) hprod
  refine ⟨hx0, hx, ?_⟩
  rw [variableLevel_def, N.factorialIdeal_eq]
  exact sw332_47_weighted_member (algebraMap (Polynomial ℤ) Frac) (N.b 2) _ x hx

end

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The cyclotomic prism on `ℤ[q]` gives a joint
witness in two variables. The base ideal is nonzero, the residue of the degree-two weight is
a nonunit, and the nonzero mixed monomial enters the filtration after multiplication by the weight. -/
theorem cyclotomic_witness :
    ∃ (G : Prism (Polynomial ℤ)) (N : Normalized G),
      G.I = Ideal.span {Polynomial.X - 1} ∧ G.I ≠ ⊥ ∧
      (∀ n, G.J n = Ideal.span {Polynomial.cyclotomic n ℤ}) ∧
      ¬ IsUnit (Ideal.Quotient.mk G.I (N.b 2)) ∧
      let Pol := MvPolynomial (ULift.{0} (Fin 2)) (Polynomial ℤ)
      let Frac := adams N (ULift.{0} (Fin 2)) .primePower (zeroSection G 2).K
      let x : Frac := algebraMap Pol Frac (MvPolynomial.X ⟨0⟩ * MvPolynomial.X ⟨1⟩)
      x ≠ 0 ∧ x ∈ variableOrder 2 N 2 ∧
        algebraMap (Polynomial ℤ) Frac (N.b 2) * x ∈ variableLevel 2 N 2 := by
  obtain ⟨G, N, hi, hj, _, _⟩ := exists_cyclotomic_adamsDenom
  have hI : G.I ≠ ⊥ := by
    have hx : Polynomial.X - 1 ∈ G.I := hi ▸ Ideal.subset_span (Set.mem_singleton _)
    intro h
    rw [h, Ideal.mem_bot] at hx
    exact Polynomial.X_sub_C_ne_zero (1 : ℤ) (by simpa only [Polynomial.C_1] using hx)
  have hw : ¬ IsUnit (Ideal.Quotient.mk G.I (N.b 2)) := by
    have hp := N.residue_primePow (⟨2, Nat.prime_two⟩ : Nat.Primes) 0
    have hb : N.b 2 = N.d 2 := by simp [Normalized.b, MixedOrders.weight]
    have hres : Ideal.Quotient.mk G.I (N.b 2) = 2 := by
      rw [hb]
      exact hp
    let eval : (Polynomial ℤ ⧸ G.I) →+* ℤ :=
      Ideal.Quotient.lift G.I (Polynomial.evalRingHom 1) (by
        change G.I ≤ RingHom.ker (Polynomial.evalRingHom 1)
        rw [hi, Ideal.span_le]
        rintro _ rfl
        simp [RingHom.mem_ker])
    rw [hres]
    intro h
    have ht : IsUnit (2 : ℤ) := by simpa only [map_ofNat] using h.map eval
    exact (by decide : (2 : ℤ).natAbs ≠ 1) (Int.isUnit_iff_natAbs_eq.mp ht)
  exact ⟨G, N, hi, hI, hj, hw, sw332_47_mixed_monomial N⟩

end Masullo.ADIV.AllOrders.Toric
