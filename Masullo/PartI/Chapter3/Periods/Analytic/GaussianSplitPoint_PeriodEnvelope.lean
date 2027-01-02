module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftMod3Ratio_Stage2
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightEval_Legs
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.BlockEnvelopeExistence
public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalagePeriods
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftEval_Affine

/-!
# Explicit small envelopes in the Gaussian split-point calculation

Paper: Complete (edition 2026-12-13), Theorem I.3.5.3.2 (c5), pp. 103–104;
BS Lemma 16.10(2), p. 110, and Remark 16.16, pp. 112–113.

The right-hand Gaussian evaluation restricts a class of the q-site to small envelope nerves for
two presentations of the Gaussian algebra. Here both nerves come from the period blocks
themselves (`periodEnvelopes`). The results for an arbitrary map with the stated restriction do not
quote BS Lemma 16.10(2); those for `taylorQ` inherit it from the upstream definition of `taylorQ`.

* `gaussianFrameLiftData`: the Gaussian frame lifts to a toric presentation over `ℤ[q]` whose
  labels are the frame units. `gaussianFrameSmallEnvelopes` are the resulting envelopes.
* `explicitNerveIso`: the cosimplicial period blocks are the nerve of `periodEnvelopes`.
* `taylorQ_restrict_periodEnvelopes`: `taylorQ` restricts to the labelled comparison on
  `periodEnvelopes`.
* `gaussian_right_eval_of_taylorQ_restrict`, `gaussian_forward_calibrations_of_taylorQ_restrict`:
  the evaluation and the forward calibrations for any map with that restriction.
* `gaussian_right_eval_taylorQ_of_periodEnvelopes`,
  `gaussian_forward_calibrations_of_periodEnvelopes`: the case of `taylorQ`.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.ChartSite
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open AOmega AOmega.GaussianSplit AOmega.InvertMu
open scoped NormedField Valued TensorProduct Simplicial

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "GaussA" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "gaussZ" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "S" => Polynomial ℤ

section FrameRegular

open MvPolynomial RingTheory.Sequence

/-- The two equations `z² + 1` and `2w - 1` over any base ring. -/
private def frameRel (K : Type) [CommRing K] : List (MvPolynomial (Fin 2) K) :=
  [C 2 * X 1 - 1, X 0 ^ 2 + 1]

private theorem monic_mem {K : Type} [CommRing K] (I : Ideal K) (f : Polynomial K)
    (h : (Polynomial.X ^ 2 + 1) * f ∈ I.map Polynomial.C) : f ∈ I.map Polynomial.C := by
  have hk (g : Polynomial K) :
      g ∈ I.map Polynomial.C ↔ g.map (Ideal.Quotient.mk I) = 0 := by
    rw [← Polynomial.coe_mapRingHom, ← RingHom.mem_ker, Polynomial.ker_mapRingHom, Ideal.mk_ker]
  have hm : (Polynomial.X ^ 2 + 1 : Polynomial (K ⧸ I)).Monic := by
    simpa only [map_one] using Polynomial.monic_X_pow_add_C (1 : K ⧸ I) two_ne_zero
  rw [hk] at h ⊢
  rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one] at h
  exact hm.isRegular.left.mul_left_eq_zero_iff.mp h

private theorem frameRel_regular (K : Type) [CommRing K] [IsDomain K] :
    IsWeaklyRegular (MvPolynomial (Fin 2) K) (frameRel K) := by
  rw [frameRel, isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    isSMulRegular_quotient_iff_mem_of_smul_mem, ← Submodule.ideal_span_singleton_smul,
    Ideal.smul_eq_mul, Ideal.mul_top]
  constructor
  · have h : (C 2 * X 1 - 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro h
      have h0 := congrArg (eval (fun _ => (0 : K))) h
      rw [map_sub, map_mul, eval_X, mul_zero, map_one, map_zero, zero_sub] at h0
      exact one_ne_zero (neg_eq_zero.mp h0)
    exact mul_right_injective₀ h
  · intro f hf
    let e := (finSuccEquiv K 1).toRingEquiv
    let a : MvPolynomial (Fin 1) K := C 2 * X 0 - 1
    have ha : e (C 2 * X 1 - 1) = Polynomial.C a := by
      change finSuccEquiv K 1 (C 2 * X (Fin.succ 0) - 1) = _
      rw [map_sub, map_mul, finSuccEquiv_X_succ, map_one, ← algebraMap_eq, AlgEquiv.commutes]
      simp only [a, map_sub, map_mul, map_one]
      rfl
    have hz : e (X 0 ^ 2 + 1) = Polynomial.X ^ 2 + 1 := by
      change finSuccEquiv K 1 (X 0 ^ 2 + 1) = _
      rw [map_add, map_pow, finSuccEquiv_X_zero, map_one]
    have hm (g : MvPolynomial (Fin 2) K) : g ∈ Ideal.span {C 2 * X 1 - 1} ↔
        e g ∈ (Ideal.span {a}).map Polynomial.C := by
      rw [Ideal.map_span, Set.image_singleton, ← ha, Ideal.mem_span_singleton,
        Ideal.mem_span_singleton, map_dvd_iff]
    rw [hm] at hf ⊢
    rw [smul_eq_mul, map_mul, hz] at hf
    exact monic_mem _ _ hf

private theorem frameRel_relative : RelativelyRegular (MvPolynomial (Fin 2) S) (frameRel S) := by
  refine ⟨frameRel_regular S, fun t => ?_⟩
  let K := t.asIdeal.ResidueField
  let e := (algebraTensorAlgEquiv (σ := Fin 2) S K).toRingEquiv
  apply (regular_equiv e _).mpr
  have hx (x : MvPolynomial (Fin 2) S) : e ((1 : K) ⊗ₜ[S] x) = map (algebraMap S K) x := by
    change algebraTensorAlgEquiv (σ := Fin 2) S K _ = _
    rw [algebraTensorAlgEquiv_tmul, one_smul]
  have h2 : algebraMap S K 2 = 2 := map_ofNat _ 2
  simpa only [frameRel, List.map_cons, List.map_nil, Algebra.TensorProduct.includeRight_apply,
    hx, map_sub, map_add, map_mul, map_pow, map_one, map_X, map_C, h2] using frameRel_regular K

end FrameRegular

section GaussHom

/-- A Gaussian algebra map into any ring with the required inverse of `2` and square root
of `-1`. -/
private theorem exists_gauss_hom {Q : Type} [CommRing Q] {v : GaussA} (hv : 2 * v = 1) (z w : Q)
    (hz : z ^ 2 + 1 = 0) (hw : 2 * w = 1) : ∃ g : GaussA →+* Q, g gaussZ = z ∧ g v = w := by
  have h2 : IsUnit ((algebraMap ℤ Q) (((2 : ℕ+) : ℕ) : ℤ)) := by
    change IsUnit ((algebraMap ℤ Q) 2)
    rw [map_ofNat]
    exact IsUnit.of_mul_eq_one w hw
  let b : B₂ →+* Q := IsLocalization.Away.lift («S» := B₂) _ h2
  let g : GaussA →+* Q := AdjoinRoot.lift b z (by
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
    exact hz)
  refine ⟨g, AdjoinRoot.lift_root _, ?_⟩
  have h : 2 * g v = 1 := by
    have h := congrArg g hv
    rwa [map_one, map_mul, map_ofNat] at h
  exact (left_inv_eq_right_inv ((mul_comm _ _).trans hw) h).symm

end GaussHom

section FrameLift

open MvPolynomial
attribute [local instance high] Ring.toIntAlgebra

local notation "GA" => (Gaussian.algebra.obj : Type)

/-- The Gaussian root in the smooth Gaussian algebra. -/
private def zA : GA := gaussZ

/-- The three units of the frame, as units of the smooth algebra. -/
private theorem frame_units : ∃ u i : (GA)ˣ, u.val = 2 ∧ i.val = zA ∧
    ∀ x : (GA)ˣ, x ∈ Gaussian.frame.units ↔ x = u ∨ x = u⁻¹ ∨ x = i := by
  classical
  obtain ⟨u, i, hu, hi, hU⟩ := Gaussian.unit_labels
  refine ⟨u, i, hu, hi, fun x => ?_⟩
  have h : x ∈ Gaussian.frame.units ↔ x ∈ ({u, u⁻¹, i} : Finset (GaussA)ˣ) :=
    iff_of_eq (congrArg (Membership.mem · x) hU)
  exact h.trans (Finset.mem_insert.trans (or_congr Iff.rfl
    (Finset.mem_insert.trans (or_congr Iff.rfl Finset.mem_singleton))))

/-- The inverse of `2` in the Gaussian algebra. -/
private theorem exists_half : ∃ w : GA, 2 * w = 1 := by
  obtain ⟨u, _, hu, -, -⟩ := frame_units
  exact ⟨(u⁻¹).val, hu ▸ u.mul_inv⟩

private def halfA : GA := exists_half.choose

private theorem two_halfA : 2 * halfA = 1 := exists_half.choose_spec

private theorem inv_two {u : (GA)ˣ} (hu : u.val = 2) : (u⁻¹).val = halfA :=
  left_inv_eq_right_inv (hu ▸ u.inv_mul) two_halfA

private theorem frame_unit_cases (x : (GA)ˣ) (hx : x ∈ Gaussian.frame.units) :
    x.val = 2 ∨ x.val = halfA ∨ x.val = zA := by
  obtain ⟨u, i, hu, hi, hU⟩ := frame_units
  rcases (hU x).mp hx with rfl | rfl | rfl
  · exact Or.inl hu
  · exact Or.inr (Or.inl (inv_two hu))
  · exact Or.inr (Or.inr hi)

private def baseLabel : Fin 2 → GA := ![zA, halfA]

private theorem lift_onto {e : ℕ} (t : Fin e → GA)
    (ht : Algebra.adjoin ℤ (Set.range t) = ⊤) :
    Function.Surjective (aeval (R := S) fun i => (1 : S) ⊗ₜ[ℤ] t i) := by
  have hs : Function.Surjective (aeval (R := ℤ) t) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, ht]
  exact ((Algebra.Generators.ofSurjective _ hs).baseChange S).aeval_val_surjective

private theorem baseLabel_top : Algebra.adjoin ℤ (Set.range baseLabel) = ⊤ := by
  apply top_unique
  rw [← show Algebra.adjoin ℤ (Units.val '' (Gaussian.frame.units : Set (GA)ˣ)) =
    (⊤ : Subalgebra ℤ GA) from Gaussian.frame.generate]
  apply Algebra.adjoin_le
  rintro _ ⟨u, hu, rfl⟩
  rcases frame_unit_cases u hu with h | h | h
  · rw [SetLike.mem_coe, h]
    exact ofNat_mem _ 2
  · rw [SetLike.mem_coe, h]
    exact Algebra.subset_adjoin ⟨1, rfl⟩
  · rw [SetLike.mem_coe, h]
    exact Algebra.subset_adjoin ⟨0, rfl⟩

private abbrev baseEval : MvPolynomial (Fin 2) S →ₐ[S] (S ⊗[ℤ] GA) :=
  aeval (R := S) fun i => (1 : S) ⊗ₜ[ℤ] baseLabel i

private theorem base_kernel :
    Ideal.ofList (frameRel S) = RingHom.ker baseEval.toRingHom := by
  let I := Ideal.ofList (frameRel S)
  change I = _
  have hI : I = Ideal.span {C 2 * X 1 - 1, X 0 ^ 2 + 1} := by
    change Ideal.ofList [C 2 * X 1 - 1, X 0 ^ 2 + 1] = _
    unfold Ideal.ofList
    congr 1
    ext x
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  have h2 : (C 2 : MvPolynomial (Fin 2) S) = 2 := map_ofNat _ 2
  have e0 : baseEval (X 0) = (1 : S) ⊗ₜ[ℤ] zA := aeval_X _ _
  have e1 : baseEval (X 1) = (1 : S) ⊗ₜ[ℤ] halfA := aeval_X _ _
  let r : GA →+* S ⊗[ℤ] GA := Algebra.TensorProduct.includeRight.toRingHom
  apply le_antisymm
  · rw [hI, Ideal.span_le, Set.pair_subset_iff]
    constructor
    · change baseEval (C 2 * X 1 - 1) = 0
      rw [h2, map_sub, map_mul, map_ofNat, e1, map_one, sub_eq_zero]
      have h := congrArg r two_halfA
      rwa [map_mul, map_ofNat, map_one] at h
    · change baseEval (X 0 ^ 2 + 1) = 0
      rw [map_add, map_pow, e0, map_one]
      have h := congrArg r (show zA ^ 2 + 1 = 0 from gaussZ_sq)
      rwa [map_add, map_pow, map_one, map_zero] at h
  · let π := Ideal.Quotient.mk I
    obtain ⟨g, gz, gw⟩ : ∃ g : GA →+* MvPolynomial (Fin 2) S ⧸ I, g zA = π (X 0) ∧ g halfA = π (X 1) :=
      exists_gauss_hom two_halfA (π (X 0)) (π (X 1))
      (by
        rw [← map_pow, ← map_one π, ← map_add, Ideal.Quotient.eq_zero_iff_mem, hI]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      (by
        rw [← map_ofNat π 2, ← map_mul, ← sub_eq_zero, ← map_one π, ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem, hI, ← h2]
        exact Ideal.subset_span (Set.mem_insert _ _))
    let u : S →+* MvPolynomial (Fin 2) S ⧸ I := π.comp C
    let F := (Algebra.TensorProduct.lift u.toIntAlgHom g.toIntAlgHom
      (fun _ _ => mul_comm _ _)).toRingHom
    have hF (s : S) (a : GA) : F (s ⊗ₜ[ℤ] a) = u s * g a :=
      Algebra.TensorProduct.lift_tmul _ _ _ _ _
    have h : F.comp baseEval.toRingHom = π := by
      apply MvPolynomial.ringHom_ext
      · intro s
        change F (baseEval (C s)) = _
        rw [← algebraMap_eq, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply, hF,
          map_one, mul_one]
        rfl
      · intro i
        change F (baseEval (X i)) = _
        rw [aeval_X, hF, map_one, one_mul]
        fin_cases i
        · exact gz
        · exact gw
    intro x hx
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π x = 0
    rw [← h, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]

/-- The Gaussian root and `1/2` are different labels. -/
private theorem baseLabel_injective : Function.Injective baseLabel := by
  have h : zA ≠ halfA := by
    intro h
    obtain ⟨g, gz, gw⟩ : ∃ g : GA →+* ℂ, g zA = Complex.I ∧ g halfA = 1 / 2 :=
      exists_gauss_hom two_halfA Complex.I (1 / 2)
      (by rw [Complex.I_sq, neg_add_cancel]) (by norm_num)
    have he : Complex.I = 1 / 2 := gz.symm.trans ((congrArg g h).trans gw)
    have := congrArg Complex.im he
    norm_num at this
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h
  · exact absurd hij.symm h
  · rfl

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. -/
private theorem exists_frameLift :
    ∃ (U : ToricPresentation Gaussian.frame.units.card (S ⊗[ℤ] GA)) (_ : Equations U),
      ∀ i, U.ε (X i) = (1 : S) ⊗ₜ[ℤ] ((Gaussian.frame.units.equivFin.symm i).val.val : GA) := by
  classical
  have : Algebra.Smooth ℤ GA := Gaussian.algebra.property
  obtain ⟨U₀, hU₀⟩ := ToricPresentation.exists_of_eval (inferInstance : Algebra.Smooth S _)
    baseEval (lift_onto _ baseLabel_top)
  let q₀ : Equations U₀ := ⟨frameRel S, by
    change _ = RingHom.ker U₀.ε.toRingHom
    rw [hU₀]
    exact base_kernel, frameRel_relative⟩
  let t : Fin Gaussian.frame.units.card → GA :=
    fun i => (Gaussian.frame.units.equivFin.symm i).val.val
  have ht : Algebra.adjoin ℤ (Set.range t) = ⊤ := by
    apply top_unique
    rw [← show Algebra.adjoin ℤ (Units.val '' (Gaussian.frame.units : Set (GA)ˣ)) =
      (⊤ : Subalgebra ℤ GA) from Gaussian.frame.generate]
    apply Algebra.adjoin_mono
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨Gaussian.frame.units.equivFin ⟨u, hu⟩, by simp only [t, Equiv.symm_apply_apply]⟩
  obtain ⟨U, hU⟩ := ToricPresentation.exists_of_eval (inferInstance : Algebra.Smooth S _)
    (aeval (R := S) fun i => (1 : S) ⊗ₜ[ℤ] t i) (lift_onto t ht)
  have hm (j : Fin 2) : ∃ u ∈ Gaussian.frame.units, (u.val : GA) = baseLabel j := by
    obtain ⟨u, i, hu, hi, hF⟩ := frame_units
    fin_cases j
    · exact ⟨i, (hF i).mpr (Or.inr (Or.inr rfl)), hi⟩
    · exact ⟨u⁻¹, (hF _).mpr (Or.inr (Or.inl rfl)), inv_two hu⟩
  choose v hv he using hm
  let i (j : Fin 2) := Gaussian.frame.units.equivFin ⟨v j, hv j⟩
  have hi (j) : t (i j) = baseLabel j := by
    simp only [t, i, Equiv.symm_apply_apply]
    exact he j
  obtain ⟨q⟩ := q₀.enlarge (V := U) i
    (fun j k h => baseLabel_injective ((hi j).symm.trans ((congrArg t h).trans (hi k))))
    (fun j => by rw [hU, hU₀, aeval_X, aeval_X, hi])
  exact ⟨U, q, fun j => by rw [hU, aeval_X]⟩

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. A regular toric lift of
the exact list of units `2, 1/2, z` of `Gaussian.frame`: the constant lift of `ℤ[1/2][z]/(z²+1)`,
with the equations `2w - 1`, `z² + 1` and the graph equation of the label `2`. -/
def gaussianFrameLiftData : Masullo.Complete.EInfinity.BEPeriods.FrameLiftData Gaussian.frame where
  lift := CommAlgCat.of S (S ⊗[ℤ] GA)
  presentation := exists_frameLift.choose
  equations := exists_frameLift.choose_spec.choose
  fibre := (Affine.exists_fiberEquiv Gaussian.algebra).exists.choose
  labels i := by
    have h := exists_frameLift.choose_spec.choose_spec i
    refine (congrArg (fun x => (Affine.exists_fiberEquiv Gaussian.algebra).exists.choose
      (Ideal.Quotient.mk _ x)) h).trans ?_
    refine ((Affine.exists_fiberEquiv Gaussian.algebra).exists.choose_spec _ _).trans ?_
    rw [Polynomial.eval_one, one_zsmul]

/-- The labelled presentation of `gaussianFrameLiftData` is the frame presentation. Unlike
`FrameLiftData.present_eq`, this needs no given family of small envelopes. -/
theorem gaussianFrameLiftData_present {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    [PeriodPair c] :
    present c gaussianFrameLiftData.equations Gaussian.algebra gaussianFrameLiftData.fibre =
      framePolynomial (.period c) Gaussian.frame := by
  have ha : periodLabel gaussianFrameLiftData.equations Gaussian.algebra
      gaussianFrameLiftData.fibre = fun i => (Gaussian.frame.units.equivFin.symm i).val.val :=
    funext gaussianFrameLiftData.labels
  unfold present framePolynomial
  simp only [ha]

/-- Paper: BS Lemma 16.10(2), p. 110, and Remark 16.16, pp. 112–113. The small q-PD envelopes of
the frame presentation of the Gaussian algebra, given by the completed period blocks of
`gaussianFrameLiftData`. -/
@[instance_reducible] def gaussianFrameSmallEnvelopes {l : Nat.Primes} [Fact l.val.Prime]
    (c : Cyclo l) [PeriodPair c] :
    SmallEnvelopes (.period c) Gaussian.algebra (framePolynomial (.period c) Gaussian.frame) :=
  cast (congrArg (SmallEnvelopes (.period c) Gaussian.algebra) (gaussianFrameLiftData_present c))
    (periodEnvelopes c gaussianFrameLiftData.equations Gaussian.algebra
      gaussianFrameLiftData.fibre)

end FrameLift

section TestNerve

variable {p : Nat.Primes} [Fact p.val.Prime] {B : QBase p} {A : smoothZ.FullSubcategory}
  (K : SimplexCategory ⥤ ((qPoints B).obj (op A)).Elements)
  (X : SimplexCategory ⥤ CommAlgCat.{0} B.ring)
  (σ : ∀ m, X.obj m ≃+* (K.obj m).obj.U.right.obj.carrier)

local notation "rings" => CategoryTheory.Functor.comp (QTest.forget B) (underAlgebras (QBase.P B))

private theorem nerveAlgebra_ext {k : Type} [CommRing k] {Y Z : CommAlgCat.{0} k} {f g : Y ⟶ Z}
    (he : f.hom.toRingHom = g.hom.toRingHom) : f = g :=
  CommAlgCat.hom_ext (AlgHom.toRingHom_injective he)

/-- An algebra whose underlying ring is identified with that of a test, over the base. -/
private def testAlgebraIso {Y : CommAlgCat.{0} B.ring} {T : QTest B}
    (τ : Y ≃+* T.U.right.obj.carrier)
    (hτ : ∀ w : B.ring, τ (algebraMap B.ring Y w) = T.U.hom.hom.toRingHom w) :
    Y ≅ (rings).obj T where
  hom := QTest.overHom (A := Y) (B := (rings).obj T) τ.toRingHom hτ
  inv := QTest.overHom (A := (rings).obj T) (B := Y) τ.symm.toRingHom
    (fun w => τ.symm_apply_eq.mpr (hτ w).symm)
  hom_inv_id := nerveAlgebra_ext (RingHom.ext τ.symm_apply_apply)
  inv_hom_id := nerveAlgebra_ext (RingHom.ext τ.apply_symm_apply)

/-- Compare a cosimplicial algebra with the algebras of a cosimplicial family of tests. -/
private def nerveOfTests
    (hσ : ∀ m (w : B.ring), σ m (algebraMap B.ring (X.obj m) w) =
      (K.obj m).obj.U.hom.hom.toRingHom w)
    (h : ∀ {m n} (u : m ⟶ n) (x : X.obj m), σ n ((X.map u).hom x) =
      (K.map u).hom.map.right.hom.toRingHom (σ m x)) :
    X ≅ K ⋙ Functor.Elements.π _ ⋙ QTest.forget B ⋙ underAlgebras B.P :=
  NatIso.ofComponents (fun m => testAlgebraIso (σ m) (hσ m))
    (fun u => nerveAlgebra_ext (RingHom.ext (h u)))

private theorem nerveOfTests_inv_apply (hσ h) (m : SimplexCategory)
    (y : (K.obj m).obj.U.right.obj.carrier) :
    ((nerveOfTests K X σ hσ h).inv.app m).hom y = (σ m).symm y := by rfl

end TestNerve

section Nerve

open TauCeti PeriodEnvelope DeltaRing QCrys

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "b" => QBase.period c
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "ξ₀" => xi p.val c.C c.ε c.roots
local notation "P[" D "]" => MvPolynomial (Fin (Chart.vars D)) S
local notation "E(" D ")" => periodObj p c.C c.ε c.roots D
local notation "ι(" D ")" => algebraMap W E(D)

local instance periodEnvelopeNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

local instance periodEnvelopeComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

variable [PeriodPair c]

section Arrows

attribute [local instance] periodBlockDelta

variable (D : Chart) (A : SmoothZ) (φ : red(D.R) ≃+* A.obj)

private theorem periodPoly_param :
    periodPolynomial c D (algebraMap S P[D] Polynomial.X) = ι(D) (b).q := by
  have hh : periodPolynomial c D (algebraMap S P[D] (Polynomial.X - 1)) =
      ι(D) ((WittVector.teichmuller p.val c.ε : W) - 1) :=
    (period_scalars p c.C c.ε D.setup c.roots).2.2.2
  rw [map_sub, map_one, map_sub, map_one, map_sub, map_one] at hh
  exact sub_left_inj.mp hh

private theorem arrow_scalar {T U : QTest b} (f : T ⟶ U) :
    f.map.right.hom.toRingHom.comp T.U.hom.hom.toRingHom = U.U.hom.hom.toRingHom :=
  (Prism.Hom.comp_toRingHom f.map.right.hom T.U.hom.hom).symm.trans
    (congrArg (fun g : (b).P ⟶ U.U.right => g.hom.toRingHom) (Under.w f.map))

private theorem testArrow_ext {T U : QTest b} {f g : T ⟶ U}
    (he : f.map.right.hom.toRingHom = g.map.right.hom.toRingHom) : f = g := by
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext he

/-- Paper: BS Lemma 16.10(2), p. 110. Two arrows of (unpointed) q-PD tests out of a period
block agree once they agree on the toric variables. No separation
condition on the residue of the target is needed. -/
theorem periodArrow_ext {T : QTest b} (f g : periodChartTest c D A φ ⟶ T)
    (hx : ∀ j, f.map.right.hom.toRingHom (periodPolynomial c D (MvPolynomial.X j)) =
      g.map.right.hom.toRingHom (periodPolynomial c D (MvPolynomial.X j))) :
    f = g := by
  apply testArrow_ext
  let a := T.U.hom.hom.toRingHom
  have hs (u : periodChartTest c D A φ ⟶ T) (w : W) :
      u.map.right.hom.toRingHom (ι(D) w) = a w := RingHom.congr_fun (arrow_scalar c u) w
  have hq : f.map.right.hom.toRingHom.comp (periodPolynomial c D) =
      g.map.right.hom.toRingHom.comp (periodPolynomial c D) := by
    refine MvPolynomial.ringHom_ext' (Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_) hx
    have hu (u : periodChartTest c D A φ ⟶ T) :
        u.map.right.hom.toRingHom (periodPolynomial c D (algebraMap S P[D] Polynomial.X)) =
          a (b).q := (congrArg u.map.right.hom.toRingHom (periodPoly_param c D)).trans (hs u _)
    exact (hu f).trans (hu g).symm
  have ha : @IsDeltaMap p.val W _ _ _ (periodDeltaRing p.val c.C) _ a := by
    rw [period_delta_eq c]
    exact T.U.hom.hom.isDeltaMap
  have hd : letI := D.setup.toAmbient.deltaRing p
      IsDeltaMap p.val (g.map.right.hom.toRingHom.comp (periodPolynomial c D)) := by
    let := D.pres.toAmbient.deltaRing p
    let := primeCompletionDelta p (CommAlgCat.of P[D] (Setup.E D.setup p))
    have hr : IsDeltaMap p.val (periodRight c D) :=
      (period_scalars p c.C c.ε D.setup c.roots).2.1
    have hg : IsDeltaMap p.val g.map.right.hom.toRingHom := g.map.right.hom.isDeltaMap
    exact hg.comp (hr.comp (factor_delta p D.setup))
  have hJ (u : periodChartTest c D A φ ⟶ T) : periodIdeal c D ≤
      (frobeniusPreimageIdeal p.val (a (b).q)).comap u.map.right.hom.toRingHom :=
    u.ideal_le.trans (Ideal.comap_mono T.pair.frobenius)
  have hh : g.map.right.hom.toRingHom (periodPolynomial c D (algebraMap S P[D] h)) =
      a (mu p.val c.C c.ε) :=
    (congrArg g.map.right.hom.toRingHom
      (period_scalars p c.C c.ε D.setup c.roots).2.2.2).trans (hs g _)
  have he (s) : g.map.right.hom.toRingHom (periodPolynomial c D (D.setup.x s)) ∈
      frobeniusPreimageIdeal p.val (a (b).q) := by
    apply hJ g
    have hm : D.setup.x s ∈ D.setup.toPresentation.J := by
      rw [Presentation.J, ← D.setup.generates]
      exact Ideal.subset_span (Set.mem_range_self s)
    exact period_carries p c.C c.ε D.setup c.roots D.equations.finite (Ideal.mem_sup_left hm)
  have hξ : a ξ₀ ∈ frobeniusPreimageIdeal p.val (a (b).q) := by
    have h : g.map.right.hom.toRingHom (ι(D) ξ₀) ∈ frobeniusPreimageIdeal p.val (a (b).q) :=
      hJ g (periodIdeal_xi c D)
    rwa [hs] at h
  refine (period_presentation_universal p c.C c.ε D.setup c.roots D.equations.finite a
    (g.map.right.hom.toRingHom.comp (periodPolynomial c D)) _ (receiving_target c T) ha hd hh hξ
    he).unique ?_ ?_
  · exact ⟨f.map.right.hom.isDeltaMap, arrow_scalar c f, hq, hJ f⟩
  · exact ⟨g.map.right.hom.isDeltaMap, arrow_scalar c g, rfl, hJ g⟩

/-- The ring of a period test is the period block itself. -/
private def chartRing : E(D) ≃+* (periodChartTest c D A φ).U.right.obj.carrier :=
  RingEquiv.refl E(D)

private theorem chartRing_scalar (w : W) :
    chartRing c D A φ (ι(D) w) =
      (periodChartTest c D A φ).U.hom.hom.toRingHom w := by rfl

private theorem chartRing_natural {D D' : Chart} (φ : red(D.R) ≃+* A.obj)
    (ψ : red(D'.R) ≃+* A.obj) (u : D ⟶ D') (x : E(D)) :
    chartRing c D' A ψ (((period p c.C c.ε c.roots).map u).hom x) =
      (periodChartMap c D D' A A φ ψ u).map.right.hom.toRingHom (chartRing c D A φ x) :=
  (RingHom.congr_fun (periodChartMap_algebra c A (D := D) (D' := D') (A' := A) φ ψ u) x).symm

end Arrows

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
    (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj)

local notation "t₁" => present c q A φ
local notation "Per" => period p c.C c.ε c.roots

/-- The structure map of the explicit envelopes at a simplex operator is the chart map which
reindexes the blocks of toric variables. -/
private theorem chart_operator {m n : SimplexCategory} (u : m ⟶ n) :
    periodChartMap c ((cech q).obj m) ((cech q).obj n) A A φ φ ((cech q).map u) =
      (@SmallEnvelopes.operator p _ b A t₁ (periodEnvelopes c q A φ) m n u).hom := by
  let := periodEnvelopes c q A φ
  refine periodArrow_ext c ((cech q).obj m) A φ (T := periodChartTest c ((cech q).obj n) A φ)
    _ _ fun j => ?_
  obtain ⟨⟨i, k⟩, rfl⟩ := (finProdFinEquiv (m := m.len + 1) (n := l)).surjective j
  refine (periodChartMap_apply c A (D := (cech q).obj m) (D' := (cech q).obj n) (A' := A)
    φ φ ((cech q).map u) _).trans ?_
  refine Eq.trans ?_ (SmallEnvelopes.operator_apply b A t₁ u i k).symm
  refine congrArg (periodPolynomial c ((cech q).obj n)) ?_
  exact (RingHom.congr_fun (Hab.blockPresentationMap_toRingHom V u.toOrderHom)
    (MvPolynomial.X (finProdFinEquiv (i, k)))).trans
    ((MvPolynomial.rename_X _ _).trans (congrArg MvPolynomial.X (by
      simp only [ToricPresentation.blockIndex, Equiv.symm_apply_apply])))

private theorem chart_operator_apply {m n : SimplexCategory} (u : m ⟶ n)
    (x : E((cech q).obj m)) :
    chartRing c ((cech q).obj n) A φ (((Per).map ((cech q).map u)).hom x) =
      (show periodChartTest c ((cech q).obj m) A φ ⟶ periodChartTest c ((cech q).obj n) A φ from
        (@SmallEnvelopes.operator p _ b A t₁ (periodEnvelopes c q A φ) m n
          u).hom).map.right.hom.toRingHom (chartRing c ((cech q).obj m) A φ x) := by
  rw [← chart_operator c q A φ u]
  exact chartRing_natural c A φ φ ((cech q).map u) x

private def blockRing (m : SimplexCategory) : (cech q ⋙ Per).obj m ≃+*
    ((@SmallEnvelopes.tests p _ b A t₁ (periodEnvelopes c q A φ)).obj m).obj.U.right.obj.carrier :=
  chartRing c ((cech q).obj m) A φ

private theorem blockRing_scalar (m : SimplexCategory) (w : W) :
    blockRing c q A φ m (algebraMap W ((cech q ⋙ Per).obj m) w) =
      ((@SmallEnvelopes.tests p _ b A t₁ (periodEnvelopes c q A φ)).obj
        m).obj.U.hom.hom.toRingHom w :=
  chartRing_scalar c ((cech q).obj m) A φ w

private theorem blockRing_natural {m n : SimplexCategory} (u : m ⟶ n) (x : (cech q ⋙ Per).obj m) :
    blockRing c q A φ n (((cech q ⋙ Per).map u).hom x) =
      ((@SmallEnvelopes.tests p _ b A t₁ (periodEnvelopes c q A φ)).map
        u).hom.map.right.hom.toRingHom (blockRing c q A φ m x) :=
  chart_operator_apply c q A φ u x

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BS Remark 16.16, p. 113. The cosimplicial period
blocks are the small envelope nerve for the family `periodEnvelopes`, by the identity map in
every degree. No existence theorem for small envelopes is used. -/
def explicitNerveIso :
    cech q ⋙ Per ≅ @smallNerve p _ b A t₁ (periodEnvelopes c q A φ) :=
  nerveOfTests (@SmallEnvelopes.tests p _ b A t₁ (periodEnvelopes c q A φ)) (cech q ⋙ Per)
    (blockRing c q A φ) (blockRing_scalar c q A φ) (blockRing_natural c q A φ)

/-- On underlying rings the comparison is the identity in every degree. -/
theorem explicitNerveIso_inv_apply (m : SimplexCategory)
    (x : periodObj p c.C c.ε c.roots ((cech q).obj m)) :
    ((explicitNerveIso c q A φ).inv.app m).hom x = x :=
  nerveOfTests_inv_apply (@SmallEnvelopes.tests p _ b A t₁ (periodEnvelopes c q A φ))
    (cech q ⋙ Per) (blockRing c q A φ) _ _ m x

end Nerve

section ExplicitLimit

variable {D : Type} [CommRing D] (F : Chart ⥤ CommAlgCat.{0} D) {Z : CosimplicialObject Chart}
  {X : SimplexCategory ⥤ CommAlgCat.{0} D}

local notation "chains" => CategoryTheory.Functor.obj
  (Functor.whiskeringRight SimplexCategory Chart _) (F ⋙ modules D) ⋙
    Hab.PeriodNormalization.moduleNormalization D

/-- Normalized toric cochains of a cosimplicial chart, as the derived limit of an isomorphic
algebra nerve. -/
private def explicitLimit (i : Z ⋙ F ≅ X) :
    (NormalizedLimit.liftComplex D).obj ((chains).obj Z) ≅ nerveTotal X :=
  (liftNormalizedFunctor D).mapIso i ≪≫ normalizationLimit X

private theorem explicitLimit_augment (i : Z ⋙ F ≅ X) (z : Cone (levelModules (Z ⋙ F))) :
    toricAugmentation F Z z ≫ (explicitLimit F i).hom =
      nerveAugmentation X ((Cone.postcompose (nerveModulesMap i.hom)).obj z) := by
  refine (congrArg (normalizedAugmentation (Z ⋙ F) z ≫ ·)
    (normalizationLimit_natural i.hom)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ nerveTotalMap i.hom) (normalizationLimit_augmentation _ z)).trans
    (nerveAugmentation_nerveTotalMap i.hom z)

private theorem explicitLimit_change {Y : SimplexCategory ⥤ CommAlgCat.{0} D} (i : Z ⋙ F ≅ X)
    (j : Z ⋙ F ≅ Y) (a : X ⟶ Y) (h : i.hom ≫ a = j.hom) :
    (liftNormalizedMap i.hom ≫ (normalizationLimit X).hom) ≫ nerveTotalMap a =
      (explicitLimit F j).hom := by
  rw [Category.assoc, ← normalizationLimit_natural, ← Category.assoc]
  refine congrArg (· ≫ (normalizationLimit Y).hom) ?_
  exact ((liftNormalizedFunctor D).map_comp i.hom a).symm.trans
    (congrArg (liftNormalizedFunctor D).map h)

end ExplicitLimit

section ExplicitLabelled

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local instance explicitLabelledNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance explicitLabelledComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

variable [PeriodPair c] {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
    (q : Equations V) (A : smoothZ.FullSubcategory)
    (φ : (R ⧸ Ideal.span {algebraMap S R h}) ≃+* A.obj)

local notation "b" => QBase.period c
local notation "Per" => period p c.C c.ε c.roots
local notation "t₁" => present c q A φ

section AnyFamily

variable [SmallEnvelopes (QBase.period c) A (present c q A φ)]
  (i : cech q ⋙ period p c.C c.ε c.roots ≅ smallNerve (QBase.period c) A (present c q A φ))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The normalized cochains of the labelled period
blocks as the derived limit of a small envelope nerve, for any family of small envelopes and any
identification of its nerve with the period blocks. -/
def labelledNOf : labelledPeriod c q ≅ nerveTotal (smallNerve b A t₁) :=
  explicitLimit Per i

/-- Every augmentation of the period diagram gives the corresponding augmentation of the
small nerve by the same identification. -/
theorem labelledNOf_augmentation (z : Cone (levelModules (cech q ⋙ Per))) :
    toricAugmentation Per (cech q) z ≫ (labelledNOf c q A φ i).hom =
      nerveAugmentation (smallNerve b A t₁)
        ((Cone.postcompose (nerveModulesMap i.hom)).obj z) :=
  explicitLimit_augment Per i z

end AnyFamily

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The labelled comparison `labelledN` with the
explicit envelopes `periodEnvelopes` in place of `chosenSmallEnvelopes`. -/
def explicitLabelledN : labelledPeriod c q ≅
    nerveTotal (@smallNerve p _ b A t₁ (periodEnvelopes c q A φ)) :=
  @labelledNOf p _ c _ R _ _ l V q A φ (periodEnvelopes c q A φ) (explicitNerveIso c q A φ)

end ExplicitLabelled

section TaylorRestrict

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local instance taylorRestrictNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance taylorRestrictComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "b" => QBase.period c

section ChosenToExplicit

variable [PeriodPair c] {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
    (q : Equations V) (A : smoothZ.FullSubcategory)
    (φ : (R ⧸ Ideal.span {algebraMap S R h}) ≃+* A.obj)

local notation "t₁" => present c q A φ

private theorem coord_id (j : Fin (present c q A φ).n) :
    ((qTarget (QBase.period c)).map (𝟙 A)).hom ((present c q A φ).coord (QBase.period c) A j) =
      (present c q A φ).coord (QBase.period c) A (id j) := by
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The comparison of the chosen envelopes with the explicit ones. -/
private def chosenToExplicit (m : SimplexCategory) :
    (@SmallEnvelopes.env p _ b A t₁ (chosenSmallEnvelopes c t₁) m).test.obj ⟶
      periodChartTest c ((cech q).obj m) A φ :=
  (@smallSubstitution p _ b A A t₁ t₁ (chosenSmallEnvelopes c t₁) (periodEnvelopes c q A φ)
    (𝟙 A) id (coord_id c q A φ) m).hom

private theorem chosenToExplicit_comp (m : SimplexCategory) :
    (show periodChartTest c ((cech q).obj m) A φ ⟶ _ from (blockIso c q A φ m).hom.hom) ≫
      chosenToExplicit c q A φ m = 𝟙 _ := by
  refine periodArrow_ext c ((cech q).obj m) A φ (T := periodChartTest c ((cech q).obj m) A φ)
    _ _ fun j => ?_
  obtain ⟨⟨i, k⟩, rfl⟩ := (finProdFinEquiv (m := m.len + 1) (n := l)).surjective j
  refine (TauCeti.Prism.Hom.comp_apply (chosenToExplicit c q A φ m).map.right.hom
    (blockIso c q A φ m).hom.hom.map.right.hom _).trans ?_
  refine (congrArg (chosenToExplicit c q A φ m).map.right.hom.toRingHom
    (blockIso_hom_apply c q A φ m i k)).trans ?_
  refine (@smallSubstitution_apply p _ b A A t₁ t₁ (chosenSmallEnvelopes c t₁)
    (periodEnvelopes c q A φ) (𝟙 A) id (coord_id c q A φ) m i k).trans ?_
  exact (TauCeti.Prism.Hom.id_apply
    (periodChartTest c ((cech q).obj m) A φ).U.right.obj.prism _).symm

private theorem chosenToExplicit_apply (m : SimplexCategory)
    (x : periodObj p c.C c.ε c.roots ((cech q).obj m)) :
    (chosenToExplicit c q A φ m).map.right.hom.toRingHom
      ((blockIso c q A φ m).hom.hom.map.right.hom.toRingHom (chartRing c _ A φ x)) =
        chartRing c _ A φ x := by
  have h := congrArg (fun f => f.map.right.hom.toRingHom (chartRing c _ A φ x))
    (chosenToExplicit_comp c q A φ m)
  exact (TauCeti.Prism.Hom.comp_apply (chosenToExplicit c q A φ m).map.right.hom
    (blockIso c q A φ m).hom.hom.map.right.hom _).symm.trans (h.trans (TauCeti.Prism.Hom.id_apply
    (periodChartTest c ((cech q).obj m) A φ).U.right.obj.prism _))

private theorem blockNerveIso_explicit :
    (blockNerveIso c q A φ).hom ≫
      @smallNerveSubstitution p _ b A A t₁ t₁ (chosenSmallEnvelopes c t₁)
        (periodEnvelopes c q A φ) (𝟙 A) id (coord_id c q A φ) =
      (explicitNerveIso c q A φ).hom := by
  apply NatTrans.ext
  funext m
  apply nerveAlgebra_ext
  refine RingHom.ext fun x => ?_
  have hb : ((blockNerveIso c q A φ).hom.app m).hom.toRingHom =
      (blockIso c q A φ m).hom.hom.map.right.hom.toRingHom :=
    (congrArg (fun f => f.hom.toRingHom) (blockNerveIso_hom_app c q A φ m)).trans
      (blockAlgebraIso_hom c q A φ m)
  exact (congrArg (chosenToExplicit c q A φ m).map.right.hom.toRingHom
    (RingHom.congr_fun hb x)).trans (chosenToExplicit_apply c q A φ m x)

end ChosenToExplicit

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BS Remark 16.16, p. 113. On every labelled period
presentation, `taylorQ` restricts to the labelled comparison on the explicit envelopes
`periodEnvelopes`. (`taylorQ` itself is constructed upstream from `chosenSmallEnvelopes`.) -/
theorem taylorQ_restrict_periodEnvelopes (X : PeriodBasis) :
    (taylorQ c).hom.app X.A ≫ @smallRes p _ (QBase.period c) X.A (present c X.q X.A X.φ)
        (periodEnvelopes c X.q X.A X.φ) =
      (labelledComparison c X.q X.A X.φ).hom ≫ (explicitLabelledN c X.q X.A X.φ).hom := by
  have hnerve : (periodBlockNerveIso c X.q X.A X.φ).hom = (explicitNerveIso c X.q X.A X.φ).hom := by
    apply NatTrans.ext
    funext m
    have hi : ((periodBlockNerveIso c X.q X.A X.φ).hom.app m) ≫
        ((explicitNerveIso c X.q X.A X.φ).inv.app m) = 𝟙 _ := by
      apply nerveAlgebra_ext
      refine RingHom.ext fun x => ?_
      change ((explicitNerveIso c X.q X.A X.φ).inv.app m).hom
        (((periodBlockNerveIso c X.q X.A X.φ).hom.app m).hom x) = x
      exact (congrArg ((explicitNerveIso c X.q X.A X.φ).inv.app m).hom
        ((congrArg (fun f => f.hom x) (periodBlockNerveIso_hom_app c X.q X.A X.φ m)).trans
          (periodBlockAlgebraIso_hom_apply c X.q X.A X.φ m x))).trans
        (explicitNerveIso_inv_apply c X.q X.A X.φ m x)
    exact (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id_app (explicitNerveIso c X.q X.A X.φ) m).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hi).trans (Category.id_comp _))))
  have hN : (periodLabelledN c X.q X.A X.φ).hom = (explicitLabelledN c X.q X.A X.φ).hom := by
    rw [periodLabelledN_hom, hnerve]
    rfl
  exact (taylorQ_restrict_period c X).trans (congrArg (_ ≫ ·) hN)

end TaylorRestrict

section GaussianEval

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)

local notation "kU" => Gaussian.frame.units.card
local notation "W" => WittVector l.val (PreTilt (valuationRing c.C) l.val)

local instance gaussianEvalNonunit : Fact ¬IsUnit (l.val : valuationRing c.C) := c.nonunit
local instance gaussianEvalComplete :
    IsAdicComplete (Ideal.span {(l.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "P₀" => framePolynomial (QBase.period c) Gaussian.frame
local notation "PG" => present c gaussianEquations Gaussian.algebra gaussianBaseEquiv
local notation "test₀" => periodTest c gaussianEquations Gaussian.algebra gaussianBaseEquiv ⦋0⦌
local notation "src" => CategoryTheory.Functor.obj
  (NormalizedLimit.liftComplex (QBase.ring (QBase.period c)))
    (CategoryTheory.Functor.obj (CochainComplex.single₀ _)
      (ModuleCat.of (QBase.ring (QBase.period c)) (QBase.ring (QBase.period c))))

variable [SmallEnvelopes (QBase.period c) Gaussian.algebra
    (present c gaussianEquations Gaussian.algebra gaussianBaseEquiv)]
  (i : cech gaussianEquations ⋙ period l c.C c.ε c.roots ≅
    smallNerve (QBase.period c) Gaussian.algebra
      (present c gaussianEquations Gaussian.algebra gaussianBaseEquiv))

/-- The substitution from the frame nerve to a small nerve of `gaussianPeriodBasis`,
sending the frame coordinates to the first labels. -/
@[expose] def explicitFrameSubst [SmallEnvelopes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame)] :
    smallNerve (QBase.period c) Gaussian.algebra P₀ ⟶ smallNerve (QBase.period c) Gaussian.algebra PG :=
  smallNerveSubstitution (𝟙 Gaussian.algebra) (Fin.castAdd gaussianBaseBasis.l)
    (gaussianPeriodBasis_coord c)

private theorem explicit_smallRes [SmallEnvelopes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame)] :
    smallRes (QBase.period c) Gaussian.algebra PG =
      smallRes (QBase.period c) Gaussian.algebra P₀ ≫ nerveTotalMap (explicitFrameSubst c) := by
  have h := smallRes_substitution (B := QBase.period c) (t := P₀) (s := PG) (𝟙 Gaussian.algebra)
    (Fin.castAdd gaussianBaseBasis.l) (gaussianPeriodBasis_coord c)
  rwa [CategoryTheory.Functor.map_id, Category.id_comp] at h

/-- `qTestLift` does not see the restriction of the point along the identity. -/
private theorem qTestLift_pull_id (hl : l.val = 3)
    (E : ((qPoints (QBase.period c)).obj (op Gaussian.algebra)).Elements) :
    qTestLift c hl ((NatTrans.mapElements ((qPoints (QBase.period c)).map
      (𝟙 Gaussian.algebra).op)).obj E) = qTestLift c hl E := by
  refine (qTestLift_unique c hl E (qTestLift c hl ((NatTrans.mapElements ((qPoints
    (QBase.period c)).map (𝟙 Gaussian.algebra).op)).obj E)) fun x => ?_)
  refine (qTestLift_reduce c hl _ x).trans ?_
  have hpt : ((qPoints (QBase.period c)).map (𝟙 Gaussian.algebra).op).app E.1 E.2 = E.2 := by
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  exact congrArg (fun u => qPointHom (.period c) (R := Gaussian.algebra) (E := E.obj) u
    (integralInput (.period c) Gaussian.algebra x)) hpt

private theorem explicitCone_subst [SmallEnvelopes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame)] (hl : l.val = 3) (x : GaussA) :
    ((Cone.postcompose (nerveModulesMap (explicitFrameSubst c))).obj
        (qTestLiftConeOf c hl (SmallEnvelopes.tests (QBase.period c) Gaussian.algebra P₀) x)).π =
      (qTestLiftConeOf c hl (SmallEnvelopes.tests (QBase.period c) Gaussian.algebra PG) x).π := by
  ext n : 2
  apply LinearMap.ext_ring
  let f := smallSubstitution (t := P₀) (s := PG) (𝟙 Gaussian.algebra)
    (Fin.castAdd gaussianBaseBasis.l) (gaussianPeriodBasis_coord c) n
  have hn := RingHom.congr_fun (qTestLift_natural c hl f) x
  rw [qTestLift_pull_id] at hn
  change ((nerveModulesMap (explicitFrameSubst c)).app n).hom
      ((LinearMap.toSpanSingleton (QBase.period c).ring
        ((levelModules (IntegralQPeriod.coefficients
          (SmallEnvelopes.tests (QBase.period c) Gaussian.algebra P₀))).obj n)
        (qTestLift c hl ((SmallEnvelopes.tests (QBase.period c) Gaussian.algebra P₀).obj n) x)) 1) =
    (LinearMap.toSpanSingleton (QBase.period c).ring
        ((levelModules (IntegralQPeriod.coefficients
          (SmallEnvelopes.tests (QBase.period c) Gaussian.algebra PG))).obj n)
        (qTestLift c hl ((SmallEnvelopes.tests (QBase.period c) Gaussian.algebra PG).obj n) x)) 1
  erw [LinearMap.toSpanSingleton_apply_one, LinearMap.toSpanSingleton_apply_one]
  exact hn

private theorem explicitAug_congr {D : Type} [CommRing D] {X : SimplexCategory ⥤ CommAlgCat.{0} D}
    (pt : ModuleCat.{0} D) {π π' : (Functor.const SimplexCategory).obj pt ⟶ levelModules X}
    (h : π = π') : nerveAugmentation X ⟨pt, π⟩ = nerveAugmentation X ⟨pt, π'⟩ := by
  rw [h]

private theorem explicit_cancel {C : Type*} [Category* C] {X Y Z T : C} (a : X ⟶ Z)
    (r : Y ⟶ Z) [IsIso r] (n : Z ⟶ T) : (a ≫ (asIso r).inv) ≫ r ≫ n = a ≫ n := by
  rw [asIso_inv, Category.assoc, IsIso.inv_hom_id_assoc]

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16. The q-site class `qSiteMorph x`,
restricted to any small nerve of `gaussianPeriodBasis`, is the derived augmentation of
the `qTestLift` cone of `x` on that nerve. -/
theorem qSiteMorph_smallRes_explicit [SmallEnvelopes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame)]
    [IsIso (smallRes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame))] (hl : l.val = 3) (x : GaussA) :
    qSiteMorph c hl x ≫ smallRes (QBase.period c) Gaussian.algebra PG =
      nerveAugmentation (smallNerve (QBase.period c) Gaussian.algebra PG)
        (qTestLiftConeOf c hl (SmallEnvelopes.tests (QBase.period c) Gaussian.algebra PG) x) := by
  rw [explicit_smallRes]
  refine (explicit_cancel _ _ _).trans ?_
  exact (nerveAugmentation_nerveTotalMap _ _).trans
    (explicitAug_congr _ (explicitCone_subst c hl x))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. The `qTestLift` cone of `x`
on the labelled period blocks, through an identification `i` of the blocks with a small nerve. -/
@[expose] def blockConeOf (hl : l.val = 3) (x : GaussA) :
    Cone (levelModules (cech gaussianEquations ⋙ period l c.C c.ε c.roots)) :=
  (Cone.postcompose (nerveModulesMap i.inv)).obj
      (qTestLiftConeOf c hl (SmallEnvelopes.tests (QBase.period c) Gaussian.algebra PG) x)

private theorem blockConeOf_postcompose (hl : l.val = 3) (x : GaussA) :
    ((Cone.postcompose (nerveModulesMap i.hom)).obj (blockConeOf c i hl x)).π =
      (qTestLiftConeOf c hl (SmallEnvelopes.tests (QBase.period c) Gaussian.algebra PG) x).π := by
  have e : nerveModulesMap i.inv ≫ nerveModulesMap i.hom = 𝟙 _ := by
    unfold nerveModulesMap
    exact (Functor.whiskerRight_comp _ _ _).symm.trans
      ((congrArg (fun a => Functor.whiskerRight a _) (Iso.inv_hom_id _)).trans
        (Functor.whiskerRight_id' _))
  exact (Category.assoc _ _ _).trans ((congrArg _ e).trans (Category.comp_id _))

/-- The zeroth leg of `blockConeOf x` at `1` is `qTestLift` of `x` on the zeroth pointed test of
the family, read in the zeroth period block. -/
theorem blockConeOf_zero_one (hl : l.val = 3) (x : GaussA) :
    ((blockConeOf c i hl x).π.app ⦋0⦌).hom (1 : (QBase.period c).ring) =
      (i.inv.app ⦋0⦌).hom
        (qTestLift c hl ((SmallEnvelopes.tests (QBase.period c) Gaussian.algebra PG).obj ⦋0⦌) x) := by
  refine congrArg (i.inv.app ⦋0⦌).hom ?_
  exact one_smul (QBase.period c).ring _

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104; BS Remark 16.16. For any map
`e` from Taylor sections to q-site sections with the restriction equation on a small
nerve of `gaussianPeriodBasis`, the equation `y ≫ e = m ≫ qSiteMorph x` can be checked on the
labelled period cochains. -/
theorem taylorQ_restrict_eval_iff [SmallEnvelopes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame)]
    [IsIso (smallRes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame))] (hl : l.val = 3) (x : GaussA)
    (e : (taylorOverPeriod c).obj Gaussian.algebra ⟶
      (qSections (QBase.period c)).obj Gaussian.algebra)
    (he : e ≫ smallRes (QBase.period c) Gaussian.algebra PG =
      (labelledComparison c gaussianEquations Gaussian.algebra gaussianBaseEquiv).hom ≫
        (labelledNOf c gaussianEquations Gaussian.algebra gaussianBaseEquiv i).hom)
    (y : src ⟶ (taylorOverPeriod c).obj Gaussian.algebra) (m : src ⟶ src) :
    y ≫ e = m ≫ qSiteMorph c hl x ↔
      y ≫ (labelledComparison c gaussianEquations Gaussian.algebra gaussianBaseEquiv).hom =
        m ≫ toricAugmentation (period l c.C c.ε c.roots) (cech gaussianEquations)
          (blockConeOf c i hl x) := by
  have : IsIso (smallRes (QBase.period c) Gaussian.algebra PG) :=
    smallRes_isIso_period c Gaussian.algebra PG
  have hR : m ≫ qSiteMorph c hl x ≫ smallRes (QBase.period c) Gaussian.algebra PG =
      (m ≫ toricAugmentation (period l c.C c.ε c.roots) (cech gaussianEquations)
        (blockConeOf c i hl x)) ≫
        (labelledNOf c gaussianEquations Gaussian.algebra gaussianBaseEquiv i).hom := by
    rw [qSiteMorph_smallRes_explicit]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (m ≫ ·) ?_
    exact ((labelledNOf_augmentation c gaussianEquations Gaussian.algebra
      gaussianBaseEquiv i _).trans
        (explicitAug_congr _ (blockConeOf_postcompose c i hl x))).symm
  have hL := (Category.assoc y e _).trans ((congrArg (y ≫ ·) he).trans (Category.assoc _ _ _).symm)
  constructor
  · intro h
    apply (cancel_mono
      (labelledNOf c gaussianEquations Gaussian.algebra gaussianBaseEquiv i).hom).mp
    exact hL.symm.trans ((congrArg (· ≫ smallRes (QBase.period c) Gaussian.algebra PG) h).trans
      ((Category.assoc _ _ _).trans hR))
  · intro h
    apply (cancel_mono (smallRes (QBase.period c) Gaussian.algebra PG)).mp
    exact hL.trans ((congrArg (· ≫ (labelledNOf c gaussianEquations Gaussian.algebra
      gaussianBaseEquiv i).hom) h).trans (hR.symm.trans (Category.assoc _ _ _).symm))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. If the degree-0 value of
`rightEvalChain` on the toric element `xt` is `qTestLift x` on the zeroth test, the labelled comparison of the
corresponding Taylor cocycle is `rightEvalScalar c` times the augmentation of
`blockConeOf x`. -/
theorem labelledComparison_eval_of_leg (hl : l.val = 3) (x : GaussA)
    (xt : (Affine.finiteCech gaussianToric).obj ⦋0⦌)
    (hxt : ((Affine.finiteCech gaussianToric).map (SimplexCategory.δ 0)).hom xt =
      ((Affine.finiteCech gaussianToric).map (SimplexCategory.δ 1)).hom xt)
    (y : PeriodLabels.taylorZeroCocycles Gaussian.algebra)
    (hy : ((Affine.liftMap gaussianToric Gaussian.algebra gaussianBaseEquiv).app ⦋0⦌).hom
      xt = y.val.val)
    (hC : (((rightEvalChain c gaussianEquations (toricZeroChain gaussianToric xt hxt)).f 0)
      (rightEvalGen c)).val = (i.inv.app ⦋0⦌).hom
        (qTestLift c hl ((SmallEnvelopes.tests (QBase.period c) Gaussian.algebra PG).obj ⦋0⦌) x)) :
    (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
        (PeriodLabels.taylorDegZeroMorph c Gaussian.algebra y) ≫
      (labelledComparison c gaussianEquations Gaussian.algebra gaussianBaseEquiv).hom =
    (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
        ((rightEvalScalar c • 𝟙 (CoherentChange.unitSingle W)) ≫ (rightEvalUnitIso c).inv) ≫
      toricAugmentation (period l c.C c.ε c.roots) (cech gaussianEquations)
        (blockConeOf c i hl x) := by
  let a := NormalizedLimit.augment (blockConeOf c i hl x)
  have ha : ((rightEvalChain c gaussianEquations (toricZeroChain gaussianToric xt hxt)).f 0)
      (rightEvalGen c) = (a.f 0) (1 : W) := by
    apply Subtype.ext
    refine (hC.trans (blockConeOf_zero_one c i hl x).symm).trans ?_
    exact (ConcreteCategory.congr_hom (NormalizedLimit.augment_f (blockConeOf c i hl x))
      (1 : (QBase.period c).ring)).symm
  have hT := taylorDegZeroMorph_commonPeriodComparison c gaussianEquations Gaussian.algebra
    gaussianBaseEquiv xt hxt y hy
  have hE := rightEval_finitePeriodComparison_eq c gaussianEquations xt hxt a ha
  refine ((CategoryTheory.Functor.map_comp _ _ _).symm.trans ?_).trans
    (CategoryTheory.Functor.map_comp _ _ _)
  exact congrArg (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
    (hT.trans (hE.trans (Category.assoc _ _ _).symm))

/-- The explicit envelopes `periodEnvelopes` for the labelled presentation `gaussianPeriodBasis`
of the Gaussian algebra. -/
@[expose, instance_reducible] def gaussianLabelEnvelopes (c : Cyclo l) [PeriodPair c] :
    SmallEnvelopes (QBase.period c) Gaussian.algebra
      (present c gaussianEquations Gaussian.algebra gaussianBaseEquiv) :=
  periodEnvelopes c gaussianEquations Gaussian.algebra gaussianBaseEquiv

/-- Identifications of the Gaussian period blocks with the nerve of a given family of small
envelopes. -/
@[expose, reducible] def GaussianBlockIdent (c : Cyclo l) [PeriodPair c]
    (E : SmallEnvelopes (QBase.period c) Gaussian.algebra
      (present c gaussianEquations Gaussian.algebra gaussianBaseEquiv)) : Type :=
  cech gaussianEquations ⋙ period l c.C c.ε c.roots ≅
    @smallNerve l _ (QBase.period c) Gaussian.algebra
      (present c gaussianEquations Gaussian.algebra gaussianBaseEquiv) E

/-- The value `qTestLift x` on the zeroth pointed test of the family, read in the zeroth period
block through the identification `i`. -/
@[expose, reducible] def blockLiftOf (hl : l.val = 3) (x : GaussA) :
    (cech gaussianEquations ⋙ period l c.C c.ε c.roots).obj ⦋0⦌ :=
  (i.inv.app ⦋0⦌).hom
    (qTestLift c hl ((SmallEnvelopes.tests (QBase.period c) Gaussian.algebra PG).obj ⦋0⦌) x)

/-- `explicitNerveIso` for the labelled presentation of the Gaussian algebra. -/
@[expose, reducible] def gaussianLabelIdent (c : Cyclo l) [PeriodPair c] :
    GaussianBlockIdent c (gaussianLabelEnvelopes c) :=
  explicitNerveIso c gaussianEquations Gaussian.algebra gaussianBaseEquiv

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. `explicitLabelledN` for the labelled presentation
of the Gaussian algebra. -/
@[expose, reducible] def gaussianLabelledN (c : Cyclo l) [PeriodPair c] :
    labelledPeriod c gaussianEquations ≅
      nerveTotal (@smallNerve l _ (QBase.period c) Gaussian.algebra
        (present c gaussianEquations Gaussian.algebra gaussianBaseEquiv)
        (gaussianLabelEnvelopes c)) :=
  explicitLabelledN c gaussianEquations Gaussian.algebra gaussianBaseEquiv

end GaussianEval

section LegValues

open _root_.Masullo.ADII.Affine _root_.Masullo.ADII.EtaleSection

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)

local instance legValuesNonunit : Fact ¬IsUnit (l.val : valuationRing c.C) := c.nonunit
local instance legValuesComplete :
    IsAdicComplete (Ideal.span {(l.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "Stg" => _root_.Masullo.ADII.Affine.stage Gaussian.algebra gaussianUnitStage
local notation "fib" => _root_.Masullo.ADII.Affine.fiberEquiv Gaussian.algebra
local notation "D₀" => Functor.obj (cech gaussianEquations) ⦋0⦌

/-- The parameter `q` is `1` in the special fibre. -/
private theorem red_X {R : Type} [CommRing R] [Algebra S R] :
    Ideal.Quotient.mk (Ideal.span {algebraMap S R h}) (algebraMap S R Polynomial.X) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {algebraMap S R h})), Ideal.Quotient.eq,
    ← map_one (algebraMap S R), ← map_sub]
  exact Ideal.subset_span rfl

/-- The `0`-th block evaluates each block variable at the original variable. -/
private theorem blocks_zero_ε_X {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (V : ToricPresentation e R) (j : Fin (0 + 1)) (i : Fin e) :
    (V.blocks 0).ε (MvPolynomial.X (finProdFinEquiv (j, i))) = V.ε (MvPolynomial.X i) := by
  rw [V.blocks_eval, ToricPresentation.blockEval, MvPolynomial.aeval_X, Equiv.symm_apply_apply]

/-- The completed Taylor image on the `0`-th Gaussian block, as a ring map into the period block. -/
private def legΦ : (finiteCech gaussianToric).obj ⦋0⦌ →+* periodObj l c.C c.ε c.roots D₀ :=
  (periodRight c D₀).comp ((taylorEquiv l D₀).symm.toRingHom.comp
    ((Scholze.completionUnit l).app ((finiteCech gaussianToric).obj ⦋0⦌)).hom.toRingHom)

/-- `legΦ` followed by the augmentation. -/
private def legΨ : (finiteCech gaussianToric).obj ⦋0⦌ →+* (qTarget (QBase.period c)).obj Gaussian.algebra :=
  (periodAugmentation c D₀ Gaussian.algebra gaussianBaseEquiv).comp (legΦ c)

/-- `legΨ` on the unit stage, through `gaussianUnitSubst`. -/
private def legΨS : (finiteCech Stg).obj ⦋0⦌ →+* (qTarget (QBase.period c)).obj Gaussian.algebra :=
  (legΨ c).comp (gaussianUnitSubst.app ⦋0⦌).hom.toRingHom

/-- The reduction of the constant lift `S ⊗ A` followed by the integral input. -/
private def legκ : S ⊗[ℤ] Gaussian.algebra.obj →+* (qTarget (QBase.period c)).obj Gaussian.algebra :=
  (integralInput (QBase.period c) Gaussian.algebra).comp ((fib).toRingHom.comp (Ideal.Quotient.mk _))

private theorem legΨ_polynomial (z : MvPolynomial (Fin ((0 + 1) * (Gaussian.frame.units.card +
      gaussianBaseBasis.l))) S) :
    legΨ c ((gaussianToric.blocks 0).polynomial z) = integralInput (QBase.period c) Gaussian.algebra
      (gaussianBaseEquiv (Ideal.Quotient.mk _ ((gaussianToric.blocks 0).ε z))) :=
  periodAugmentation_taylor_polynomial c D₀ Gaussian.algebra gaussianBaseEquiv z

/-- `legΨ` sends the completed parameter of the `0`-th Gaussian block to `1`. -/
private theorem legΨ_param :
    legΨ c ((gaussianToric.blocks 0).polynomial (MvPolynomial.C Polynomial.X)) = 1 := by
  rw [legΨ_polynomial, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, red_X, map_one, map_one]

private theorem legκ_param :
    legκ c (algebraMap S (S ⊗[ℤ] Gaussian.algebra.obj) Polynomial.X) = 1 := by
  rw [legκ, RingHom.comp_apply, RingHom.comp_apply, red_X, map_one, map_one]

private theorem legΨS_param :
    legΨS c (((Stg).blocks 0).polynomial (MvPolynomial.C Polynomial.X)) = 1 := by
  rw [← coefficient_algebraMap]
  exact (congrArg (legΨ c) ((gaussianUnitSubst.app ⦋0⦌).hom.commutes _)).trans
    ((congrArg (legΨ c) (coefficient_algebraMap (gaussianToric.blocks 0) Polynomial.X)).trans
      (legΨ_param c))

private theorem legΨS_X (j : Fin (0 + 1)) (i : Fin gaussianUnitStage.val.card) :
    legΨS c (((Stg).blocks 0).polynomial (MvPolynomial.X (finProdFinEquiv (j, i)))) =
      legκ c (((Stg).blocks 0).ε (MvPolynomial.X (finProdFinEquiv (j, i)))) := by
  have hs := substitution_X (Stg) gaussianToric
    (gaussianBaseEquiv.symm.toRingHom.comp (fib).toRingHom)
    (fun w => Fin.castAdd gaussianBaseBasis.l (gaussianUnitIndex w)) gaussianUnitSubst_labels 0 j i
  have hl := congrArg gaussianBaseEquiv (gaussianUnitSubst_labels i)
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply] at hl
  refine (congrArg (legΨ c) hs).trans ?_
  rw [legΨ_polynomial, blocks_zero_ε_X, blocks_zero_ε_X, legκ, RingHom.comp_apply,
    RingHom.comp_apply, ← hl]

private theorem legΨS_polynomial (z : MvPolynomial (Fin ((0 + 1) * gaussianUnitStage.val.card)) S) :
    legΨS c (((Stg).blocks 0).polynomial z) = legκ c (((Stg).blocks 0).ε z) := by
  suffices h : (legΨS c).comp ((Stg).blocks 0).polynomial =
      (legκ c).comp ((Stg).blocks 0).ε.toRingHom from RingHom.congr_fun h z
  apply MvPolynomial.ringHom_ext
  · intro r
    have hc : ((legΨS c).comp ((Stg).blocks 0).polynomial).comp MvPolynomial.C =
        ((legκ c).comp ((Stg).blocks 0).ε.toRingHom).comp MvPolynomial.C := by
      apply Polynomial.ringHom_ext
      · intro a
        exact RingHom.congr_fun (RingHom.ext_int
          ((((legΨS c).comp ((Stg).blocks 0).polynomial).comp MvPolynomial.C).comp Polynomial.C)
          ((((legκ c).comp ((Stg).blocks 0).ε.toRingHom).comp MvPolynomial.C).comp
            Polynomial.C)) a
      · refine (legΨS_param c).trans ?_
        refine Eq.trans ?_ (congrArg (legκ c) (MvPolynomial.algebraMap_eq (R := S)
          (σ := Fin ((0 + 1) * gaussianUnitStage.val.card)) ▸ (((Stg).blocks 0).ε.commutes
            Polynomial.X)).symm)
        exact (legκ_param c).symm
    exact RingHom.congr_fun hc r
  · intro t
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective t
    exact legΨS_X c j i

private theorem legκ_h : legκ c (algebraMap S (S ⊗[ℤ] Gaussian.algebra.obj) h) = 0 := by
  rw [legκ, RingHom.comp_apply, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero, map_zero]

/-- `legΨS` kills the reduction ideal `(h, J)` of the `0`-th block of the unit stage. -/
private theorem legΨS_redIdeal : redIdeal ((Stg).blocks 0) ≤ RingHom.ker (legΨS c) := by
  unfold redIdeal
  refine Ideal.map_le_iff_le_comap.mpr (sup_le ?_ ?_)
  · intro z hz
    exact Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ((legΨS_polynomial c z).trans
      ((congrArg (legκ c) (RingHom.mem_ker.mp hz)).trans (map_zero _))))
  · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    exact Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ((legΨS_polynomial c _).trans
      ((congrArg (legκ c) (((Stg).blocks 0).ε.commutes h)).trans (legκ_h c))))

/-- The Gaussian root is one of the labels of the unit stage. -/
private theorem gaussZ_mem_unitStage : gaussZ ∈ gaussianUnitStage.val := by
  classical
  obtain ⟨u, i, -, hi, hU⟩ := Gaussian.unit_labels
  refine Finset.mem_image.mpr ⟨i, ?_, hi⟩
  rw [hU]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- On the étale constant lift of `z`, `legΨS` is the integral input of `z`. -/
private theorem legΨS_stageSection :
    legΨS c (EtaleSection.stageSection Gaussian.algebra gaussianAlgebra_etale gaussianUnitStage
      gaussZ) = integralInput (QBase.period c) Gaussian.algebra gaussZ := by
  let i₀ := gaussianUnitStage.val.equivFin ⟨gaussZ, gaussZ_mem_unitStage⟩
  have hi₀ : (gaussianUnitStage.val.equivFin.symm i₀).val = gaussZ :=
    congrArg Subtype.val (Equiv.symm_apply_apply _ _)
  let z := MvPolynomial.X (R := S) (finProdFinEquiv ((0 : Fin (0 + 1)), i₀))
  have hε : ((Stg).blocks 0).ε z = (1 : S) ⊗ₜ[ℤ] gaussZ :=
    (blocks_zero_ε_X _ _ _).trans ((stage_eval _ _ _).trans
      (congrArg (fun a => (1 : S) ⊗ₜ[ℤ] a) hi₀))
  let s := etaleSection (constantLift_etale Gaussian.algebra gaussianAlgebra_etale) ((Stg).blocks 0)
  have hsec := etaleSection_isSection (constantLift_etale Gaussian.algebra gaussianAlgebra_etale)
    ((Stg).blocks 0) z
  have hdiff : legΨS c (s (((Stg).blocks 0).ε z)) = legΨS c (((Stg).blocks 0).polynomial z) :=
    sub_eq_zero.mp ((map_sub (legΨS c) _ _).symm.trans
      (legΨS_redIdeal c (Ideal.Quotient.eq.mp hsec)))
  refine (congrArg (fun y => legΨS c (s y)) hε.symm).trans
    (hdiff.trans ((legΨS_polynomial c z).trans ?_))
  exact (congrArg (legκ c) (blocks_zero_ε_X _ _ _)).trans
    (congrArg (integralInput (QBase.period c) Gaussian.algebra)
      ((stage_label _ _ _).trans hi₀))

local notation "test₀" => periodTest c gaussianEquations Gaussian.algebra gaussianBaseEquiv ⦋0⦌

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. The completed Taylor image
of the toric Gaussian root on the `0`-th period block is `qTestLift` of `z`. -/
private theorem legΦ_gaussianToricZ (hl : l.val = 3) :
    legΦ c gaussianToricZ = qTestLift c hl (test₀) gaussZ := by
  let g : GaussA →+* periodObj l c.C c.ε c.roots D₀ := (legΦ c).comp
    ((gaussianUnitSubst.app ⦋0⦌).hom.toRingHom.comp
      (EtaleSection.stageSection Gaussian.algebra gaussianAlgebra_etale gaussianUnitStage))
  have hg : g = qTestLift c hl (test₀) := by
    refine qTestLift_unique c hl (test₀) g fun x => ?_
    suffices h : (Ideal.Quotient.mk (periodIdeal c D₀)).comp g =
        (qPointHom (.period c) (R := Gaussian.algebra) (E := (test₀).obj)
          (test₀).val).toRingHom.comp (integralInput (.period c) Gaussian.algebra) from
      RingHom.congr_fun h x
    apply AdjoinRoot.ringHom_ext
    · apply IsLocalization.ringHom_ext (.powers (((2 : ℕ+) : ℕ) : ℤ))
      exact RingHom.ext_int _ _
    · exact (periodResidue c D₀ Gaussian.algebra gaussianBaseEquiv).eq_symm_apply.mpr
        (legΨS_stageSection c)
  exact RingHom.congr_fun hg gaussZ

/-- The chain-level evaluation of the toric unit is `qTestLift 1` on the zeroth block. -/
theorem rightEvalChain_one_eq_qTestLift (hl : l.val = 3) :
    (((rightEvalChain c gaussianEquations (toricZeroChain gaussianToric 1
      (one_horizontal gaussianToric))).f 0) (rightEvalGen c)).val = qTestLift c hl (test₀) 1 :=
  (rightEvalChain_zero_val c gaussianEquations 1 (one_horizontal gaussianToric)).trans
    ((map_one (legΦ c)).trans (map_one (qTestLift c hl (test₀))).symm)

/-- The chain-level evaluation of the toric Gaussian root is `qTestLift z` on the zeroth block. -/
theorem rightEvalChain_gaussZ_eq_qTestLift (hl : l.val = 3) :
    (((rightEvalChain c gaussianEquations (toricZeroChain gaussianToric gaussianToricZ
      gaussianToricZ_horizontal)).f 0) (rightEvalGen c)).val = qTestLift c hl (test₀) gaussZ :=
  (rightEvalChain_zero_val c gaussianEquations gaussianToricZ gaussianToricZ_horizontal).trans
    (legΦ_gaussianToricZ c hl)

end LegValues

section ExplicitLegs

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)

local instance explicitLegsNonunit : Fact ¬IsUnit (l.val : valuationRing c.C) := c.nonunit
local instance explicitLegsComplete :
    IsAdicComplete (Ideal.span {(l.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "envs" => periodEnvelopes c gaussianEquations Gaussian.algebra gaussianBaseEquiv
local notation "niso" => explicitNerveIso c gaussianEquations Gaussian.algebra gaussianBaseEquiv

/-- The zeroth test of `periodEnvelopes` is the zeroth period block, with the identity
comparison: the cone-leg condition for the unit. -/
private theorem explicitLeg_one (hl : l.val = 3) :
    (((rightEvalChain c gaussianEquations (toricZeroChain gaussianToric 1
      (one_horizontal gaussianToric))).f 0) (rightEvalGen c)).val =
      ((niso).inv.app ⦋0⦌).hom (qTestLift c hl ((@SmallEnvelopes.tests l _ (QBase.period c)
        Gaussian.algebra _ (envs)).obj ⦋0⦌) 1) :=
  (rightEvalChain_one_eq_qTestLift c hl).trans
    (explicitNerveIso_inv_apply c gaussianEquations Gaussian.algebra gaussianBaseEquiv ⦋0⦌ _).symm

private theorem explicitLeg_gaussZ (hl : l.val = 3) :
    (((rightEvalChain c gaussianEquations (toricZeroChain gaussianToric gaussianToricZ
      gaussianToricZ_horizontal)).f 0) (rightEvalGen c)).val =
      ((niso).inv.app ⦋0⦌).hom (qTestLift c hl ((@SmallEnvelopes.tests l _ (QBase.period c)
        Gaussian.algebra _ (envs)).obj ⦋0⦌) gaussZ) :=
  (rightEvalChain_gaussZ_eq_qTestLift c hl).trans
    (explicitNerveIso_inv_apply c gaussianEquations Gaussian.algebra gaussianBaseEquiv ⦋0⦌ _).symm

end ExplicitLegs

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

local instance periodEnvelopePrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

section Calibration

variable (d : PeriodData 2 three)

local instance periodEnvelopeW : CommRing d.W := PeriodData.instCommRingW d

/-- The canonical period pair `instPeriodPairCyclo`, pinned for the cyclotomic data at `p = 3`. -/
local instance periodEnvelopePair : PeriodPair (cyclo d) := instPeriodPairCyclo (cyclo d)

local notation "T₃" => Localization.Away d.μ
local notation "P₀" => framePolynomial (QBase.period (cyclo d)) Gaussian.frame
local notation "PG" => present (cyclo d) gaussianEquations Gaussian.algebra gaussianBaseEquiv

private theorem restrict_assemble {𝒞 : Type*} [Category 𝒞] {A B D E : 𝒞} (s : A ⟶ B)
    (T : B ⟶ D) (lab : D ⟶ E) (w : B ⟶ B) (V : B ⟶ A) (aug : A ⟶ E) (m : A ⟶ A)
    (hD : T ≫ lab = (w ≫ V) ≫ aug) (hS : m ≫ s = s ≫ w) (hU : s ≫ V = 𝟙 A) :
    (s ≫ T) ≫ lab = m ≫ aug := by
  rw [Category.assoc, hD, ← Category.assoc, ← Category.assoc, ← hS, Category.assoc,
    Category.assoc, ← Category.assoc s, hU, Category.id_comp]

/-- The scalar action of `W` on the degree-0 class of a map out of `qSiteSource d`. -/
private theorem restrict_class_smul (w : d.W) {K : DerivedCategory (ModuleCat.{1} d.W)}
    (r : qSiteSource d ⟶ K) :
    ((ProperBetaMaster.localized d 0).map ((NormalizedLimit.liftComplex d.W).map
        ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map (w • 𝟙 (ModuleCat.of d.W d.W))) ≫
        r)).hom (qSiteUnitGen d) =
      algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map r).hom (qSiteUnitGen d) := by
  have h := qSiteUnitGen_smul d w
  dsimp only at h
  have hc := ConcreteCategory.congr_hom ((ProperBetaMaster.localized d 0).map_comp
    ((NormalizedLimit.liftComplex d.W).map
      ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map (w • 𝟙 (ModuleCat.of d.W d.W)))) r)
    (qSiteUnitGen d)
  exact hc.trans ((congrArg (((ProperBetaMaster.localized d 0).map r).hom) h).trans
    (map_smul _ _ _))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104; BS Theorem 17.2. The
degree-0 class equation for one element, for any family of small envelopes on the labelled
presentation and any map `e` with the corresponding restriction equation. -/
theorem right_eval_of_restrict_of_leg
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra
      (framePolynomial (QBase.period (cyclo d)) Gaussian.frame)]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra
      (framePolynomial (QBase.period (cyclo d)) Gaussian.frame))]
    [E : SmallEnvelopes (.period (cyclo d)) Gaussian.algebra
      (present (cyclo d) gaussianEquations Gaussian.algebra gaussianBaseEquiv)]
    (i : GaussianBlockIdent (cyclo d) E)
    (e : (taylorOverPeriod (cyclo d)).obj Gaussian.algebra ⟶
      (qSections (.period (cyclo d))).obj Gaussian.algebra)
    (he : e ≫ smallRes (.period (cyclo d)) Gaussian.algebra PG =
      (labelledComparison (cyclo d) gaussianEquations Gaussian.algebra gaussianBaseEquiv).hom ≫
        (labelledNOf (cyclo d) gaussianEquations Gaussian.algebra gaussianBaseEquiv i).hom)
    (x : GaussA) (xt : (Affine.finiteCech gaussianToric).obj ⦋0⦌)
    (hxt : ((Affine.finiteCech gaussianToric).map (SimplexCategory.δ 0)).hom xt =
      ((Affine.finiteCech gaussianToric).map (SimplexCategory.δ 1)).hom xt)
    (y : PeriodLabels.taylorZeroCocycles Gaussian.algebra)
    (hy : ((Affine.liftMap gaussianToric Gaussian.algebra gaussianBaseEquiv).app ⦋0⦌).hom
      xt = y.val.val)
    (hC : (((rightEvalChain (cyclo d) gaussianEquations
        (toricZeroChain gaussianToric xt hxt)).f 0) (rightEvalGen (cyclo d))).val =
      blockLiftOf (cyclo d) i rfl x) :
    ((ProperBetaMaster.localized d 0).map e).hom (taylorDegZeroClass d y) =
      algebraMap d.W T₃ (rightEvalScalarW d) • ((ProperBetaMaster.localized d 0).map
        (qSiteMorph (cyclo d) rfl x)).hom (qSiteUnitGen d) := by
  have hm : ((qSiteSourceIso d).hom ≫ (liftW d).map (PeriodLabels.taylorDegZeroMorph (cyclo d)
        Gaussian.algebra y)) ≫ e =
      (NormalizedLimit.liftComplex d.W).map ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map
        (rightEvalScalarW d • 𝟙 (ModuleCat.of d.W d.W))) ≫ qSiteMorph (cyclo d) rfl x := by
    refine (taylorQ_restrict_eval_iff (cyclo d) i rfl x e he _ _).mpr ?_
    have hD := labelledComparison_eval_of_leg (cyclo d) i rfl x xt hxt y hy hC
    have hU : (qSiteSourceIso d).hom ≫ (liftW d).map (rightEvalUnitIso (cyclo d)).inv = 𝟙 _ := by
      rw [qSiteSourceIso_eq_rightEvalUnitIso]
      exact ((liftW d).mapIso (rightEvalUnitIso (cyclo d))).hom_inv_id
    exact restrict_assemble _ _ _ _ _ _ _
      (hD.trans (congrArg (· ≫ _) ((liftW d).map_comp _ _))) (qSiteSourceIso_smul d _) hU
  have h := congrArg (fun f => ((ProperBetaMaster.localized d 0).map f).hom (qSiteUnitGen d)) hm
  refine Eq.trans ?_ (h.trans (restrict_class_smul d _ _))
  exact (ConcreteCategory.congr_hom ((ProperBetaMaster.localized d 0).map_comp _ _)
    (qSiteUnitGen d)).symm

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104; BS Theorem 17.2 and Remark
16.16. Let `e` be any map from the completed Taylor sections to the q-site sections of the
Gaussian algebra which restricts to the labelled comparison on the explicit envelopes
`periodEnvelopes`. Then `e` sends the localized degree-0 classes of the unit cocycle and of
`gaussianZeroZ` to one common scalar times the q-site classes of `1` and `z`. BS Lemma 16.10(2)
(existence of small envelopes) is not quoted. -/
theorem gaussian_right_eval_of_taylorQ_restrict
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra
      (framePolynomial (QBase.period (cyclo d)) Gaussian.frame)]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra
      (framePolynomial (QBase.period (cyclo d)) Gaussian.frame))]
    (e : (taylorOverPeriod (cyclo d)).obj Gaussian.algebra ⟶
      (qSections (.period (cyclo d))).obj Gaussian.algebra)
    (he : e ≫ @smallRes three _ (.period (cyclo d)) Gaussian.algebra PG
        (gaussianLabelEnvelopes (cyclo d)) =
      (labelledComparison (cyclo d) gaussianEquations Gaussian.algebra gaussianBaseEquiv).hom ≫
        (gaussianLabelledN (cyclo d)).hom) :
    ∃ w₂ : d.W,
      ((ProperBetaMaster.localized d 0).map e).hom
          (taylorDegZeroClass d ⟨PeriodLabels.taylorZeroOne Gaussian.algebra,
            PeriodLabels.taylorZeroOne_mem Gaussian.algebra⟩) =
        algebraMap d.W T₃ w₂ • ((ProperBetaMaster.localized d 0).map
          (qSiteMorph (cyclo d) rfl 1)).hom (qSiteUnitGen d) ∧
      ((ProperBetaMaster.localized d 0).map e).hom (taylorDegZeroClass d gaussianZeroZ) =
        algebraMap d.W T₃ w₂ • ((ProperBetaMaster.localized d 0).map
          (qSiteMorph (cyclo d) rfl gaussZ)).hom (qSiteUnitGen d) := by
  exact ⟨rightEvalScalarW d,
    @right_eval_of_restrict_of_leg d _ _ (gaussianLabelEnvelopes (cyclo d))
      (gaussianLabelIdent (cyclo d)) e he 1 1 (one_horizontal gaussianToric) _ (map_one _)
      (explicitLeg_one (cyclo d) rfl),
    @right_eval_of_restrict_of_leg d _ _ (gaussianLabelEnvelopes (cyclo d))
      (gaussianLabelIdent (cyclo d)) e he gaussZ gaussianToricZ gaussianToricZ_horizontal _
      liftMap_gaussianToricZ (explicitLeg_gaussZ (cyclo d) rfl)⟩

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104; BS Theorem 17.2 and Remark
16.16. The right-hand Gaussian evaluation of `taylorQ`, with both families of small envelopes
explicit: `periodEnvelopes` on the labelled presentation and `gaussianFrameSmallEnvelopes` on the
frame. `chosenSmallEnvelopes` enters only through the upstream definition of `taylorQ` and the
bridge `taylorQ_restrict_periodEnvelopes` away from it. -/
theorem gaussian_right_eval_taylorQ_of_periodEnvelopes :
    letI := gaussianFrameSmallEnvelopes (cyclo d)
    haveI := smallRes_isIso_period (cyclo d) Gaussian.algebra P₀
    ∃ w₂ : d.W,
      ((ProperBetaMaster.localized d 0).map ((taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
          (taylorDegZeroClass d ⟨PeriodLabels.taylorZeroOne Gaussian.algebra,
            PeriodLabels.taylorZeroOne_mem Gaussian.algebra⟩) =
        algebraMap d.W T₃ w₂ • ((ProperBetaMaster.localized d 0).map
          (qSiteMorph (cyclo d) rfl 1)).hom (qSiteUnitGen d) ∧
      ((ProperBetaMaster.localized d 0).map ((taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
          (taylorDegZeroClass d gaussianZeroZ) =
        algebraMap d.W T₃ w₂ • ((ProperBetaMaster.localized d 0).map
          (qSiteMorph (cyclo d) rfl gaussZ)).hom (qSiteUnitGen d) := by
  let _ := gaussianFrameSmallEnvelopes (cyclo d)
  have := smallRes_isIso_period (cyclo d) Gaussian.algebra P₀
  exact gaussian_right_eval_of_taylorQ_restrict d _
    (taylorQ_restrict_periodEnvelopes (cyclo d) gaussianPeriodBasis)

private theorem combine_steps {W T : Type*} [CommRing W] [CommRing T] [Algebra W T]
    {A B C : Type*} [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B]
    [AddCommGroup C] [Module T C]
    (f : A →ₗ[T] B) (g : B →ₗ[T] C) (fg : A →ₗ[T] C) (hcomp : ∀ v, fg v = g (f v))
    (w₁ w₂ : W) (a : A) (b : B) (c : C)
    (h₁ : f a = algebraMap W T w₁ • b) (h₂ : g b = algebraMap W T w₂ • c) :
    algebraMap W T (w₁ * w₂) • c = fg a := by
  rw [hcomp, h₁, map_smul, h₂, smul_smul, map_mul]

local instance periodEnvelopeAlg : Algebra (LaurentSeries B₂) (Localization.Away d.μ) :=
  d.toTp.toAlgebra

local notation "Kg" => completedDW d (siteD gaussian.hom gs)

/-- Paper: Complete Theorem I.3.5.3.2 c5, p. 104; BS Remark 16.16. The two forward degree-0
class equations of `gaussian_forward_calibrations`, for the frame envelopes
`gaussianFrameSmallEnvelopes` and any map `e` in place of `taylorQ` which satisfies the
restriction equation on `periodEnvelopes`. BS Lemma 16.10(2) is not quoted. -/
theorem gaussian_forward_calibrations_of_taylorQ_restrict
    (e : (taylorOverPeriod (cyclo d)).obj Gaussian.algebra ⟶
      (qSections (.period (cyclo d))).obj Gaussian.algebra)
    (he : e ≫ @smallRes three _ (.period (cyclo d)) Gaussian.algebra PG
        (gaussianLabelEnvelopes (cyclo d)) =
      (labelledComparison (cyclo d) gaussianEquations Gaussian.algebra gaussianBaseEquiv).hom ≫
        (gaussianLabelledN (cyclo d)).hom) :
    letI := gaussianFrameSmallEnvelopes (cyclo d)
    haveI := smallRes_isIso_period (cyclo d) Gaussian.algebra P₀
    ∃ w : d.W,
      algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map
            (qSiteMorph (cyclo d) rfl 1)).hom (qSiteUnitGen d) =
          ((ProperBetaMaster.localized d 0).map ((gaussianSingletonChain d).hom ≫ e)).hom
            (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
              (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianQOne)))) ∧
      algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map
            (qSiteMorph (cyclo d) rfl gaussZ)).hom (qSiteUnitGen d) =
          ((ProperBetaMaster.localized d 0).map ((gaussianSingletonChain d).hom ≫ e)).hom
            (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
              (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianZ)))) := by
  let _ := gaussianFrameSmallEnvelopes (cyclo d)
  have := smallRes_isIso_period (cyclo d) Gaussian.algebra P₀
  obtain ⟨w₁, h₁, hz⟩ := gaussian_left_eval_singletonChain d
  obtain ⟨w₂, k₁, kz⟩ := gaussian_right_eval_of_taylorQ_restrict d e he
  let f := ((ProperBetaMaster.localized d 0).map (gaussianSingletonChain d).hom).hom
  let g := ((ProperBetaMaster.localized d 0).map e).hom
  let fg := ((ProperBetaMaster.localized d 0).map ((gaussianSingletonChain d).hom ≫ e)).hom
  have hcomp : ∀ v, fg v = g (f v) := fun v =>
    ConcreteCategory.congr_hom ((ProperBetaMaster.localized d 0).map_comp
      (gaussianSingletonChain d).hom e) v
  exact ⟨w₁ * w₂, combine_steps f g fg hcomp w₁ w₂ _ _ _ h₁ k₁,
    combine_steps f g fg hcomp w₁ w₂ _ _ _ hz kz⟩

/-- Paper: Complete Theorem I.3.5.3.2 c5, p. 104; BS Remark 16.16. The forward calibrations of
`taylorQ` for the frame envelopes `gaussianFrameSmallEnvelopes`. -/
theorem gaussian_forward_calibrations_of_periodEnvelopes :
    letI := gaussianFrameSmallEnvelopes (cyclo d)
    haveI := smallRes_isIso_period (cyclo d) Gaussian.algebra P₀
    ∃ w : d.W,
      algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map
            (qSiteMorph (cyclo d) rfl 1)).hom (qSiteUnitGen d) =
          ((ProperBetaMaster.localized d 0).map ((gaussianSingletonChain d).hom ≫
            (taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
            (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
              (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianQOne)))) ∧
      algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map
            (qSiteMorph (cyclo d) rfl gaussZ)).hom (qSiteUnitGen d) =
          ((ProperBetaMaster.localized d 0).map ((gaussianSingletonChain d).hom ≫
            (taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
            (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
              (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianZ)))) :=
  gaussian_forward_calibrations_of_taylorQ_restrict d _
    (taylorQ_restrict_periodEnvelopes (cyclo d) gaussianPeriodBasis)

/-- Paper: Complete Theorem I.3.5.3.2 c5, pp. 103–104. `no_gaussian_descent_properBetaObjectwise`
proved with the explicit envelopes on both presentations. `chosenSmallEnvelopes` still enters
through the upstream definitions of `properBetaObjectwise` and `taylorQ`, the Stage 2 reduction,
and the bridge `taylorQ_restrict_periodEnvelopes`. -/
theorem no_gaussian_descent_properBetaObjectwise_of_periodEnvelopes
    (e : EtaleComparison.Embeddings three) :
    ¬ ∃ a : QY gaussian.hom gs 0 ≃ₗ[LaurentSeries B₂] VY gaussian.hom 0,
      ∀ x : QY gaussian.hom gs 0,
        properBetaObjectwise d e gaussian.hom gs gp 0 (1 ⊗ₜ x) = 1 ⊗ₜ a x := by
  let _ := gaussianFrameSmallEnvelopes (cyclo d)
  have := smallRes_isIso_period (cyclo d) Gaussian.algebra P₀
  obtain ⟨w, c₁, cz⟩ := gaussian_forward_calibrations_of_periodEnvelopes d
  exact no_gaussian_descent_properBetaObjectwise_of_forward_calibrations d e w c₁ cz

end Calibration

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
