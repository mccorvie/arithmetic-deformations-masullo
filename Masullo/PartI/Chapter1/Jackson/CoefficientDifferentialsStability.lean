module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.DerivationLimit
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Envelope
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativePD.Taylor

/-! Complete, Lemma I.1.5.1.1, p. 40 (TeX lines 2766–2772), last sentence.

The Jackson operator on `𝒟_ℋ(P,J) = lim_r B/G_r B`, for `P = S[T₁,…,T_e]` with its toric
Adams operations, is reduced modulo `h` and compared with the classical divided power
derivative under the isomorphism (I.1.4.2.3).

* The operator `∂` on `𝒟_ℋ(P,J)` is `RelativeNerve.envelopePartial U i`, the continuous
  extension of `RelativeNerve.fractionPartial U i` on the uncompleted algebra `B`.
* The isomorphism `𝒟_ℋ(P,J)/h ≃ lim_n C/(n! Ī^[n])` is `RelativeNerve.habiroPD U`. Its
  residues are computed by `RelativeNerve.habiroPD_residue`.
* The factorial completion of `C` is `pdCompletion U.specialEnvelope.object`. -/

public section
noncomputable section
namespace Masullo.ADII.ToricPresentation

open CategoryTheory Hab Crystalline Scholze.RelativeNerve
open Affine.ClassicalCech Affine.ClassicalCech.PDVertical
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

local notation "C(" U ")" => DividedPowerEnvelope.object (Presentation.specialEnvelope (ToricPresentation.toPresentation U))

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R) (i : Fin e)

section

private theorem sw327_30_ext {M : Type} [AddCommGroup M] [Module C(U) M]
    {D D' : DividedPowerDerivation ℤ C(U) (algebraMap ℤ C(U)) M}
    (hD : ∀ b : P[e], D (algebraMap P[e] U.C b) = D' (algebraMap P[e] U.C b)) : D = D' := by
  refine envelopeDerivation_ext U.specialEnvelope fun p => ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective p
  exact hD b

-- The operator of §I.1.5.1 on the h-completion of B gives the derivation on C.
private theorem sw327_30_exists :
    ∃ δ : DividedPowerDerivation ℤ C(U) (algebraMap ℤ C(U)) C(U),
      (∀ b : P[e], δ (algebraMap P[e] U.C b) = algebraMap P[e] U.C (MvPolynomial.pderiv i b)) ∧
      ∀ b : U.toAmbient.Bf U.J, δ (U.fractional.rho b) = U.fractional.rho (fractionPartial U i b) := by
  let c := CompletionPair.localPolynomial U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  obtain ⟨δ, hρ, hp, hγ⟩ := c.jackson_specialFiber U.toric i
  refine ⟨{ toDerivation := δ
            map_ringHom' := δ.map_algebraMap
            map_dpow' := fun n hn x hx => ?_ }, hp, fun b => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hγ x hx m
  · exact (hρ (toCompletion _ b)).trans (congrArg _ (toCompletion_fractionPartial U i b).symm)

end

/-- Paper: Complete Lemma I.1.5.1.1, p. 40 (proof). The classical divided power envelope
`C = D_{P₀}(J₀)` has exactly one divided power derivation which is `∂/∂Tᵢ` on the images of
polynomials. -/
theorem existsUnique_classicalPartial :
    ∃! δ : DividedPowerDerivation ℤ C(U) (algebraMap ℤ C(U)) C(U),
      ∀ b : P[e], δ (algebraMap P[e] U.C b) = algebraMap P[e] U.C (MvPolynomial.pderiv i b) := by
  obtain ⟨δ, hδ, _⟩ := sw327_30_exists U i
  exact ⟨δ, hδ, fun ε hε => sw327_30_ext U fun b => (hε b).trans (hδ b).symm⟩

/-- Paper: Complete Lemma I.1.5.1.1, p. 40 (proof). The divided power derivative with respect
to `t = Tᵢ` on the classical envelope `C`, before completion. -/
def classicalPartial : DividedPowerDerivation ℤ C(U) (algebraMap ℤ C(U)) C(U) :=
  (existsUnique_classicalPartial U i).choose

/-- Paper: Complete Lemma I.1.5.1.1, p. 40 (proof). On polynomials the derivative on `C` is the
ordinary partial derivative. -/
theorem classicalPartial_polynomial (b : P[e]) :
    classicalPartial U i (algebraMap P[e] U.C b) = algebraMap P[e] U.C (MvPolynomial.pderiv i b) :=
  (existsUnique_classicalPartial U i).choose_spec.1 b

/-- Paper: Complete Lemma I.1.5.1.1, p. 40 (proof). The derivative on `C` sends `x^[n+1]` to
`x^[n] ∂x` for every `x` in the divided power ideal. -/
theorem classicalPartial_dpow (n : ℕ) (x : C(U)) (hx : x ∈ C(U).ideal) :
    classicalPartial U i (C(U).dividedPowers.dpow (n + 1) x) =
      C(U).dividedPowers.dpow n x * classicalPartial U i x :=
  (classicalPartial U i).map_dpow (n + 1) n.succ_pos x hx

/-- Paper: Complete Lemma I.1.5.1.1, p. 40 (proof). Before completion, reduction modulo `h`
`ρ : B → C` carries the Jackson operator on `B` to the divided power derivative on `C`. -/
theorem rho_fractionPartial (b : U.toAmbient.Bf U.J) :
    (U.fractional.rho (fractionPartial U i b) : C(U)) = classicalPartial U i (U.fractional.rho b) := by
  obtain ⟨δ, hδ, hρ⟩ := sw327_30_exists U i
  rw [(existsUnique_classicalPartial U i).unique (classicalPartial_polynomial U i) hδ]
  exact (hρ b).symm

section

private def sw327_30_toCompletion :
    letI := Module.compHom (pdCompletion C(U)) (toPDCompletion C(U)).toRingHom
    DividedPowerDerivation ℤ C(U) (algebraMap ℤ C(U)) (pdCompletion C(U)) :=
  letI := Module.compHom (pdCompletion C(U)) (toPDCompletion C(U)).toRingHom
  { toDerivation := Derivation.mk'
      ((toPDCompletion C(U)).toRingHom.toAddMonoidHom.toIntLinearMap.comp
        (classicalPartial U i).toDerivation.toLinearMap) fun a b => by
          change (toPDCompletion C(U)).toRingHom (classicalPartial U i (a * b)) =
            (toPDCompletion C(U)).toRingHom a * (toPDCompletion C(U)).toRingHom (classicalPartial U i b) +
            (toPDCompletion C(U)).toRingHom b * (toPDCompletion C(U)).toRingHom (classicalPartial U i a)
          rw [← map_mul, ← map_mul, ← map_add]
          exact congrArg _ ((classicalPartial U i).leibniz a b)
    map_ringHom' := fun a => by
      change (toPDCompletion C(U)).toRingHom (classicalPartial U i (algebraMap ℤ C(U) a)) = 0
      exact (congrArg _ ((classicalPartial U i).map_ringHom' a)).trans (map_zero _)
    map_dpow' := fun n hn x hx => by
      change (toPDCompletion C(U)).toRingHom (classicalPartial U i _) =
        (toPDCompletion C(U)).toRingHom _ * (toPDCompletion C(U)).toRingHom (classicalPartial U i x)
      rw [← map_mul]
      exact congrArg _ ((classicalPartial U i).map_dpow n hn x hx) }

-- Restrict a divided power derivation of the completion to the classical envelope.
private def sw327_30_restrict
    (Δ : DividedPowerDerivation ℤ (pdCompletion C(U)) (algebraMap ℤ (pdCompletion C(U)))
      (pdCompletion C(U))) :
    letI := Module.compHom (pdCompletion C(U)) (toPDCompletion C(U)).toRingHom
    DividedPowerDerivation ℤ C(U) (algebraMap ℤ C(U)) (pdCompletion C(U)) :=
  letI := Module.compHom (pdCompletion C(U)) (toPDCompletion C(U)).toRingHom
  { toDerivation := Derivation.mk'
      (Δ.toDerivation.toLinearMap.comp
        (toPDCompletion C(U)).toRingHom.toAddMonoidHom.toIntLinearMap) fun a b => by
          change Δ ((toPDCompletion C(U)).toRingHom (a * b)) =
            (toPDCompletion C(U)).toRingHom a * Δ ((toPDCompletion C(U)).toRingHom b) +
            (toPDCompletion C(U)).toRingHom b * Δ ((toPDCompletion C(U)).toRingHom a)
          rw [map_mul]
          exact Δ.leibniz _ _
    map_ringHom' := fun a => by
      change Δ ((toPDCompletion C(U)).toRingHom (algebraMap ℤ C(U) a)) = 0
      rw [eq_intCast, map_intCast]
      exact (congrArg Δ (eq_intCast (algebraMap ℤ (pdCompletion C(U))) a).symm).trans
        (Δ.map_ringHom' a)
    map_dpow' := fun n hn x hx => by
      have hx' : (toPDCompletion C(U)).toRingHom x ∈ (pdCompletion C(U)).ideal :=
        (toPDCompletion C(U)).ideal_comp (Ideal.mem_map_of_mem _ hx)
      change Δ ((toPDCompletion C(U)).toRingHom (C(U).dividedPowers.dpow n x)) =
        (toPDCompletion C(U)).toRingHom (C(U).dividedPowers.dpow (n - 1) x) *
          Δ ((toPDCompletion C(U)).toRingHom x)
      rw [(toPDCompletion C(U)).isDPMorphism.map_dpow hx,
        (toPDCompletion C(U)).isDPMorphism.map_dpow hx]
      exact Δ.map_dpow n hn _ hx' }

end

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The continuous divided power derivative with respect
to `t = Tᵢ` on the factorial completion `lim_n C/(n! Ī^[n])` of (I.1.4.2.3): there is exactly one
divided power derivation of the completed ring which is continuous for the inverse limit
topology and is `∂/∂Tᵢ` on the images of polynomials. -/
theorem existsUnique_completedPartial :
    ∃! Δ : DividedPowerDerivation ℤ (pdCompletion C(U)) (algebraMap ℤ (pdCompletion C(U)))
        (pdCompletion C(U)),
      ModuleContinuous C(U) C(U) Δ ∧
      ∀ b : P[e], Δ (toPDCompletion C(U) (algebraMap P[e] U.C b)) =
        toPDCompletion C(U) (algebraMap P[e] U.C (MvPolynomial.pderiv i b)) := by
  let d := sw327_30_toCompletion U i
  refine ⟨limitPDDerivation C(U) d, ⟨limitDerivation_continuous C(U) d, fun b => ?_⟩, ?_⟩
  · refine (limitDerivation_of C(U) d _).trans ?_
    exact congrArg (toPDCompletion C(U)).toRingHom (classicalPartial_polynomial U i b)
  · rintro Δ ⟨hc, hb⟩
    refine DividedPowerDerivation.ext fun x => ?_
    refine congrFun (continuous_ext hc (limitDerivation_continuous C(U) d) fun a => ?_) x
    refine Eq.trans ?_ (limitDerivation_of C(U) d a).symm
    let _ := Module.compHom (pdCompletion C(U)) (toPDCompletion C(U)).toRingHom
    have h : sw327_30_restrict U Δ = d := sw327_30_ext U fun b => (hb b).trans
      (congrArg (toPDCompletion C(U)).toRingHom (classicalPartial_polynomial U i b)).symm
    exact congrArg (fun D : DividedPowerDerivation ℤ C(U) (algebraMap ℤ C(U)) (pdCompletion C(U)) =>
      D a) h

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The continuous divided power derivative with respect
to `t = Tᵢ` on the factorial completion of the classical divided power envelope. -/
def completedPartial :
    DividedPowerDerivation ℤ (pdCompletion C(U)) (algebraMap ℤ (pdCompletion C(U)))
      (pdCompletion C(U)) :=
  (existsUnique_completedPartial U i).choose

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The completed derivative is continuous for the
inverse limit topology of `lim_n C/(n! Ī^[n])`. -/
theorem completedPartial_continuous : ModuleContinuous C(U) C(U) (completedPartial U i) :=
  (existsUnique_completedPartial U i).choose_spec.1.1

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. On polynomials the completed derivative is the
ordinary partial derivative. -/
theorem completedPartial_polynomial (b : P[e]) :
    completedPartial U i (toPDCompletion C(U) (algebraMap P[e] U.C b)) =
      toPDCompletion C(U) (algebraMap P[e] U.C (MvPolynomial.pderiv i b)) :=
  (existsUnique_completedPartial U i).choose_spec.1.2 b

private theorem sw327_30_completed_eq :
    completedPartial U i = limitPDDerivation C(U) (sw327_30_toCompletion U i) :=
  (existsUnique_completedPartial U i).unique ⟨completedPartial_continuous U i,
    completedPartial_polynomial U i⟩ ⟨limitDerivation_continuous C(U) _, fun b =>
      (limitDerivation_of C(U) (sw327_30_toCompletion U i) _).trans
        (congrArg (toPDCompletion C(U)).toRingHom (classicalPartial_polynomial U i b))⟩

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The completed derivative extends the divided power
derivative on `C`. -/
theorem completedPartial_of (c : C(U)) :
    completedPartial U i (toPDCompletion C(U) c) = toPDCompletion C(U) (classicalPartial U i c) := by
  rw [sw327_30_completed_eq]
  exact limitDerivation_of C(U) (sw327_30_toCompletion U i) c

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The divided power rule `∂(x^[n+1]) = x^[n] ∂x` on the
divided power ideal of the factorial completion. -/
theorem completedPartial_dpow (n : ℕ) (x : pdCompletion C(U)) (hx : x ∈ (pdCompletion C(U)).ideal) :
    completedPartial U i ((pdCompletion C(U)).dividedPowers.dpow (n + 1) x) =
      (pdCompletion C(U)).dividedPowers.dpow n x * completedPartial U i x :=
  (completedPartial U i).map_dpow (n + 1) n.succ_pos x hx

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The class of `∂x` at level `n` is the derivative of
any representative of `x` at level `n + 1`. -/
theorem completedPartial_residue (n : ℕ) (x : pdCompletion C(U)) (c : C(U))
    (hc : x.val (n + 1) = Ideal.Quotient.mk _ c) :
    (completedPartial U i x).val n = Ideal.Quotient.mk _ (classicalPartial U i c) := by
  rw [sw327_30_completed_eq]
  have h := limitDerivation_rep C(U) (sw327_30_toCompletion U i) n (x := x) (a := c)
    (hc.symm.trans (pdProjection_apply C(U) (n + 1) x).symm)
  have h' := moduleLevel_scalar_iff.mp h
  rw [pdProjection_apply] at h'
  exact h'.trans (pdProjection_of C(U) n (classicalPartial U i c))

/-- Paper: Complete Lemma I.1.5.1.1, p. 40, last sentence. Let `P = S[T₁,…,T_e]` carry its toric
Adams operations, with any presentation `P → R` of a smooth `S`-algebra, and let `t = Tᵢ`. Under the
isomorphism `𝒟_ℋ(P,J)/h ≃ lim_n C/(n! Ī^[n])` of (I.1.4.2.3) the operator induced by `∂` on
`𝒟_ℋ(P,J) = lim_r B/G_r B` is the continuous divided power derivative with respect to `t`. -/
theorem envelopePartial_specialFiber (x : U.habiroEnvelope) :
    (habiroPD U (Ideal.Quotient.mk _ (envelopePartial U i x)) : pdCompletion C(U)) =
      completedPartial U i (habiroPD U (Ideal.Quotient.mk _ x)) := by
  apply Subtype.ext
  funext n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val (3 * (n + 1)))
  have hlow := Residue.lower U.fractional.HSystem (show n + 1 ≤ 3 * (n + 1) by omega) hb.symm
  refine (habiroPD_residue U _ n _ (envelopePartial_residue U i n x b hb.symm)).trans ?_
  refine Eq.trans ?_ (completedPartial_residue U i n _ _ (habiroPD_residue U x (n + 1) b hlow)).symm
  exact congrArg (Ideal.Quotient.mk _) (rho_fractionPartial U i b)

section

private theorem sw327_30_rho_coeff (b : P[e]) :
    U.fractional.rho (algebraMap P[e] (U.toAmbient.Bf U.J) b) = algebraMap P[e] U.C b := by
  obtain ⟨E, hE⟩ := U.toPresentation.localRho_factors ⟨e, ⟨AlgEquiv.refl⟩⟩
  change U.toPresentation.localRho _ (toCompletion _ (algebraMap P[e] _ b)) = _
  rw [hE, (toCompletion (U.toAmbient.Bf U.J)).commutes]
  exact E.commutes b

private theorem sw327_30_torsionFree : IsAddTorsionFree U.C := by
  obtain ⟨ι, hi, _⟩ := local_integral_fiber_embedding U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  refine ⟨fun n hn x y _ hxy => hi ?_⟩
  apply (smul_right_injective _ (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0))
  simpa only [Nat.cast_smul_eq_nsmul, map_nsmul] using congrArg ι hxy

private theorem sw327_30_mul_fraction (L : Ambient P[e]) (p : Nat.Primes) (x : P[e]) :
    algebraMap P[e] (Localization (L.denoms p)) (algebraMap S P[e] (qInt p.val)) * L.fraction p x =
      algebraMap P[e] (Localization (L.denoms p)) (L.lambda.adams p.val x) := by
  let d : L.denoms p := ⟨algebraMap S P[e] (qInt p.val),
    (le_sup_right : Submonoid.closure _ ≤ L.denoms p) (Submonoid.subset_closure ⟨0, rfl⟩)⟩
  exact (congrArg (algebraMap P[e] (Localization (L.denoms p)) d.val * ·)
    (Localization.mk_eq_mk'_apply (L.lambda.adams p.val x) d)).trans
      (IsLocalization.mk'_spec' _ _ d)

private theorem sw327_30_C_h : algebraMap P[e] U.C (MvPolynomial.C h) = 0 := by
  have hz : Ideal.Quotient.mk (level (algebraMap S P[e] h) 1) (MvPolynomial.C h) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, level, pow_one]
    exact Ideal.mem_span_singleton_self _
  exact (congrArg U.specialEnvelope.algebraMap.toRingHom hz).trans (map_zero _)

private theorem sw327_30_C_two : algebraMap P[e] U.C (MvPolynomial.C (qInt 2)) = 2 := by
  have hq : qInt 2 = 2 + h := by
    rw [qInt_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, pow_zero, pow_one, h]
    ring
  rw [hq, map_add, map_add, sw327_30_C_h, add_zero, map_ofNat, map_ofNat]

end

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. A nonzero instance of the last sentence. For the
toric plane over the origin, `t = T₁` lies in the divided power ideal and the first `2`-fraction
`u = t²/[2]_q` of `B` reduces to the divided square `t^[2]`. The Jackson operator sends `u` to
`t`, the continuous divided power derivative sends `t^[2]` to `t`, and `t` is nonzero in the
factorial completion. -/
theorem envelopePartial_specialFiber_witness :
    let U : ToricPresentation 2 S :=
      ⟨jackson_plane_setup.choose.toPresentation, jackson_plane_setup.choose_spec.1⟩
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    let t : P[2] := MvPolynomial.X 0
    let x : C(U) := algebraMap P[2] U.C t
    x ∈ C(U).ideal ∧ ∃ u : U.toAmbient.Ef U.J p, u.val = U.toAmbient.fraction p t ∧
      habiroPD U (Ideal.Quotient.mk _ (U.toHabiroEnvelope (U.toAmbient.includeFraction U.J p u))) =
        toPDCompletion C(U) (C(U).dividedPowers.dpow 2 x) ∧
      envelopePartial U 0 (U.toHabiroEnvelope (U.toAmbient.includeFraction U.J p u)) =
        U.toHabiroEnvelope (algebraMap P[2] _ t) ∧
      completedPartial U 0 (toPDCompletion C(U) (C(U).dividedPowers.dpow 2 x)) =
        toPDCompletion C(U) x ∧
      toPDCompletion C(U) x ≠ 0 := by
  intro U p t x
  have ht : t ∈ U.J := RingHom.mem_ker.mpr (jackson_plane_setup.choose_spec.2.2.1 0)
  have hx : x ∈ C(U).ideal := U.specialEnvelope.algebraMap.ideal_comp
    (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ht))
  have hdx : classicalPartial U 0 x = 1 := by
    refine (classicalPartial_polynomial U 0 t).trans ?_
    rw [MvPolynomial.pderiv_X_self]
    exact map_one _
  have hdγ : classicalPartial U 0 (C(U).dividedPowers.dpow 2 x) = x := by
    rw [classicalPartial_dpow U 0 1 x hx, hdx, mul_one, C(U).dividedPowers.dpow_one hx]
  let u : U.toAmbient.Ef U.J p :=
    ⟨U.toAmbient.fraction p t, Algebra.subset_adjoin ⟨t, ht, 0, rfl⟩⟩
  have hψ : U.toAmbient.lambda.adams p.val t = t ^ 2 := U.toric p 0
  have hu : algebraMap P[2] (U.toAmbient.Bf U.J) (MvPolynomial.C (qInt 2)) *
      U.toAmbient.includeFraction U.J p u = algebraMap P[2] _ (t ^ 2) := by
    have h₀ : algebraMap P[2] (U.toAmbient.Ef U.J p) (MvPolynomial.C (qInt 2)) * u =
        algebraMap P[2] _ (t ^ 2) := Subtype.ext
      ((sw327_30_mul_fraction U.toAmbient p t).trans (congrArg _ hψ))
    have h₁ := congrArg (U.toAmbient.includeFraction U.J p) h₀
    rwa [map_mul, AlgHom.commutes, AlgHom.commutes] at h₁
  have hρ : (U.fractional.rho (U.toAmbient.includeFraction U.J p u) : C(U)) =
      C(U).dividedPowers.dpow 2 x := by
    let := sw327_30_torsionFree U
    have h₁ := congrArg U.fractional.rho hu
    rw [map_mul, sw327_30_rho_coeff, sw327_30_rho_coeff, sw327_30_C_two, map_pow] at h₁
    have h₂ : (2 : C(U)) * C(U).dividedPowers.dpow 2 x = x ^ 2 := by
      simpa only [Nat.factorial_two, Nat.cast_ofNat] using
        C(U).dividedPowers.factorial_mul_dpow_eq_pow (n := 2) hx
    have h₃ : (2 : ℕ) • U.fractional.rho (U.toAmbient.includeFraction U.J p u) =
        (2 : ℕ) • (show U.C from C(U).dividedPowers.dpow 2 x) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      exact h₁.trans h₂.symm
    exact eq_of_nsmul_eq_nsmul_of_addCommute two_ne_zero (AddCommute.all _ _) h₃
  refine ⟨hx, u, rfl, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    funext n
    exact (habiroPD_residue U _ n _ rfl).trans (congrArg (Ideal.Quotient.mk _) hρ)
  · rw [envelopePartial_of, fractionPartial_prime]
    refine congrArg U.toHabiroEnvelope
      (Eq.trans ?_ ((U.toAmbient.includeFraction U.J p).commutes t))
    refine congrArg (U.toAmbient.includeFraction U.J p) (Subtype.ext ?_)
    refine (U.toAmbient.jackson_fraction U.toric p 0 t).trans (congrArg (algebraMap P[2] _) ?_)
    have h₁ : jacksonPolynomial (0 : Fin 2) t = 1 := by
      have hd := jacksonPolynomial_X_pow (0 : Fin 2) 1
      rwa [pow_one, Nat.sub_self, pow_zero, mul_one, qInt_eq_sum, Finset.sum_range_one, pow_zero,
        map_one] at hd
    rw [h₁, U.special.adams_apply_one p.property.ne_zero, mul_one]
    exact pow_one _
  · exact (completedPartial_of U 0 _).trans (congrArg (toPDCompletion C(U)).toRingHom hdγ)
  · intro hz
    have h₁ : toPDCompletion C(U) (1 : C(U)) = 0 := by
      rw [← hdx, ← completedPartial_of, hz]
      exact map_zero (completedPartial U 0).toDerivation
    have h₂ : (1 : C(U)) ∈ C(U).ideal := by
      rw [← factorialLevel_one, ← Ideal.Quotient.eq_zero_iff_mem]
      exact congrArg (fun z : (pdSystem C(U).dividedPowers).limit => z.val 1) h₁
    have h₃ : U.specialAug 1 = 0 := U.specialAug_spec.2 h₂
    rw [map_one, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, level, pow_one,
      Ideal.mem_span_singleton] at h₃
    have h₄ : h ∣ (1 : S) := h₃
    have h₅ := map_dvd (Polynomial.evalRingHom (1 : ℤ)) h₄
    rw [h, map_sub, map_one, Polynomial.coe_evalRingHom, Polynomial.eval_X, sub_self,
      zero_dvd_iff] at h₅
    exact one_ne_zero h₅

end Masullo.ADII.ToricPresentation
