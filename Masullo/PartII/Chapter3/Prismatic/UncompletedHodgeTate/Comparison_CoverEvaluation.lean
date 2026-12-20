module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Evaluation
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_CoverEvaluation_Imports

/-! Complete, Lemma II.3.1.2.1, pp. 173–174, and Proposition II.3.2.1.1, p. 177.
The integral divided chart is tested by evaluation on displaced labels of
a smooth lift. Formal smoothness gives the comparison modulo the square of
the parameter, and regularity permits cancellation modulo the parameter. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison

open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

section
variable {B : Type} [CommRing B] [Algebra ℚ B]

private theorem polynomial_eval_faithful {r : ℕ} {p q : MvPolynomial (Fin r) B}
    (h : ∀ x, eval x p = eval x q) : p = q := by
  induction r with
  | zero =>
    obtain ⟨x, rfl⟩ := (isEmptyRingEquiv B (Fin 0)).symm.surjective p
    obtain ⟨y, rfl⟩ := (isEmptyRingEquiv B (Fin 0)).symm.surjective q
    simp only [isEmptyRingEquiv_symm_apply, eval_C] at h ⊢
    rw [h 0]
  | succ r ih =>
    apply (finSuccEquiv B r).injective
    ext j : 2
    apply ih
    intro x
    have he := Masullo.ADII.Hab.AdditiveBar.Vector.eval_ext
      (p := (finSuccEquiv B r p).map (eval x))
      (q := (finSuccEquiv B r q).map (eval x)) (fun t => by
        rw [← eval_eq_eval_mv_eval', ← eval_eq_eval_mv_eval', h])
    rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, he]
end

section
variable {V K U : Type} [CommRing V] [CommRing K] [Algebra V K] [CommRing U] [Algebra V U]
  {σ : Type} {E : Subalgebra V (MvPolynomial σ K)} {t : V} {x : σ → U}

private theorem polynomial_value (H : DividedChart E t x) (p : MvPolynomial σ V) :
    (aeval (fun j => (⟨X j,H.hasX j⟩ : E)) p).val = MvPolynomial.map (algebraMap V K) p := by
  induction p using MvPolynomial.induction_on with
  | C v => rw [aeval_C, map_C]; rfl
  | add p q hp hq => rw [map_add, Subalgebra.coe_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Subalgebra.coe_mul, map_mul, hp, aeval_X, map_X]

private theorem universal_evaluation (H : DividedChart E t x)
    (hi : Function.Injective (algebraMap V K)) (ht : IsLeftRegular (algebraMap V U t)) :
    ∃ a : E →ₐ[V] MvPolynomial σ U,
      ∀ j, a ⟨X j,H.hasX j⟩ = C (x j) + C (algebraMap V U t) * X j := by
  let c : U →ₐ[V] MvPolynomial σ U := IsScalarTower.toAlgHom V U _
  have hc (u : U) : c u = C u := rfl
  have H' : DividedChart E t (fun j => c (x j)) := by
    refine ⟨H.hasX, ?_⟩
    obtain ⟨s, hs, hf⟩ := H.generates
    refine ⟨s, hs, fun w hw => ?_⟩
    obtain ⟨p, hp, hd⟩ := hf w hw
    refine ⟨p, hp, ?_⟩
    rw [← comp_aeval_apply x c p, ← c.commutes]
    exact map_dvd c hd
  have hreg : IsLeftRegular (algebraMap V (MvPolynomial σ U) t) := by
    rw [IsScalarTower.algebraMap_apply V U (MvPolynomial σ U), algebraMap_eq]
    intro a b h
    apply MvPolynomial.ext
    intro m
    apply ht
    simpa only [coeff_C_mul] using congrArg (fun p : MvPolynomial σ U => p.coeff m) h
  obtain ⟨a, ha⟩ := H'.evaluate hi hreg (fun j => X j)
  refine ⟨a, fun j => ?_⟩
  rw [ha, hc, IsScalarTower.algebraMap_apply V U (MvPolynomial σ U), algebraMap_eq]

end

section
variable {V W : Type} [CommRing V] [CommRing W] [Algebra V W] (t : V)
local notation "u" => algebraMap V W t
local notation "J" => Ideal.span {u}
local notation "Q₁" => W ⧸ J
local notation "Q₂" => W ⧸ (J ^ 2)
local notation "q₁" => Ideal.Quotient.mkₐ V J
local notation "q₂" => Ideal.Quotient.mkₐ V (J ^ 2)

private def squareTransition : Q₂ →ₐ[V] Q₁ :=
  Ideal.Quotient.factorₐ V (show J ^ 2 ≤ J from Ideal.pow_le_self (by decide))

private theorem squareTransition_mk (w : W) :
    squareTransition t (Ideal.Quotient.mk (J ^ 2) w) = Ideal.Quotient.mk J w := rfl

private theorem squareTransition_surjective :
    Function.Surjective (squareTransition (W := W) t) :=
  Ideal.Quotient.factor_surjective (show J ^ 2 ≤ J from Ideal.pow_le_self (by decide))

private theorem squareTransition_nilpotent :
    IsNilpotent (RingHom.ker (squareTransition (W := W) t).toRingHom) := by
  refine ⟨2, ?_⟩
  change (RingHom.ker (Ideal.Quotient.factor (show J ^ 2 ≤ J from Ideal.pow_le_self (by decide)))) ^ 2 = 0
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
  exact Ideal.map_quotient_self (J ^ 2)

private theorem squareTransition_cancel (ht : IsLeftRegular u) (a b : Q₂)
    (h : algebraMap V Q₂ t * a = algebraMap V Q₂ t * b) :
    squareTransition t a = squareTransition t b := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  change q₂ u * q₂ a = q₂ u * q₂ b at h
  rw [← map_mul, ← map_mul] at h
  have hm : u * a - u * b ∈ J ^ 2 := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp h
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← mul_sub, pow_two] at hm
  obtain ⟨c, hc⟩ := hm
  have he : a - b = u * c := ht (by beta_reduce; rw [← mul_assoc, ← hc])
  rw [squareTransition_mk, squareTransition_mk]
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    (Ideal.mem_span_singleton.mpr ⟨c, he⟩)

private theorem squareTransition_velocity (a b : Q₂) (h : squareTransition t a = squareTransition t b) :
    ∃ y : Q₂, a = b + algebraMap V Q₂ t * y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [squareTransition_mk, squareTransition_mk] at h
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp h)
  refine ⟨q₂ y, ?_⟩
  change q₂ a = q₂ b + q₂ u * q₂ y
  rw [← map_mul, ← map_add, ← hy, add_sub_cancel]

end

section

variable {V K W U : Type} [CommRing V] [CommRing K] [Algebra V K]
  [CommRing W] [Algebra V W] [CommRing U] [Algebra V U]
  {σ : Type} {E : Subalgebra V (MvPolynomial σ K)} {t : V} {x : σ → U}
local notation "u" => algebraMap V W t
local notation "J" => Ideal.span {u}
local notation "Q₁" => W ⧸ J
local notation "Q₂" => W ⧸ (J ^ 2)

private theorem ext_mod_parameter (H : DividedChart E t x)
    (ht : IsLeftRegular u) (a b : E →ₐ[V] Q₂)
    (hab : ∀ j, a ⟨X j,H.hasX j⟩ = b ⟨X j,H.hasX j⟩) :
    (squareTransition (W := W) t).comp a = (squareTransition t).comp b := by
  let ι := aeval (R := V) (fun j => (⟨X j,H.hasX j⟩ : E))
  have hι : a.comp ι = b.comp ι := by
    ext j
    rw [AlgHom.comp_apply, AlgHom.comp_apply, show ι (X j) = ⟨X j,H.hasX j⟩ from aeval_X _ j]
    exact hab j
  obtain ⟨s,hs,hf⟩ := H.generates
  subst E
  let ar := (squareTransition (W := W) t).comp a
  let br := (squareTransition (W := W) t).comp b
  change ar = br
  apply AlgHom.ext
  rintro ⟨w,hw⟩
  induction hw using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨j,rfl⟩|h
    · exact congrArg (squareTransition t) (hab j)
    obtain ⟨f,hf',-⟩ := hf z h
    let zz : Algebra.adjoin V (Set.range X ∪ s) := ⟨z,Algebra.subset_adjoin (Or.inr h)⟩
    have he : algebraMap V (Algebra.adjoin V (Set.range X ∪ s)) t * zz = ι f := by
      apply Subtype.ext
      exact hf'.trans (polynomial_value H f).symm
    have ea : algebraMap V Q₂ t * a zz = a (ι f) := by
      rw [← a.commutes, ← map_mul, he]
    have eb : algebraMap V Q₂ t * b zz = b (ι f) := by
      rw [← b.commutes, ← map_mul, he]
    exact squareTransition_cancel t ht _ _ (ea.trans ((DFunLike.congr_fun hι f).trans eb.symm))
  | algebraMap v => exact (ar.commutes v).trans (br.commutes v).symm
  | add z w hz hw az aw =>
    change ar (⟨z,hz⟩ + ⟨w,hw⟩) = br (⟨z,hz⟩ + ⟨w,hw⟩)
    rw [map_add, map_add, az, aw]
  | mul z w hz hw az aw =>
    change ar (⟨z,hz⟩ * ⟨w,hw⟩) = br (⟨z,hz⟩ * ⟨w,hw⟩)
    rw [map_mul, map_mul, az, aw]

end

section

variable {V K W D B : Type} [CommRing V] [CommRing K] [Algebra V K]
  [CommRing W] [Algebra V W] [CommRing D] [CommRing B] [Algebra D B] [Algebra ℚ B]
  {g : V →+* D} {t : V} {r : ℕ}
  {L : ChartLift B g t} {x : Fin r → L.U} {E : Subalgebra V (MvPolynomial (Fin r) K)}
local notation "u" => algebraMap V W t
local notation "J" => Ideal.span {u}
local notation "Q₁" => W ⧸ J
local notation "Q₂" => W ⧸ (J ^ 2)
local notation "q₁" => Ideal.Quotient.mkₐ V J
local notation "q₂" => Ideal.Quotient.mkₐ V (J ^ 2)

private theorem universal_reduced_zero (H : DividedChart E t x)
    (a : E →ₐ[V] MvPolynomial (Fin r) L.U)
    (ha : ∀ j, a ⟨X j,H.hasX j⟩ = C (x j) + C (algebraMap V L.U t) * X j)
    (e : (Fin r → L.U) → E →ₐ[V] L.U)
    (he : ∀ y j, e y ⟨X j,H.hasX j⟩ = x j + algebraMap V L.U t * y j)
    (z : E) (hz : ∀ y, L.reduce (e y z) = 0) :
    MvPolynomial.map L.reduce (a z) = 0 := by
  apply polynomial_eval_faithful
  intro y
  choose v hv using fun j => L.onto (y j)
  let f := (aeval (R := L.U) v).restrictScalars V
  have hf : f.comp a = e v := by
    apply H.ext L.regular
    intro j
    rw [AlgHom.comp_apply, ha, he]
    simp only [f, AlgHom.restrictScalars_apply, map_add, map_mul, aeval_C, aeval_X,
      Algebra.algebraMap_self_apply]
  rw [map_zero]
  have h := hz v
  rw [← hf, AlgHom.comp_apply] at h
  change L.reduce (MvPolynomial.eval v (a z)) = 0 at h
  rw [MvPolynomial.map_eval, show L.reduce ∘ v = y from funext hv] at h
  exact h

/-- Divided equations can be tested on a formally smooth lift. A morphism
into a ring in which the parameter is regular is detected modulo that parameter
by all displaced evaluations, provided the reduced labels factor through the smooth fibre. -/
private theorem detect_displacements (H : DividedChart E t x)
    (hi : Function.Injective (algebraMap V K)) (ht : IsLeftRegular u)
    (f : E →ₐ[V] W) (b : B →+* Q₁)
    (hb : ∀ v, b (algebraMap D B (g v)) = algebraMap V Q₁ v)
    (hx : ∀ j, b (L.reduce (x j)) = q₁ (f ⟨X j,H.hasX j⟩))
    (e : (Fin r → L.U) → E →ₐ[V] L.U)
    (he : ∀ y j, e y ⟨X j,H.hasX j⟩ = x j + algebraMap V L.U t * y j)
    (z : E) (hz : ∀ y, L.reduce (e y z) = 0) :
    u ∣ f z := by
  obtain ⟨a,ha⟩ := universal_evaluation H hi L.regular
  have hzero := universal_reduced_zero H a ha e he z hz
  let c : L.U →ₐ[V] Q₁ :=
    { b.comp L.reduce with
      commutes' := fun v => by
        change b (L.reduce (algebraMap V L.U v)) = _
        rw [L.scalar, hb] }
  let π := squareTransition (W := W) t
  let l := Algebra.FormallySmooth.liftOfSurjective c π
    (squareTransition_surjective (W := W) t) (squareTransition_nilpotent (W := W) t)
  have hl (v : L.U) : π (l v) = b (L.reduce v) :=
    Algebra.FormallySmooth.liftOfSurjective_apply c π _ _ v
  have hv (j : Fin r) : π (q₂ (f ⟨X j,H.hasX j⟩)) = π (l (x j)) := by
    rw [hl]
    exact (hx j).symm
  choose y hy using fun j => squareTransition_velocity t _ _ (hv j)
  let k : MvPolynomial (Fin r) L.U →ₐ[V] Q₂ :=
    { eval₂Hom l.toRingHom y with
      commutes' := fun v => by
        change eval₂Hom l.toRingHom y (algebraMap V (MvPolynomial (Fin r) L.U) v) = _
        rw [IsScalarTower.algebraMap_apply V L.U (MvPolynomial (Fin r) L.U), algebraMap_eq,
          eval₂Hom_C]
        exact l.commutes v }
  have hvar (j : Fin r) : ((q₂).comp f) ⟨X j,H.hasX j⟩ = (k.comp a) ⟨X j,H.hasX j⟩ := by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ha]
    change q₂ (f ⟨X j,H.hasX j⟩) = eval₂Hom l.toRingHom y _
    rw [map_add, map_mul, eval₂Hom_C, eval₂Hom_C, eval₂Hom_X', show l.toRingHom (algebraMap V L.U t) = _ from l.commutes t]
    exact hy j
  have Hcomp := ext_mod_parameter H ht ((q₂).comp f) (k.comp a) hvar
  have hred (p : MvPolynomial (Fin r) L.U) :
      π (k p) = eval₂Hom b (fun j => π (y j)) (MvPolynomial.map L.reduce p) := by
    suffices π.toRingHom.comp k.toRingHom =
        (eval₂Hom b (fun j => π (y j))).comp (MvPolynomial.map L.reduce) from RingHom.congr_fun this p
    apply MvPolynomial.ringHom_ext
    · intro v
      change π (eval₂Hom l.toRingHom y (C v)) = eval₂Hom b _ (MvPolynomial.map L.reduce (C v))
      rw [eval₂Hom_C, map_C, eval₂Hom_C]
      exact hl v
    · intro j
      change π (eval₂Hom l.toRingHom y (X j)) = eval₂Hom b _ (MvPolynomial.map L.reduce (X j))
      rw [eval₂Hom_X', map_X, eval₂Hom_X']
  have hfinal : q₁ (f z) = 0 := by
    have he := DFunLike.congr_fun Hcomp z
    change q₁ (f z) = π (k (a z)) at he
    rw [he, hred, hzero, map_zero]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hfinal)

end


section

variable {V K D B : Type} [CommRing V] [CommRing K] [Algebra V K]
  [CommRing D] [CommRing B] [Algebra D B] [Algebra ℚ B]
  {g : V →+* D} {t : V} {r : ℕ}
  {L : ChartLift B g t} {x : Fin r → L.U} {E : Subalgebra V (MvPolynomial (Fin r) K)}

private theorem clear_divisibility (S : Submonoid V) (z : E)
    (W : Type) [CommRing W] [Algebra E W] [Algebra V W] [IsScalarTower V E W]
    [IsLocalization (Algebra.algebraMapSubmonoid E S) W]
    (h : algebraMap V W t ∣ algebraMap E W z) :
    ∃ s ∈ S, ∃ w : E, s • z = t • w := by
  let T := Algebra.algebraMapSubmonoid E S
  obtain ⟨w,hw⟩ := h
  obtain ⟨⟨q,s⟩,hq⟩ := IsLocalization.surj T w
  have hw' : algebraMap E W z = algebraMap E W (algebraMap V E t) * w := by
    rw [← IsScalarTower.algebraMap_apply]
    exact hw
  have he : algebraMap E W (s.val * z) = algebraMap E W (algebraMap V E t * q) := by
    rw [map_mul, map_mul, mul_comm (algebraMap E W s.val), hw', mul_assoc, hq]
  obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists T W).mp he
  obtain ⟨v,hv,hvs⟩ := s.property
  obtain ⟨b,hb,hbc⟩ := c.property
  have he' : algebraMap V E b * (algebraMap V E v * z) =
      algebraMap V E b * (algebraMap V E t * q) := by
    rw [hvs, hbc]
    exact hc
  refine ⟨b*v,S.mul_mem hb hv,algebraMap V E b * q,?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc, he', mul_left_comm]

private theorem chart_parameter_regular (ht : IsUnit (algebraMap V K t)) :
    IsLeftRegular (algebraMap V E t) := by
  intro a b h
  apply Subtype.ext
  apply (ht.map (C : K →+* MvPolynomial (Fin r) K)).mul_left_cancel
  exact congrArg Subtype.val h

/-- Paper: Complete Lemma II.3.1.2.1, pp. 173–174, and Proposition II.3.2.1.1, p. 177.
A divided chart over a rational fibre is detected modulo the parameter by
displaced evaluations after localization at the inverse image of the fibre units.
The map from the smooth fibre to the reduced localization is supplied by the
presentation of the chart. -/
theorem detect_after_localization (H : DividedChart E t x)
    (hi : Function.Injective (algebraMap V K)) (ht : IsUnit (algebraMap V K t))
    (hb : ∀ (W : Type) [CommRing W] [Algebra V W] (f : E →ₐ[V] W),
      (∀ v, IsUnit (g v) → IsUnit (algebraMap V W v)) →
      ∃ b : B →+* (W ⧸ Ideal.span {algebraMap V W t}),
        (∀ v, b (algebraMap D B (g v)) = algebraMap V _ v) ∧
        ∀ j, b (L.reduce (x j)) = Ideal.Quotient.mk _ (f ⟨X j,H.hasX j⟩))
    (e : (Fin r → L.U) → E →ₐ[V] L.U)
    (he : ∀ y j, e y ⟨X j,H.hasX j⟩ = x j + algebraMap V L.U t * y j)
    (z : E) (hz : ∀ y, L.reduce (e y z) = 0) :
    ∃ s, IsUnit (g s) ∧ ∃ w : E, s • z = t • w := by
  let S := (IsUnit.submonoid D).comap g.toMonoidHom
  let T := Algebra.algebraMapSubmonoid E S
  let W := Localization T
  let f : E →ₐ[V] W := IsScalarTower.toAlgHom V E W
  have hunit (v : V) (hv : IsUnit (g v)) : IsUnit (algebraMap V W v) := by
    rw [IsScalarTower.algebraMap_apply V E W]
    exact IsLocalization.map_units W (⟨_,⟨v,hv,rfl⟩⟩ : T)
  have hreg : IsLeftRegular (algebraMap V W t) := by
    rw [IsScalarTower.algebraMap_apply V E W]
    have : Module.Flat E W := IsLocalization.flat W T
    exact ((isSMulRegular_algebraMap_iff _).mpr
      (Module.Flat.isSMulRegular_of_isRegular (M := W)
        (isLeftRegular_iff_isRegular.mp (chart_parameter_regular (E := E) ht)))).isLeftRegular
  obtain ⟨b,hb',hx⟩ := hb W f hunit
  have hd := detect_displacements H hi hreg f b hb' hx e he z hz
  obtain ⟨s,hs,w,hw⟩ := clear_divisibility S z W hd
  exact ⟨s,hs,w,hw⟩

end

end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
