module

public import Masullo.PartIV.Chapter2.IntegralShimuraPoints
import Masullo.PartIV.Chapter2.OrdinarySupersingular_Framing_Imports

/-! Complete IV.2.9.3, pp. 439–440. Rank-two frames at the first cyclotomic point.

The split line and the annulus |p| < |x| < 1 suffice. Translation by an integral
constant, scaling by p, and inversion preserve existence of a meromorphic comparison.
After pullback to the given untilt, elementary column operations recover the chart
bound on every geometric test. Finally we apply the integral image calculation
in a basis with the two axes exchanged. -/

noncomputable section
namespace Masullo.PartIV.Shtukas.PlaneFraming

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped Matrix TensorProduct
open Matrix (GeneralLinearGroup)
open Matrix.GeneralLinearGroup (map)

variable {p : ℕ} [Fact p.Prime] {P : DeRhamPeriods p} {M : MultiplicativeBase}
  {ℓ : FirstDivision M p}

local notation "red[" C "]" => RingHom.comp (AlgHom.toRingHom (DeRhamPeriods.res P))
  (RingEquiv.toRingHom (RingEquiv.symm (PeriodPoint.plus C)))

/-- A meromorphic Frobenius comparison at the original period point. Its
integral expansion has simple determinant and kills (x,1) modulo the leg.
No chart bound or integral specialization is part of this condition. -/
@[expose] public def HasPeriods (C : PeriodPoint P) (x : ℂ_[p]) : Prop :=
  ∃ (Y : LegCurve p) (D : ShtukaDatum p 2) (K : TateLevel p 2)
    (_ : LocalShtukaSpace Y D K) (β : GL (Fin 2) (Y.M C.test))
    (A : Matrix (Fin 2) (Fin 2) C.test.R) (u : C.test.Rˣ),
    K.K = ⊤ ∧ D.μ = shimuraMu 2 1 ∧
    map (Y.coeff C.test) D.b * map (Y.φ C.test).toRingHom β = β ∧
    (map (Y.expand C.test) β).val = A.map (algebraMap C.test.R C.test.K) ∧
    A.det = C.test.inc C.test.ξ * u.val ∧
    (A.map red[C]).mulVec ![x, 1] = 0

section Operations

private theorem red_zp (C : PeriodPoint P) (a : ℤ_[p]) :
    P.res (C.plus.symm (C.test.zp a)) = algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] a) := by
  have hi : Function.Injective (algebraMap C.test.R C.test.K) :=
    IsLocalization.injective C.test.K (Submonoid.powers_le.mpr
      (isRegular_iff_mem_nonZeroDivisors.mp C.test.parameter))
  have h : C.test.zp a = C.plus (P.inc (algebraMap ℤ_[p] P.A a)) := by
    apply hi
    exact (RingHom.congr_fun C.zp a).symm.trans (RingHom.congr_fun C.square _)
  rw [h, RingEquiv.symm_apply_apply, P.inc_zp]
  exact P.res.commutes _

private theorem red_parameter (C : PeriodPoint P) : red[C] (C.test.inc C.test.ξ) = 0 := by
  let := P.complete
  let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  let e := P.witt.trans (WittVector.mapEquiv (PreTilt.mapEquiv p C.integers))
  obtain ⟨a, ha⟩ := e.surjective C.test.ξ
  have ha' : WittVector.map (PreTilt.map p C.integers.toRingHom) (P.witt a) = C.test.ξ := by
    have hm : (PreTilt.mapEquiv p C.integers).toRingHom = PreTilt.map p C.integers.toRingHom :=
      RingHom.ext (PreTilt.mapEquiv_apply C.integers)
    simp only [RingEquiv.toRingHom_eq_coe] at hm
    simpa only [e, RingEquiv.trans_apply, WittVector.mapEquiv_apply, hm,
      RingEquiv.toRingHom_eq_coe] using ha
  have he : P.θ a = 0 := by
    apply C.integers.injective
    rw [P.theta_spec, map_zero]
    have h := WittVector.theta_natural C.integers.toRingHom (P.witt a)
    rw [ha'] at h
    exact h.symm.trans (RingHom.mem_ker.mp (C.test.kernel.symm ▸ Ideal.mem_span_singleton_self _))
  change P.res (C.plus.symm (C.test.inc C.test.ξ)) = 0
  rw [← ha', ← C.witt, RingEquiv.symm_apply_apply]
  exact (P.reduce_inc _).trans (by rw [he]; rfl)

private theorem fixed_lift (Y : LegCurve p) (Z : LegTest p) (a : ℤ_[p]) :
    ∃ t : Y.M Z, Y.φ Z t = t ∧ Y.expand Z t = algebraMap Z.R Z.K (Z.zp a) := by
  obtain ⟨w, hw, hφ, _⟩ := Z.integral a
  refine ⟨Y.mer Z (algebraMap _ _ w), ?_, ?_⟩
  · rw [Y.mer_frob]
    exact congrArg (fun r => Y.mer Z (algebraMap _ _ r)) hφ
  · rw [Y.mer_expand, hw]

-- Multiply the meromorphic comparison on the right by a constant
-- change of coordinates and track its effect on the reduction.
private theorem change_right {C : PeriodPoint P} {x y : ℂ_[p]} (h : HasPeriods C x)
    (V : Matrix (Fin 2) (Fin 2) C.test.R) (hV : IsUnit V.det)
    (hv : ∃ a : ℂ_[p], (V.map red[C]).mulVec ![y, 1] = a • ![x, 1])
    (lift : ∀ Y : LegCurve p, ∃ g : GL (Fin 2) (Y.M C.test),
      map (Y.φ C.test).toRingHom g = g ∧
      (map (Y.expand C.test) g).val = V.map (algebraMap C.test.R C.test.K)) :
    HasPeriods C y := by
  obtain ⟨Y, D, K, S, β, A, u, hK, hD, hb, he, hd, ha⟩ := h
  obtain ⟨g, hg, hg'⟩ := lift Y
  refine ⟨Y, D, K, S, β * g, A * V, u * hV.unit, hK, hD, ?_, ?_, ?_, ?_⟩
  · rw [map_mul, hg, ← mul_assoc, hb]
  · rw [map_mul, Units.val_mul, he, hg']
    exact (map_mul (algebraMap C.test.R C.test.K).mapMatrix A V).symm
  · rw [Matrix.det_mul, hd, mul_assoc, Units.val_mul, IsUnit.unit_spec]
  · obtain ⟨a, h⟩ := hv
    rw [show (A * V).map red[C] = A.map red[C] * V.map red[C] from
      map_mul red[C].mapMatrix _ _, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ha, smul_zero]

private theorem translate {C : PeriodPoint P} {x : ℂ_[p]} (h : HasPeriods C x) (a : ℤ_[p]) :
    HasPeriods C (x + algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] a)) := by
  refine change_right h !![1, -C.test.zp a; 0, 1] ?_ ⟨1, ?_⟩ ?_
  · simp [Matrix.det_fin_two]
  · funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, red_zp]
  · intro Y
    obtain ⟨t, ht, he⟩ := fixed_lift Y C.test a
    refine ⟨GeneralLinearGroup.mk'' !![1,-t;0,1] (by simp [Matrix.det_fin_two]), ?_, ?_⟩
    · apply Units.ext
      change (!![1,-t;0,1].map (Y.φ C.test).toRingHom) = !![1,-t;0,1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [RingEquiv.toRingHom_eq_coe, ht]
    · change (!![1,-t;0,1].map (Y.expand C.test)) = _
      ext i j
      fin_cases i <;> fin_cases j <;> simp [he]

private theorem period_p_unit (Z : LegTest p) : IsUnit (p : Z.R) := by
  have h := (isUnit_iff_ne_zero.mpr (WittVector.FractionRing.p_ne_zero p
    (AlgebraicClosure (ZMod p)))).map Z.unram
  rwa [map_natCast] at h

private theorem scale {C : PeriodPoint P} {x : ℂ_[p]} (h : HasPeriods C x) :
    HasPeriods C ((p : ℂ_[p]) * x) := by
  refine change_right h !![1,0;0,p] ?_ ⟨p, ?_⟩ ?_
  · simpa [Matrix.det_fin_two] using period_p_unit C.test
  · funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro Y
    have h := (isUnit_iff_ne_zero.mpr (WittVector.FractionRing.p_ne_zero p
      (AlgebraicClosure (ZMod p)))).map (Y.coeff C.test)
    rw [map_natCast] at h
    refine ⟨GeneralLinearGroup.mk'' !![1,0;0,p] (by simpa [Matrix.det_fin_two] using h), ?_, ?_⟩
    · apply Units.ext
      change (!![1,0;0,(p : Y.M C.test)].map (Y.φ C.test).toRingHom) = !![1,0;0,(p : Y.M C.test)]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · change (!![1,0;0,(p : Y.M C.test)].map (Y.expand C.test)) = _
      ext i j
      fin_cases i <;> fin_cases j <;> simp

private def switchAxes (R : Type) [CommRing R] : GL (Fin 2) R where
  val := !![0,1;1,0]
  inv := !![0,1;1,0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem switchAxes_map {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) :
    map f (switchAxes R) = switchAxes T := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    (first | exact map_zero f | exact map_one f)

private theorem invert {C : PeriodPoint P} {x : ℂ_[p]} (h : HasPeriods C x) (hx : x ≠ 0) :
    HasPeriods C x⁻¹ := by
  refine change_right h !![0,1;1,0] ?_ ⟨x⁻¹, ?_⟩ ?_
  · simp [Matrix.det_fin_two]
  · funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx]
  · intro Y
    refine ⟨switchAxes _, switchAxes_map _, ?_⟩
    rw [switchAxes_map]
    exact congrArg Units.val (switchAxes_map (algebraMap C.test.R C.test.K)).symm

-- The split comparison uses Fontaine's period on one axis.
private theorem zero_periods (C : PeriodPoint P) (Y : LegCurve p)
    (spaces : ∀ D : ShtukaDatum p 2, D.μ = shimuraMu 2 1 →
      ∀ K, Nonempty (LocalShtukaSpace Y D K)) : HasPeriods C 0 := by
  let Z := C.test
  obtain ⟨t, v, ht, hv⟩ := Y.fontaineT Z C.geometric
  let q := Units.mk0 (p : FractionRing (WittVector p (AlgebraicClosure (ZMod p))))
    (WittVector.FractionRing.p_ne_zero p _)
  let D : ShtukaDatum p 2 :=
    ⟨legDiagonal q⁻¹ (shimuraMu 2 1), shimuraMu 2 1, (shimuraMu_bound (n := 2) 1).1.1⟩
  obtain ⟨K, hK⟩ := integralLevel_exists p 2
  obtain ⟨S⟩ := spaces D rfl K
  let β : GL (Fin 2) (Y.M Z) := GeneralLinearGroup.mk'' !![0,t.val;1,0]
    (by simp [Matrix.det_fin_two])
  let A : Matrix (Fin 2) (Fin 2) Z.R := !![0,v.val * Z.inc Z.ξ;1,0]
  refine ⟨Y, D, K, S, β, A, -v, hK, rfl, ?_, ?_, ?_, ?_⟩
  · have hq : Y.coeff Z q⁻¹.val * Y.φ Z t.val = t.val := by
      rw [ht, ← mul_assoc, ← map_mul, show q⁻¹.val * (p : _) = 1 from q.inv_mul, map_one, one_mul]
    apply Units.ext
    change (legDiagonal q⁻¹ (shimuraMu 2 1)).val.map (Y.coeff Z) *
      (!![0,t.val;1,0].map (Y.φ Z).toRingHom) = !![0,t.val;1,0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [legDiagonal, Matrix.mul_apply,
      Matrix.diagonal_apply, shimuraMu_def]
    simpa only [Units.val_inv_eq_inv_val] using hq
  · change !![0,t.val;1,0].map (Y.expand Z) = A.map (algebraMap Z.R Z.K)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, hv]
  · simp [A, Z, Matrix.det_fin_two, mul_comm]
  · have h : P.res (C.plus.symm (Z.inc Z.ξ)) = 0 := red_parameter C
    funext i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]

end Operations

section Normalization

local notation "ι" => algebraMap ℚ_[p] ℂ_[p]
local notation "j" => algebraMap ℚ_[p] ℓ.k.E

private theorem norm_p : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast ι]
  exact (PadicComplex.norm_extends' p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one

-- The distance to the closed subfield is bounded below for a nonrational point.
private theorem lower_bound (x : ℂ_[p]) (h : x ∉ Set.range ι) :
    ∃ N : ℕ, ∀ z : ℚ_[p], ‖(p : ℂ_[p])‖ ^ N ≤ ‖x - ι z‖ := by
  have hi : Isometry ι := Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact PadicComplex.norm_extends' p _
  have hc : IsClosed (Set.range ι) := hi.isClosedEmbedding.isClosed_range
  obtain ⟨ε, he, hε⟩ := Metric.isOpen_iff.mp hc.isOpen_compl x h
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one he (norm_p (p := p))
  refine ⟨N, fun z => le_trans hN.le ?_⟩
  by_contra! hz
  exact (hε (show ι z ∈ Metric.ball x ε by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]))
    (Set.mem_range_self z)

private theorem residue_digit (U : ShimuraUntilt ℓ) (x : ℓ.k.E) (hx : ‖ℓ.k.ι x‖ ≤ 1) :
    ∃ a : ℤ_[p], ‖ℓ.k.ι (x - j (algebraMap ℤ_[p] ℚ_[p] a))‖ < 1 := by
  obtain ⟨a, ha⟩ := first_cyclotomic_totally_ramified U x ((U.isometry _).trans_le hx)
  refine ⟨a, ?_⟩
  rw [map_sub, ℓ.k.ι.commutes, ← U.isometry, map_sub]
  exact ha

-- Subtract a residue digit and, if necessary, divide by p. Each division
-- lowers the exponent in the lower bound for distance to the rational field.
private theorem periods_of_bounded (U : ShimuraUntilt ℓ)
    (annulus : ∀ y : ℓ.k.E, ‖(p : ℂ_[p])‖ < ‖ℓ.k.ι y‖ → ‖ℓ.k.ι y‖ < 1 →
      HasPeriods ℓ.C (ℓ.k.ι y))
    (N : ℕ) (x : ℓ.k.E) (hx : ‖ℓ.k.ι x‖ ≤ 1)
    (hN : ∀ z : ℚ_[p], ‖(p : ℂ_[p])‖ ^ N ≤ ‖ℓ.k.ι x - ι z‖) :
    HasPeriods ℓ.C (ℓ.k.ι x) := by
  induction N generalizing x with
  | zero =>
    obtain ⟨a, ha⟩ := residue_digit U x hx
    rw [map_sub, ℓ.k.ι.commutes] at ha
    exact (ha.not_ge ((pow_zero _).symm.trans_le (hN _))).elim
  | succ N ih =>
    obtain ⟨a, ha⟩ := residue_digit U x hx
    let c := algebraMap ℤ_[p] ℚ_[p] a
    let y := x - j c
    have hy : HasPeriods ℓ.C (ℓ.k.ι y) := by
      by_cases h : ‖(p : ℂ_[p])‖ < ‖ℓ.k.ι y‖
      · exact annulus y h ha
      have hp : 0 < ‖(p : ℂ_[p])‖ :=
        norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      let w := y / (p : ℓ.k.E)
      have hw : ‖ℓ.k.ι w‖ ≤ 1 := by
        rw [show w = y / (p : ℓ.k.E) from rfl, map_div₀, map_natCast,
          norm_div, div_le_iff₀ hp, one_mul]
        exact le_of_not_gt h
      have hev : (p : ℂ_[p]) * ℓ.k.ι w = ℓ.k.ι y := by
        rw [show w = y / (p : ℓ.k.E) from rfl, map_div₀, map_natCast,
          mul_div_cancel₀ _ (norm_pos_iff.mp hp)]
      have hb (z : ℚ_[p]) : ‖(p : ℂ_[p])‖ ^ N ≤ ‖ℓ.k.ι w - ι z‖ := by
        apply le_of_mul_le_mul_left _ hp
        have hh := hN (c + p * z)
        rw [pow_succ', map_add, map_mul, map_natCast, ← sub_sub] at hh
        rw [← norm_mul, mul_sub, hev, show y = x - j c from rfl, map_sub, ℓ.k.ι.commutes]
        exact hh
      exact hev ▸ scale (ih w hw hb)
    have he : ℓ.k.ι y + ι c = ℓ.k.ι x := by
      rw [show y = x - j c from rfl, map_sub, ℓ.k.ι.commutes, sub_add_cancel]
    exact he ▸ translate hy a

private theorem periods_of_integral (U : ShimuraUntilt ℓ) (split : HasPeriods ℓ.C 0)
    (annulus : ∀ y : ℓ.k.E, ‖(p : ℂ_[p])‖ < ‖ℓ.k.ι y‖ → ‖ℓ.k.ι y‖ < 1 →
      HasPeriods ℓ.C (ℓ.k.ι y))
    (x : ℓ.k.E) (hx : ‖ℓ.k.ι x‖ ≤ 1) : HasPeriods ℓ.C (ℓ.k.ι x) := by
  by_cases h : ℓ.k.ι x ∈ Set.range ι
  · obtain ⟨z, hz⟩ := h
    let a : ℤ_[p] := ⟨z,
      (PadicComplex.norm_extends' p z).symm.trans_le ((congrArg norm hz).trans_le hx)⟩
    have he : 0 + ι (algebraMap ℤ_[p] ℚ_[p] a) = ℓ.k.ι x := (zero_add _).trans hz
    exact he ▸ translate split a
  · obtain ⟨N, hN⟩ := lower_bound _ h
    exact periods_of_bounded U annulus N x hx hN

private theorem periods_of_annulus (U : ShimuraUntilt ℓ) (split : HasPeriods ℓ.C 0)
    (annulus : ∀ y : ℓ.k.E, ‖(p : ℂ_[p])‖ < ‖ℓ.k.ι y‖ → ‖ℓ.k.ι y‖ < 1 →
      HasPeriods ℓ.C (ℓ.k.ι y)) (x : ℓ.k.E) : HasPeriods ℓ.C (ℓ.k.ι x) := by
  by_cases hx : ‖ℓ.k.ι x‖ ≤ 1
  · exact periods_of_integral U split annulus x hx
  have h : ‖ℓ.k.ι x⁻¹‖ ≤ 1 := by
    rw [map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge hx)
  have hn : ℓ.k.ι x ≠ 0 := fun e => hx (by rw [e, norm_zero]; exact zero_le_one)
  have ht := periods_of_integral U split annulus x⁻¹ h
  rw [map_inv₀] at ht
  simpa only [inv_inv] using invert ht (inv_ne_zero hn)

end Normalization

section Leg

private theorem pull_leg_unit {Z W : LegTest p} (f : LegMap W Z) :
    ∃ u : W.Rˣ, f.dR (Z.inc Z.ξ) = u.val * W.inc W.ξ := by
  have h := WittVector.ker_fontaineTheta_eq_span_map f.plus Z.kernel
  rw [W.kernel] at h
  have h' := congrArg (Ideal.map W.inc) h
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton] at h'
  have he : f.dR (Z.inc Z.ξ) = W.inc (WittVector.map (PreTilt.map p f.plus) Z.ξ) :=
    RingHom.congr_fun f.witt Z.ξ
  rw [← he] at h'
  have h₁ : f.dR (Z.inc Z.ξ) ∈ Ideal.span {W.inc W.ξ} :=
    h'.symm ▸ Ideal.mem_span_singleton_self _
  have h₂ : W.inc W.ξ ∈ Ideal.span {f.dR (Z.inc Z.ξ)} :=
    h' ▸ Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h₁
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp h₂
  have hm : W.inc W.ξ * (u * v) = W.inc W.ξ * 1 := by
    rw [mul_one, ← mul_assoc, ← hu, ← hv]
  have huv : u * v = 1 := W.parameter.left hm
  exact ⟨⟨u, v, huv, (mul_comm v u).trans huv⟩, hu.trans (mul_comm _ _)⟩

private theorem column_divisibility (U : ShimuraUntilt ℓ) (x : U.C)
    (A : Matrix (Fin 2) (Fin 2) U.Z.R)
    (ha : (A.map U.red).mulVec ![x,1] = 0) :
    ∃ (c : U.Z.R) (v : Fin 2 → U.Z.R), U.red c = x ∧
      ∀ i, A i 0 * c + A i 1 = U.Z.inc U.Z.ξ * v i := by
  obtain ⟨c, hc⟩ := U.onto x
  have hd (i : Fin 2) : U.Z.inc U.Z.ξ ∣ A i 0 * c + A i 1 := by
    rw [← Ideal.mem_span_singleton, ← U.kernel, RingHom.mem_ker, map_add, map_mul, hc]
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.zero_apply] using congrFun ha i
  choose v hv using hd
  exact ⟨c, v, hc, hv⟩

-- Divide the exceptional column by the parameter. The simple determinant
-- makes this new pair of columns an integral basis.
private theorem factor {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (c t : R) (ht : IsRegular t) (u : Rˣ) (hd : A.det = t * u.val) (v : Fin 2 → R)
    (hv : ∀ i, A i 0 * c + A i 1 = t * v i) :
    ∃ L V : GL (Fin 2) R, A = L.val * !![t,0;0,1] * V.val := by
  let B := !![v 0, A 0 0; v 1, A 1 0]
  have hB : B.det = -u.val := by
    apply ht.left
    dsimp only
    rw [mul_neg, ← hd, Matrix.det_fin_two, Matrix.det_fin_two]
    change t * (v 0 * A 1 0 - A 0 0 * v 1) = _
    rw [mul_sub, ← mul_assoc, ← hv, mul_comm (A 0 0) (v 1), ← mul_assoc, ← hv]
    ring
  let V : GL (Fin 2) R := GeneralLinearGroup.mk'' !![0,1;1,-c] (by simp [Matrix.det_fin_two])
  refine ⟨GeneralLinearGroup.mk'' B (by rw [hB]; exact u.isUnit.neg), V, ?_⟩
  change A = B * !![t,0;0,1] * !![0,1;1,-c]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [mul_comm (v 0), ← hv]
    ring
  · rw [mul_comm (v 1), ← hv]
    ring

private theorem factor_map {R T : Type} [CommRing R] [CommRing T] (i : R →+* T)
    (t : R) (z : Tˣ) (hz : i t = z.val) :
    (!![t,0;0,1].map i) = (legDiagonal z (shimuraMu 2 1)).val := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [legDiagonal, shimuraMu_def, hz]

private theorem factor_bound (Z : LegTest p) (L V : GL (Fin 2) Z.R)
    (B : GL (Fin 2) Z.K) (hb : B.val =
      (L.val * !![Z.inc Z.ξ,0;0,1] * V.val).map (algebraMap Z.R Z.K)) :
    BoundedModification (Z := Z) B (shimuraMu 2 1) := by
  intro W _ f
  obtain ⟨u, hu⟩ := pull_leg_unit f
  let k := algebraMap W.R W.K
  let i := k.comp f.dR
  let w := Units.map k.toMonoidHom u
  let z := W.uniformizer
  have he : i (Z.inc Z.ξ) = (w * z).val := by
    rw [RingHom.comp_apply, hu, map_mul, Units.val_mul]
    rfl
  refine ⟨shimuraMu 2 1, map f.dR L * legDiagonal u (shimuraMu 2 1), map f.dR V,
    LegBound.refl (shimuraMu_bound (n := 2) 1).1.1, ?_⟩
  have hd : map k (legDiagonal u (shimuraMu 2 1)) * legDiagonal z (shimuraMu 2 1) =
      legDiagonal (w * z) (shimuraMu 2 1) := by
    apply Units.ext
    change (Matrix.diagonal _).map k * Matrix.diagonal _ = Matrix.diagonal _
    rw [Matrix.diagonal_map (map_zero k), Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    rw [mul_zpow, Units.val_mul, ← map_zpow]
    rfl
  rw [map_mul, mul_assoc (map k (map f.dR L)), hd]
  apply Units.ext
  change B.val.map f.punct = (L.val.map i) * _ * (V.val.map i)
  rw [hb, Matrix.map_map, ← RingHom.coe_comp, f.square]
  change i.mapMatrix (L.val * _ * V.val) = _
  rw [map_mul, map_mul]
  exact congrArg (fun a => L.val.map i * a * V.val.map i)
    (factor_map i (Z.inc Z.ξ) (w * z) he)

private theorem flag_of_column (y : ShimuraPoint ℓ 2) (hy : y.d = 1) (x : y.U.C)
    (A : Matrix (Fin 2) (Fin 2) y.U.Z.R)
    (he : (map (y.Y.expand y.U.Z) y.chart.β).val = A.map (algebraMap y.U.Z.R y.U.Z.K))
    (ha : (A.map y.U.red).mulVec ![x,1] = 0) : y.flag = shimuraLine x := by
  obtain ⟨c, v, hc, hv⟩ := column_divisibility y.U x A ha
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [shimuraLine_def, Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ⟨![c,1], funext (Fin.forall_fin_two.mpr ⟨hc, map_one _⟩), ?_⟩
    intro i
    let k := algebraMap y.U.Z.R y.U.Z.K
    have hcol : A.mulVec ![c,1] i = y.U.Z.inc y.U.Z.ξ * v i := by
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one] using hv i
    refine ⟨v i, ?_⟩
    change k (v i) = (map (y.Y.expand y.U.Z) y.chart.β).val.mulVec
      (y.U.Z.uniformizer⁻¹.val • (k ∘ ![c,1])) i
    rw [he, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← k.map_mulVec, hcol, map_mul]
    rw [← mul_assoc, show y.U.Z.uniformizer⁻¹.val * k (y.U.Z.inc y.U.Z.ξ) = 1 from
      Units.inv_mul y.U.Z.uniformizer, one_mul]
  · rw [shimuraLine_def, finrank_span_singleton (fun h => one_ne_zero (congrFun h 1)),
      (arithmetic_line y).2.2.1, hy]
    rfl

private theorem red_pull (U : ShimuraUntilt ℓ) (a : ℓ.C.test.R) :
    U.red (U.b.dR a) = U.embed (ℓ.P.res (ℓ.C.plus.symm a)) := by
  obtain ⟨t, rfl⟩ := ℓ.C.plus.surjective a
  rw [RingEquiv.symm_apply_apply]
  exact RingHom.congr_fun U.square t

private theorem pull_column (U : ShimuraUntilt ℓ) (x : ℓ.k.E)
    (A : Matrix (Fin 2) (Fin 2) ℓ.C.test.R)
    (h : (A.map (ℓ.P.res.toRingHom.comp ℓ.C.plus.symm.toRingHom)).mulVec ![ℓ.k.ι x,1] = 0) :
    ((A.map U.b.dR).map U.red).mulVec ![U.cyclotomic x,1] = 0 := by
  let r := ℓ.P.res.toRingHom.comp ℓ.C.plus.symm.toRingHom
  have he : (A.map U.b.dR).map U.red = (A.map r).map U.embed := by
    ext i j
    exact red_pull U _
  have hx : U.embed ∘ (![ℓ.k.ι x,1] : Fin 2 → ℂ_[p]) = ![U.cyclotomic x,1] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, map_one _⟩)
  rw [he, ← hx]
  funext i
  rw [← U.embed.map_mulVec, h]
  exact map_zero _

private theorem pull_frame (Y : LegCurve p) (D : ShtukaDatum p 2) (U : ShimuraUntilt ℓ)
    (β : GL (Fin 2) (Y.M ℓ.C.test)) (A : Matrix (Fin 2) (Fin 2) ℓ.C.test.R)
    (hb : map (Y.coeff ℓ.C.test) D.b * map (Y.φ ℓ.C.test).toRingHom β = β)
    (he : (map (Y.expand ℓ.C.test) β).val = A.map (algebraMap ℓ.C.test.R ℓ.C.test.K)) :
    let B := map (Y.pull U.b) β
    map (Y.coeff U.Z) D.b * map (Y.φ U.Z).toRingHom B = B ∧
      (map (Y.expand U.Z) B).val = (A.map U.b.dR).map (algebraMap U.Z.R U.Z.K) := by
  have hφ : map (Y.φ U.Z).toRingHom (map (Y.pull U.b) β) =
      map (Y.pull U.b) (map (Y.φ ℓ.C.test).toRingHom β) := by
    simpa only [GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply] using
      congrArg (fun k => map k β) (Y.pull_φ U.b).symm
  have hc : map (Y.pull U.b) (map (Y.coeff ℓ.C.test) D.b) = map (Y.coeff U.Z) D.b := by
    simpa only [GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply] using
      congrArg (fun k => map k D.b) (Y.pull_coeff U.b)
  have hx : map (Y.expand U.Z) (map (Y.pull U.b) β) =
      map U.b.punct (map (Y.expand ℓ.C.test) β) := by
    simpa only [GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply] using
      congrArg (fun k => map k β) (Y.pull_expand U.b)
  dsimp only
  constructor
  · rw [hφ, ← hc, ← map_mul, hb]
  · rw [hx]
    change (map (Y.expand ℓ.C.test) β).val.map U.b.punct = _
    rw [he, Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp, U.b.square]
    rfl

private theorem point_of_periods (U : ShimuraUntilt ℓ) (x : ℓ.k.E)
    (h : HasPeriods ℓ.C (ℓ.k.ι x)) :
    ∃ y : ShimuraPoint ℓ 2, y.U = U ∧ y.d = 1 ∧ y.flag = shimuraLine (y.U.cyclotomic x) := by
  obtain ⟨Y, D, K, S, β, A, u, hK, hD, hb, he, hd, ha⟩ := h
  obtain ⟨hb', he'⟩ := pull_frame Y D U β A hb he
  have ha' := pull_column U x A ha
  obtain ⟨c, v, _, hv⟩ := column_divisibility U _ _ ha'
  obtain ⟨a, hα⟩ := pull_leg_unit U.b
  let w := a * Units.map U.b.dR.toMonoidHom u
  have hd' : (A.map U.b.dR).det = U.Z.inc U.Z.ξ * w.val := by
    change (U.b.dR.mapMatrix A).det = _
    rw [← U.b.dR.map_det, hd, map_mul, hα, mul_comm a.val, mul_assoc]
    rfl
  obtain ⟨L, V, heq⟩ := factor _ _ _ U.Z.parameter w hd' v hv
  let B := map (Y.pull U.b) β
  have hbound : BoundedModification (Z := U.Z) (map (Y.expand U.Z) B) D.μ := by
    rw [hD]
    exact factor_bound _ L V _ (heq ▸ he')
  let z : LocalShtukaChart Y D U.Z := ⟨B, hb', hbound⟩
  let y : ShimuraPoint ℓ 2 := ⟨U, Y, D, 1, hD, K, hK, S, z⟩
  exact ⟨y, rfl, rfl, flag_of_column y rfl _ _ he' ha'⟩

end Leg

section Arithmetic

local notation "ℤ₀" => 𝓞 ℚ
local notation "S₀" => GlobalDisc ℚ ℚ ℤ₀
local notation "disc[" l "]" => DivisionDisc (MultiplicativeBase.G M) (FirstDivision.v l)
  (FirstDivision.v l) ℤ₀ 1
local notation "t[" l "]" => divisionFactorDisc (MultiplicativeBase.G M) (FirstDivision.v l)
  (FirstDivision.v l) ℤ₀ 1
local notation "punct[" l "]" => PuncturedDivisionDisc (MultiplicativeBase.G M)
  (FirstDivision.v l) (FirstDivision.v l) ℤ₀ 1
local notation "x₁[" l "]" => PunctureIndex.mk (FirstDivision.v l) (FirstDivision.v l)
  (FirstDivision.hw l) 0

-- Exchange the two Tate coordinates so that the comparison is in the
-- order used by arithmetic_lift_specializes. This is a change inside the
-- hyperspecial orbit, so the specialization still has the original frame.
private theorem swapPoint (y : ShimuraPoint ℓ 2) (hy : y.d = 1) (a : ℓ.k.E)
    (hf : y.flag = shimuraLine (y.U.cyclotomic a)) :
    ∃ z : ShimuraPoint ℓ 2, z.d = 1 ∧
      z.flag = Submodule.span z.U.C {![1, z.U.cyclotomic a]} ∧
      ∀ X, z.FromIntegral X → y.FromIntegral X := by
  let Z := y.U.Z
  let B := y.chart.β * switchAxes (y.Y.M Z)
  let chart : LocalShtukaChart y.Y y.D Z :=
    { β := B
      descent := by
        dsimp only [B]
        rw [map_mul, ← mul_assoc, y.chart.descent, switchAxes_map]
      bound := by
        intro W hW f
        obtain ⟨m, P, Q, h, he⟩ := y.chart.bound W hW f
        refine ⟨m, P, Q * switchAxes W.R, h, ?_⟩
        dsimp only [B]
        rw [map_mul, map_mul, he, map_mul (map (algebraMap W.R W.K)) Q, switchAxes_map,
          switchAxes_map, switchAxes_map, mul_assoc] }
  let z : ShimuraPoint ℓ 2 := { y with chart := chart }
  refine ⟨z, hy, Eq.symm (Submodule.eq_of_le_of_finrank_eq ?_ ?_), ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨c, hc⟩ := y.U.onto (y.U.cyclotomic a)
    refine Submodule.subset_span ⟨![1,c], ?_, ?_⟩
    · exact funext (Fin.forall_fin_two.mpr ⟨map_one y.U.red, hc⟩)
    let i := algebraMap Z.R Z.K
    have hm : Z.uniformizer⁻¹.val • (i ∘ ![c,1]) ∈ inverseLegLattice y.chart := by
      rw [(arithmetic_line y).2.2.2, hf, shimuraLine_def]
      refine ⟨![c,1], by rw [smul_smul, Units.mul_inv, one_smul], ?_⟩
      rw [show y.U.red ∘ (![c,1] : Fin 2 → Z.R) = ![y.U.cyclotomic a,1] from
        funext (Fin.forall_fin_two.mpr ⟨hc, map_one _⟩)]
      exact Submodule.mem_span_singleton_self _
    have hs : (switchAxes Z.K).val.mulVec (i ∘ ![1,c]) = i ∘ ![c,1] := by
      funext j
      fin_cases j <;> simp [switchAxes, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    intro j
    change (map (y.Y.expand Z) B).val.mulVec (Z.uniformizer⁻¹.val • (i ∘ ![1,c])) j
      ∈ Set.range i
    dsimp only [B]
    rw [map_mul, switchAxes_map, GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_smul, hs]
    exact hm j
  · rw [finrank_span_singleton (fun h => one_ne_zero (congrFun h 0)),
      (arithmetic_line z).2.2.1, show z.d = 1 from hy]
    rfl
  · rintro X ⟨b, s, e, c, w, hc, hw, hl⟩
    refine ⟨b, s, e, c, w, hc, hw.trans ?_, hl⟩
    apply (y.S.orbit chart y.chart).mpr
    intro W _ f
    refine ⟨⟨switchAxes ℤ_[p], by rw [y.full]; exact Subgroup.mem_top _⟩, ?_⟩
    dsimp only [chart, B]
    rw [map_mul, switchAxes_map, switchAxes_map]

private theorem swappedLift (ℓ : FirstDivision M p) (a : disc[ℓ]) :
    ∃ V : GL (Fin 2) disc[ℓ],
      arithmeticMatrix ℓ 1 V = !![t[ℓ], 0; -a, 1] ∧
      ArithmeticLift ℓ 1 (Submodule.span ℓ.k.E {![1,ℓ.k.red a]}) V := by
  let V : GL (Fin 2) disc[ℓ] := GeneralLinearGroup.mk'' !![1,0;-a,1] (by
    rw [Matrix.det_fin_two]
    change IsUnit ((1 : disc[ℓ]) * 1 - 0 * -a)
    rw [one_mul, zero_mul, sub_zero]
    exact isUnit_one)
  have hV : V.val = !![1,0;-a,1] := rfl
  have he : arithmeticMatrix ℓ 1 V = !![t[ℓ], 0; -a, 1] := by
    rw [arithmeticMatrix_def, hV]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_mul]
  refine ⟨V, he, ?_⟩
  dsimp only [ArithmeticLift]
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · rw [Submodule.map_span, Set.image_singleton]
    have hr : Set.range (fun i : Fin 1 =>
        (Pi.single (⟨i.val, by omega⟩ : Fin 2) 1 : Fin 2 → ℓ.k.E)) =
        {Pi.single (0 : Fin 2) 1} := by
      ext x
      exact ⟨by rintro ⟨j, rfl⟩; fin_cases j; rfl,
        fun hx => ⟨0, (Set.mem_singleton_iff.mp hx).symm⟩⟩
    apply congrArg (Submodule.span ℓ.k.E)
    refine Eq.trans ?_ hr.symm
    apply congrArg (fun v : Fin 2 → ℓ.k.E => ({v} : Set (Fin 2 → ℓ.k.E)))
    change (!![1,0;-a,1].map ℓ.k.red).mulVec ![1,ℓ.k.red a] = Pi.single 0 1
    funext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · let i := algebraMap disc[ℓ] punct[ℓ]
    rw [Matrix.det_fin_two]
    change IsUnit (i t[ℓ] * i 1 - i 0 * i (-a))
    rw [map_one, map_zero, mul_one, zero_mul, sub_zero]
    exact IsLocalization.Away.algebraMap_isUnit _
  · have ht : ℓ.k.red t[ℓ] = 0 := RingHom.mem_ker.mp
      (ℓ.k.kernel.symm ▸ Ideal.mem_span_singleton_self _)
    ext x
    rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      Submodule.mem_span_singleton]
    constructor
    · intro h
      have h1 := congrFun h 1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
      change ℓ.k.red (-a) * x 0 + ℓ.k.red 1 * x 1 = 0 at h1
      rw [map_neg, map_one, one_mul, neg_mul, neg_add_eq_zero] at h1
      refine ⟨x 0, funext (Fin.forall_fin_two.mpr ⟨mul_one _, ?_⟩)⟩
      exact (mul_comm _ _).trans h1
    · rintro ⟨c,rfl⟩
      rw [Matrix.mulVec_smul]
      have h : (!![t[ℓ],0;-a,1].map ℓ.k.red).mulVec ![1,ℓ.k.red a] = 0 := by
        funext j
        fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ht]
      rw [h, smul_zero]

private theorem swappedEdge (a : disc[ℓ]) (X : Shtuka.{0,0,0,0} M.G ℤ₀ 2)
    (e : Module.Basis (Fin 2) S₀ X.carrier) (h : EdgeMatrix (X := X) e x₁[ℓ]
      (!![1, -a; 0, t[ℓ]].map (algebraMap disc[ℓ] punct[ℓ]))) :
    EdgeMatrix (X := X) (e.reindex Fin.revPerm) x₁[ℓ]
      (!![t[ℓ], 0; -a, 1].map (algebraMap disc[ℓ] punct[ℓ])) := by
  intro j
  rw [Module.Basis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply, h j.rev,
    Fin.sum_univ_two, Fin.sum_univ_two]
  refine (add_comm _ _).trans ?_
  simp only [Module.Basis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
  fin_cases j <;> rfl

private theorem planeFromFraming (a : disc[ℓ]) (X : Shtuka.{0,0,0,0} M.G ℤ₀ 2)
    (e : Module.Basis (Fin 2) S₀ X.carrier) (h : EdgeMatrix (X := X) e x₁[ℓ]
      (!![1, -a; 0, t[ℓ]].map (algebraMap disc[ℓ] punct[ℓ])))
    (y : ShimuraPoint ℓ 2) (hy : y.d = 1)
    (hf : y.flag = shimuraLine (y.U.cyclotomic (ℓ.k.red a))) : y.FromIntegral X := by
  obtain ⟨z, hz, hfz, back⟩ := swapPoint y hy _ hf
  obtain ⟨V, he, hv⟩ := swappedLift ℓ a
  apply back
  refine arithmetic_lift_specializes z _ ?_ V (by rw [hz]; exact hv) X
    (e.reindex Fin.revPerm) (by rw [hz, he]; exact swappedEdge a X e h)
  rw [hfz, extendFlag]
  let f := z.U.cyclotomic
  let u : Fin 2 → ℓ.k.E := ![1,ℓ.k.red a]
  have hu : f ∘ u = ![1,f (ℓ.k.red a)] :=
    funext (Fin.forall_fin_two.mpr ⟨map_one f, rfl⟩)
  rw [← hu]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact Submodule.mem_span_singleton.mpr ⟨f c, funext fun i => (map_mul f c (u i)).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨u, Submodule.mem_span_singleton_self _, rfl⟩

/-- Paper: Complete IV.2.9.3.1, pp. 439–440. Normalize the cyclotomic coordinate,
pull the comparison back to the specified untilt and identify the integral
specialization of the given shtuka using the exchange of the two axes.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
public theorem from_annulus (U : ShimuraUntilt ℓ) (a : disc[ℓ])
    (X : Shtuka.{0,0,0,0} M.G ℤ₀ 2) (e : Module.Basis (Fin 2) S₀ X.carrier)
    (h : EdgeMatrix (X := X) e x₁[ℓ]
      (!![1, -a; 0, t[ℓ]].map (algebraMap disc[ℓ] punct[ℓ])))
    (Y : LegCurve p) (spaces : ∀ D : ShtukaDatum p 2, D.μ = shimuraMu 2 1 →
      ∀ K, Nonempty (LocalShtukaSpace Y D K))
    (annulus : ∀ x : ℓ.k.E, ‖(p : ℂ_[p])‖ < ‖ℓ.k.ι x‖ → ‖ℓ.k.ι x‖ < 1 →
      HasPeriods ℓ.C (ℓ.k.ι x)) :
    ∃ y : ShimuraPoint ℓ 2, y.U = U ∧ y.d = 1 ∧ y.FromIntegral X ∧
      y.flag = shimuraLine (y.U.cyclotomic (ℓ.k.red a)) := by
  have hs := zero_periods ℓ.C Y spaces
  obtain ⟨y, hy, hd, hf⟩ := point_of_periods U (ℓ.k.red a) (periods_of_annulus U hs annulus _)
  exact ⟨y, hy, hd, planeFromFraming a X e h y hd hf, hf⟩

end Arithmetic
end Masullo.PartIV.Shtukas.PlaneFraming
