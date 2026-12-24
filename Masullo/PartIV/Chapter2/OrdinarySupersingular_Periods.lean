module

public import Masullo.PartIV.Chapter2.OrdinarySupersingular_Framing
public import Masullo.PartIV.Chapter2.OrdinarySupersingular_Witt

/-! Scalar sections and the supersingular frame for Complete IV.2.9.3, pp. 439–440.
The annulus calculation gives two Witt vectors. All arguments here are
conditional on data for single meromorphic sections on the same curve as
the local space. -/

noncomputable section
namespace Masullo.PartIV.Shtukas.Annulus

open scoped Matrix
open Matrix (GeneralLinearGroup)
open Matrix.GeneralLinearGroup (map)

variable {p : ℕ} [Fact p.Prime] {P : DeRhamPeriods p}

local notation "Q₀" => FractionRing (WittVector p (AlgebraicClosure (ZMod p)))
local notation "red[" C "]" => RingHom.comp (AlgHom.toRingHom (DeRhamPeriods.res P))
  (RingEquiv.toRingHom (RingEquiv.symm (PeriodPoint.plus C)))
local notation "i[" Z "]" => algebraMap (LegTest.R Z) (LegTest.K Z)

/-- Paper: Complete Example IV.2.9.3.2, p. 440. The supersingular descent matrix. -/
@[expose] public def datum (p : ℕ) [Fact p.Prime] : ShtukaDatum p 2 :=
  let F := FractionRing (WittVector p (AlgebraicClosure (ZMod p)))
  ⟨GeneralLinearGroup.mk'' !![0,(p : F)⁻¹;1,0] (by
    simp [Matrix.det_fin_two, WittVector.FractionRing.p_ne_zero p (AlgebraicClosure (ZMod p))]),
    shimuraMu 2 1, (shimuraMu_bound (n := 2) 1).1.1⟩

variable (C : PeriodPoint P) (Y : LegCurve p)

/-- Scalar analysis needed from the meromorphic section functor at C.
For one Witt vector w = [t]v with v a unit, sum ∑_{n ∈ ℤ} p⁻ⁿ φ^(2n)(w).
The lift specifies the two integral expansions and the equation φ²a = pa.
The index is additive on nonzero products, as for the least dominant Witt
index at the Gauss norm of the untilt. Both leading indices are zero on
the specified open range. The constants condition concerns anti-invariant
sections. Clearing a possible simple pole and checking its residue tests
regularity at the chosen leg, hence at each of its Frobenius translates. -/
public structure ScalarPeriods where
  index : Y.M C.test → ℤ
  prime : index p = 1
  product (a b : Y.M C.test) : a ≠ 0 → b ≠ 0 → index (a * b) = index a + index b
  lift :
    letI : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
    letI := P.complete
    ∀ (t : PreTilt 𝓞_ℂ_[p] p) (v : (WittVector p (PreTilt 𝓞_ℂ_[p] p))ˣ),
      ‖(p : ℂ_[p])‖ ^ p < ‖(t.untilt : ℂ_[p])‖ ^ (p*p-1) →
      ‖(t.untilt : ℂ_[p])‖ ^ (p*p-1) < ‖(p : ℂ_[p])‖ →
      let w := WittVector.teichmuller p t * v.val
      ∃ (a : Y.M C.test) (x y : C.test.R),
        Y.φ C.test (Y.φ C.test a) = (p : Y.M C.test) * a ∧
        Y.expand C.test a = i[C.test] x ∧ Y.expand C.test (Y.φ C.test a) = i[C.test] y ∧
        Evaluates w (red[C] x) ∧ Evaluates (WittVector.frobeniusEquiv p _ w) (red[C] y) ∧
        index a = 0 ∧ index (Y.φ C.test a) = 0
  constants (a : Y.M C.test) (x : C.test.R)
      (_ : Y.φ C.test a = -a)
      (_ : Y.expand C.test a * i[C.test] (C.test.inc C.test.ξ) = i[C.test] x)
      (_ : red[C] x = 0) : a ∈ Set.range (Y.coeff C.test)

variable {C Y}

private theorem lift_series (H : ScalarPeriods C Y) {A : ℂ_[p] × ℂ_[p]}
    (h : SeriesValue A) (hi : Interior A) :
    ∃ (a : Y.M C.test) (x y : C.test.R),
      Y.φ C.test (Y.φ C.test a) = (p : Y.M C.test) * a ∧
      Y.expand C.test a = i[C.test] x ∧ Y.expand C.test (Y.φ C.test a) = i[C.test] y ∧
      red[C] x = A.1 ∧ red[C] y = A.2 ∧ H.index a = 0 ∧ H.index (Y.φ C.test a) = 0 := by
  let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  let := P.complete
  obtain ⟨t, v, ht, hx, hy⟩ := witt_of_series h hi
  obtain ⟨a, x, y, ha, ex, ey, rx, ry, i, j⟩ :=
    H.lift t v (by rw [ht]; exact hi.1) (by rw [ht]; exact hi.2.1)
  exact ⟨a, x, y, ha, ex, ey, rx.unique hx, ry.unique hy, i, j⟩

private theorem integral_inj (Z : LegTest p) : Function.Injective i[Z] :=
  IsLocalization.injective Z.K (Submonoid.powers_le.mpr
    (isRegular_iff_mem_nonZeroDivisors.mp Z.parameter))

private theorem section_ne {A : ℂ_[p] × ℂ_[p]} (h : Interior A)
    {x : C.test.R} {a : Y.M C.test} (hx : red[C] x = A.1)
    (ha : Y.expand C.test a = i[C.test] x) : a ≠ 0 := by
  intro hzero
  rw [hzero, map_zero] at ha
  have he := integral_inj C.test (ha.symm.trans (map_zero _).symm)
  have hh := h.1
  have hpp : 1 < p * p := one_lt_mul_of_lt_of_le (Fact.out : p.Prime).one_lt
    (Fact.out : p.Prime).one_lt.le
  rw [← hx, he, map_zero, norm_zero, zero_pow (Nat.sub_ne_zero_of_lt hpp)] at hh
  exact hh.not_ge (by positivity)

private theorem det_ne (H : ScalarPeriods C Y) {a b : Y.M C.test}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (ha₀ : H.index a = 0) (ha₁ : H.index (Y.φ C.test a) = 0)
    (hb₀ : H.index b = 0) (hb₁ : H.index (Y.φ C.test b) = 0) :
    Y.φ C.test a * Y.φ C.test b - (p : Y.M C.test) * (a * b) ≠ 0 := by
  let : IsDomain (Y.M C.test) := Function.Injective.isDomain
    (C.field.symm.toRingHom.comp (Y.expand C.test))
    (C.field.symm.injective.comp (Y.expand_inj _ C.geometric))
  have hp : (p : Y.M C.test) ≠ 0 := by
    rw [← map_natCast (Y.coeff C.test)]
    exact (map_ne_zero_iff (Y.coeff C.test) (Y.coeff C.test).injective).mpr
      (WittVector.FractionRing.p_ne_zero p _)
  intro he
  have hi := congrArg H.index (sub_eq_zero.mp he)
  rw [H.product _ _ ((map_ne_zero_iff _ (Y.φ C.test).injective).mpr ha)
      ((map_ne_zero_iff _ (Y.φ C.test).injective).mpr hb),
    H.product _ _ hp (mul_ne_zero ha hb), H.product _ _ ha hb, H.prime, ha₀, ha₁, hb₀, hb₁] at hi
  norm_num at hi

-- Divide by Fontaine's period. The quotient is anti-invariant, so
-- regularity at this leg suffices to apply the constants condition.
private theorem simple_zero (H : ScalarPeriods C Y)
    {a : Y.M C.test} {x : C.test.R} (hn : a ≠ 0)
    (hf : Y.φ C.test a = -((p : Y.M C.test) * a))
    (he : Y.expand C.test a = i[C.test] x) (hr : red[C] x = 0) :
    IsUnit a ∧ ∃ v : C.test.Rˣ, x = C.test.inc C.test.ξ * v.val := by
  let Z := C.test
  obtain ⟨t, u, ht, hu⟩ := Y.fontaineT Z C.geometric
  rw [map_natCast] at ht
  let r := a * t⁻¹.val
  have hr' : r * t.val = a := by rw [show r = a * _ from rfl, mul_assoc, Units.inv_mul, mul_one]
  have hφ : Y.φ Z r = -r := by
    apply (t.isUnit.map (Y.φ Z)).mul_left_inj.mp
    rw [← map_mul, hr', hf, ht, neg_mul, mul_left_comm r, hr']
  have hreg : Y.expand Z r * i[Z] (Z.inc Z.ξ) = i[Z] (u⁻¹.val * x) := by
    apply (u.isUnit.map i[Z]).mul_right_inj.mp
    rw [← map_mul, ← mul_assoc u.val, Units.mul_inv, one_mul, mul_left_comm, ← map_mul,
      ← hu, ← map_mul, hr', he]
  obtain ⟨q, hq⟩ := H.constants r _ hφ hreg (by rw [map_mul, hr, mul_zero])
  have hq' : q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hq
    exact hn (hr'.symm.trans (by rw [← hq, zero_mul]))
  have ha : a = Y.coeff Z q * t.val := by rw [hq, hr']
  refine ⟨ha.symm ▸ ((isUnit_iff_ne_zero.mpr hq').map (Y.coeff Z)).mul t.isUnit,
    u * ((isUnit_iff_ne_zero.mpr hq').map Z.unram).unit, ?_⟩
  apply integral_inj Z
  rw [← he, ha, map_mul, hu, Units.val_mul, IsUnit.unit_spec]
  have hc := RingHom.congr_fun (Y.constants Z) q
  rw [RingHom.comp_apply, RingHom.comp_apply] at hc
  rw [hc, ← map_mul, mul_comm (Z.unram q), mul_comm u.val (Z.inc Z.ξ), mul_assoc]

private theorem matrix_descent (Y : LegCurve p) (Z : LegTest p)
    (a b : Y.M Z) (ha : Y.φ Z (Y.φ Z a) = (p : Y.M Z) * a)
    (hb : Y.φ Z (Y.φ Z b) = (p : Y.M Z) * b)
    (β : GL (Fin 2) (Y.M Z))
    (hv : β.val = !![a,-Y.φ Z b;Y.φ Z a,-((p : Y.M Z) * b)]) :
    map (Y.coeff Z) (datum p).b * map (Y.φ Z).toRingHom β = β := by
  have hp : Y.coeff Z (p : Q₀)⁻¹ * (p : Y.M Z) = 1 := by
    rw [← map_natCast (Y.coeff Z), ← map_mul,
      inv_mul_cancel₀ (WittVector.FractionRing.p_ne_zero p _), map_one]
  apply Units.ext
  change (!![0,(p : Q₀)⁻¹;1,0].map (Y.coeff Z)) * β.val.map (Y.φ Z).toRingHom = β.val
  rw [hv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, ← mul_assoc, hp]

private theorem det_formula {R : Type} [CommRing R] (a b f g : R) (p : ℕ) :
    (!![a, -g; f, -((p : R) * b)]).det = f * g - (p : R) * (a * b) := by
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem reduction_zero {R : Type} [CommRing R] (r : R →+* ℂ_[p])
    {z : ℂ_[p]} {a b f g : R}
    (hx : z * r a = r g) (hy : z * r f = (p : ℂ_[p]) * r b) :
    r (f * g - (p : R) * (a * b)) = 0 ∧
    (!![a, -g; f, -((p : R) * b)].map r).mulVec ![z,1] = 0 := by
  constructor
  · rw [map_sub, map_mul, map_mul, map_mul, map_natCast, ← hx, mul_left_comm, ← mul_assoc,
      hy, sub_eq_zero]
    ring
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm _ z, hx, hy]

/-- Build the rank-two comparison from single-section lifts. Its columns are
(a,φa) and −(φb,pb). Their determinant is a scalar of Frobenius eigenvalue
−p and cannot vanish by additivity of the leading Witt index. -/
public theorem hasPeriods_of_scalar (H : ScalarPeriods C Y)
    (K : TateLevel p 2) (hK : K.K = ⊤) (S : LocalShtukaSpace Y (datum p) K)
    (z : ℂ_[p]) (h₀ : ‖(p : ℂ_[p])‖ < ‖z‖) (h₁ : ‖z‖ < 1) :
    PlaneFraming.HasPeriods C z := by
  obtain ⟨A, B, hA, hB, hi, hj, hx, hy⟩ := match_values z h₀ h₁
  obtain ⟨a, x, f, ha, ex, ef, rx, rf, ia, ia'⟩ := lift_series H hA hi
  obtain ⟨b, y, g, hb, ey, eg, ry, rg, ib, ib'⟩ := lift_series H hB hj
  have hn := det_ne H (section_ne hi rx ex) (section_ne hj ry ey) ia ia' ib ib'
  rw [← rx, ← rg] at hx
  rw [← rf, ← ry] at hy
  obtain ⟨hr, hv⟩ := reduction_zero red[C] hx hy
  let Z := C.test
  let φ := Y.φ Z
  let δ := φ a * φ b - (p : Y.M Z) * (a * b)
  have hφ : φ δ = -((p : Y.M Z) * δ) := by
    simp only [δ, φ, Z, map_sub, map_mul, map_natCast, ha, hb]
    ring
  have he : Y.expand Z δ = i[Z] (f * g - (p : Z.R) * (x * y)) := by
    simp only [δ, φ, Z, map_sub, map_mul, map_natCast, ex, ef, ey, eg]
  obtain ⟨hu, u, hdet⟩ := simple_zero H hn hφ he hr
  let β : GL (Fin 2) (Y.M Z) :=
    GeneralLinearGroup.mk'' !![a,-φ b;φ a,-((p : Y.M Z) * b)] (by
      rw [det_formula]
      exact hu)
  let L : Matrix (Fin 2) (Fin 2) Z.R := !![x,-g;f,-((p : Z.R) * y)]
  refine ⟨Y, datum p, K, S, β, L, u, hK, rfl, matrix_descent Y Z a b ha hb β rfl,
    ?_, (det_formula x y f g p).trans hdet, hv⟩
  change !![a,-φ b;φ a,-((p : Y.M Z) * b)].map (Y.expand Z) = L.map i[Z]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [L, φ, Z, ex, ey, ef, eg]

end Masullo.PartIV.Shtukas.Annulus
