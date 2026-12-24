module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic
public import Masullo.PartIII.Chapter4.FormalGroupDerivative
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PowerSeries.Substitution

/-! Complete §§III.4.2.3.3 and III.4.2.3.5, pp. 317–320. Divided differences, global and local Taylor frames, and connection operators. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct Simplicial

/-! ### §III.4.2.3.3 & §III.4.2.3.5: Divided-difference complex, operators, and connections -/

section CoordinateComplex

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete III.4.2.3.3 and III.4.2.3.6, pp. 317–320. Taylor translations
for a formally étale frame, including frames after localization. -/
structure LocalFrameTaylor {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    (f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R) where
  etale : f.toRingHom.FormallyEtale
  lift : Fin l → R →ₐ[𝓞 H] PowerSeries R
  origin (i a) : (lift i a).constantCoeff = a
  shift (i j) : lift i (f (MvPolynomial.X j)) =
    PowerSeries.C (f (MvPolynomial.X j)) + if i = j then PowerSeries.X else 0

/-- Paper: Complete III.4.2.3.3, pp. 317–318. A global étale frame gives a formally étale
Taylor frame with the same translations. -/
@[expose] def FrameTaylor.ofFrameTaylor {l : ℕ} {R : Type*}
    [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) : LocalFrameTaylor f where
  etale := t.etale.1
  lift := t.lift
  origin := t.origin
  shift := t.shift

/-- Paper: Complete III.4.2.3.6, p. 320. Restriction of the localized polynomial frame
to the polynomial algebra over the global ring of integers. -/
def localizedFrameMap {l : ℕ} {V₀ R : Type*} [CommRing V₀] [CommRing R]
    [Algebra (𝓞 H) R] [Algebra V₀ R] (f₀ : MvPolynomial (Fin l) V₀ →ₐ[V₀] R) :
    MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R :=
  MvPolynomial.aeval (fun i ↦ f₀ (MvPolynomial.X i))

/-- Paper: Complete III.4.2.3.6, p. 320. The restricted frame takes each variable to
its image under the étale frame over the localization. -/
theorem localizedFrameMap_X {l : ℕ} {V₀ R : Type*} [CommRing V₀] [CommRing R]
    [Algebra (𝓞 H) R] [Algebra V₀ R] (f₀ : MvPolynomial (Fin l) V₀ →ₐ[V₀] R) (i : Fin l) :
    localizedFrameMap (H := H) f₀ (MvPolynomial.X i) = f₀ (MvPolynomial.X i) :=
  MvPolynomial.aeval_X _ _

/-- Paper: Complete III.4.2.3.3, (III.4.2.3.7), p. 318. The `n`-th divided partial derivative
`∂_i^{[n]} : R →ₗ[B] R` in coordinate direction `i` of an étale frame `t : LocalFrameTaylor f`. -/
@[expose] def frameTaylorDir {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : LocalFrameTaylor f) (i : Fin l) (n : ℕ) :
    R →ₗ[𝓞 H] R :=
  ((PowerSeries.coeff n).restrictScalars (𝓞 H)).comp (t.lift i).toLinearMap

/-- Paper: Complete III.4.2.3.3, (III.4.2.3.7), p. 318. Higher divided partial derivative
`∂^{[ν]} = ∏_i ∂_i^{[ν_i]}` for a multi-index `ν : Fin l → ℕ`. -/
@[expose] def frameTaylorPartial {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : LocalFrameTaylor f) (ν : Fin l → ℕ) :
    R →ₗ[𝓞 H] R :=
  (List.finRange l).foldr (fun i acc ↦ (frameTaylorDir t i (ν i)).comp acc) LinearMap.id

/-- Paper: Complete III.4.2.3.3, (III.4.2.3.7), p. 318. Multi-index scalar factorial
`c_ν = ∏_i c_{ν_i} ∈ B`. -/
@[expose] def multiScalarFactorial {l : ℕ} (ν : Fin l → ℕ) : 𝓞 H :=
  ∏ i : Fin l, scalarFactorial M (ν i)

/-- Paper: Complete III.4.2.3.5, (III.4.2.3.10), pp. 319–320. Connection operators `∇_ν` on an
`R`-module `N` in an étale frame `t : LocalFrameTaylor f`: `B`-linear operators with `∇_0 = 1`,
Leibniz rule, composition rule, and quasi-nilpotence (`∇_ν(m) ∈ c_r N` for all but finitely many
`ν` for each `m ∈ N`, `r ≥ 1`). -/
structure RamifiedConnectionOperators {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : LocalFrameTaylor f)
    (N : Type*) [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [IsScalarTower (𝓞 H) R N] where
  op : (Fin l → ℕ) → (N →ₗ[𝓞 H] N)
  op_zero : op 0 = LinearMap.id
  leibniz : ∀ (ν : Fin l → ℕ) (a : R) (m : N),
    op ν (a • m) =
      ∑ p ∈ (Fintype.piFinset fun i : Fin l ↦ Finset.antidiagonal (ν i)),
        (∏ i : Fin l, ramifiedMulCoeff M (p i).1 (p i).2) •
          ((multiScalarFactorial M (fun i ↦ (p i).1) •
            frameTaylorPartial t (fun i ↦ (p i).1) a) •
            op (fun i ↦ (p i).2) m)
  comp : ∀ (α β : Fin l → ℕ) (m : N),
    op α (op β m) =
      (∏ i : Fin l, ramifiedAddCoeff M (α i) (β i)) • op (α + β) m
  quasiNilpotent : ∀ (m : N) (r : ℕ), 1 ≤ r →
    {ν : Fin l → ℕ | ¬ ∃ n : N, op ν m = scalarFactorial M r • n}.Finite

section TrivialConnectionHelpers

section ZeroTaylorCoefficient

private theorem coordinateScalarFactorial_zero : scalarFactorial M 0 = 1 := by
  simp only [scalarFactorial, factorialSeries, Nat.zero_div, pow_zero, Finset.prod_const_one,
    finprod_one, map_one]

private theorem frameTaylorDir_zero_apply {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : LocalFrameTaylor f) (i : Fin l) (x : R) :
    frameTaylorDir t i 0 x = x := by
  simpa only [frameTaylorDir, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AlgHom.toLinearMap_apply, PowerSeries.coeff_zero_eq_constantCoeff] using t.origin i x

end ZeroTaylorCoefficient

private theorem trivialConn_op_zero {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : LocalFrameTaylor f) :
    multiScalarFactorial M (0 : Fin l → ℕ) • frameTaylorPartial t (0 : Fin l → ℕ) =
      LinearMap.id := by
  have hdir (i : Fin l) : frameTaylorDir t i 0 = LinearMap.id :=
    LinearMap.ext (frameTaylorDir_zero_apply t i)
  have hfold (is : List (Fin l)) :
      is.foldr (fun i acc ↦ (frameTaylorDir t i 0).comp acc) LinearMap.id = LinearMap.id := by
    induction is with
    | nil => rfl
    | cons i is ih => rw [List.foldr_cons, ih, hdir, LinearMap.id_comp]
  rw [multiScalarFactorial, frameTaylorPartial]
  simp only [Pi.zero_apply, coordinateScalarFactorial_zero M, Finset.prod_const_one, one_smul]
  exact hfold _

section TaylorProduct

private theorem taylorFold_mul {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    (l : ℕ) (D : Fin l → ℕ → R →ₗ[B] R)
    (hD : ∀ i n x y, D i n (x * y) =
      ∑ p ∈ Finset.antidiagonal n, D i p.1 x * D i p.2 y)
    (ν : Fin l → ℕ) (x y : R) :
    (Fin.foldr l (fun i acc ↦ (D i (ν i)).comp acc) LinearMap.id) (x * y) =
      ∑ p ∈ Fintype.piFinset (fun i ↦ Finset.antidiagonal (ν i)),
        (Fin.foldr l (fun i acc ↦ (D i (p i).1).comp acc) LinearMap.id) x *
          (Fin.foldr l (fun i acc ↦ (D i (p i).2).comp acc) LinearMap.id) y := by
  classical
  induction l with
  | zero =>
    simp only [Fin.foldr_zero, LinearMap.id_apply, Fintype.piFinset_of_isEmpty,
      Finset.univ_unique, Finset.sum_singleton]
  | succ l ih =>
    let S : Fin (l + 1) → Finset (ℕ × ℕ) := fun i ↦ Finset.antidiagonal (ν i)
    have hS : Fintype.piFinset S =
        (S 0 ×ˢ Fintype.piFinset (Fin.tail S)).map
          (Fin.consEquiv (fun _ ↦ ℕ × ℕ)).toEmbedding := by
      simpa only [Finset.filter_true] using
        (Finset.filter_piFinset_eq_map_consEquiv S (fun _ ↦ True))
    simp only [Fin.foldr_succ, LinearMap.comp_apply]
    rw [ih (fun i ↦ D i.succ) (fun i ↦ hD i.succ) (fun i ↦ ν i.succ), map_sum]
    simp_rw [hD]
    rw [← Finset.sum_comm]
    change _ = ∑ p ∈ Fintype.piFinset S, _
    rw [hS, Finset.sum_map, Finset.sum_product]
    simp only [Equiv.toEmbedding_apply, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, S]
    rfl

private theorem frameTaylorPartial_mul {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : LocalFrameTaylor f)
    (ν : Fin l → ℕ) (x y : R) :
    frameTaylorPartial t ν (x * y) =
      ∑ p ∈ Fintype.piFinset (fun i ↦ Finset.antidiagonal (ν i)),
        frameTaylorPartial t (fun i ↦ (p i).1) x *
          frameTaylorPartial t (fun i ↦ (p i).2) y := by
  simp only [frameTaylorPartial, ← Fin.foldr_eq_finRange_foldr]
  refine taylorFold_mul l (frameTaylorDir t) (fun i n a b ↦ ?_) ν x y
  simp only [frameTaylorDir, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AlgHom.toLinearMap_apply, map_mul, PowerSeries.coeff_mul]

private theorem multiScalarFactorial_antidiagonal {l : ℕ} (ν : Fin l → ℕ) (p : Fin l → ℕ × ℕ)
    (hp : p ∈ Fintype.piFinset (fun i ↦ Finset.antidiagonal (ν i))) :
    (∏ i, ramifiedMulCoeff M (p i).1 (p i).2) *
        (multiScalarFactorial M (fun i ↦ (p i).1) *
          multiScalarFactorial M (fun i ↦ (p i).2)) = multiScalarFactorial M ν := by
  simp only [multiScalarFactorial, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [ramifiedMulCoeff_spec, Finset.mem_antidiagonal.mp (Fintype.mem_piFinset.mp hp i)]

end TaylorProduct

private theorem trivialConn_leibniz {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : LocalFrameTaylor f) (ν : Fin l → ℕ) (a m : R) :
    (multiScalarFactorial M ν • frameTaylorPartial t ν) (a • m) =
      ∑ p ∈ (Fintype.piFinset fun i : Fin l ↦ Finset.antidiagonal (ν i)),
        (∏ i : Fin l, ramifiedMulCoeff M (p i).1 (p i).2) •
          ((multiScalarFactorial M (fun i ↦ (p i).1) •
            frameTaylorPartial t (fun i ↦ (p i).1) a) •
            (multiScalarFactorial M (fun i ↦ (p i).2) •
              frameTaylorPartial t (fun i ↦ (p i).2)) m) := by
  simp only [smul_eq_mul, LinearMap.smul_apply]
  rw [frameTaylorPartial_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← multiScalarFactorial_antidiagonal M ν p hp, smul_mul_smul_comm, mul_smul]

section TaylorComposition

private theorem powerSeries_formallyEtale_ext {A B C : Type*}
    [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (hf : f.FormallyEtale)
    (L L' : B →+* PowerSeries C) (hcomp : L.comp f = L'.comp f)
    (h0 : PowerSeries.constantCoeff.comp L = PowerSeries.constantCoeff.comp L') : L = L' := by
  let : Algebra A B := f.toAlgebra
  let : Algebra A (PowerSeries C) := (L.comp f).toAlgebra
  let : Algebra.FormallyEtale A B := hf
  let g : B →ₐ[A] PowerSeries C :=
    { toRingHom := L, commutes' := fun _ ↦ rfl }
  let g' : B →ₐ[A] PowerSeries C :=
    { toRingHom := L', commutes' := fun x ↦ (RingHom.congr_fun hcomp x).symm }
  let J : Ideal (PowerSeries C) := Ideal.span {PowerSeries.X}
  have hsep : (⨅ n : ℕ, J ^ n) = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    rw [Ideal.mem_bot]
    apply PowerSeries.ext
    intro k
    have hk : a ∈ J ^ (k + 1) := (iInf_le (fun n : ℕ ↦ J ^ n) (k + 1)) ha
    dsimp only [J] at hk
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hk
    exact (hk k k.lt_succ_self).trans (map_zero _).symm
  have heq : g = g' := by
    apply Algebra.FormallyUnramified.ext_of_iInf J hsep
    intro b
    apply Ideal.Quotient.eq.mpr
    dsimp only [J]
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub]
    exact sub_eq_zero.mpr (RingHom.congr_fun h0 b)
  exact congrArg AlgHom.toRingHom heq

private theorem doubleTaylor_ext {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    {l : ℕ} {f : MvPolynomial (Fin l) B →ₐ[B] R} (hf : f.toRingHom.FormallyEtale)
    (u v : R →ₐ[B] PowerSeries (PowerSeries R))
    (hX : ∀ k, u (f (MvPolynomial.X k)) = v (f (MvPolynomial.X k)))
    (hzero : ∀ x, PowerSeries.constantCoeff (PowerSeries.constantCoeff (u x)) =
      PowerSeries.constantCoeff (PowerSeries.constantCoeff (v x))) : u = v := by
  have h : u.comp f = v.comp f := MvPolynomial.algHom_ext hX
  have hh := congrArg AlgHom.toRingHom h
  apply AlgHom.toRingHom_injective
  apply powerSeries_formallyEtale_ext f.toRingHom hf _ _ hh
  apply powerSeries_formallyEtale_ext f.toRingHom hf
  · exact congrArg (PowerSeries.constantCoeff.comp ·) hh
  · exact RingHom.ext hzero

private def doubleTaylorLift {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R}
    (t : LocalFrameTaylor f) (i j : Fin l) : R →ₐ[𝓞 H] PowerSeries (PowerSeries R) :=
  (PowerSeries.mapAlgHom (t.lift i)).comp (t.lift j)

private theorem doubleTaylorLift_X {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R}
    (t : LocalFrameTaylor f) (i j k : Fin l) :
    doubleTaylorLift t i j (f (MvPolynomial.X k)) =
      PowerSeries.C (PowerSeries.C (f (MvPolynomial.X k))) +
        (if i = k then PowerSeries.C PowerSeries.X else 0) +
        (if j = k then PowerSeries.X else 0) := by
  simp only [doubleTaylorLift, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, t.shift j,
    map_add, PowerSeries.map_C, AlgHom.coe_toRingHom, t.shift i]
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp only [hi, hj, ite_true, ite_false, PowerSeries.map_X, map_zero]

private theorem doubleTaylorLift_coeff {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R}
    (t : LocalFrameTaylor f) (i j : Fin l) (r s : ℕ) (x : R) :
    PowerSeries.coeff r (PowerSeries.coeff s (doubleTaylorLift t i j x)) =
      frameTaylorDir t i r (frameTaylorDir t j s x) := by
  simp only [doubleTaylorLift, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply,
    PowerSeries.coeff_map, AlgHom.coe_toRingHom,
    frameTaylorDir, LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply]

private def swapDoubleTaylor {R : Type*} [CommRing R] :
    PowerSeries (PowerSeries R) →+* PowerSeries (PowerSeries R) where
  toFun f := PowerSeries.mk fun n ↦ PowerSeries.mk fun m ↦
    PowerSeries.coeff n (PowerSeries.coeff m f)
  map_zero' := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, map_zero]
  map_one' := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;>
      simp only [hn, hm, ite_true, ite_false, map_zero, PowerSeries.coeff_one]
  map_add' f g := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, map_add]
  map_mul' f g := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum]
    exact Finset.sum_comm

private theorem swapDoubleTaylor_coeff {R : Type*} [CommRing R]
    (f : PowerSeries (PowerSeries R)) (r s : ℕ) :
    PowerSeries.coeff r (PowerSeries.coeff s (swapDoubleTaylor f)) =
      PowerSeries.coeff s (PowerSeries.coeff r f) := by
  change PowerSeries.coeff r (PowerSeries.coeff s (PowerSeries.mk
    (fun n ↦ PowerSeries.mk fun m ↦ PowerSeries.coeff n (PowerSeries.coeff m f)))) = _
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]

private theorem swapDoubleTaylor_C {R : Type*} [CommRing R] (f : PowerSeries R) :
    swapDoubleTaylor (PowerSeries.C f) = f.map PowerSeries.C := by
  ext n m
  rw [swapDoubleTaylor_coeff, PowerSeries.coeff_map, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp only [map_zero]

private theorem swapDoubleTaylor_map_C {R : Type*} [CommRing R] (f : PowerSeries R) :
    swapDoubleTaylor (f.map PowerSeries.C) = PowerSeries.C f := by
  ext n m
  rw [swapDoubleTaylor_coeff, PowerSeries.coeff_map, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp only [map_zero]

private theorem frameTaylorDir_commute {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R}
    (t : LocalFrameTaylor f) (i j : Fin l) (r s : ℕ) :
    Function.Commute (frameTaylorDir t i r) (frameTaylorDir t j s) := by
  let swap : PowerSeries (PowerSeries R) →ₐ[𝓞 H] PowerSeries (PowerSeries R) :=
    { toRingHom := swapDoubleTaylor
      commutes' := fun b ↦ by
        change swapDoubleTaylor (algebraMap (𝓞 H) (PowerSeries (PowerSeries R)) b) = _
        simp only [PowerSeries.algebraMap_apply, swapDoubleTaylor_C, PowerSeries.map_C] }
  have hswapX : swapDoubleTaylor (PowerSeries.X : PowerSeries (PowerSeries R)) =
      PowerSeries.C PowerSeries.X := by
    rw [← PowerSeries.map_X (PowerSeries.C (R := R)), swapDoubleTaylor_map_C]
  have heq : doubleTaylorLift t i j = swap.comp (doubleTaylorLift t j i) := by
    apply doubleTaylor_ext t.etale
    · intro k
      change doubleTaylorLift t i j (f (MvPolynomial.X k)) =
        swapDoubleTaylor (doubleTaylorLift t j i (f (MvPolynomial.X k)))
      rw [doubleTaylorLift_X, doubleTaylorLift_X]
      simp only [map_add, swapDoubleTaylor_C, PowerSeries.map_C, hswapX,
        apply_ite swapDoubleTaylor, map_zero, PowerSeries.map_X]
      ac_rfl
    · intro x
      change PowerSeries.constantCoeff (PowerSeries.constantCoeff (doubleTaylorLift t i j x)) =
        PowerSeries.constantCoeff (PowerSeries.constantCoeff
          (swapDoubleTaylor (doubleTaylorLift t j i x)))
      simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, swapDoubleTaylor_coeff,
        doubleTaylorLift_coeff, frameTaylorDir_zero_apply]
  intro x
  have h := congrArg (fun v : R →ₐ[𝓞 H] PowerSeries (PowerSeries R) ↦
    PowerSeries.coeff r (PowerSeries.coeff s (v x))) heq
  change _ = PowerSeries.coeff r (PowerSeries.coeff s
    (swapDoubleTaylor (doubleTaylorLift t j i x))) at h
  simpa only [swapDoubleTaylor_coeff, doubleTaylorLift_coeff] using h

private def bivariateToDouble {R : Type*} [CommRing R] :
    MvPowerSeries (Fin 2) R →ₐ[R] PowerSeries (PowerSeries R) :=
  (PowerSeries.mapAlgHom (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()))).comp
    (MvPowerSeries.finSuccEquiv R 1).toAlgHom

private theorem bivariateToDouble_coeff {R : Type*} [CommRing R]
    (u : MvPowerSeries (Fin 2) R) (r s : ℕ) :
    PowerSeries.coeff r (PowerSeries.coeff s (bivariateToDouble u)) =
      MvPowerSeries.coeff ((Finsupp.single (0 : Fin 1) r).cons s) u := by
  let e : Fin 1 ↪ Unit := (Equiv.ofUnique _ _).toEmbedding
  have he : Finsupp.embDomain e (Finsupp.single 0 r) = Finsupp.single () r :=
    Finsupp.embDomain_single e 0 r
  simp only [bivariateToDouble, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply,
    PowerSeries.coeff]
  change MvPowerSeries.coeff (Finsupp.single () r)
    (MvPowerSeries.rename e (PowerSeries.coeff s (MvPowerSeries.finSuccEquiv R 1 u))) = _
  rw [← he, MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_coeff_finSuccEquiv]

private theorem frameTaylorDir_comp_apply {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R}
    (t : LocalFrameTaylor f) (i : Fin l) (r s : ℕ) (x : R) :
    frameTaylorDir t i r (frameTaylorDir t i s x) =
      ((r + s).choose r : ℕ) • frameTaylorDir t i (r + s) x := by
  let z : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0 + MvPowerSeries.X 1
  have hz : PowerSeries.HasSubst z :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp only [z, map_add,
      MvPowerSeries.constantCoeff_X, add_zero])
  let S : PowerSeries R →ₐ[R] PowerSeries (PowerSeries R) :=
    bivariateToDouble.comp (PowerSeries.substAlgHom hz)
  let L := (S.restrictScalars (𝓞 H)).comp (t.lift i)
  have hcoeff (u : PowerSeries R) (a b : ℕ) :
      PowerSeries.coeff a (PowerSeries.coeff b (S u)) =
        ((b + a).choose b : R) * PowerSeries.coeff (b + a) u := by
    rw [show S u = bivariateToDouble (u.subst z) from by
      rw [show S u = bivariateToDouble (PowerSeries.substAlgHom hz u) from rfl,
        PowerSeries.coe_substAlgHom], bivariateToDouble_coeff]
    rw [PowerSeries.coeff_subst_X_zero_add_X_one]
    simp only [Finsupp.cons_zero, show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
      Finsupp.cons_succ, Finsupp.single_eq_same]
  have heq : doubleTaylorLift t i i = L := by
    apply doubleTaylor_ext t.etale
    · intro k
      rw [doubleTaylorLift_X]
      change _ = S (t.lift i (f (MvPolynomial.X k)))
      rw [t.shift, map_add]
      have hC (x : R) : S (PowerSeries.C x) = PowerSeries.C (PowerSeries.C x) := by
        change bivariateToDouble (PowerSeries.substAlgHom hz (PowerSeries.C x)) = _
        rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_C]
        simp only [bivariateToDouble, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          MvPowerSeries.finSuccEquiv_C, PowerSeries.mapAlgHom_apply, PowerSeries.map_C,
          AlgHom.coe_toRingHom, MvPowerSeries.rename_C]
        rfl
      have hX : S PowerSeries.X = PowerSeries.X + PowerSeries.C PowerSeries.X := by
        change bivariateToDouble (PowerSeries.substAlgHom hz PowerSeries.X) = _
        rw [PowerSeries.substAlgHom_X]
        simp only [z, bivariateToDouble, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          map_add, MvPowerSeries.finSuccEquiv_X_zero,
          show (1 : Fin 2) = (0 : Fin 1).succ from rfl, MvPowerSeries.finSuccEquiv_X_succ,
          PowerSeries.mapAlgHom_apply, PowerSeries.map_X, PowerSeries.map_C,
          AlgHom.coe_toRingHom, MvPowerSeries.rename_X]
        rfl
      rw [hC]
      by_cases h : i = k
      · simp only [h, ite_true, hX]; ac_rfl
      · simp only [h, ite_false, map_zero, add_zero]
    · intro a
      change _ = PowerSeries.constantCoeff (PowerSeries.constantCoeff (S (t.lift i a)))
      simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, doubleTaylorLift_coeff,
        frameTaylorDir_zero_apply, hcoeff, zero_add, Nat.choose_zero_right, Nat.cast_one,
        one_mul]
      rw [PowerSeries.coeff_zero_eq_constantCoeff, t.origin]
  have h := congrArg (fun v : R →ₐ[𝓞 H] PowerSeries (PowerSeries R) ↦
    PowerSeries.coeff r (PowerSeries.coeff s (v x))) heq
  change _ = PowerSeries.coeff r (PowerSeries.coeff s (S (t.lift i x))) at h
  rw [doubleTaylorLift_coeff, hcoeff, Nat.choose_symm_add, Nat.add_comm s r] at h
  simpa only [nsmul_eq_mul, frameTaylorDir, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply] using h

end TaylorComposition

section TaylorFoldComposition

private theorem foldr_linear_commute {ι B R : Type*} [CommRing B] [AddCommMonoid R] [Module B R]
    (L : List ι) (D : ι → R →ₗ[B] R) (g : R →ₗ[B] R)
    (h : ∀ i, Function.Commute (D i) g) :
    Function.Commute (L.foldr (fun i acc ↦ (D i).comp acc) LinearMap.id : R →ₗ[B] R) g := by
  induction L with
  | nil => intro x; rfl
  | cons i L ih =>
    intro x
    simp only [List.foldr_cons, LinearMap.comp_apply]
    rw [ih x, h i]

private theorem foldr_fin_linear_weight {B R : Type*} [CommRing B]
    [AddCommMonoid R] [Module B R] (l : ℕ) (D : Fin l → R →ₗ[B] R) (c : Fin l → B) (x : R) :
    (Fin.foldr l (fun i acc ↦ (c i • D i).comp acc) LinearMap.id) x =
      (∏ i, c i) • (Fin.foldr l (fun i acc ↦ (D i).comp acc) LinearMap.id) x := by
  induction l with
  | zero => simp only [Fin.foldr_zero, Fin.prod_univ_zero, one_smul, LinearMap.id_apply]
  | succ l ih =>
    simp only [Fin.foldr_succ, LinearMap.comp_apply, Fin.prod_univ_succ, LinearMap.smul_apply]
    rw [ih, map_smul, mul_smul]

private theorem foldr_fin_linear_comp {B R : Type*} [CommRing B]
    [AddCommMonoid R] [Module B R]
    (l : ℕ) (D : Fin l → ℕ → R →ₗ[B] R) (c : Fin l → ℕ → ℕ → B)
    (hc : ∀ i m n x, D i m (D i n x) = c i m n • D i (m + n) x)
    (hcomm : ∀ i j m n, Function.Commute (D i m) (D j n))
    (α β : Fin l → ℕ) (x : R) :
    (Fin.foldr l (fun i acc ↦ (D i (α i)).comp acc) LinearMap.id)
        ((Fin.foldr l (fun i acc ↦ (D i (β i)).comp acc) LinearMap.id) x) =
      (∏ i, c i (α i) (β i)) •
        (Fin.foldr l (fun i acc ↦ (D i (α i + β i)).comp acc) LinearMap.id) x := by
  induction l with
  | zero => simp only [Fin.foldr_zero, Fin.prod_univ_zero, one_smul, LinearMap.id_apply]
  | succ l ih =>
    have htail : Function.Commute
        (Fin.foldr l (fun i acc ↦ (D i.succ (α i.succ)).comp acc) LinearMap.id :
          R →ₗ[B] R) (D 0 (β 0)) := by
      rw [Fin.foldr_eq_finRange_foldr]
      exact foldr_linear_commute _ _ _ (fun i ↦ hcomm i.succ 0 (α i.succ) (β 0))
    simp only [Fin.foldr_succ, LinearMap.comp_apply, Fin.prod_univ_succ]
    rw [htail, ih (fun i ↦ D i.succ) (fun i ↦ c i.succ) (fun i ↦ hc i.succ)
      (fun i j ↦ hcomm i.succ j.succ) (fun i ↦ α i.succ) (fun i ↦ β i.succ),
      map_smul, map_smul, hc, ← mul_smul, mul_comm]

private theorem scaledTaylorFold {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : LocalFrameTaylor f)
    (ν : Fin l → ℕ) (x : R) :
    (Fin.foldr l
        (fun i acc ↦ (scalarFactorial M (ν i) • frameTaylorDir t i (ν i)).comp acc)
        LinearMap.id) x =
      (multiScalarFactorial M ν • frameTaylorPartial t ν) x := by
  rw [foldr_fin_linear_weight]
  simp only [multiScalarFactorial, frameTaylorPartial, Fin.foldr_eq_finRange_foldr,
    LinearMap.smul_apply]

private theorem scaledTaylorDir_comp {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : LocalFrameTaylor f)
    (i : Fin l) (m n : ℕ) (x : R) :
    (scalarFactorial M m • frameTaylorDir t i m)
        ((scalarFactorial M n • frameTaylorDir t i n) x) =
      ramifiedAddCoeff M m n • (scalarFactorial M (m + n) • frameTaylorDir t i (m + n)) x := by
  simp only [LinearMap.smul_apply, map_smul, ← mul_smul, ramifiedAddCoeff_spec,
    frameTaylorDir_comp_apply, ← Nat.cast_smul_eq_nsmul (𝓞 H)]
  congr 1
  ac_rfl

end TaylorFoldComposition

private theorem trivialConn_comp {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : LocalFrameTaylor f) (α β : Fin l → ℕ) (m : R) :
    (multiScalarFactorial M α • frameTaylorPartial t α)
      ((multiScalarFactorial M β • frameTaylorPartial t β) m) =
      (∏ i : Fin l, ramifiedAddCoeff M (α i) (β i)) •
        (multiScalarFactorial M (α + β) • frameTaylorPartial t (α + β)) m := by
  simp_rw [← scaledTaylorFold, Pi.add_apply]
  apply foldr_fin_linear_comp l _ _ (scaledTaylorDir_comp M t)
  intro i j r s x
  simp only [LinearMap.smul_apply, map_smul]
  rw [smul_comm (scalarFactorial M r), frameTaylorDir_commute t i j r s x]

section ScalarFactorialDivisibility

private theorem coordinateFactorialSeries_support (n : ℕ) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) ↦
      ∏ j ∈ Finset.Icc 1 n, M.divisionFactor v j ^ (n / v.asIdeal.absNorm ^ j)) ⊆
      {v | v.asIdeal.absNorm ≤ n} := by
  intro v hv
  change v.asIdeal.absNorm ≤ n
  by_contra! h
  apply hv
  apply Finset.prod_eq_one
  intro j hj
  rw [Nat.div_eq_of_lt (h.trans_le (le_self_pow₀ (by omega)
    (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1))), pow_zero]

private theorem coordinateScalarFactorial_dvd {m n : ℕ} (h : m ≤ n) :
    scalarFactorial M m ∣ scalarFactorial M n := by
  classical
  apply map_dvd PowerSeries.constantCoeff
  let V := Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 F) n
  rw [factorialSeries, factorialSeries,
    finprod_eq_finsetProd_of_mulSupport_subset _ (s := V.toFinset)
      (fun v hv ↦ V.mem_toFinset.mpr ((coordinateFactorialSeries_support M m hv).trans h)),
    finprod_eq_finsetProd_of_mulSupport_subset _ (s := V.toFinset)
      (fun v hv ↦ V.mem_toFinset.mpr (coordinateFactorialSeries_support M n hv))]
  apply Finset.prod_dvd_prod_of_dvd
  intro v _
  refine (Finset.prod_dvd_prod_of_dvd _ _ (fun j _ ↦
    pow_dvd_pow _ (Nat.div_le_div_right h))).trans ?_
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right h)

end ScalarFactorialDivisibility

private theorem trivialConn_quasiNilpotent {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : LocalFrameTaylor f) (m : R) (r : ℕ)
    (hr : 1 ≤ r) :
    {ν : Fin l → ℕ | ¬ ∃ n : R,
      (multiScalarFactorial M ν • frameTaylorPartial t ν) m = scalarFactorial M r • n}.Finite := by
  refine (Set.Finite.pi' (fun _ : Fin l ↦ Set.finite_lt_nat r)).subset ?_
  intro ν hν i
  by_contra hi
  have hdvd : scalarFactorial M r ∣ multiScalarFactorial M ν :=
    (coordinateScalarFactorial_dvd M (Nat.le_of_not_gt hi)).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  obtain ⟨d, hd⟩ := hdvd
  exact hν ⟨d • frameTaylorPartial t ν m, by rw [LinearMap.smul_apply, hd, mul_smul]⟩

end TrivialConnectionHelpers

/-- Paper: Complete III.4.2.3.3 & III.4.2.3.5, pp. 318–319. Canonical connection operators
`∇_ν = c_ν ∂^{[ν]}` on the structure crystal `N = R`. -/
def trivialConnectionOperators {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : LocalFrameTaylor f) :
    RamifiedConnectionOperators M t R where
  op ν := multiScalarFactorial M ν • frameTaylorPartial t ν
  op_zero := trivialConn_op_zero M t
  leibniz := trivialConn_leibniz M t
  comp := trivialConn_comp M t
  quasiNilpotent := trivialConn_quasiNilpotent M t

/-- Nonzero multi-indices `ν ∈ ℕ^l \ {0}` indexing normalized divided-difference cochains. -/
@[expose] def NonzeroMultiIndex (l : ℕ) : Type := {ν : Fin l → ℕ // ν ≠ 0}

/-- Submodule of restricted cochain functions `(Fin a → NonzeroMultiIndex l) → N`. -/
def dividedDiffSubmodule (N : Type*) [AddCommGroup N] [Module (𝓞 H) N] (l a : ℕ) :
    Submodule (𝓞 H) ((Fin a → NonzeroMultiIndex l) → N) where
  carrier := {u | ∀ r : ℕ, {νs | ¬ ∃ n : N, u νs = scalarFactorial M r • n}.Finite}
  zero_mem' r := by
    have hempty : {νs : Fin a → NonzeroMultiIndex l |
        ¬ ∃ n : N, (0 : (Fin a → NonzeroMultiIndex l) → N) νs = scalarFactorial M r • n} = ∅ := by
      ext νs
      simp only [Pi.zero_apply, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact ⟨0, (smul_zero _).symm⟩
    rw [hempty]
    exact Set.finite_empty
  add_mem' {u v} hu hv r := by
    refine ((hu r).union (hv r)).subset fun νs hνs ↦ ?_
    by_contra h
    rw [Set.mem_union, not_or] at h
    have h1 : ∃ n : N, u νs = scalarFactorial M r • n := by
      by_contra h1; exact h.1 h1
    have h2 : ∃ n : N, v νs = scalarFactorial M r • n := by
      by_contra h2; exact h.2 h2
    obtain ⟨n₁, hn₁⟩ := h1
    obtain ⟨n₂, hn₂⟩ := h2
    exact hνs ⟨n₁ + n₂, by rw [Pi.add_apply, hn₁, hn₂, smul_add]⟩
  smul_mem' b {u} hu r := by
    refine (hu r).subset fun νs hνs ↦ ?_
    by_contra h
    have h1 : ∃ n : N, u νs = scalarFactorial M r • n := by
      by_contra h1; exact h h1
    obtain ⟨n, hn⟩ := h1
    exact hνs ⟨b • n, by rw [Pi.smul_apply, hn, smul_comm]⟩

/-- Paper: Complete III.4.2.3.3, (III.4.2.3.5), p. 317. Degree-`a` normalized restricted cochains
`∑_{ν_1,…,ν_a ≠ 0} u_{ν_1,…,ν_a} Z_1^{⟨ν_1⟩}⋯Z_a^{⟨ν_a⟩}` with values in `N` (all but finitely
many coefficients lie in `c_r N` for each `r`). Structured type with `inferInstanceAs`. -/
def dividedDiffCochains (N : Type*) [AddCommGroup N] [Module (𝓞 H) N] (l a : ℕ) : Type _ :=
  dividedDiffSubmodule M N l a

instance instAddCommGroupDividedDiffCochains (N : Type*) [AddCommGroup N] [Module (𝓞 H) N]
    (l a : ℕ) : AddCommGroup (dividedDiffCochains M N l a) :=
  inferInstanceAs (AddCommGroup (dividedDiffSubmodule M N l a))

instance instModuleBDividedDiffCochains (N : Type*) [AddCommGroup N] [Module (𝓞 H) N]
    (l a : ℕ) : Module (𝓞 H) (dividedDiffCochains M N l a) :=
  inferInstanceAs (Module (𝓞 H) (dividedDiffSubmodule M N l a))

/-- Paper: Complete III.4.2.3.3, (III.4.2.3.5), p. 317. Coefficient extraction for a normalized
divided-difference cochain. -/
def dividedDiffCochainsCoeff {N : Type*} [AddCommGroup N] [Module (𝓞 H) N] {l a : ℕ}
    (u : dividedDiffCochains M N l a) : (Fin a → NonzeroMultiIndex l) → N :=
  Subtype.val u

/-- Paper: Complete III.4.2.3.3, (III.4.2.3.5), p. 317. Extensionality for normalized
divided-difference cochains. -/
theorem dividedDiffCochains_ext {N : Type*} [AddCommGroup N] [Module (𝓞 H) N] {l a : ℕ}
    {u v : dividedDiffCochains M N l a}
    (h : ∀ νs, dividedDiffCochainsCoeff M u νs = dividedDiffCochainsCoeff M v νs) : u = v :=
  Subtype.ext (funext h)

section CoefficientAPI

variable {N : Type*} [AddCommGroup N] [Module (𝓞 H) N] {l a : ℕ}

/-- Paper: Complete (III.4.2.3.5), p. 317. The restriction condition on a coefficient family. -/
theorem mem_dividedDiffSubmodule_iff (u : (Fin a → NonzeroMultiIndex l) → N) :
    u ∈ dividedDiffSubmodule M N l a ↔
      ∀ r : ℕ, {νs | ¬ ∃ n : N, u νs = scalarFactorial M r • n}.Finite :=
  Iff.rfl

/-- Paper: Complete (III.4.2.3.5), p. 317. Coefficient extraction identifies cochains
linearly with the submodule of factorially restricted functions. -/
theorem dividedDiffCochainsCoeff_equiv :
    ∃ e : dividedDiffCochains M N l a ≃ₗ[𝓞 H] dividedDiffSubmodule M N l a,
      ∀ u, (e u).val = dividedDiffCochainsCoeff M u :=
  ⟨LinearEquiv.refl (𝓞 H) (dividedDiffSubmodule M N l a), fun _ ↦ rfl⟩

/-- The zero cochain has zero coefficient at every tuple. -/
theorem dividedDiffCochainsCoeff_zero (νs : Fin a → NonzeroMultiIndex l) :
    dividedDiffCochainsCoeff M (0 : dividedDiffCochains M N l a) νs = 0 := by
  rfl

/-- Paper: Complete (III.4.2.3.5), p. 317. Any value occurs at the empty tuple in degree zero. -/
theorem dividedDiffCochainsCoeff_deg0_surjective :
    Function.Surjective (fun u : dividedDiffCochains M N l 0 ↦
      dividedDiffCochainsCoeff M u Fin.elim0) := by
  intro x
  refine ⟨⟨fun _ ↦ x, ?_⟩, rfl⟩
  exact fun _ ↦ Set.toFinite _

end CoefficientAPI

section DifferentialHelpers

/-- Merge adjacent nonzero multi-indices at position `j` (`0 ≤ j < a`) in an `(a + 1)`-tuple. -/
private def mergeMultiIndex {l a : ℕ} (j : Fin a)
    (νs : Fin (a + 1) → NonzeroMultiIndex l) : Fin a → NonzeroMultiIndex l :=
  fun k ↦
    if hlt : k.val < j.val then νs ⟨k.val, by omega⟩
    else if heq : k.val = j.val then
      ⟨(νs ⟨j.val, by omega⟩).1 + (νs ⟨j.val + 1, by omega⟩).1, by
        intro h0
        apply (νs ⟨j.val, by omega⟩).2
        funext i
        have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
        omega⟩
    else νs ⟨k.val + 1, by omega⟩

/-- Coefficient formula for the differential `(III.4.2.3.6)` on normalized cochains with
connection operators `conn`. -/
private def dividedDiffFormula {l a : ℕ} {R : Type} {N : Type*} [CommRing R] [Algebra (𝓞 H) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [IsScalarTower (𝓞 H) R N]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} {t : LocalFrameTaylor f}
    (conn : RamifiedConnectionOperators M t N)
    (u : (Fin a → NonzeroMultiIndex l) → N)
    (νs : Fin (a + 1) → NonzeroMultiIndex l) : N :=
  conn.op (νs 0).1 (u (fun k ↦ νs k.succ)) +
    ∑ j : Fin a, ((-1 : ℤ) ^ (j.val + 1)) •
      ((∏ i : Fin l, ramifiedAddCoeff M ((νs ⟨j.val, by omega⟩).1 i)
          ((νs ⟨j.val + 1, by omega⟩).1 i)) •
        u (mergeMultiIndex j νs))

section RestrictedDifferential

private def joinedIndex {l : ℕ} (x y : NonzeroMultiIndex l) : NonzeroMultiIndex l :=
  ⟨x.1 + y.1, by
    intro h
    apply x.2
    funext i
    exact (Nat.add_eq_zero_iff.mp (congrFun h i)).1⟩

-- Use the same carrier in all three branches, before projecting to a coordinate.
private theorem mergeMultiIndex_apply {l a : ℕ} (j : Fin a)
    (xs : Fin (a + 1) → NonzeroMultiIndex l) (k : Fin a) :
    mergeMultiIndex j xs k =
      if _ : k.val < j.val then xs k.castSucc
      else if _ : k.val = j.val then joinedIndex (xs j.castSucc) (xs j.succ)
      else xs k.succ := rfl

private theorem mergeMultiIndex_left {l a : ℕ} {j k : Fin a}
    (xs : Fin (a + 1) → NonzeroMultiIndex l) (h : k.val < j.val) :
    mergeMultiIndex j xs k = xs k.castSucc := by
  rw [mergeMultiIndex_apply, dite_eq_left h]

private theorem mergeMultiIndex_middle {l a : ℕ} (j : Fin a)
    (xs : Fin (a + 1) → NonzeroMultiIndex l) :
    mergeMultiIndex j xs j = joinedIndex (xs j.castSucc) (xs j.succ) := by
  rw [mergeMultiIndex_apply, dite_eq_right (Nat.lt_irrefl _), dite_eq_left rfl]

private theorem mergeMultiIndex_right {l a : ℕ} {j k : Fin a}
    (xs : Fin (a + 1) → NonzeroMultiIndex l) (h : j.val < k.val) :
    mergeMultiIndex j xs k = xs k.succ := by
  rw [mergeMultiIndex_apply, dite_eq_right (Nat.not_lt_of_ge h.le), dite_eq_right (Nat.ne_of_gt h)]

private theorem mergeMultiIndex_finite_fiber {l a : ℕ} (j : Fin a)
    (ys : Fin a → NonzeroMultiIndex l) :
    (mergeMultiIndex j ⁻¹' {ys}).Finite := by
  -- Every input entry is bounded coordinatewise by the sum of the output entries.
  let b (i : Fin l) := (∑ k : Fin a, (ys k).1 i) + 1
  have hb (k : Fin a) (i : Fin l) : (ys k).1 i < b i :=
    Nat.lt_succ_of_le (Finset.single_le_sum (f := fun k : Fin a ↦ (ys k).1 i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
  let S := {ν : Fin l → ℕ | ∀ i, ν i ∈ {n | n < b i}}
  have hS : S.Finite := Set.Finite.pi' (fun i ↦ Set.finite_lt_nat (b i))
  refine (Set.Finite.pi' (fun _ : Fin (a + 1) ↦ hS.preimage Subtype.val_injective.injOn)).subset ?_
  intro xs hx k i
  have heq : mergeMultiIndex j xs = ys := hx
  have hval (s : Fin a) (x : NonzeroMultiIndex l) (hx : mergeMultiIndex j xs s = x) :
      x.1 i < b i := by
    subst x
    exact (congrArg (fun z : NonzeroMultiIndex l ↦ z.1 i) (congrFun heq s)).trans_lt (hb s i)
  change (xs k).1 i < b i
  by_cases hl : k.val < j.val
  · let s : Fin a := ⟨k.val, by omega⟩
    exact hval s _ (mergeMultiIndex_left xs hl)
  by_cases hr : j.val + 1 < k.val
  · let s : Fin a := ⟨k.val - 1, by omega⟩
    have hs : j.val < s.val := by dsimp only [s]; omega
    have hk : s.succ = k := Fin.ext (by simp only [Fin.val_succ, s]; omega)
    exact hval s _ ((mergeMultiIndex_right xs hs).trans (congrArg xs hk))
  have hsum : (xs j.castSucc).1 i + (xs j.succ).1 i < b i :=
    hval j _ (mergeMultiIndex_middle j xs)
  by_cases hj : k.val = j.val
  · have hk : k = j.castSucc := Fin.ext hj
    subst k
    exact lt_of_le_of_lt (Nat.le_add_right _ _) hsum
  · have hk : k = j.succ := Fin.ext (by rw [Fin.val_succ]; omega)
    subst k
    exact lt_of_le_of_lt (Nat.le_add_left _ _) hsum

private theorem dividedDiffLeading_mem {l a : ℕ} {R : Type} {N : Type*} [CommRing R]
    [Algebra (𝓞 H) R] [AddCommGroup N] [Module R N] [Module (𝓞 H) N]
    [IsScalarTower (𝓞 H) R N] {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R}
    {t : LocalFrameTaylor f} (conn : RamifiedConnectionOperators M t N)
    (u : dividedDiffCochains M N l a) :
    (fun νs ↦ conn.op (νs 0).1 (dividedDiffCochainsCoeff M u (Fin.tail νs))) ∈
      dividedDiffSubmodule M N l (a + 1) := by
  classical
  intro r
  by_cases hr : 1 ≤ r
  -- A bad tuple has a bad tail, then one of finitely many heads for its coefficient.
  · let T := {ys | ¬ ∃ n : N, dividedDiffCochainsCoeff M u ys = scalarFactorial M r • n}
    have hT : T.Finite := u.property r
    let A (ys : Fin a → NonzeroMultiIndex l) : Set (NonzeroMultiIndex l) :=
      Subtype.val ⁻¹' {ν | ¬ ∃ n : N,
        conn.op ν (dividedDiffCochainsCoeff M u ys) = scalarFactorial M r • n}
    let e := (Fin.consEquiv (fun _ : Fin (a + 1) ↦ NonzeroMultiIndex l)).symm
    have hA (ys : Fin a → NonzeroMultiIndex l) : (A ys).Finite :=
      (conn.quasiNilpotent (dividedDiffCochainsCoeff M u ys) r hr).preimage
        Subtype.val_injective.injOn
    refine (hT.biUnion fun ys _ ↦ ((hA ys).prod (Set.finite_singleton ys)).preimage
      e.injective.injOn).subset ?_
    intro xs hx
    refine Set.mem_biUnion (x := Fin.tail xs) ?_ ?_
    · intro h
      obtain ⟨n, hn⟩ := h
      exact hx ⟨conn.op (xs 0).1 n, (congrArg (conn.op (xs 0).1) hn).trans
        (map_smul _ _ _)⟩
    · exact ⟨hx, rfl⟩
  · have hr0 : r = 0 := by omega
    subst r
    refine Set.finite_empty.subset ?_
    intro xs hx
    exact False.elim (hx ⟨_, by rw [coordinateScalarFactorial_zero M, one_smul]⟩)

private theorem dividedDiffMerged_mem {l a : ℕ} {N : Type*}
    [AddCommGroup N] [Module (𝓞 H) N] (u : dividedDiffCochains M N l a) (j : Fin a)
    (b : (Fin (a + 1) → NonzeroMultiIndex l) → 𝓞 H) (e : ℤ) :
    (fun νs ↦ e • (b νs • dividedDiffCochainsCoeff M u (mergeMultiIndex j νs))) ∈
      dividedDiffSubmodule M N l (a + 1) := by
  intro r
  have hu : {ys | ¬ ∃ n : N, dividedDiffCochainsCoeff M u ys = scalarFactorial M r • n}.Finite :=
    u.property r
  refine (hu.preimage' fun ys _ ↦ mergeMultiIndex_finite_fiber j ys).subset ?_
  intro xs hx h
  obtain ⟨n, hn⟩ := h
  refine hx ⟨e • (b xs • n), ?_⟩
  change e • (b xs • dividedDiffCochainsCoeff M u (mergeMultiIndex j xs)) = _
  rw [hn, smul_comm (b xs) (scalarFactorial M r), smul_comm e (scalarFactorial M r)]

end RestrictedDifferential

private theorem dividedDiffFormula_mem {l a : ℕ} {R : Type} {N : Type*} [CommRing R] [Algebra (𝓞 H) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [IsScalarTower (𝓞 H) R N]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} {t : LocalFrameTaylor f}
    (conn : RamifiedConnectionOperators M t N) (u : dividedDiffCochains M N l a) :
    dividedDiffFormula M conn (dividedDiffCochainsCoeff M u) ∈ dividedDiffSubmodule M N l (a + 1) := by
  have hsum :
      (∑ j : Fin a, fun νs : Fin (a + 1) → NonzeroMultiIndex l ↦
        ((-1 : ℤ) ^ (j.val + 1)) •
          ((∏ i : Fin l, ramifiedAddCoeff M ((νs j.castSucc).1 i) ((νs j.succ).1 i)) •
            dividedDiffCochainsCoeff M u (mergeMultiIndex j νs))) ∈
        dividedDiffSubmodule M N l (a + 1) :=
    Submodule.sum_mem _ fun j _ ↦ dividedDiffMerged_mem M u j _ _
  have hadd := (dividedDiffSubmodule M N l (a + 1)).add_mem
    (dividedDiffLeading_mem M conn u) hsum
  convert hadd using 1
  funext νs
  simp only [dividedDiffFormula, Pi.add_apply, Finset.sum_apply]
  rfl

private theorem dividedDiffFormula_add {l a : ℕ} {R : Type} {N : Type*} [CommRing R] [Algebra (𝓞 H) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [IsScalarTower (𝓞 H) R N]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} {t : LocalFrameTaylor f}
    (conn : RamifiedConnectionOperators M t N) (u v : dividedDiffCochains M N l a) :
    (⟨dividedDiffFormula M conn (dividedDiffCochainsCoeff M (u + v)),
        dividedDiffFormula_mem M conn (u + v)⟩ : dividedDiffCochains M N l (a + 1)) =
      ⟨dividedDiffFormula M conn (dividedDiffCochainsCoeff M u),
        dividedDiffFormula_mem M conn u⟩ +
      ⟨dividedDiffFormula M conn (dividedDiffCochainsCoeff M v),
        dividedDiffFormula_mem M conn v⟩ := by
  apply Subtype.ext
  funext νs
  have h : dividedDiffCochainsCoeff M (u + v) =
      dividedDiffCochainsCoeff M u + dividedDiffCochainsCoeff M v := rfl
  change dividedDiffFormula M conn (dividedDiffCochainsCoeff M (u + v)) νs =
    dividedDiffFormula M conn (dividedDiffCochainsCoeff M u) νs +
      dividedDiffFormula M conn (dividedDiffCochainsCoeff M v) νs
  simp only [h, dividedDiffFormula, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  abel

private theorem dividedDiffFormula_smul {l a : ℕ} {R : Type} {N : Type*} [CommRing R] [Algebra (𝓞 H) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [IsScalarTower (𝓞 H) R N]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} {t : LocalFrameTaylor f}
    (conn : RamifiedConnectionOperators M t N) (b : 𝓞 H) (u : dividedDiffCochains M N l a) :
    (⟨dividedDiffFormula M conn (dividedDiffCochainsCoeff M (b • u)),
        dividedDiffFormula_mem M conn (b • u)⟩ : dividedDiffCochains M N l (a + 1)) =
      (RingHom.id (𝓞 H) b) • ⟨dividedDiffFormula M conn (dividedDiffCochainsCoeff M u),
        dividedDiffFormula_mem M conn u⟩ := by
  apply Subtype.ext
  funext νs
  have h : dividedDiffCochainsCoeff M (b • u) = b • dividedDiffCochainsCoeff M u := rfl
  change dividedDiffFormula M conn (dividedDiffCochainsCoeff M (b • u)) νs =
    b • dividedDiffFormula M conn (dividedDiffCochainsCoeff M u) νs
  simp only [h, dividedDiffFormula, Pi.smul_apply, map_smul, smul_add, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm (_ : 𝓞 H) b, smul_comm (_ : ℤ) b]

section DifferentialSquare

private theorem joinedIndex_assoc {l : ℕ} (x y z : NonzeroMultiIndex l) :
    joinedIndex (joinedIndex x y) z = joinedIndex x (joinedIndex y z) :=
  Subtype.ext (add_assoc x.1 y.1 z.1)

private theorem tail_mergeMultiIndex_zero {l a : ℕ} (xs : Fin (a + 2) → NonzeroMultiIndex l) :
    Fin.tail (mergeMultiIndex 0 xs) = Fin.tail (Fin.tail xs) := by
  funext k
  exact mergeMultiIndex_right (j := 0) (k := k.succ) xs (Nat.succ_pos _)

private theorem tail_mergeMultiIndex_succ {l a : ℕ} (j : Fin a)
    (xs : Fin (a + 2) → NonzeroMultiIndex l) :
    Fin.tail (mergeMultiIndex j.succ xs) = mergeMultiIndex j (Fin.tail xs) := by
  funext k
  change mergeMultiIndex j.succ xs k.succ = _
  rcases lt_trichotomy k j with hk | rfl | hk
  · rw [mergeMultiIndex_left xs (Nat.succ_lt_succ hk : k.succ.val < j.succ.val),
      mergeMultiIndex_left (Fin.tail xs) hk]
    rfl
  · rw [mergeMultiIndex_middle, mergeMultiIndex_middle]
    rfl
  · rw [mergeMultiIndex_right xs (Nat.succ_lt_succ hk : j.succ.val < k.succ.val),
      mergeMultiIndex_right (Fin.tail xs) hk]
    rfl

private theorem mergeMultiIndex_twice {l a : ℕ} (i j : Fin a)
    (xs : Fin (a + 2) → NonzeroMultiIndex l) (h : j ≤ i) :
    mergeMultiIndex i (mergeMultiIndex j.castSucc xs) =
      mergeMultiIndex j (mergeMultiIndex i.succ xs) := by
  funext k
  rcases lt_trichotomy k j with hkj | heq | hjk
  · rw [mergeMultiIndex_left (k := k) (j := i) _ (hkj.trans_le h),
      mergeMultiIndex_left (k := k) (j := j) _ hkj,
      mergeMultiIndex_left (k := k.castSucc) (j := j.castSucc) xs hkj,
      mergeMultiIndex_left (k := k.castSucc) (j := i.succ) xs (Nat.lt_succ_of_lt (hkj.trans_le h))]
  · subst k
    rcases h.eq_or_lt with he | hji
    · subst i
      rw [mergeMultiIndex_middle, mergeMultiIndex_middle, mergeMultiIndex_middle,
        mergeMultiIndex_middle,
        mergeMultiIndex_right (k := j.succ) (j := j.castSucc) xs (Nat.lt_succ_self _),
        mergeMultiIndex_left (k := j.castSucc) (j := j.succ) xs (Nat.lt_succ_self _),
        Fin.castSucc_succ, joinedIndex_assoc]
    · rw [mergeMultiIndex_left (k := j) (j := i) _ hji,
        mergeMultiIndex_middle, mergeMultiIndex_middle,
        mergeMultiIndex_left (k := j.castSucc) (j := i.succ) xs (Nat.lt_succ_of_lt hji),
        mergeMultiIndex_left (k := j.succ) (j := i.succ) xs (Nat.succ_lt_succ hji),
        Fin.castSucc_succ]
  · rw [mergeMultiIndex_right (k := k) (j := j) (mergeMultiIndex i.succ xs) hjk]
    rcases lt_trichotomy k i with hki | heq | hik
    · rw [mergeMultiIndex_left (k := k) (j := i) _ hki,
        mergeMultiIndex_right (k := k.castSucc) (j := j.castSucc) xs hjk,
        mergeMultiIndex_left (k := k.succ) (j := i.succ) xs (Nat.succ_lt_succ hki),
        Fin.castSucc_succ]
    · subst k
      rw [mergeMultiIndex_middle, mergeMultiIndex_middle,
        mergeMultiIndex_right (k := i.castSucc) (j := j.castSucc) xs hjk,
        mergeMultiIndex_right (k := i.succ) (j := j.castSucc) xs (Nat.lt_succ_of_lt hjk),
        Fin.castSucc_succ]
    · rw [mergeMultiIndex_right (k := k) (j := i) _ hik,
        mergeMultiIndex_right (k := k.succ) (j := j.castSucc) xs (Nat.lt_succ_of_lt hjk),
        mergeMultiIndex_right (k := k.succ) (j := i.succ) xs (Nat.succ_lt_succ hik)]

private theorem ramifiedAddCoeff_assoc_coordinate (r s t : ℕ) :
    ramifiedAddCoeff M r s * ramifiedAddCoeff M (r + s) t =
      ramifiedAddCoeff M s t * ramifiedAddCoeff M r (s + t) := by
  have hchoose : (r + s + t).choose (r + s) * (r + s).choose r =
      (r + s + t).choose r * (s + t).choose s := by
    simpa only [Nat.add_sub_cancel_left, add_assoc] using
      (Nat.choose_mul (n := r + s + t) (k := r + s) (s := r) (Nat.le_add_right r s))
  apply mul_right_cancel₀ (scalarFactorial_ne_zero M (r + s + t))
  calc
    _ = ((r + s + t).choose (r + s) : 𝓞 H) *
        (ramifiedAddCoeff M r s * scalarFactorial M (r + s)) * scalarFactorial M t := by
      rw [mul_assoc, ramifiedAddCoeff_spec]
      ac_rfl
    _ = (((r + s + t).choose (r + s) * (r + s).choose r : ℕ) : 𝓞 H) *
        (scalarFactorial M r * scalarFactorial M s * scalarFactorial M t) := by
      rw [ramifiedAddCoeff_spec, Nat.cast_mul]
      ac_rfl
    _ = ((r + s + t).choose r : 𝓞 H) * scalarFactorial M r *
        (ramifiedAddCoeff M s t * scalarFactorial M (s + t)) := by
      rw [hchoose, Nat.cast_mul, ramifiedAddCoeff_spec]
      ac_rfl
    _ = _ := by
      rw [add_assoc r s t, mul_assoc (ramifiedAddCoeff M s t),
        ramifiedAddCoeff_spec M r (s + t)]
      ac_rfl

private def mergeWeight {l : ℕ} (x y : NonzeroMultiIndex l) : 𝓞 H :=
  ∏ i : Fin l, ramifiedAddCoeff M (x.1 i) (y.1 i)

private theorem mergeWeight_assoc {l : ℕ} (x y z : NonzeroMultiIndex l) :
    mergeWeight M x y * mergeWeight M (joinedIndex x y) z =
      mergeWeight M y z * mergeWeight M x (joinedIndex y z) := by
  simp only [mergeWeight, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ ramifiedAddCoeff_assoc_coordinate M (x.1 k) (y.1 k) (z.1 k)

private theorem mergeWeight_twice {l a : ℕ} (i j : Fin a)
    (xs : Fin (a + 2) → NonzeroMultiIndex l) (h : j ≤ i) :
    mergeWeight M (xs j.castSucc.castSucc) (xs j.castSucc.succ) *
      mergeWeight M (mergeMultiIndex j.castSucc xs i.castSucc)
        (mergeMultiIndex j.castSucc xs i.succ) =
    mergeWeight M (xs i.succ.castSucc) (xs i.succ.succ) *
      mergeWeight M (mergeMultiIndex i.succ xs j.castSucc) (mergeMultiIndex i.succ xs j.succ) := by
  rcases h.eq_or_lt with heq | hji
  · subst i
    rw [mergeMultiIndex_middle, mergeMultiIndex_middle,
      mergeMultiIndex_right (j := j.castSucc) (k := j.succ) xs (Nat.lt_succ_self _),
      mergeMultiIndex_left (j := j.succ) (k := j.castSucc) xs (Nat.lt_succ_self _)]
    exact mergeWeight_assoc M _ _ _
  · rw [mergeMultiIndex_right (j := j.castSucc) (k := i.castSucc) xs hji,
      mergeMultiIndex_right (j := j.castSucc) (k := i.succ) xs (Nat.lt_succ_of_lt hji),
      mergeMultiIndex_left (j := i.succ) (k := j.castSucc) xs (Nat.lt_succ_of_lt hji),
      mergeMultiIndex_left (j := i.succ) (k := j.succ) xs (Nat.succ_lt_succ hji)]
    exact mul_comm _ _

-- Pair the zeroth column with the remaining entries of the zeroth row, then recurse.
private theorem pairedFaces_sum_zero {N : Type*} [AddCommGroup N] {n : ℕ}
    (b : Fin n → Fin (n + 1) → N)
    (h : ∀ i j : Fin n, j ≤ i → b i j.castSucc = -b j i.succ) :
    (∑ i, ∑ j, b i j) = 0 := by
  induction n with
  | zero => exact Finset.sum_of_isEmpty _
  | succ n ih =>
    have h0 (i : Fin (n + 1)) : b i 0 = -b 0 i.succ := h i 0 (Fin.zero_le _)
    have ht : (∑ i : Fin n, ∑ j : Fin (n + 1), b i.succ j.succ) = 0 :=
      ih (fun i j ↦ b i.succ j.succ) fun i j hij ↦ h i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)
    simp_rw [Fin.sum_univ_succ (n := n + 1), h0]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Fin.sum_univ_succ (fun i : Fin (n + 1) ↦ ∑ j : Fin (n + 1), b i j.succ),
      ht, add_zero, neg_add_cancel]

section Faces

variable {l a : ℕ} {R : Type} {N : Type*} [CommRing R] [Algebra (𝓞 H) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [IsScalarTower (𝓞 H) R N]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} {t : LocalFrameTaylor f}
    (conn : RamifiedConnectionOperators M t N)

-- On normalized coefficients the final face vanishes. Face zero acts by the connection.
private def dividedFace (j : Fin (a + 1)) (u : (Fin a → NonzeroMultiIndex l) → N)
    (xs : Fin (a + 1) → NonzeroMultiIndex l) : N :=
  Fin.cases (motive := fun _ ↦ N)
    (conn.op (xs 0).1 (u (Fin.tail xs)))
    (fun k ↦ mergeWeight M (xs k.castSucc) (xs k.succ) • u (mergeMultiIndex k xs)) j

private theorem dividedFace_zero (u : (Fin a → NonzeroMultiIndex l) → N)
    (xs : Fin (a + 1) → NonzeroMultiIndex l) :
    dividedFace M conn 0 u xs = conn.op (xs 0).1 (u (Fin.tail xs)) := rfl

private theorem dividedFace_succ (j : Fin a) (u : (Fin a → NonzeroMultiIndex l) → N)
    (xs : Fin (a + 1) → NonzeroMultiIndex l) :
    dividedFace M conn j.succ u xs =
      mergeWeight M (xs j.castSucc) (xs j.succ) • u (mergeMultiIndex j xs) := rfl

private theorem dividedDiffFormula_faces (u : (Fin a → NonzeroMultiIndex l) → N)
    (xs : Fin (a + 1) → NonzeroMultiIndex l) :
    dividedDiffFormula M conn u xs =
      ∑ j : Fin (a + 1), (-1 : ℤ) ^ j.val • dividedFace M conn j u xs := by
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
  rfl

private theorem dividedFace_formula (j : Fin (a + 2)) (u : (Fin a → NonzeroMultiIndex l) → N)
    (xs : Fin (a + 2) → NonzeroMultiIndex l) :
    dividedFace M conn j (dividedDiffFormula M conn u) xs =
      ∑ i : Fin (a + 1), (-1 : ℤ) ^ i.val • dividedFace M conn j (dividedFace M conn i u) xs := by
  cases j using Fin.cases with
  | zero =>
    rw [dividedFace_zero, dividedDiffFormula_faces, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_zsmul _ _ _
  | succ j =>
    rw [dividedFace_succ, dividedDiffFormula_faces, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

private theorem dividedFace_comp (i j : Fin (a + 1)) (h : j ≤ i)
    (u : (Fin a → NonzeroMultiIndex l) → N) (xs : Fin (a + 2) → NonzeroMultiIndex l) :
    dividedFace M conn j.castSucc (dividedFace M conn i u) xs =
      dividedFace M conn i.succ (dividedFace M conn j u) xs := by
  cases j using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, dividedFace_zero, dividedFace_succ, dividedFace_zero]
    cases i using Fin.cases with
    | zero =>
      rw [dividedFace_zero, mergeMultiIndex_middle, tail_mergeMultiIndex_zero, conn.comp]
      rfl
    | succ i =>
      rw [dividedFace_succ, tail_mergeMultiIndex_succ,
        mergeMultiIndex_left (k := 0) (j := i.succ) xs (Nat.succ_pos _), map_smul]
      rfl
  | succ j =>
    cases i using Fin.cases with
    | zero => exact False.elim (not_lt_of_ge h j.succ_pos)
    | succ i =>
      have hji := Fin.succ_le_succ_iff.mp h
      rw [Fin.castSucc_succ, dividedFace_succ, dividedFace_succ, dividedFace_succ,
        dividedFace_succ, ← mul_smul, ← mul_smul, mergeMultiIndex_twice i j xs hji,
        mergeWeight_twice M i j xs hji]

end Faces

end DifferentialSquare

private theorem dividedDiffDifferential_sq {l a : ℕ} {R : Type} {N : Type*} [CommRing R] [Algebra (𝓞 H) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [IsScalarTower (𝓞 H) R N]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} {t : LocalFrameTaylor f}
    (conn : RamifiedConnectionOperators M t N) (u : dividedDiffCochains M N l a)
    (νs : Fin (a + 2) → NonzeroMultiIndex l) :
    dividedDiffFormula M conn (dividedDiffFormula M conn (dividedDiffCochainsCoeff M u)) νs = 0 := by
  rw [dividedDiffFormula_faces]
  simp_rw [dividedFace_formula, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply pairedFaces_sum_zero
  intro i j h
  rw [dividedFace_comp M conn i j h, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, neg_neg]
  exact smul_comm _ _ _

end DifferentialHelpers

/-- Paper: Complete III.4.2.3.3, (III.4.2.3.6), p. 317. The differential `∂` on normalized
divided-difference cochains with coefficients in `(N, conn)`. -/
def dividedDiffDifferential {l : ℕ} {R : Type} {N : Type*} [CommRing R] [Algebra (𝓞 H) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [IsScalarTower (𝓞 H) R N]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} {t : LocalFrameTaylor f}
    (conn : RamifiedConnectionOperators M t N) (a : ℕ) :
    dividedDiffCochains M N l a →ₗ[𝓞 H] dividedDiffCochains M N l (a + 1) where
  toFun u := ⟨dividedDiffFormula M conn (dividedDiffCochainsCoeff M u),
    dividedDiffFormula_mem M conn u⟩
  map_add' := dividedDiffFormula_add M conn
  map_smul' := dividedDiffFormula_smul M conn

/-- Paper: Complete III.4.2.3.3, (III.4.2.3.7), p. 318. In degree `0` for `N = R`,
`∂f = ∑_{ν ≠ 0} c_ν ∂^{[ν]}(f) Z^{⟨ν⟩}`. -/
theorem dividedDiffDifferential_deg0 {l : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : LocalFrameTaylor f)
    (u : dividedDiffCochains M R l 0) (ν : NonzeroMultiIndex l) :
    dividedDiffCochainsCoeff M (dividedDiffDifferential M (trivialConnectionOperators M t) 0 u)
        (fun _ ↦ ν) =
      multiScalarFactorial M ν.1 •
        frameTaylorPartial t ν.1 (dividedDiffCochainsCoeff M u Fin.elim0) := by
  have hfun : (fun k : Fin 0 ↦ (fun _ : Fin 1 ↦ ν) k.succ) = Fin.elim0 :=
    funext fun k ↦ Fin.elim0 k
  change (trivialConnectionOperators M t).op ν.1
    (dividedDiffCochainsCoeff M u (fun k ↦ (fun _ ↦ ν) k.succ)) +
    ∑ j : Fin 0, ((-1 : ℤ) ^ (j.val + 1)) •
      ((∏ i : Fin l, ramifiedAddCoeff M (((fun _ : Fin 1 ↦ ν) ⟨j.val, by omega⟩).1 i)
          (((fun _ : Fin 1 ↦ ν) ⟨j.val + 1, by omega⟩).1 i)) •
        dividedDiffCochainsCoeff M u (mergeMultiIndex j (fun _ ↦ ν))) = _
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hfun]
  rfl

/-- Paper: Complete III.4.2.3.3, (III.4.2.3.5)–(III.4.2.3.6), p. 317. The normalized cochain
complex of divided differences with coefficients in `(N, conn)`. -/
def dividedDiffComplexWithConn.{u} {l : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [IsScalarTower (𝓞 H) R N]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} {t : LocalFrameTaylor f}
    (conn : RamifiedConnectionOperators M t N) : CochainComplex (ModuleCat.{u} (𝓞 H)) ℕ :=
  CochainComplex.of (fun a ↦ ModuleCat.of (𝓞 H) (dividedDiffCochains M N l a))
    (fun a ↦ ModuleCat.ofHom (dividedDiffDifferential M conn a))
    (fun a ↦ by
      ext u
      exact dividedDiffCochains_ext M fun νs ↦ dividedDiffDifferential_sq M conn u νs)

/-- Paper: Complete III.4.2.3.3, (III.4.2.3.5)–(III.4.2.3.6), p. 317. The normalized complex of
divided differences for the structure crystal `N = R`. -/
def dividedDiffComplex {l : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    CochainComplex (ModuleCat.{0} (𝓞 H)) ℕ :=
  dividedDiffComplexWithConn M (trivialConnectionOperators M t.ofFrameTaylor)

section DifferentialAPI

variable {l : ℕ} {R : Type} {N : Type*} [CommRing R] [Algebra (𝓞 H) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [IsScalarTower (𝓞 H) R N]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} {t : LocalFrameTaylor f}
    (conn : RamifiedConnectionOperators M t N)

/-- Paper: Complete (III.4.2.3.6), p. 317, and (III.4.2.3.10), p. 319.
The first face acts by the connection. Each middle face merges two adjacent multi-indices.
The last face contributes zero since the final multi-index is nonzero. -/
theorem dividedDiffDifferential_coeff {a : ℕ} (u : dividedDiffCochains M N l a)
    (νs : Fin (a + 1) → NonzeroMultiIndex l) :
    dividedDiffCochainsCoeff M (dividedDiffDifferential M conn a u) νs =
      conn.op (νs 0).1 (dividedDiffCochainsCoeff M u (fun k ↦ νs k.succ)) +
        ∑ j : Fin a, ((-1 : ℤ) ^ (j.val + 1)) •
          ((∏ i, ramifiedAddCoeff M ((νs j.castSucc).1 i) ((νs j.succ).1 i)) •
            dividedDiffCochainsCoeff M u (fun k ↦
              if _ : k.val < j.val then νs k.castSucc
              else if _ : k.val = j.val then
                ⟨(νs j.castSucc).1 + (νs j.succ).1, fun h ↦
                  (νs j.castSucc).2 (funext fun i ↦ (Nat.add_eq_zero_iff.mp (congrFun h i)).1)⟩
              else νs k.succ)) := by
  rfl

/-- The degree-`a` object of the complex is the module of restricted cochains. -/
theorem dividedDiffComplexWithConn_X (a : ℕ) :
    (dividedDiffComplexWithConn M conn).X a =
      ModuleCat.of (𝓞 H) (dividedDiffCochains M N l a) := by
  rfl

/-- Paper: Complete (III.4.2.3.6), p. 317. Under the degreewise identifications the complex
differential is the linear map computed by `dividedDiffDifferential_coeff`. -/
theorem dividedDiffComplexWithConn_d (a : ℕ) :
    (dividedDiffComplexWithConn M conn).d a (a + 1) =
      eqToHom (dividedDiffComplexWithConn_X M conn a) ≫
        ModuleCat.ofHom (dividedDiffDifferential M conn a) ≫
        eqToHom (dividedDiffComplexWithConn_X M conn (a + 1)).symm := by
  exact (CochainComplex.of_d (fun b ↦ ModuleCat.of (𝓞 H) (dividedDiffCochains M N l b))
    (fun b ↦ ModuleCat.ofHom (dividedDiffDifferential M conn b)) a).trans
      ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))

/-- Apply the complex differential to a section. After transport to cochains one can
evaluate any coefficient with `dividedDiffDifferential_coeff`. -/
theorem dividedDiffComplexWithConn_d_apply (a : ℕ) (x : (dividedDiffComplexWithConn M conn).X a) :
    eqToHom (dividedDiffComplexWithConn_X M conn (a + 1))
        ((dividedDiffComplexWithConn M conn).d a (a + 1) x) =
      dividedDiffDifferential M conn a (eqToHom (dividedDiffComplexWithConn_X M conn a) x) := by
  rw [← ModuleCat.comp_apply, dividedDiffComplexWithConn_d, Category.assoc, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id, ModuleCat.comp_apply, ModuleCat.ofHom_apply]

end DifferentialAPI

/-- Paper: Complete III.4.2.3.3, p. 318. One-variable localized operator
`a_n = ϖ^{w_Q(n)} ∂^{[n]}` over `B_{(w)}` for `w ∣ v` and uniformizer `ϖ` of `B_{(w)}`. -/
@[expose] def localDividedOp {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    {f₀ : MvPolynomial (Fin 1) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    (t : LocalFrameTaylor (localizedFrameMap (H := H) f₀))
    (ϖ : Localization.AtPrime w.asIdeal) (n : ℕ) : R →ₗ[𝓞 H] R :=
  LinearMap.smulRight LinearMap.id (algebraMap (Localization.AtPrime w.asIdeal) R
    (ϖ ^ qFactorialVal v.asIdeal.absNorm n)) |>.comp (frameTaylorDir t 0 n)

section LocalMultiplicationHelpers

private theorem qFactorialVal_sum_through {Q n N : ℕ} (hQ : 1 < Q) (hn : n ≤ N) :
    qFactorialVal Q n = ∑ j ∈ Finset.Icc 1 N, n / Q ^ j := by
  rw [qFactorialVal]
  apply Finset.sum_subset (Finset.Icc_subset_Icc_right hn)
  intro j hj hjn
  have hnj : n < j := by
    rw [Finset.mem_Icc] at hj hjn
    omega
  exact Nat.div_eq_of_lt (hnj.trans (Nat.lt_pow_self hQ))

private def carryPositions (Q m n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (m + n)).filter (fun j ↦ Q ^ j ≤ m % Q ^ j + n % Q ^ j)

private theorem qFactorialVal_add_carry {Q : ℕ} (hQ : 1 < Q) (m n : ℕ) :
    qFactorialVal Q (m + n) = qFactorialVal Q m + qFactorialVal Q n +
      (carryPositions Q m n).card := by
  have hc : (∑ j ∈ Finset.Icc 1 (m + n), if Q ^ j ≤ m % Q ^ j + n % Q ^ j then 1 else 0) =
      (carryPositions Q m n).card := Finset.sum_boole _ _
  rw [qFactorialVal_sum_through hQ (le_refl (m + n)),
    qFactorialVal_sum_through hQ (Nat.le_add_right m n),
    qFactorialVal_sum_through hQ (Nat.le_add_left n m), ← Finset.sum_add_distrib,
    ← hc, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ Nat.add_div (pow_pos (by omega) j)

-- A carry in base p^f is a carry in base p at a position divisible by f.
private theorem carryPositions_card_le {p f : ℕ} (hp : p.Prime) (hf : 0 < f) (m n : ℕ) :
    (carryPositions (p ^ f) m n).card ≤ multiplicity p ((m + n).choose m) := by
  let : Fact p.Prime := ⟨hp⟩
  have hb : Nat.log p (m + n) < f * (m + n) + 1 :=
    Nat.lt_succ_of_le ((Nat.log_le_self p _).trans (Nat.le_mul_of_pos_left _ hf))
  have hchoose := multiplicity_choose' (p := p) (k := m) (n := n) (b := f * (m + n) + 1)
    (by rw [Nat.add_comm n m]; exact hb)
  rw [Nat.add_comm n m] at hchoose
  rw [hchoose, carryPositions]
  refine Finset.card_le_card_of_injOn (fun j ↦ f * j) ?_ ?_
  · intro j hj
    obtain ⟨hj, hc⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.mul_pos hf hj₁, ?_⟩, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.mul_le_mul_left f hj₂)
    · simpa only [← pow_mul] using hc
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hf h

private theorem localNatCast_isUnit_iff {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (n : ℕ) :
    IsUnit (n : Localization.AtPrime w.asIdeal) ↔ ¬ residueChar v ∣ n := by
  let V := Localization.AtPrime w.asIdeal
  let : w.asIdeal.LiesOver v.asIdeal := hw
  let : CharP (𝓞 F ⧸ v.asIdeal) (residueChar v) := ringChar.charP _
  rw [← map_natCast (algebraMap (𝓞 H) V), IsLocalization.AtPrime.isUnit_to_map_iff V w.asIdeal]
  change (n : 𝓞 H) ∉ w.asIdeal ↔ _
  rw [← map_natCast (algebraMap (𝓞 F) (𝓞 H)), ← Ideal.mem_comap]
  change (n : 𝓞 F) ∉ w.asIdeal.under (𝓞 F) ↔ _
  rw [← Ideal.over_def w.asIdeal v.asIdeal, ← Ideal.Quotient.eq_zero_iff_mem,
    map_natCast, CharP.cast_eq_zero_iff (𝓞 F ⧸ v.asIdeal) (residueChar v)]

private theorem localUniformizer_dvd_residueChar {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    {ϖ : Localization.AtPrime w.asIdeal} (hϖ : Irreducible ϖ) :
    ϖ ∣ (residueChar v : Localization.AtPrime w.asIdeal) := by
  let : IsDiscreteValuationRing (Localization.AtPrime w.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 H) w.ne_bot _
  have hn : ¬ IsUnit (residueChar v : Localization.AtPrime w.asIdeal) :=
    fun h ↦ (localNatCast_isUnit_iff hw _).mp h (dvd_refl _)
  rwa [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq]

private theorem frameTaylorDir_local_smul {l : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {w : HeightOneSpectrum (𝓞 H)} [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : LocalFrameTaylor f)
    (i : Fin l) (n : ℕ) (b : Localization.AtPrime w.asIdeal) (x : R) :
    frameTaylorDir t i n (b • x) = b • frameTaylorDir t i n x :=
  (IsLocalization.linearMap_compatibleSMul w.asIdeal.primeCompl
    (Localization.AtPrime w.asIdeal) R R).map_smul (frameTaylorDir t i n) b x

private theorem localDividedOp_apply {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    {f₀ : MvPolynomial (Fin 1) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    (t : LocalFrameTaylor (localizedFrameMap (H := H) f₀))
    (ϖ : Localization.AtPrime w.asIdeal) (n : ℕ) (x : R) :
    localDividedOp (v := v) (w := w) (f₀ := f₀) t ϖ n x =
      ϖ ^ qFactorialVal v.asIdeal.absNorm n • frameTaylorDir t 0 n x := by
  rw [localDividedOp]
  simp only [LinearMap.comp_apply, LinearMap.smulRight_apply,
    LinearMap.id_apply, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, mul_comm]

end LocalMultiplicationHelpers

/-- Paper: Complete III.4.2.3.3, p. 318. Multiplication law for the one-variable localized
operators `a_n = ϖ^{w_Q(n)} ∂^{[n]}`: the coefficient
`c = binom(m + n, m) ϖ^{w_Q(m) + w_Q(n) - w_Q(m + n)}` is integral in `B_{(w)}` (uniquely
characterized without `ℕ`-subtraction since `w_Q(m) + w_Q(n) ≤ w_Q(m + n)`), and
`a_m ∘ a_n = c • a_{m+n}` on `R`. -/
theorem localDividedOp_mul {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal)
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    {f₀ : MvPolynomial (Fin 1) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    (_hf₀ : f₀.toRingHom.Etale)
    (t : LocalFrameTaylor (localizedFrameMap (H := H) f₀))
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) (m n : ℕ) :
    let V₀ := Localization.AtPrime w.asIdeal
    let Q := v.asIdeal.absNorm
    qFactorialVal Q m + qFactorialVal Q n ≤ qFactorialVal Q (m + n) ∧
    ∃! c : V₀,
      c * ϖ ^ (qFactorialVal Q (m + n) - (qFactorialVal Q m + qFactorialVal Q n)) =
        ((m + n).choose m : V₀) ∧
      ∀ x : R,
        localDividedOp (v := v) (w := w) (f₀ := f₀) t ϖ m
          (localDividedOp (v := v) (w := w) (f₀ := f₀) t ϖ n x) =
          c • localDividedOp (v := v) (w := w) (f₀ := f₀) t ϖ (m + n) x := by
  intro V Q
  let p := residueChar v
  let d := qFactorialVal Q (m + n) - (qFactorialVal Q m + qFactorialVal Q n)
  have hp : p.Prime := residueChar_prime v
  have hcarry := qFactorialVal_add_carry (HeightOneSpectrum.one_lt_absNorm v) m n
  have hle : qFactorialVal Q m + qFactorialVal Q n ≤ qFactorialVal Q (m + n) := by
    dsimp only [Q]
    omega
  refine ⟨hle, ?_⟩
  have hd : d ≤ multiplicity p ((m + n).choose m) := by
    have h := carryPositions_card_le hp (v.asIdeal.inertiaDeg_pos ℤ) m n
    rw [← absNorm_eq_residueChar_pow_inertiaDeg v] at h
    dsimp only [d, Q]
    omega
  have hpow : ϖ ^ d ∣ ((m + n).choose m : V) := by
    have hpdiv : p ^ d ∣ (m + n).choose m :=
      (pow_dvd_pow p hd).trans (pow_multiplicity_dvd _ _)
    exact (pow_dvd_pow_of_dvd (localUniformizer_dvd_residueChar hw hϖ) _).trans
      (by exact_mod_cast (map_dvd (Nat.castRingHom V) hpdiv))
  obtain ⟨c, hc⟩ := hpow
  refine ⟨c, ⟨(mul_comm c _).trans hc.symm, ?_⟩, ?_⟩
  · intro x
    have hexp : qFactorialVal Q m + qFactorialVal Q n + d = qFactorialVal Q (m + n) :=
      Nat.add_sub_of_le hle
    have hscalar : ϖ ^ qFactorialVal Q m * ϖ ^ qFactorialVal Q n * ((m + n).choose m : V) =
        c * ϖ ^ qFactorialVal Q (m + n) := by
      rw [hc, ← pow_add, ← mul_assoc, ← pow_add, hexp, mul_comm]
    rw [localDividedOp_apply, localDividedOp_apply, localDividedOp_apply,
      frameTaylorDir_local_smul, frameTaylorDir_comp_apply, ← Nat.cast_smul_eq_nsmul V]
    simp only [← mul_smul, ← mul_assoc]
    exact congrArg (fun b : V ↦ b • frameTaylorDir t 0 (m + n) x) hscalar
  · intro c' hc'
    apply mul_right_cancel₀ (pow_ne_zero d hϖ.ne_zero)
    exact hc'.1.trans (hc.trans (mul_comm _ _))

section LocalPowerHelpers

private theorem qFactorialVal_primePower_step {p f : ℕ} (hp : p.Prime) (hf : 0 < f) (j : ℕ) :
    qFactorialVal (p ^ f) (p ^ (j + 1)) =
      p * qFactorialVal (p ^ f) (p ^ j) + if f ∣ j + 1 then 1 else 0 := by
  have hQ : 1 < p ^ f := one_lt_pow₀ hp.one_lt hf.ne'
  have hle : p ^ j ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp.pos j.le_succ
  rw [qFactorialVal_sum_through hQ (le_refl (p ^ (j + 1))),
    qFactorialVal_sum_through hQ hle, Finset.mul_sum]
  -- Only the term with f * k = j + 1 can contribute the extra carry.
  have hdiv (k : ℕ) : p ^ (j + 1) / (p ^ f) ^ k =
      p * (p ^ j / (p ^ f) ^ k) + if f * k = j + 1 then 1 else 0 := by
    rw [← pow_mul]
    by_cases h : f * k ≤ j
    · rw [ite_eq_right (by omega), add_zero, pow_succ',
        Nat.mul_div_assoc p (pow_dvd_pow p h)]
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right hp.one_lt (by omega : j < f * k)),
        mul_zero, zero_add]
      split_ifs with he
      · rw [he, Nat.div_self (pow_pos hp.pos _)]
      · exact Nat.div_eq_of_lt (Nat.pow_lt_pow_right hp.one_lt (by omega))
  simp only [hdiv, Finset.sum_add_distrib]
  congr 1
  by_cases hd : f ∣ j + 1
  · obtain ⟨k, hk⟩ := hd
    have hkpos : 1 ≤ k := by
      by_contra! h
      have h0 : k = 0 := by omega
      rw [h0, mul_zero] at hk
      omega
    have hkle : k ≤ p ^ (j + 1) :=
      (Nat.le_mul_of_pos_left k hf).trans (hk ▸ (Nat.lt_pow_self hp.one_lt).le)
    rw [Finset.sum_eq_single k, ite_eq_left hk.symm, ite_eq_left ⟨k, hk⟩]
    · intro q _ hq
      exact ite_eq_right (fun he ↦ hq (Nat.eq_of_mul_eq_mul_left hf (he.trans hk)))
    · exact fun h ↦ (h (Finset.mem_Icc.mpr ⟨hkpos, hkle⟩)).elim
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun he ↦ hd ⟨k, he.symm⟩)

private def repeatedTaylorBinomial (b k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, ((i + 1) * b).choose b

private theorem repeatedTaylorBinomial_factorial (b k : ℕ) :
    repeatedTaylorBinomial b k * b.factorial ^ k = (k * b).factorial := by
  induction k with
  | zero => simp only [repeatedTaylorBinomial, Finset.range_zero, Finset.prod_empty,
      pow_zero, mul_one, zero_mul, Nat.factorial_zero]
  | succ k ih =>
    rw [repeatedTaylorBinomial, Finset.prod_range_succ, pow_succ,
      ← repeatedTaylorBinomial, Nat.succ_mul]
    calc
      _ = (k * b + b).choose b * b.factorial *
          (repeatedTaylorBinomial b k * b.factorial ^ k) := by ac_rfl
      _ = _ := by
        rw [ih, mul_right_comm _ b.factorial, Nat.add_choose_mul_factorial_mul_factorial]

private theorem repeatedTaylorBinomial_primeMultiplicity {p : ℕ} (hp : p.Prime) (j : ℕ) :
    multiplicity p (repeatedTaylorBinomial (p ^ j) p) = 1 := by
  have hfact := repeatedTaylorBinomial_factorial (p ^ j) p
  have hfin : FiniteMultiplicity p (repeatedTaylorBinomial (p ^ j) p * (p ^ j).factorial ^ p) := by
    rw [hfact]
    exact Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.factorial_pos _⟩
  have hm := congrArg (multiplicity p) hfact
  have hsum : (∑ i ∈ Finset.range (j + 1), p ^ i) =
      p * (∑ i ∈ Finset.range j, p ^ i) + 1 := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_succ', pow_zero, add_comm]
  rw [multiplicity_mul hp.prime hfin, multiplicity_pow hp.prime,
    ← pow_succ' p j, hp.multiplicity_factorial_pow (n := j),
    hp.multiplicity_factorial_pow (n := j + 1), hsum] at hm
  exact Nat.add_right_cancel (hm.trans (Nat.add_comm _ 1))

private theorem residueChar_local_unit_pow (g : Ground F H)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) {ϖ : Localization.AtPrime w.asIdeal}
    (hϖ : Irreducible ϖ) :
    ∃ u : (Localization.AtPrime w.asIdeal)ˣ,
      (residueChar v : Localization.AtPrime w.asIdeal) =
        (u : Localization.AtPrime w.asIdeal) * ϖ ^ v.asIdeal.ramificationIdx ℤ := by
  let V := Localization.AtPrime w.asIdeal
  let p := residueChar v
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 H) w.ne_bot _
  let : w.asIdeal.LiesOver v.asIdeal := hw
  let : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := g.unramified w
  let : v.asIdeal.LiesOver P := ⟨by
    ext a
    rw [Ideal.mem_span_singleton, Ideal.under, Ideal.mem_comap, eq_intCast,
      ← Ideal.Quotient.eq_zero_iff_mem, map_intCast, CharP.intCast_eq_zero_iff]
    rfl⟩
  let : w.asIdeal.LiesOver P := Ideal.LiesOver.trans w.asIdeal v.asIdeal P
  have hp : (p : V) ≠ 0 := by
    rw [← map_natCast (algebraMap (𝓞 H) V), ← map_zero (algebraMap (𝓞 H) V)]
    exact (IsLocalization.injective V w.asIdeal.primeCompl_le_nonZeroDivisors).ne
      (Nat.cast_ne_zero.mpr (residueChar_prime v).ne_zero)
  obtain ⟨d, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp hϖ
  have hspan : P.map (algebraMap ℤ V) = IsLocalRing.maximalIdeal V ^ d := by
    rw [Ideal.map_span, Set.image_singleton, eq_intCast, Int.cast_natCast,
      hu, Ideal.span_singleton_mul_left_unit u.isUnit, hϖ.maximalIdeal_eq,
      Ideal.span_singleton_pow]
  have hd : w.asIdeal.ramificationIdx ℤ = d :=
    Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow P w.asIdeal d hspan
  have ht : w.asIdeal.ramificationIdx ℤ = v.asIdeal.ramificationIdx ℤ := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) v.asIdeal w.asIdeal,
      Ideal.ramificationIdx_eq_one w.asIdeal (𝓞 F), mul_one]
  exact ⟨u, (hd.symm.trans ht) ▸ hu⟩

private theorem localDividedOp_iterate {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    {f₀ : MvPolynomial (Fin 1) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    (t : LocalFrameTaylor (localizedFrameMap (H := H) f₀))
    (ϖ : Localization.AtPrime w.asIdeal) (b k : ℕ) (x : R) :
    (localDividedOp (v := v) (w := w) (f₀ := f₀) t ϖ b)^[k] x =
      (ϖ ^ (k * qFactorialVal v.asIdeal.absNorm b) *
        (repeatedTaylorBinomial b k : Localization.AtPrime w.asIdeal)) •
        frameTaylorDir t 0 (k * b) x := by
  let V := Localization.AtPrime w.asIdeal
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply]
    simp only [zero_mul, pow_zero, repeatedTaylorBinomial,
      Finset.range_zero, Finset.prod_empty, Nat.cast_one, mul_one, one_smul,
      frameTaylorDir_zero_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, localDividedOp_apply, frameTaylorDir_local_smul,
      frameTaylorDir_comp_apply, ← Nat.cast_smul_eq_nsmul V]
    simp only [Nat.succ_mul, add_comm (k * b) b, repeatedTaylorBinomial,
      Finset.prod_range_succ, Nat.cast_mul, pow_add, ← mul_smul]
    congr 1
    ac_rfl

end LocalPowerHelpers

/-- Paper: Complete III.4.2.3.3, (III.4.2.3.8), p. 318. The `p`-power relation for the
one-variable localized operators at `w ∣ v`:
`a_{p^j}^p = u · ϖ^{e - 1_{f_v ∣ j + 1}} a_{p^{j+1}}` for a unit `u ∈ B_{(w)}ˣ`. -/
theorem localDividedOp_pow_p (_g : Ground F H) {R : Type*} [CommRing R] [Algebra (𝓞 H) R]
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal)
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    {f₀ : MvPolynomial (Fin 1) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    (_hf₀ : f₀.toRingHom.Etale)
    (t : LocalFrameTaylor (localizedFrameMap (H := H) f₀))
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) (j : ℕ) :
    let p := residueChar v
    let e := v.asIdeal.ramificationIdx ℤ
    let fv := v.asIdeal.inertiaDeg ℤ
    ∃ u : (Localization.AtPrime w.asIdeal)ˣ, ∀ x : R,
      (localDividedOp (v := v) (w := w) (f₀ := f₀) t ϖ (p ^ j))^[p] x =
        ((u : Localization.AtPrime w.asIdeal) *
          ϖ ^ (e - if fv ∣ j + 1 then 1 else 0)) •
          localDividedOp (v := v) (w := w) (f₀ := f₀) t ϖ (p ^ (j + 1)) x := by
  intro p e f
  let V := Localization.AtPrime w.asIdeal
  let Q := v.asIdeal.absNorm
  let d := if f ∣ j + 1 then 1 else 0
  let C := repeatedTaylorBinomial (p ^ j) p
  let b := C.divMaxPow p
  have hp : p.Prime := residueChar_prime v
  have hf : 0 < f := Ideal.inertiaDeg_pos v.asIdeal ℤ
  have he : 0 < e := Ideal.ramificationIdx_pos ℤ v.asIdeal
  have hmult : padicValNat p C = 1 :=
    Nat.padicValNat_def.trans (repeatedTaylorBinomial_primeMultiplicity hp j)
  have hC : C = b * p := by
    have h := Nat.divMaxPow_mul_pow_padicValNat p C
    rw [hmult, pow_one] at h
    exact h.symm
  have hC₀ : C ≠ 0 := by
    intro h
    have hfac := repeatedTaylorBinomial_factorial (p ^ j) p
    change C * _ = _ at hfac
    rw [h, zero_mul] at hfac
    exact Nat.factorial_ne_zero _ hfac.symm
  have hb := (localNatCast_isUnit_iff hw b).mpr (Nat.not_dvd_divMaxPow hp.one_lt hC₀)
  obtain ⟨u, hu⟩ := residueChar_local_unit_pow _g hw hϖ
  have hu' : (p : V) = (u : V) * ϖ ^ e := hu
  have hscale : qFactorialVal Q (p ^ (j + 1)) = p * qFactorialVal Q (p ^ j) + d := by
    rw [show Q = p ^ f from absNorm_eq_residueChar_pow_inertiaDeg v]
    exact qFactorialVal_primePower_step hp hf j
  have hd : d ≤ e := by
    dsimp only [d]
    split_ifs <;> omega
  refine ⟨hb.unit * u, fun x ↦ ?_⟩
  have hmul : p * p ^ j = p ^ (j + 1) := (pow_succ' p j).symm
  have hscalar :
      ϖ ^ (p * qFactorialVal Q (p ^ j)) * (C : V) =
        ((hb.unit * u : Vˣ) : V) * ϖ ^ (e - d) * ϖ ^ qFactorialVal Q (p ^ (j + 1)) := by
    rw [hC, Nat.cast_mul, hu', Units.val_mul, IsUnit.unit_spec, mul_assoc (_ * _), ← pow_add,
      hscale]
    rw [show e - d + (p * qFactorialVal Q (p ^ j) + d) =
        p * qFactorialVal Q (p ^ j) + e by omega, pow_add]
    ac_rfl
  rw [localDividedOp_iterate, localDividedOp_apply, hmul, ← mul_smul]
  exact congrArg (fun a : V ↦ a • frameTaylorDir t 0 (p ^ (j + 1)) x) hscalar

/-- Paper: Complete III.4.2.3.3, p. 317. The scalar complex is the
coefficient complex with the trivial connection. -/
theorem dividedDiffComplex_def {l : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    dividedDiffComplex M t =
      dividedDiffComplexWithConn M (trivialConnectionOperators M t.ofFrameTaylor) := by rfl

end CoordinateComplex

end Masullo.ADIII
