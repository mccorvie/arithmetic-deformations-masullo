module

public import Masullo.AppendixB.CohomologyGeometry
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.WittVector.Frobenius
public import StacksFrontier.AlgebraicGeometry.Ample.Defs
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowUp
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.EtaleFundamentalGroup
public import StacksFrontier.AlgebraicGeometry.Limits.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.EulerCharacteristic
public import StacksFrontier.Topology.Sheaves.Modules.Invertible
import Masullo.AppendixB.Toricity_Imports

/-! Complete (2026-12-13), Appendix B, §§B.5.1–B.5.2, pp. 613–615 (TeX lines 52831–52995).
Positivity, simple connectedness and toricity of the geometric generic fibre of a smooth
projective full `Λ`-scheme: Proposition B.5.1.1, Theorem B.5.2.1, Examples B.5.2.2–B.5.2.3.

The birational notions are written on the function field. A prime divisor over `X` is a discrete
valuation ring of `k(X)` essentially of finite type over `k`; orders of rational top forms along
it give canonical divisors and discrepancies. -/

public section

noncomputable section

namespace Masullo.AppendixB

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsDedekindDomain NumberField
open Masullo.ADIII
open scoped AlgebraicGeometry KaehlerDifferential

universe u

/-! ### Divisorial valuations and orders of rational top forms -/

section DivisorialOrders

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Paper: Complete §B.5.1, p. 613 (klt pairs). The local rings of prime divisors on normal models
of the function field `K/k`: discrete valuation rings `k ⊆ R ⊆ K` with fraction field `K`,
essentially of finite type over `k`. -/
@[expose] def IsGeometricDivisorRing (R : Subalgebra k K) : Prop :=
  IsFractionRing R K ∧ Algebra.EssFiniteType k R ∧ ∃ _ : IsDomain R, IsDiscreteValuationRing R

/-- Paper: Complete §B.5.1, p. 613 (klt pairs). The rational function `g` has order `n` along the
discrete valuation ring `R`: it is a unit of `R` times the `n`-th power of a uniformizer. -/
@[expose] def HasOrderAt (R : Subalgebra k K) (g : K) (n : ℤ) : Prop :=
  ∃ (ϖ : R) (e : Rˣ), Irreducible ϖ ∧ g = ((e : R) : K) * (ϖ : K) ^ n

/-- Paper: Complete §B.5.1, p. 613 (klt pairs). The rational `d`-form `ω` has order `n` along `R`:
`ω = g · db₁ ∧ ⋯ ∧ db_d` for an `R`-basis of the module of differentials `Ω_{R/k}` and a rational
function `g` of order `n`. -/
@[expose] def HasFormOrderAt (R : Subalgebra k K) {d : ℕ} (ω : ⋀[K]^d Ω[K⁄k]) (n : ℤ) : Prop :=
  ∃ (b : Module.Basis (Fin d) R Ω[R⁄k]) (g : K), HasOrderAt R g n ∧
    ω = g • exteriorPower.ιMulti K d (fun i ↦ KaehlerDifferential.map k k R K (b i))

/-- Paper: Complete §B.5.1, p. 613 (klt pairs). The ring `R` dominates the local ring `O`, so that
the divisor of `R` has its centre at the point with local ring `O`. -/
@[expose] def IsCenteredOn (R O : Subalgebra k K) : Prop :=
  O ≤ R ∧ ∀ f ∈ O, f⁻¹ ∈ R → f⁻¹ ∈ O

end DivisorialOrders

/-! ### Canonical divisors, klt pairs and ample rational divisors -/

section LogPairs

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]

/-- Paper: Complete §B.5.1, p. 613. The function field of an integral `k`-scheme, remembering its
structure morphism. -/
@[expose] def FunctionFieldOver (_p : X ⟶ Spec (CommRingCat.of k)) : Type u := X.functionField

instance instFieldFunctionFieldOverAppendixB : Field (FunctionFieldOver p) :=
  inferInstanceAs (Field X.functionField)

instance instAlgebraFunctionFieldOverAppendixB : Algebra k (FunctionFieldOver p) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra

/-- Paper: Complete §B.5.1, p. 613. The local ring `𝒪_{X,x}` as a `k`-subalgebra of the function
field. -/
@[expose] def localSubalgebra (x : X) : Subalgebra k (FunctionFieldOver p) where
  __ := (algebraMap (X.presheaf.stalk x) X.functionField).range
  algebraMap_mem' c :=
    ⟨X.presheaf.germ ⊤ x trivial
      (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop).hom c),
      Scheme.algebraMap_germ_eq_germToFunctionField X (U := ⊤) (x := x) trivial _⟩

/-- Paper: Complete §B.5.1, p. 613. The rational Weil divisor `K` is the divisor of the rational
top form `ω`, a canonical divisor `K_X`. -/
@[expose] def IsDivisorOfForm {d : ℕ} (ω : ⋀[FunctionFieldOver p]^d Ω[FunctionFieldOver p⁄k])
    (K : AlgebraicCycle X ℚ) : Prop :=
  ω ≠ 0 ∧ K.IsWeilDivisor ∧ ∀ y : X, Order.coheight y = 1 →
    ∃ n : ℤ, HasFormOrderAt (localSubalgebra p y) ω n ∧ K y = n

/-- Paper: Complete §B.5.1, p. 613. The function `f` is a local equation of `m D` at `x`: the two
divisors agree along every prime divisor through `x`. -/
@[expose] def IsLocalEquation (D : AlgebraicCycle X ℚ) (x : X) (m : ℕ)
    (f : FunctionFieldOver p) : Prop :=
  D.IsWeilDivisor ∧ f ≠ 0 ∧ 0 < m ∧ ∀ y : X, Order.coheight y = 1 → y ⤳ x →
    ∃ n : ℤ, HasOrderAt (localSubalgebra p y) f n ∧ (n : ℚ) = m * D y

/-- Paper: Complete §B.5.1, p. 613. The pair `(X, Δ)` is Kawamata log terminal: `X` is normal,
`K_X + Δ` is `ℚ`-Cartier, and every prime divisor over `X` has discrepancy greater than `-1`.
If `f` is an equation of `m (K_X + Δ)` at the centre of the divisor, its discrepancy is
`ord(ω) - ord(f) / m`. Divisors lying on `X` itself are included, which bounds the coefficients
of `Δ` below one. -/
@[expose] def IsKltPair (Δ : AlgebraicCycle X ℚ) : Prop :=
  IsNormal X ∧ Δ.IsWeilDivisor ∧
    ∃ (d : ℕ) (ω : ⋀[FunctionFieldOver p]^d Ω[FunctionFieldOver p⁄k]) (K : AlgebraicCycle X ℚ),
      ω ≠ 0 ∧ IsDivisorOfForm p ω K ∧
      ∀ x : X, (∃ m f, f ≠ 0 ∧ IsLocalEquation p (K + Δ) x m f) ∧
        ∀ m f, f ≠ 0 → IsLocalEquation p (K + Δ) x m f →
          ∀ R : Subalgebra k (FunctionFieldOver p), IsGeometricDivisorRing R →
            IsCenteredOn R (localSubalgebra p x) →
            ∃ a b : ℤ, HasFormOrderAt R ω a ∧ HasOrderAt R f b ∧ (-1 : ℚ) < a - b / m

/-- Paper: Complete §B.5.1, p. 613. The rational Weil divisor `D` on a normal variety is
`ℚ`-Cartier and ample: every point lies in an affine open set which is the complement of an
effective divisor `div(f) + n D` with `n > 0`. This is Stacks Tag 01PS for the sheaves `𝒪(n D)`,
whose sections are the functions `f` with `div(f) + n D ≥ 0`. -/
@[expose] def IsAmpleQDivisor (D : AlgebraicCycle X ℚ) : Prop :=
  D.IsWeilDivisor ∧ CompactSpace X ∧ ∀ x : X, (∃ m f, f ≠ 0 ∧ IsLocalEquation p D x m f) ∧
    ∃ (n : ℕ) (f : FunctionFieldOver p) (E : AlgebraicCycle X ℚ) (U : X.Opens),
      0 < n ∧ f ≠ 0 ∧ E.IsWeilDivisor ∧ 0 ≤ E ∧
      (∀ y : X, Order.coheight y = 1 →
        ∃ b : ℤ, HasOrderAt (localSubalgebra p y) f b ∧ E y = b + n * D y) ∧
      (∀ z : X, z ∈ U ↔ ∀ y : X, y ⤳ z → E y = 0) ∧ x ∈ U ∧ IsAffineOpen U

/-- Paper: Complete §B.5.1, p. 613. The rational divisor `-(K_X + Δ)` is ample. -/
@[expose] def IsAntiLogCanonicalAmple (Δ : AlgebraicCycle X ℚ) : Prop :=
  ∃ (d : ℕ) (ω : ⋀[FunctionFieldOver p]^d Ω[FunctionFieldOver p⁄k]) (K : AlgebraicCycle X ℚ),
    ω ≠ 0 ∧ IsDivisorOfForm p ω K ∧ IsAmpleQDivisor p (-(K + Δ))

section CoeffLtOne

section Orders

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- An integral power of an irreducible element which is a unit has exponent zero. -/
private theorem tor_lp_zpow_unit {R : Subalgebra k K} {ϖ : R} (hϖ : Irreducible ϖ) {z : ℤ}
    (e : Rˣ) (h : (ϖ : K) ^ z = ((e : R) : K)) : z = 0 := by
  have key : ∀ (j : ℕ) (w : Rˣ), (ϖ : K) ^ j = ((w : R) : K) → j = 0 := by
    intro j w hj
    by_contra hne
    have h1 : ϖ ^ j = (w : R) := Subtype.ext ((SubmonoidClass.coe_pow ϖ j).trans hj)
    exact hϖ.not_isUnit ((isUnit_pow_iff hne).mp (h1 ▸ w.isUnit))
  obtain ⟨j, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [zpow_natCast] at h
    rw [key j e h, Nat.cast_zero]
  · rw [zpow_neg, zpow_natCast] at h
    have h2 : (ϖ : K) ^ j = (((e⁻¹ : Rˣ) : R) : K) := by
      refine (eq_comm.mp (inv_eq_iff_eq_inv.mp h)).symm.trans (inv_eq_of_mul_eq_one_left ?_)
      have := congrArg (Subtype.val : R → K) e.inv_mul
      exact this
    rw [key j _ h2, Nat.cast_zero, neg_zero]

/-- Two functions differing by a unit of a discrete valuation ring have the same order. -/
private theorem tor_lp_order_unique {R : Subalgebra k K} [IsDiscreteValuationRing R]
    {g g' : K} {m n : ℤ} (hm : HasOrderAt R g m) (hn : HasOrderAt R g' n) (u : Rˣ)
    (hu : g' = ((u : R) : K) * g) : m = n := by
  obtain ⟨ϖ, e, hϖ, rfl⟩ := hm
  obtain ⟨ϖ', e', hϖ', rfl⟩ := hn
  obtain ⟨w, rfl⟩ := IsDiscreteValuationRing.associated_of_irreducible R hϖ hϖ'
  have hϖ0 : (ϖ : K) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have he (x : Rˣ) : ((x : R) : K) ≠ 0 := fun h ↦ x.ne_zero (Subtype.ext h)
  have hcoe (x : Rˣ) (i : ℤ) : (((x ^ i : Rˣ) : R) : K) = ((x : R) : K) ^ i := by
    have := congrArg Units.val (map_zpow (Units.map (R.val : R →* K)) x i)
    rwa [Units.val_zpow_eq_zpow_val] at this
  have hinv (x : Rˣ) : (((x⁻¹ : Rˣ) : R) : K) = ((x : R) : K)⁻¹ := by
    have := hcoe x (-1)
    rwa [zpow_neg_one, zpow_neg_one] at this
  have h := tor_lp_zpow_unit (z := n - m) hϖ (u * e * (e' * w ^ n)⁻¹) (by
    have h1 : ((e' : R) : K) * ((ϖ : K) * ((w : R) : K)) ^ n =
      ((u : R) : K) * (((e : R) : K) * (ϖ : K) ^ m) := hu
    rw [mul_zpow] at h1
    have h2 : (((u * e * (e' * w ^ n)⁻¹ : Rˣ) : R) : K) =
        ((u : R) : K) * ((e : R) : K) * (((e' : R) : K) * ((w : R) : K) ^ n)⁻¹ := by
      rw [Units.val_mul, Units.val_mul, MulMemClass.coe_mul, MulMemClass.coe_mul, hinv,
        Units.val_mul, MulMemClass.coe_mul, hcoe]
    rw [h2, zpow_sub₀ hϖ0, ← div_eq_mul_inv, div_eq_div_iff (zpow_ne_zero _ hϖ0)
      (mul_ne_zero (he e') (zpow_ne_zero _ (he w)))]
    linear_combination h1)
  omega

/-- The values of an alternating map at two bases differ by the determinant. -/
private theorem tor_lp_alternating_basis {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {d : ℕ} (f : M [⋀^Fin d]→ₗ[R] N)
    (b : Module.Basis (Fin d) R M) (v : Fin d → M) : f v = b.det v • f b := by
  have h : f = (LinearMap.toSpanSingleton R N (f b)).compAlternatingMap b.det := by
    refine b.ext_alternating fun v hv ↦ ?_
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
    have h1 := f.map_perm b σ
    have h2 := b.det.map_perm b σ
    rw [b.det_self] at h2
    have h3 : b.det (fun i ↦ b (v i)) = Equiv.Perm.sign σ • (1 : R) := h2
    refine Eq.trans h1 ?_
    rw [LinearMap.compAlternatingMap_apply, h3, LinearMap.toSpanSingleton_apply, Units.smul_def,
      Units.smul_def, smul_assoc, one_smul]
  exact congrArg (fun F : M [⋀^Fin d]→ₗ[R] N ↦ F v) h

/-- The order of a nonzero rational top form along a divisor is well defined. -/
private theorem tor_lp_formOrder_unique {R : Subalgebra k K}
    [IsDiscreteValuationRing R] {d : ℕ} {ω : ⋀[K]^d Ω[K⁄k]} (hω : ω ≠ 0) {m n : ℤ}
    (hm : HasFormOrderAt R ω m) (hn : HasFormOrderAt R ω n) : m = n := by
  obtain ⟨b, g, hg, h1⟩ := hm
  obtain ⟨b', g', hg', h2⟩ := hn
  let A : Ω[R⁄k] [⋀^Fin d]→ₗ[R] ⋀[K]^d Ω[K⁄k] :=
    { ((exteriorPower.ιMulti K d).toMultilinearMap.restrictScalars R).compLinearMap
        (fun _ ↦ KaehlerDifferential.map k k R K) with
      map_eq_zero_of_eq' := fun v i j hv hij ↦
        (exteriorPower.ιMulti K d).map_eq_zero_of_eq _
          (congrArg (KaehlerDifferential.map k k R K) hv) hij }
  have hA (c : Module.Basis (Fin d) R Ω[R⁄k]) : A c =
      exteriorPower.ιMulti K d (fun i ↦ KaehlerDifferential.map k k R K (c i)) := rfl
  rw [← hA] at h1 h2
  obtain ⟨u, hu⟩ := b.isUnit_det b'
  have h3 : A b' = ((u : R) : K) • A b := by
    rw [tor_lp_alternating_basis A b b', ← hu]
    exact (algebraMap_smul K (u : R) (A b)).symm
  have hAb : A b ≠ 0 := fun h ↦ hω (by rw [h1, h, smul_zero])
  rw [h3, smul_smul] at h2
  have h4 : g = g' * ((u : R) : K) := smul_left_injective K hAb (h1.symm.trans h2)
  exact (tor_lp_order_unique hg' hg u (h4.trans (mul_comm _ _))).symm

end Orders

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]

/-- The stalk is isomorphic to the corresponding subring of the function field. -/
private def tor_lp_stalkEquiv (y : X) : X.presheaf.stalk y ≃+* localSubalgebra p y :=
  RingEquiv.ofBijective (algebraMap (X.presheaf.stalk y) X.functionField).rangeRestrict
    ⟨fun _ _ h ↦ IsFractionRing.injective (X.presheaf.stalk y) X.functionField
      (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

/-- The stalks of an affine scheme are essentially of finite type over the ring. -/
private theorem tor_lp_specStalk_essFinite (A : Type u) [CommRing A]
    (x : Spec (CommRingCat.of A)) :
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (Spec (CommRingCat.of A)).presheaf.germ ⊤ x trivial).hom.EssFiniteType := by
  let y : PrimeSpectrum A := x
  have h : Algebra.EssFiniteType A ((AlgebraicGeometry.Spec.structureSheaf A).presheaf.stalk y) :=
    Algebra.EssFiniteType.of_isLocalization _ y.asIdeal.primeCompl
  exact h

/-- The local ring of a normal scheme at a point of codimension one is a discrete valuation
ring. -/
private theorem tor_lp_stalk_dvr [IsLocallyNoetherian X] [IsNormal X] {x : X}
    (hx : Order.coheight x = 1) : IsDiscreteValuationRing (X.presheaf.stalk x) := by
  have hdim : ringKrullDim (X.presheaf.stalk x) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, hx]
    rfl
  have hK : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have hF : ¬ IsField (X.presheaf.stalk x) := fun h ↦
    zero_ne_one ((ringKrullDim_eq_zero_of_isField h).symm.trans hdim)
  have hP : IsPrincipalIdealRing (X.presheaf.stalk x) := by
    refine ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (X.presheaf.stalk x)).out 1 4).mpr
      ?_
    exact ⟨IsNormal.stalk_normal x, fun P hP hp ↦
      IsLocalRing.eq_maximalIdeal (hp.isMaximal_of_ne_bot hP)⟩
  exact { hP, (inferInstance : IsLocalRing (X.presheaf.stalk x)) with
    not_a_field' := fun h ↦ hF (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h) }

/-- The local rings of a scheme locally of finite type are essentially of finite type. -/
private theorem tor_lp_stalk_essFinite [LocallyOfFiniteType p] (y : X) :
    Algebra.EssFiniteType k (localSubalgebra p y) := by
  let α : k →+* X.presheaf.stalk y :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫ X.presheaf.germ ⊤ y trivial).hom
  let β : k →+* (Spec (CommRingCat.of k)).presheaf.stalk (p y) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec (CommRingCat.of k)).presheaf.germ ⊤ (p y) trivial).hom
  have hβ : β.EssFiniteType := tor_lp_specStalk_essFinite k (p y)
  have hα : α = (p.stalkMap y).hom.comp β := by
    refine congrArg CommRingCat.Hom.hom (?_ : _ = (_ ≫ _) ≫ p.stalkMap y)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (_ ≫ ·) (p.germ_stalkMap ⊤ y trivial).symm
  have hα' : α.EssFiniteType := hα ▸ hβ.comp (LocallyOfFiniteType.stalkMap p y)
  have hc : algebraMap k (localSubalgebra p y) =
      ((tor_lp_stalkEquiv p y : X.presheaf.stalk y →+* localSubalgebra p y)).comp α := by
    ext c
    exact (Scheme.algebraMap_germ_eq_germToFunctionField X (U := ⊤) (x := y) trivial _).symm
  have h := RingHom.EssFiniteType.respectsIso.1 α (tor_lp_stalkEquiv p y) hα'
  rw [← RingHom.essFiniteType_algebraMap, hc]
  exact h

/-- The local ring at a codimension one point of a normal variety is a divisor ring. -/
private theorem tor_lp_isGeometricDivisorRing [LocallyOfFiniteType p] [IsNormal X] (y : X)
    (hy : Order.coheight y = 1) : IsGeometricDivisorRing (localSubalgebra p y) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have := tor_lp_stalk_dvr hy
  let e := tor_lp_stalkEquiv p y
  refine ⟨?_, tor_lp_stalk_essFinite p y, e.symm.injective.isDomain e.symm.toRingHom, ?_⟩
  · refine IsFractionRing.of_field _ _ fun z ↦ ?_
    obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk y)
      (K := X.functionField) z
    exact ⟨e a, e b, h.symm⟩
  · have := e.symm.injective.isDomain e.symm.toRingHom
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e

end CoeffLtOne

/-- Paper: Complete §B.5.1, p. 613. Check on `IsKltPair`: the prime divisors lying on `X` have
discrepancy `-Δ_y`, hence the boundary of a klt pair has all coefficients below one. -/
theorem IsKltPair.coeff_lt_one {Δ : AlgebraicCycle X ℚ} (h : IsKltPair p Δ)
    (hp : LocallyOfFiniteType p) (y : X) (hy : Order.coheight y = 1) : Δ y < 1 := by
  obtain ⟨hnormal, -, d, ω, K, hω, hK, hdisc⟩ := h
  have hR := tor_lp_isGeometricDivisorRing p y hy
  obtain ⟨⟨m, f, hf, hm⟩, hall⟩ := hdisc y
  obtain ⟨a, b, ha, hb, hab⟩ := hall m f hf hm (localSubalgebra p y) hR ⟨le_rfl, fun _ _ h ↦ h⟩
  obtain ⟨-, -, hm0, hloc⟩ := hm
  obtain ⟨n, hn, hnm⟩ := hloc y hy (specializes_refl y)
  obtain ⟨a', ha', hKy⟩ := hK.2.2 y hy
  obtain ⟨-, -, hdom, hdvr⟩ := hR
  have h1 : a = a' := tor_lp_formOrder_unique hω ha ha'
  have h2 : b = n := tor_lp_order_unique hb hn 1 (by rw [Units.val_one, OneMemClass.coe_one, one_mul])
  have hadd : (K + Δ) y = K y + Δ y := rfl
  have hm1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  rw [h1, h2, hnm, hadd, mul_div_cancel_left₀ _ hm1, hKy] at hab
  linarith

end LogPairs

/-! ### Fano type, rational connectedness, simple connectedness and Euler characteristics -/

section Positivity

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))

/-- Paper: Complete Proposition B.5.1.1, p. 613. The variety `X` is of Fano type: there is an
effective rational boundary `Δ` with `(X, Δ)` klt and `-(K_X + Δ)` ample. -/
@[expose] def IsFanoType : Prop :=
  ∃ _ : IsProperVariety k p, ∃ Δ : AlgebraicCycle X ℚ,
    0 ≤ Δ ∧ IsKltPair p Δ ∧ IsAntiLogCanonicalAmple p Δ

/-- Paper: Complete Example B.5.2.2, p. 614. The Fano condition: the anticanonical divisor `-K_X`
of the proper variety `X` is ample. -/
@[expose] def IsFanoVariety : Prop :=
  ∃ _ : IsProperVariety k p, IsAntiLogCanonicalAmple p 0

/-- Paper: Complete §B.5.1, p. 613. The structure morphism of the projective line over `k`. -/
@[expose] def projectiveLineMap (k : Type u) [Field k] :
    ProjectiveSpace 1 (Spec (CommRingCat.of k)) ⟶ Spec (CommRingCat.of k) :=
  pullback.fst _ _

/-- Paper: Complete §B.5.1, p. 613. For a family `w : M × ℙ¹ ⟶ X` of rational curves, the map
`M × ℙ¹ × ℙ¹ ⟶ X × X` sending `(m, s, t)` to `(w(m, s), w(m, t))`. -/
@[expose] def twoPointMap {M : Scheme.{u}} {m : M ⟶ Spec (CommRingCat.of k)}
    (w : pullback m (projectiveLineMap k) ⟶ X)
    (hw : w ≫ p = pullback.fst m (projectiveLineMap k) ≫ m) :
    pullback (pullback.fst m (projectiveLineMap k)) (pullback.fst m (projectiveLineMap k)) ⟶
      pullback p p :=
  pullback.lift (pullback.fst _ _ ≫ w) (pullback.snd _ _ ≫ w) (by
    rw [Category.assoc, Category.assoc, hw, pullback.condition_assoc])

/-- Paper: Complete Proposition B.5.1.1, p. 613. The proper variety `X` is rationally connected:
some family of rational curves parametrized by a variety joins a general pair of points. -/
@[expose] def IsRationallyConnected : Prop :=
  IsProperVariety k p ∧ ∃ (M : Scheme.{u}) (m : M ⟶ Spec (CommRingCat.of k))
    (w : pullback m (projectiveLineMap k) ⟶ X)
    (hw : w ≫ p = pullback.fst m (projectiveLineMap k) ≫ m),
    IsVariety k m ∧ IsDominant (twoPointMap p w hw)

/-- Paper: Complete Proposition B.5.1.1, p. 613. The scheme `X` is connected with trivial étale
fundamental group at every geometric point. -/
@[expose] def IsEtaleSimplyConnected (X : Scheme.{u}) : Prop :=
  ∃ _ : ConnectedSpace X, ∀ x : GeometricPoint X, Subsingleton (EtaleFundamentalGroup X x)

/-- Paper: Complete §B.5.1, p. 613. The alternating sum `χ(X, E)` of the dimensions of the
cohomology groups of a sheaf of modules on a `k`-scheme.

API domain: this is a total function (`finrank` and `∑ᶠ` totalize). It is meaningful only for
coherent sheaves on proper `k`-schemes, where it agrees with `eulerCharacteristic`
(`sheafEuler_eq_eulerCharacteristic`). On `𝔸¹` the infinite-dimensional `H⁰(𝒪)` contributes zero.
All geometric uses below have `X` proper over `k`. -/
@[expose] def sheafEuler (E : X.Modules) : ℤ :=
  ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k p E n) : ℤ)

/-- Paper: Complete §B.5.1, p. 613. The Euler characteristic `χ(X, 𝒪_X)`. -/
@[expose] def structureSheafEuler : ℤ :=
  sheafEuler p (SheafOfModules.unit X.ringCatSheaf)

/-- Paper: Complete §B.5.1, p. 613. For a coherent sheaf on a proper scheme `sheafEuler` is the
Euler characteristic of Stacks Tag 0BEJ. -/
theorem sheafEuler_eq_eulerCharacteristic [IsProper p] (E : X.Modules) [E.IsCoherent] :
    sheafEuler p E = eulerCharacteristic k p E := by
  rfl

/-- Paper: Complete §B.5.1, equation (B.5.1.1), p. 613. The degree `χ(C, L) - χ(C, 𝒪_C)` of a line bundle `L` on a
proper curve `C` (Stacks Tag 0AYR).

API domain: meaningful only for an invertible sheaf `L` on a proper curve `C` over `k`, as in the
hypotheses of `lineDegree_psi`; elsewhere the totalized `sheafEuler` makes it a junk value. -/
@[expose] def lineDegree (L : X.Modules) : ℤ :=
  sheafEuler p L - structureSheafEuler p

/-- Paper: Complete Proposition B.5.1.1, p. 613. The Hodge numbers are diagonal:
`H^b(X, Ω^a) = 0` whenever `a ≠ b`. -/
@[expose] def HasDiagonalHodge : Prop :=
  ∀ a b : ℕ, a ≠ b →
    Subsingleton (cohomologyOverField k p (p.relativeDifferentialForms (a : ℤ)) b)

/-- Paper: Complete Proposition B.5.1.1, proof, p. 613. A proper log Fano klt pair has a
rationally connected underlying variety.

Proof reference: Q. Zhang, Rational connectedness of log `ℚ`-Fano varieties, Theorem 1 ([Zha]).
This is a local proof obligation, not a tracked literature theorem: the source was not verified
page by page, and the passage from `ℂ` to every algebraically closed field of characteristic zero
and to the dominant two-point family of `IsRationallyConnected` is part of what remains to prove.

Deviation: stated over an algebraically closed field of characteristic zero, where the manuscript
applies it, in place of the complex numbers. -/
theorem IsFanoType.isRationallyConnected [IsAlgClosed k] [CharZero k] (h : IsFanoType p) :
    IsRationallyConnected p := by
  sorry

/-- Paper: Complete Proposition B.5.1.1, proof, p. 613. A proper log Fano klt pair has trivial
geometric étale fundamental group.

Proof reference: Q. Zhang, Rational connectedness of log `ℚ`-Fano varieties, Corollary 1 ([Zha]).
This is a local proof obligation, not a tracked literature theorem: the comparison between the
topological fundamental group of the source and the automorphism group of the finite étale fibre
functor at every geometric point, and the field extension, remain to be proved.

Deviation: stated over an algebraically closed field of characteristic zero, where the manuscript
applies it, in place of the complex numbers. -/
theorem IsFanoType.isEtaleSimplyConnected [IsAlgClosed k] [CharZero k] (h : IsFanoType p) :
    IsEtaleSimplyConnected X := by
  sorry

end Positivity

/-! ### Toric varieties -/

section ToricVarieties

open MonoidalCategory CartesianMonoidalCategory MonObj

/-- Paper: Complete §B.5.2, p. 613. The split torus `Spec k[ℤ^d]` over `k`. -/
@[expose] def splitTorus (k : Type u) [Field k] (d : ℕ) : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (AddMonoidAlgebra k (Fin d → ℤ)))).asOver (Spec (CommRingCat.of k))

instance instGrpObjSplitTorusAppendixB (k : Type u) [Field k] (d : ℕ) :
    GrpObj (splitTorus k d) :=
  inferInstanceAs (GrpObj ((Spec (CommRingCat.of (AddMonoidAlgebra k (Fin d → ℤ)))).asOver
    (Spec (CommRingCat.of k))))

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))

/-- Paper: Complete §B.5.2, p. 613. An action of a split torus on `X` together with an equivariant
open embedding of the torus. -/
structure ToricStructure where
  /-- The rank of the torus. -/
  rank : ℕ
  /-- The action `T × X ⟶ X` over `k`. -/
  act : splitTorus k rank ⊗ Over.mk p ⟶ Over.mk p
  /-- The unit acts trivially. -/
  one_act : (η[splitTorus k rank] ▷ Over.mk p) ≫ act = (λ_ (Over.mk p)).hom
  /-- The action is associative. -/
  mul_act : (μ[splitTorus k rank] ▷ Over.mk p) ≫ act =
    (α_ (splitTorus k rank) (splitTorus k rank) (Over.mk p)).hom ≫
      (splitTorus k rank ◁ act) ≫ act
  /-- The embedding of the torus. -/
  embed : splitTorus k rank ⟶ Over.mk p
  /-- The torus is open in `X`. -/
  isOpenImmersion_embed : IsOpenImmersion embed.left
  /-- The action extends multiplication on the torus. -/
  equivariant : μ[splitTorus k rank] ≫ embed = (splitTorus k rank ◁ embed) ≫ act

/-- Paper: Complete Theorem B.5.2.1, p. 614. A toric variety: a normal variety containing a split
torus as an open subscheme, which is dense since the variety is irreducible, with an action of the
torus extending its multiplication. -/
@[expose] def IsToric : Prop :=
  IsVariety k p ∧ IsNormal X ∧ Nonempty (ToricStructure p)

variable {p} in
/-- Paper: Complete Theorem B.5.2.1, p. 614. The torus-invariant prime divisors, as the closures
of the codimension-one points outside the open torus. -/
@[expose] def ToricStructure.invariantDivisors (T : ToricStructure p) : Set (Set X) :=
  {D | ∃ x : X, Order.coheight x = 1 ∧ x ∉ Set.range T.embed.left ∧ D = closure {x}}

/-- Paper: Complete Theorem B.5.2.1, proof, p. 614. A smooth complete toric variety has
`χ(𝒪) = 1`.

Proof reference: Cox–Little–Schenck, Toric Varieties, Theorem 9.2.3 ([CLS]). This is a local proof
obligation, not a tracked literature theorem: the source gives vanishing of higher cohomology of
`𝒪` and `H⁰ = k` over a field in its own range, and the formula `χ = 1` over every field `k`
(including `𝔽₂`) is derived from these. -/
theorem IsToric.structureSheafEuler_eq_one (hsmooth : Smooth p) (hproper : IsProper p)
    (h : IsToric p) : structureSheafEuler p = 1 := by
  sorry

end ToricVarieties

/-! ### Frobenius liftability and the conjecture of Achinger, Witaszek and Zdanowicz -/

section FrobeniusLifting

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]

/-- Paper: Complete §B.5.2, p. 613. The Witt vectors of length two over a perfect field `k` of
characteristic `p`, as `W(k) / p²`. -/
@[expose] def WittTwo [CharP k p] [PerfectRing k p] : Type u :=
  WittVector p k ⧸ Ideal.span {(p : WittVector p k) ^ 2}

variable [CharP k p] [PerfectRing k p]

instance instCommRingWittTwoAppendixB : CommRing (WittTwo p k) :=
  inferInstanceAs (CommRing (WittVector p k ⧸ Ideal.span {(p : WittVector p k) ^ 2}))

/-- Paper: Complete §B.5.2, p. 613. The residue map `W₂(k) → k`. -/
@[expose] def wittTwoResidue : WittTwo p k →+* k :=
  Ideal.Quotient.lift _ (WittVector.constantCoeff (p := p) (R := k)) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow two_ne_zero, zero_mul])

/-- Paper: Complete §B.5.2, p. 613. The Witt Frobenius on `W₂(k)`. -/
@[expose] def wittTwoFrobenius : WittTwo p k →+* WittTwo p k :=
  Ideal.quotientMap _ (WittVector.frobenius (p := p) (R := k)) (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, map_natCast]
    exact Ideal.mem_span_singleton_self _)

/-- Paper: Complete §B.5.2, p. 613. The residue map sends the class of a Witt vector to its zeroth
coefficient. -/
theorem wittTwoResidue_mk (x : WittVector p k) :
    wittTwoResidue p k (Ideal.Quotient.mk _ x) = x.coeff 0 := by
  rfl

/-- Paper: Complete §B.5.2, p. 613. The Frobenius of `W₂(k)` is induced by that of `W(k)`. -/
theorem wittTwoFrobenius_mk (x : WittVector p k) :
    wittTwoFrobenius p k (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (WittVector.frobenius x) := by
  rfl

variable {k}

/-- Paper: Complete §B.5.2, p. 613. Frobenius liftability: `X` has a flat lift to `W₂(k)` with an
endomorphism over the Witt Frobenius which restricts to the absolute Frobenius of `X`. -/
@[expose] def IsFrobeniusLiftable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of (WittTwo p k))) (i : X ⟶ X')
    (Φ' : X' ⟶ X') (Φ : X ⟶ X),
    Flat f' ∧ IsPullback i f f' (Spec.map (CommRingCat.ofHom (wittTwoResidue p k))) ∧
    IsPowerFrobenius p Φ ∧
    Φ' ≫ f' = f' ≫ Spec.map (CommRingCat.ofHom (wittTwoFrobenius p k)) ∧ i ≫ Φ' = Φ ≫ i

end FrobeniusLifting

/-- Paper: Complete §B.5.2, p. 613. In dimension at most `n`, a Frobenius liftable, étale simply
connected, smooth projective variety over an algebraically closed field of characteristic `p` is
toric, for every prime `p`.

Deviation: [AWZ1, Conjecture 1] predicts in general a finite étale Galois cover whose Albanese
morphism is a toric fibration. This records its consequence for simply connected varieties, which
p. 613 singles out as the part used. A theorem assuming only the consequence implies the printed
one. -/
@[expose] def AWZInDimension (n : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
    Smooth f → IsProjective f → topologicalKrullDim X ≤ n →
    IsFrobeniusLiftable p f → IsEtaleSimplyConnected X → IsToric f

/-- Paper: Complete Theorem B.5.2.1, p. 614. The consequence of the conjecture of Achinger,
Witaszek and Zdanowicz used in the theorem, in every dimension. See the `Deviation:` note on
`AWZInDimension`. -/
@[expose] def AWZSimplyConnected : Prop := ∀ n : ℕ, AWZInDimension.{u} n

/-- Paper: Complete Theorem B.5.2.1, proof, p. 614. The curve and surface cases of the Frobenius
lifting conjecture, for simply connected varieties.

Proof reference: Achinger–Witaszek–Zdanowicz, Global Frobenius liftability II, Theorem 1(1) and
Theorem 6.9 ([AWZ2]). This is a local proof obligation, not a tracked literature theorem:
`AWZInDimension 2` also covers points and curves, and packages the simply connected consequence
with the local Witt and torus predicates, so the low-dimensional deductions are part of the proof. -/
theorem awzInDimension_two : AWZInDimension.{u} 2 := by
  sorry

/-- Paper: Complete §B.5.2, p. 613. The hypotheses of `AWZInDimension` hold jointly for a variety
of positive dimension in every characteristic, the projective line. -/
theorem awz_hypotheses_projectiveLine (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]
    [IsAlgClosed k] [CharP k p] :
    Smooth (projectiveLineMap k) ∧ IsProjective (projectiveLineMap k) ∧
      topologicalKrullDim (ProjectiveSpace 1 (Spec (CommRingCat.of k))) = 1 ∧
      IsFrobeniusLiftable p (projectiveLineMap k) ∧
      IsEtaleSimplyConnected (ProjectiveSpace 1 (Spec (CommRingCat.of k))) := by
  sorry

/-- Paper: Complete Proposition B.5.1.1 and Theorem B.5.2.1, pp. 613–614. The projective line
satisfies every positivity condition of this section. -/
theorem projectiveLine_positivity (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    IsFanoType (projectiveLineMap k) ∧ IsFanoVariety (projectiveLineMap k) ∧
      IsRationallyConnected (projectiveLineMap k) ∧ IsToric (projectiveLineMap k) ∧
      structureSheafEuler (projectiveLineMap k) = 1 ∧ HasDiagonalHodge (projectiveLineMap k) := by
  sorry

/-- Paper: Complete §B.5.1, p. 613. Joint non-vacuity witness for the log-pair predicates: on `ℙ¹`
over `ℂ` with boundary `Δ = [0] / 2` at a closed point `y`, the pair is klt (the discrepancy of the
divisor `y` is `-1/2`), the anti-log-canonical divisor is ample, the point is smooth, proper and
toric, and there is a geometric divisor ring centred at `y` on which a rational function has order
`-1`. -/
theorem boundaryJoint :
    let f := projectiveLineMap ℂ
    let P := ProjectiveSpace 1 (Spec (CommRingCat.of ℂ))
    ∃ (_ : IsIntegral P) (Δ : AlgebraicCycle P ℚ) (y : P),
      LocallyOfFiniteType f ∧ Smooth f ∧ IsProper f ∧ IsToric f ∧
      Order.coheight y = 1 ∧ Δ y = 1/2 ∧ 0 ≤ Δ ∧
      IsKltPair f Δ ∧ IsAntiLogCanonicalAmple f Δ ∧
      ∃ R : Subalgebra ℂ (FunctionFieldOver f),
        IsGeometricDivisorRing R ∧ IsCenteredOn R (localSubalgebra f y) ∧
        ∃ g : FunctionFieldOver f, HasOrderAt R g (-1) := by
  sorry

/-! ### Integral Betti cohomology generated by divisor classes -/

section Betti

open AlgebraicTopology Masullo.ADI.Scholze Opposite
open scoped Simplicial

/-- Paper: Complete Theorem B.5.2.1, p. 614. The integral singular chain complex. -/
@[expose] def singularChainsInt (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj X

/-- Paper: Complete Theorem B.5.2.1, p. 614. The chain of one singular simplex. -/
@[expose] def simplexChain (X : TopCat.{0}) (n : ℕ) (σ : (TopCat.toSSet.obj X).obj (op ⦋n⦌)) :
    (singularChainsInt X).X n :=
  (Sigma.ι (fun _ : (TopCat.toSSet.obj X).obj (op ⦋n⦌) ↦ ModuleCat.of ℤ ℤ) σ).hom (1 : ℤ)

/-- Paper: Complete Theorem B.5.2.1, p. 614. The cochain `φ` is a cocycle with class `a`. -/
@[expose] def RepresentsClass {X : TopCat.{0}} {n : ℕ} (φ : (singularChainsInt X).X n →ₗ[ℤ] ℤ)
    (a : singularCohomologyInt X n) : Prop :=
  ∃ z : (singularCochainComplexInt X).cycles n,
    ((singularCochainComplexInt X).iCycles n).hom z = φ ∧
      ((singularCochainComplexInt X).homologyπ n).hom z = a

/-- Paper: Complete Theorem B.5.2.1, p. 614. The class `c` is the cup product of `a` and `b`,
computed on cocycles by the front and back faces of each simplex. -/
@[expose] def IsCupProduct {X : TopCat.{0}} {m n : ℕ} (a : singularCohomologyInt X m)
    (b : singularCohomologyInt X n) (c : singularCohomologyInt X (m + n)) : Prop :=
  let front : ⦋m⦌ ⟶ ⦋m + n⦌ :=
    SimplexCategory.mkHom ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ h⟩
  let back : ⦋n⦌ ⟶ ⦋m + n⦌ :=
    SimplexCategory.mkHom ⟨fun i ↦ ⟨m + i.val, by omega⟩, fun _ _ h ↦ Nat.add_le_add_left h m⟩
  ∃ φ ψ χ, RepresentsClass φ a ∧ RepresentsClass ψ b ∧ RepresentsClass χ c ∧
    ∀ σ : (TopCat.toSSet.obj X).obj (op ⦋m + n⦌),
      χ (simplexChain X (m + n) σ) =
        φ (simplexChain X m ((TopCat.toSSet.obj X).map front.op σ)) *
          ψ (simplexChain X n ((TopCat.toSSet.obj X).map back.op σ))

section CupHelpers

private def tor_cp_fr {m n k : ℕ} (h : m + n = k) : ⦋m⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.mkHom ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ h⟩

private def tor_cp_bk {m n k : ℕ} (h : m + n = k) : ⦋n⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.mkHom ⟨fun i ↦ ⟨m + i.val, by omega⟩, fun _ _ h ↦ Nat.add_le_add_left h m⟩

private theorem tor_cp_hom_ext {a b : ℕ} {f g : ⦋a⦌ ⟶ ⦋b⦌}
    (h : ∀ i : Fin (a + 1), (f i).val = (g i).val) : f = g := by
  apply SimplexCategory.Hom.ext
  ext i
  exact h i

private theorem tor_cp_fr_val {m n k : ℕ} (h : m + n = k) (i : Fin (m + 1)) :
    ((tor_cp_fr h) i).val = i.val := rfl

private theorem tor_cp_bk_val {m n k : ℕ} (h : m + n = k) (i : Fin (n + 1)) :
    ((tor_cp_bk h) i).val = m + i.val := rfl

private theorem tor_cp_δ_val {k : ℕ} (i : Fin (k + 2)) (j : Fin (k + 1)) :
    ((SimplexCategory.δ i) j).val = if j.val < i.val then j.val else j.val + 1 := by
  change (Fin.succAbove i j).val = _
  rw [Fin.succAbove]
  simp only [Fin.lt_def, Fin.val_castSucc]
  split <;> rfl

private theorem tor_cp_comp_val {a b c : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌)
    (i : Fin (a + 1)) : ((f ≫ g) i).val = (g (f i)).val := rfl

private theorem tor_cp_fr_δ_le {m n k : ℕ} (h : m + n = k) (h' : m + 1 + n = k + 1)
    (i : Fin (m + 2)) (i' : Fin (k + 2)) (hi : i.val = i'.val) :
    tor_cp_fr h ≫ SimplexCategory.δ i' = SimplexCategory.δ i ≫ tor_cp_fr h' := by
  refine tor_cp_hom_ext fun j ↦ ?_
  rw [tor_cp_comp_val, tor_cp_comp_val, tor_cp_δ_val, tor_cp_fr_val, tor_cp_fr_val,
    tor_cp_δ_val, hi]

private theorem tor_cp_bk_δ_le {m n k : ℕ} (h : m + n = k) (h' : m + 1 + n = k + 1)
    (i' : Fin (k + 2)) (hi : i'.val ≤ m) :
    tor_cp_bk h ≫ SimplexCategory.δ i' = tor_cp_bk h' := by
  refine tor_cp_hom_ext fun j ↦ ?_
  rw [tor_cp_comp_val, tor_cp_δ_val, tor_cp_bk_val, tor_cp_bk_val, ite_eq_right (by omega)]
  omega

private theorem tor_cp_fr_δ_gt {m n k : ℕ} (h : m + n = k) (h' : m + (n + 1) = k + 1)
    (i' : Fin (k + 2)) (hi : m < i'.val) :
    tor_cp_fr h ≫ SimplexCategory.δ i' = tor_cp_fr h' := by
  refine tor_cp_hom_ext fun j ↦ ?_
  rw [tor_cp_comp_val, tor_cp_δ_val, tor_cp_fr_val, tor_cp_fr_val, ite_eq_left (by omega)]

private theorem tor_cp_bk_δ_gt {m n k : ℕ} (h : m + n = k) (h' : m + (n + 1) = k + 1)
    (i : Fin (n + 2)) (i' : Fin (k + 2)) (hi : i'.val = m + i.val) :
    tor_cp_bk h ≫ SimplexCategory.δ i' = SimplexCategory.δ i ≫ tor_cp_bk h' := by
  refine tor_cp_hom_ext fun j ↦ ?_
  rw [tor_cp_comp_val, tor_cp_comp_val, tor_cp_δ_val, tor_cp_bk_val, tor_cp_bk_val,
    tor_cp_δ_val, hi]
  split <;> split <;> omega

private theorem tor_cp_last_fr {m n k : ℕ} (h' : m + 1 + n = k) (h'' : m + (n + 1) = k) :
    SimplexCategory.δ (Fin.last (m + 1)) ≫ tor_cp_fr h' = tor_cp_fr h'' := by
  refine tor_cp_hom_ext fun j ↦ ?_
  rw [tor_cp_comp_val, tor_cp_fr_val, tor_cp_fr_val, tor_cp_δ_val, Fin.val_last,
    ite_eq_left (by omega)]

private theorem tor_cp_zero_bk {m n k : ℕ} (h' : m + 1 + n = k) (h'' : m + (n + 1) = k) :
    SimplexCategory.δ (0 : Fin (n + 2)) ≫ tor_cp_bk h'' = tor_cp_bk h' := by
  refine tor_cp_hom_ext fun j ↦ ?_
  rw [tor_cp_comp_val, tor_cp_bk_val, tor_cp_bk_val, tor_cp_δ_val,
    ite_eq_right (by rw [Fin.val_zero]; omega)]
  omega

variable {X : TopCat.{0}}

/-- The simplex `σ` restricted along a map of the simplex category. -/
private def tor_cp_res {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (σ : (TopCat.toSSet.obj X).obj (op ⦋b⦌)) :
    (TopCat.toSSet.obj X).obj (op ⦋a⦌) := (TopCat.toSSet.obj X).map f.op σ

private theorem tor_cp_res_res {a b c : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌)
    (σ : (TopCat.toSSet.obj X).obj (op ⦋c⦌)) :
    tor_cp_res f (tor_cp_res g σ) = tor_cp_res (f ≫ g) σ := by
  unfold tor_cp_res
  rw [op_comp, Functor.map_comp]
  rfl

private theorem tor_cp_ext {n : ℕ} {φ ψ : (singularChainsInt X).X n →ₗ[ℤ] ℤ}
    (h : ∀ σ, φ (simplexChain X n σ) = ψ (simplexChain X n σ)) : φ = ψ := by
  have : ModuleCat.ofHom φ = ModuleCat.ofHom ψ := by
    refine SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) (R := ModuleCat.of ℤ ℤ)
      fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact h σ
  exact congrArg ModuleCat.Hom.hom this

private theorem tor_cp_exists {n : ℕ} (g : (TopCat.toSSet.obj X).obj (op ⦋n⦌) → ℤ) :
    ∃ φ : (singularChainsInt X).X n →ₗ[ℤ] ℤ, ∀ σ, φ (simplexChain X n σ) = g σ := by
  let f : (∐ fun _ : (TopCat.toSSet.obj X).obj (op ⦋n⦌) ↦ ModuleCat.of ℤ ℤ) ⟶
      ModuleCat.of ℤ ℤ := Sigma.desc fun σ ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ (g σ))
  refine ⟨f.hom, fun σ ↦ ?_⟩
  have h : Sigma.ι (fun _ : (TopCat.toSSet.obj X).obj (op ⦋n⦌) ↦ ModuleCat.of ℤ ℤ) σ ≫ f =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ (g σ)) := Sigma.ι_comp_desc _ _
  have h1 := congrArg (fun u ↦ u.hom (1 : ℤ)) h
  exact h1.trans ((LinearMap.toSpanSingleton_apply ℤ ℤ (g σ) 1).trans (one_smul _ _))

private theorem tor_cp_d {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (op ⦋n + 1⦌)) :
    ((singularChainsInt X).d (n + 1) n).hom (simplexChain X (n + 1) σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        simplexChain X n (tor_cp_res (SimplexCategory.δ i) σ) := by
  have h := congrArg (fun u ↦ u.hom (1 : ℤ))
    (SSet.ιChainComplex_d (TopCat.toSSet.obj X) (ModuleCat.of ℤ ℤ) σ)
  refine Eq.trans h ?_
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply]
  rfl

/-- The coboundary of a cochain. -/
private def tor_cp_cob {n : ℕ} (φ : (singularChainsInt X).X n →ₗ[ℤ] ℤ) :
    (singularChainsInt X).X (n + 1) →ₗ[ℤ] ℤ := φ.comp ((singularChainsInt X).d (n + 1) n).hom

private theorem tor_cp_cob_apply {n : ℕ} (φ : (singularChainsInt X).X n →ₗ[ℤ] ℤ)
    (σ : (TopCat.toSSet.obj X).obj (op ⦋n + 1⦌)) :
    tor_cp_cob φ (simplexChain X (n + 1) σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val *
        φ (simplexChain X n (tor_cp_res (SimplexCategory.δ i) σ)) := by
  refine (congrArg φ (tor_cp_d σ)).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_zsmul φ _ _

/-- The Alexander–Whitney product of cochains. -/
private def tor_cp_cup {m n k : ℕ} (h : m + n = k) (φ : (singularChainsInt X).X m →ₗ[ℤ] ℤ)
    (ψ : (singularChainsInt X).X n →ₗ[ℤ] ℤ) : (singularChainsInt X).X k →ₗ[ℤ] ℤ :=
  (tor_cp_exists fun σ ↦ φ (simplexChain X m (tor_cp_res (tor_cp_fr h) σ)) *
    ψ (simplexChain X n (tor_cp_res (tor_cp_bk h) σ))).choose

private theorem tor_cp_cup_apply {m n k : ℕ} (h : m + n = k)
    (φ : (singularChainsInt X).X m →ₗ[ℤ] ℤ) (ψ : (singularChainsInt X).X n →ₗ[ℤ] ℤ)
    (σ : (TopCat.toSSet.obj X).obj (op ⦋k⦌)) :
    tor_cp_cup h φ ψ (simplexChain X k σ) =
      φ (simplexChain X m (tor_cp_res (tor_cp_fr h) σ)) *
        ψ (simplexChain X n (tor_cp_res (tor_cp_bk h) σ)) :=
  (tor_cp_exists fun σ ↦ φ (simplexChain X m (tor_cp_res (tor_cp_fr h) σ)) *
    ψ (simplexChain X n (tor_cp_res (tor_cp_bk h) σ))).choose_spec σ

private theorem tor_cp_leibniz {m n k : ℕ} (h : m + n = k) (h' : m + 1 + n = k + 1)
    (h'' : m + (n + 1) = k + 1) (φ : (singularChainsInt X).X m →ₗ[ℤ] ℤ)
    (ψ : (singularChainsInt X).X n →ₗ[ℤ] ℤ) :
    tor_cp_cob (tor_cp_cup h φ ψ) =
      tor_cp_cup h' (tor_cp_cob φ) ψ + (-1 : ℤ) ^ m • tor_cp_cup h'' φ (tor_cp_cob ψ) := by
  refine tor_cp_ext fun σ ↦ ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, tor_cp_cob_apply, tor_cp_cup_apply,
    tor_cp_cup_apply, tor_cp_cob_apply, tor_cp_cob_apply]
  simp only [tor_cp_cup_apply, tor_cp_res_res]
  let e : Fin (m + 1 + (n + 1)) ≃ Fin (k + 2) := finCongr (by omega)
  rw [← e.sum_comp, Fin.sum_univ_add, Fin.sum_univ_castSucc (n := m + 1),
    Fin.sum_univ_succ (n := n + 1)]
  have h1 (i : Fin (m + 1)) : (e (Fin.castAdd (n + 1) i)).val = i.val := rfl
  have h2 (i : Fin (n + 1)) : (e (Fin.natAdd (m + 1) i)).val = m + 1 + i.val := rfl
  have e1 (i : Fin (m + 1)) := tor_cp_fr_δ_le h h' i.castSucc (e (Fin.castAdd (n + 1) i)) rfl
  have e2 (i : Fin (m + 1)) := tor_cp_bk_δ_le h h' (e (Fin.castAdd (n + 1) i))
    (by rw [h1]; omega)
  have e3 (i : Fin (n + 1)) := tor_cp_fr_δ_gt h h'' (e (Fin.natAdd (m + 1) i))
    (by rw [h2]; omega)
  have e4 (i : Fin (n + 1)) := tor_cp_bk_δ_gt h h'' i.succ (e (Fin.natAdd (m + 1) i))
    (by rw [h2, Fin.val_succ]; omega)
  simp only [e1, e2, e3, e4, h1, h2, tor_cp_last_fr h' h'', tor_cp_zero_bk h' h'',
    Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, smul_eq_mul, add_mul, mul_add,
    Finset.sum_mul, Finset.mul_sum, pow_zero, one_mul, pow_add, pow_one]
  have c1 : ∀ a b c : ℤ, a + b = (a + (-1) ^ m * -1 * c) + ((-1) ^ m * c + b) := by
    intro a b c; ring
  rw [mul_assoc ((-1 : ℤ) ^ m * -1)]
  refine Eq.trans ?_ (c1 _ _ _)
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem tor_cp_cup_zero_left {m n k : ℕ} (h : m + n = k)
    (ψ : (singularChainsInt X).X n →ₗ[ℤ] ℤ) :
    tor_cp_cup (X := X) h (0 : (singularChainsInt X).X m →ₗ[ℤ] ℤ) ψ = 0 := by
  refine tor_cp_ext fun σ ↦ ?_
  rw [tor_cp_cup_apply, LinearMap.zero_apply, LinearMap.zero_apply, zero_mul]

private theorem tor_cp_cup_zero_right {m n k : ℕ} (h : m + n = k)
    (φ : (singularChainsInt X).X m →ₗ[ℤ] ℤ) :
    tor_cp_cup (X := X) h φ (0 : (singularChainsInt X).X n →ₗ[ℤ] ℤ) = 0 := by
  refine tor_cp_ext fun σ ↦ ?_
  rw [tor_cp_cup_apply, LinearMap.zero_apply, LinearMap.zero_apply, mul_zero]

private theorem tor_cp_cup_sub {m n k : ℕ} (h : m + n = k)
    (φ φ' : (singularChainsInt X).X m →ₗ[ℤ] ℤ) (ψ ψ' : (singularChainsInt X).X n →ₗ[ℤ] ℤ) :
    tor_cp_cup h φ ψ - tor_cp_cup h φ' ψ' =
      tor_cp_cup h (φ - φ') ψ + tor_cp_cup h φ' (ψ - ψ') := by
  refine tor_cp_ext fun σ ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, tor_cp_cup_apply]
  ring

/-- A cochain is a coboundary; in degree zero this means that it vanishes. -/
private def tor_cp_IsCob {n : ℕ} (φ : (singularChainsInt X).X n →ₗ[ℤ] ℤ) : Prop :=
  match n, φ with
  | 0, φ => φ = 0
  | _ + 1, φ => ∃ η, φ = tor_cp_cob η

private theorem tor_cp_d_apply {n : ℕ} (φ : (singularChainsInt X).X n →ₗ[ℤ] ℤ) :
    ((singularCochainComplexInt X).d n (n + 1)).hom φ = tor_cp_cob φ := by
  dsimp only [singularCochainComplexInt, CochainComplex.of]
  rw [CochainComplex.of_d]
  rfl

private theorem tor_cp_cocycle {n : ℕ} {φ : (singularChainsInt X).X n →ₗ[ℤ] ℤ}
    {a : singularCohomologyInt X n} (h : RepresentsClass φ a) : tor_cp_cob φ = 0 := by
  obtain ⟨z, hz, -⟩ := h
  rw [← tor_cp_d_apply, ← hz]
  exact congrArg (fun u ↦ u.hom z) ((singularCochainComplexInt X).iCycles_d n (n + 1))

private theorem tor_cp_represents {n : ℕ} {φ : (singularChainsInt X).X n →ₗ[ℤ] ℤ}
    (h : tor_cp_cob φ = 0) : ∃ a : singularCohomologyInt X n, RepresentsClass φ a := by
  let K := singularCochainComplexInt X
  let f : ModuleCat.of ℤ ℤ ⟶ K.X n := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ φ)
  have hf : f ≫ K.d n (n + 1) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    refine (congrArg (K.d n (n + 1)).hom (one_smul ℤ φ)).trans ?_
    exact (tor_cp_d_apply φ).trans h
  let z := (K.liftCycles f (n + 1) (CochainComplex.next ℕ n) hf).hom (1 : ℤ)
  refine ⟨(K.homologyπ n).hom z, z, ?_, rfl⟩
  exact (congrArg (fun u ↦ u.hom (1 : ℤ))
    (K.liftCycles_i f (n + 1) (CochainComplex.next ℕ n) hf)).trans (one_smul ℤ φ)

private theorem tor_cp_exists_rep {n : ℕ} (a : singularCohomologyInt X n) :
    ∃ φ : (singularChainsInt X).X n →ₗ[ℤ] ℤ, RepresentsClass φ a := by
  have hs : Function.Surjective ((singularCochainComplexInt X).homologyπ n).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨z, hz⟩ := hs a
  exact ⟨_, z, rfl, hz⟩

private theorem tor_cp_sub {n : ℕ} {φ ψ : (singularChainsInt X).X n →ₗ[ℤ] ℤ}
    {a b : singularCohomologyInt X n} (h : RepresentsClass φ a) (h' : RepresentsClass ψ b) :
    RepresentsClass (φ - ψ) (a - b) := by
  obtain ⟨z, rfl, rfl⟩ := h
  obtain ⟨w, rfl, rfl⟩ := h'
  exact ⟨z - w, map_sub _ z w, map_sub _ z w⟩

private theorem tor_cp_unique {n : ℕ} {φ : (singularChainsInt X).X n →ₗ[ℤ] ℤ}
    {a b : singularCohomologyInt X n} (h : RepresentsClass φ a) (h' : RepresentsClass φ b) :
    a = b := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨w, hw, rfl⟩ := h'
  have hi : Function.Injective ((singularCochainComplexInt X).iCycles n).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [hi (hz.trans hw.symm)]

private theorem tor_cp_toCycles (j n : ℕ)
    (y : (singularCochainComplexInt X).X j) :
    RepresentsClass (X := X) (n := n) (((singularCochainComplexInt X).d j n).hom y) 0 := by
  let K := singularCochainComplexInt X
  refine ⟨(K.toCycles j n).hom y, congrArg (fun u ↦ u.hom y) (K.toCycles_i j n), ?_⟩
  exact congrArg (fun u ↦ u.hom y) (K.toCycles_comp_homologyπ j n)

private theorem tor_cp_exact {j n : ℕ} (hj : (ComplexShape.up ℕ).prev n = j)
    {φ : (singularChainsInt X).X n →ₗ[ℤ] ℤ} (h : RepresentsClass φ 0) :
    ∃ y : (singularCochainComplexInt X).X j, ((singularCochainComplexInt X).d j n).hom y = φ := by
  let K := singularCochainComplexInt X
  obtain ⟨z, rfl, hz⟩ := h
  have he := (ShortComplex.mk (K.toCycles j n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ j n)).exact_of_g_is_cokernel (K.homologyIsCokernel j n hj)
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp he z hz
  refine ⟨y, ?_⟩
  rw [← hy]
  exact (congrArg (fun u ↦ u.hom y) (K.toCycles_i j n)).symm

private theorem tor_cp_zero_iff {n : ℕ} {φ : (singularChainsInt X).X n →ₗ[ℤ] ℤ} :
    RepresentsClass φ 0 ↔ tor_cp_IsCob φ := by
  cases n with
  | zero =>
    have hd : (singularCochainComplexInt X).d 0 0 = 0 :=
      (singularCochainComplexInt X).shape 0 0 (by simp)
    constructor
    · intro h
      obtain ⟨y, hy⟩ := tor_cp_exact CochainComplex.prev_nat_zero h
      rw [hd] at hy
      exact hy.symm
    · intro h
      have := tor_cp_toCycles (X := X) 0 0 0
      rw [hd] at this
      rw [show φ = 0 from h]
      exact this
  | succ n =>
    constructor
    · intro h
      obtain ⟨y, hy⟩ := tor_cp_exact (CochainComplex.prev_nat_succ n) h
      exact ⟨y, hy.symm.trans (tor_cp_d_apply y)⟩
    · rintro ⟨η, rfl⟩
      rw [← tor_cp_d_apply]
      exact tor_cp_toCycles n (n + 1) η

private theorem tor_cp_isCob_smul {n : ℕ} (c : ℤ) {φ : (singularChainsInt X).X n →ₗ[ℤ] ℤ}
    (h : tor_cp_IsCob φ) : tor_cp_IsCob (c • φ) := by
  cases n with
  | zero => exact (congrArg (c • ·) h).trans (smul_zero c)
  | succ n =>
    obtain ⟨η, rfl⟩ := h
    exact ⟨c • η, (LinearMap.smul_comp _ _ _).symm⟩

private theorem tor_cp_isCob_add {n : ℕ} {φ ψ : (singularChainsInt X).X n →ₗ[ℤ] ℤ}
    (h : tor_cp_IsCob φ) (h' : tor_cp_IsCob ψ) : tor_cp_IsCob (φ + ψ) := by
  cases n with
  | zero => exact (congrArg₂ (· + ·) h h').trans (add_zero 0)
  | succ n =>
    obtain ⟨η, rfl⟩ := h
    obtain ⟨θ, rfl⟩ := h'
    exact ⟨η + θ, (LinearMap.add_comp _ _ _).symm⟩

private theorem tor_cp_cup_cob_left {m n k : ℕ} (h : m + n = k)
    {φ : (singularChainsInt X).X m →ₗ[ℤ] ℤ} {ψ : (singularChainsInt X).X n →ₗ[ℤ] ℤ}
    (hφ : tor_cp_IsCob φ) (hψ : tor_cp_cob ψ = 0) : tor_cp_IsCob (tor_cp_cup h φ ψ) := by
  cases m with
  | zero =>
    rw [show φ = 0 from hφ, tor_cp_cup_zero_left, ← tor_cp_zero_iff]
    exact ⟨0, map_zero _, map_zero _⟩
  | succ m =>
    obtain ⟨η, rfl⟩ := hφ
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨m + n, by omega⟩
    refine ⟨tor_cp_cup (show m + n = k by omega) η ψ, ?_⟩
    rw [tor_cp_leibniz _ h (by omega), hψ, tor_cp_cup_zero_right, smul_zero, add_zero]

private theorem tor_cp_cup_cob_right {m n k : ℕ} (h : m + n = k)
    {φ : (singularChainsInt X).X m →ₗ[ℤ] ℤ} {ψ : (singularChainsInt X).X n →ₗ[ℤ] ℤ}
    (hφ : tor_cp_cob φ = 0) (hψ : tor_cp_IsCob ψ) : tor_cp_IsCob (tor_cp_cup h φ ψ) := by
  cases n with
  | zero =>
    rw [show ψ = 0 from hψ, tor_cp_cup_zero_right, ← tor_cp_zero_iff]
    exact ⟨0, map_zero _, map_zero _⟩
  | succ n =>
    obtain ⟨η, rfl⟩ := hψ
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨m + n, by omega⟩
    have hL := tor_cp_leibniz (show m + n = k by omega) (by omega) h φ η
    rw [hφ, tor_cp_cup_zero_left, zero_add] at hL
    have hs : tor_cp_cup h φ (tor_cp_cob η) =
        (-1 : ℤ) ^ m • tor_cp_cob (tor_cp_cup (show m + n = k by omega) φ η) := by
      rw [hL, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    rw [hs]
    exact tor_cp_isCob_smul _ ⟨_, rfl⟩

end CupHelpers

/-- Paper: Complete Theorem B.5.2.1, p. 614. Check on `IsCupProduct`: two classes have exactly one
cup product. -/
theorem existsUnique_isCupProduct {X : TopCat.{0}} {m n : ℕ} (a : singularCohomologyInt X m)
    (b : singularCohomologyInt X n) : ∃! c, IsCupProduct a b c := by
  have key : ∀ {φ ψ χ}, (∀ σ : (TopCat.toSSet.obj X).obj (op ⦋m + n⦌),
      χ (simplexChain X (m + n) σ) =
        φ (simplexChain X m (tor_cp_res (tor_cp_fr rfl) σ)) *
          ψ (simplexChain X n (tor_cp_res (tor_cp_bk rfl) σ))) → χ = tor_cp_cup rfl φ ψ :=
    fun h ↦ tor_cp_ext fun σ ↦ (h σ).trans (tor_cp_cup_apply rfl _ _ σ).symm
  obtain ⟨φ, hφ⟩ := tor_cp_exists_rep a
  obtain ⟨ψ, hψ⟩ := tor_cp_exists_rep b
  have hc : tor_cp_cob (tor_cp_cup (rfl : m + n = m + n) φ ψ) = 0 := by
    rw [tor_cp_leibniz rfl (by omega) (by omega), tor_cp_cocycle hφ, tor_cp_cocycle hψ,
      tor_cp_cup_zero_left, tor_cp_cup_zero_right, smul_zero, add_zero]
  obtain ⟨c, hc⟩ := tor_cp_represents hc
  refine ⟨c, ⟨φ, ψ, _, hφ, hψ, hc, fun σ ↦ tor_cp_cup_apply rfl φ ψ σ⟩, ?_⟩
  rintro c' ⟨φ', ψ', χ', hφ', hψ', hc', h⟩
  obtain rfl := key h
  have h1 := tor_cp_zero_iff.mp (by simpa only [sub_self] using tor_cp_sub hφ' hφ)
  have h2 := tor_cp_zero_iff.mp (by simpa only [sub_self] using tor_cp_sub hψ' hψ)
  have h3 : RepresentsClass (tor_cp_cup rfl φ' ψ' - tor_cp_cup rfl φ ψ) 0 := by
    rw [tor_cp_cup_sub, tor_cp_zero_iff]
    exact tor_cp_isCob_add (tor_cp_cup_cob_left rfl h1 (tor_cp_cocycle hψ'))
      (tor_cp_cup_cob_right rfl (tor_cp_cocycle hφ) h2)
  exact sub_eq_zero.mp (tor_cp_unique (tor_cp_sub hc' hc) h3)

/-- Paper: Complete Theorem B.5.2.1, p. 614. The unit of the cohomology ring, represented by the
cochain with value one on each point. -/
@[expose] def IsUnitClass {X : TopCat.{0}} (a : singularCohomologyInt X 0) : Prop :=
  ∃ φ, RepresentsClass φ a ∧ ∀ σ, φ (simplexChain X 0 σ) = 1

/-- Paper: Complete Theorem B.5.2.1, p. 614. The inclusion of a subspace. -/
@[expose] def subspaceInclusion (X : TopCat.{0}) (U : Set X) : TopCat.of U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

variable {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of ℂ))

/-- Paper: Complete Theorem B.5.2.1, p. 614. The class `a` in the integral cohomology of `Z(ℂ)`
restricts to zero on the complement of `D`. When `Z` is smooth and proper and `D` is an irreducible
divisor, the classes of degree two with this property are the integral multiples of `[D]`, by the
exact sequence of the pair `(Z(ℂ), Z(ℂ) ∖ D(ℂ))`. -/
@[expose] def IsSupportedOn (D : Set Z) {n : ℕ}
    (a : singularCohomologyInt (complexPointSpace f) n) : Prop :=
  ∃ φ, RepresentsClass φ a ∧
    RepresentsClass (φ.comp ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).map
        (subspaceInclusion (complexPointSpace f) {x | x.1 default ∉ D})).f n).hom) 0

/-- Paper: Complete Theorem B.5.2.1, p. 614. The integral cohomology ring of `Z(ℂ)` is generated
by the classes of the divisors in `𝒟`: a graded family of subgroups containing the unit and the
degree-two classes supported on the members of `𝒟` and closed under cup products is the whole
cohomology.

Deviation: the subgroup `ℤ [D]` is described by restriction to the complement of `D`, so no
orientation convention for the cycle class enters. The generated subring is unchanged. -/
@[expose] def IsCohomologyGeneratedBy (𝒟 : Set (Set Z)) : Prop :=
  ∀ S : ∀ n : ℕ, AddSubgroup (singularCohomologyInt (complexPointSpace f) n),
    (∀ a, IsUnitClass a → a ∈ S 0) →
    (∀ D ∈ 𝒟, ∀ a : singularCohomologyInt (complexPointSpace f) 2,
      IsSupportedOn f D a → a ∈ S 2) →
    (∀ m n (a : singularCohomologyInt (complexPointSpace f) m)
      (b : singularCohomologyInt (complexPointSpace f) n) c,
      a ∈ S m → b ∈ S n → IsCupProduct a b c → c ∈ S (m + n)) →
    ∀ n, S n = ⊤

/-- Paper: Complete Theorem B.5.2.1, proof, p. 614. The integral cohomology ring of a smooth
complete complex toric variety is generated by the classes of torus-invariant divisors.

Proof reference: Cox–Little–Schenck, Toric Varieties, Theorem 12.4.4 ([CLS]). This is a local proof
obligation, not a tracked literature theorem: the scope (smooth complete versus projective) and the
comparison of the support-kernel and Alexander–Whitney formulation of `IsCohomologyGeneratedBy`
with divisor cycle classes are part of what remains to prove. -/
theorem ToricStructure.isCohomologyGeneratedBy (hsmooth : Smooth f) (hproper : IsProper f)
    (hf : IsToric f) (T : ToricStructure f) : IsCohomologyGeneratedBy f T.invariantDivisors := by
  sorry

end Betti

section tor_es

private theorem tor_es_surj {V : Type*} [TopologicalSpace V] [IrreducibleSpace V] [QuasiSober V]
    (d : ℕ) (hd : topologicalKrullDim V = d) (f : V → V) (hc : Continuous f)
    (hcl : IsClosedMap f) (hfib : ∀ x y, x ⤳ y → f x = f y → y ⤳ x) :
    Function.Surjective f := by
  let g : TopologicalSpace.IrreducibleCloseds V → TopologicalSpace.IrreducibleCloseds V :=
    fun Z ↦ ⟨f '' Z, Z.2.image f hc.continuousOn, hcl _ Z.3⟩
  have hg : StrictMono g := by
    intro Z W h
    refine lt_of_le_of_ne (Set.image_mono h.le) fun he ↦ h.not_ge ?_
    obtain ⟨w, hw⟩ := QuasiSober.sober W.2 W.3
    have hwW : w ∈ (W : Set V) := by
      have := subset_closure (Set.mem_singleton w); rwa [hw.def] at this
    obtain ⟨z, hz, hzw⟩ : f w ∈ f '' (Z : Set V) := by
      have h2 : f '' (Z : Set V) = f '' (W : Set V) := congrArg (fun T ↦ T.carrier) he
      exact h2 ▸ Set.mem_image_of_mem f hwW
    have h1 : w ⤳ z := hw.specializes (h.le hz)
    have h3 : z ⤳ w := hfib w z h1 hzw.symm
    have hwZ : w ∈ (Z : Set V) := h3.mem_closed Z.3 hz
    intro t ht
    exact (hw.specializes ht).mem_closed Z.3 hwZ
  by_contra hns
  let T : TopologicalSpace.IrreducibleCloseds V := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ V, isClosed_univ⟩
  have hT : g T < T := by
    refine lt_of_le_of_ne (Set.subset_univ _) fun he ↦ hns ?_
    have h2 : f '' Set.univ = Set.univ := congrArg (fun T ↦ T.carrier) he
    rwa [Set.image_univ, Set.range_eq_univ] at h2
  have : Nonempty (TopologicalSpace.IrreducibleCloseds V) := ⟨T⟩
  obtain ⟨s, hs⟩ := Order.le_krullDim_iff.mp (le_of_eq hd.symm)
  have hlt : (s.map g hg).last < T :=
    lt_of_le_of_lt (hg.monotone (Set.subset_univ _ : s.last ≤ T)) hT
  have := Order.le_krullDim_iff.mpr ⟨(s.map g hg).snoc T hlt, rfl⟩
  have h4 : ((s.length + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim V := this
  rw [hd, hs] at h4
  have : d + 1 ≤ d := by exact_mod_cast h4
  omega

private theorem tor_es_lqf {X S V Ω : Scheme.{u}} {p : X ⟶ S} {q : Ω ⟶ S} {j : V ⟶ X}
    {s : V ⟶ Ω} (H : IsPullback j s p q) (ψ : X ⟶ X) (hψ : ψ ≫ p = p)
    (φ : V ⟶ V) (hφj : φ ≫ j = j ≫ ψ) (hφs : φ ≫ s = s)
    [LocallyOfFiniteType ψ] (hU : ∀ z : V, ψ.QuasiFiniteAt (j z)) :
    LocallyQuasiFinite φ := by
  have h1 : IsPullback j φ ψ j :=
    IsPullback.of_bot (by rw [hφs, hψ]; exact H) hφj.symm H
  let U := ψ.quasiFiniteLocus
  have hr : Set.range j ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hU z
  let j' := IsOpenImmersion.lift U.ι j hr
  have hj' : j' ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  have h2 : IsPullback j' (𝟙 V) U.ι j :=
    ⟨⟨by rw [hj', Category.id_comp]⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ c.snd)
      (fun c ↦ by rw [← cancel_mono U.ι, Category.assoc, hj', c.condition])
      (fun c ↦ Category.comp_id _) (fun c m _ h ↦ by rw [← h, Category.comp_id])⟩⟩
  have h3 := h2.paste_vert h1
  rw [Category.id_comp] at h3
  exact MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) h3 inferInstance

private theorem tor_es_qf {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X)
    (h : ∀ y, f y = f x → y = x) : f.QuasiFiniteAt x := by
  rw [Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber]
  have : Subsingleton (f.fiber (f x)) := by
    have : Subsingleton (f ⁻¹' {f x}) :=
      ⟨fun a b ↦ Subtype.ext ((h _ a.2).trans (h _ b.2).symm)⟩
    exact (f.fiberHomeo (f x)).injective.subsingleton
  rw [Set.eq_univ_of_forall (s := {f.asFiber x}) fun y ↦ Subsingleton.elim _ _]
  exact isOpen_univ

variable (F : Type u) [Field F] [NumberField F] (Ω : Type u) [Field Ω] [Algebra F Ω]

private theorem tor_es_fix {X : Scheme.{u}} [X.Over (specA F)]
    (ψ : End (X.asOver (specA F))) (v : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (h : IsPowerFrobenius q (residueFiberEndo F ψ v)) (x : X)
    (hx : (X ↘ specA F) x ∈ Set.range (specResidueToSpecA F v)) : ψ.asHom.left x = x := by
  have hr : x ∈ Set.range (pullback.fst (X ↘ specA F) (specResidueToSpecA F v)) := by
    rw [Scheme.Pullback.range_fst]; exact hx
  obtain ⟨z, rfl⟩ := hr
  have e : residueFiberEndo F ψ v ≫ pullback.fst (X ↘ specA F) (specResidueToSpecA F v) =
      pullback.fst (X ↘ specA F) (specResidueToSpecA F v) ≫ ψ.asHom.left := pullback.lift_fst _ _ _
  have h1 := congrArg (fun m : residueFiber F X v ⟶ X ↦ m z) e
  exact h1.symm.trans (congrArg (pullback.fst (X ↘ specA F) (specResidueToSpecA F v)) (h.1 z))

private theorem tor_es_spec (v : HeightOneSpectrum (𝓞 F)) (w : PrimeSpectrum Ω) :
    (specOmegaToSpecA F Ω (show specOmega Ω from w)) ⤳
      (show specA F from (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 F))) := by
  let r : 𝓞 F →+* Ω := (algebraMap F Ω).comp (algebraMap (𝓞 F) F)
  have he : specOmegaToSpecA F Ω = Spec.map (CommRingCat.ofHom r) := (Spec.map_comp _ _).symm
  rw [he]
  have h2 : PrimeSpectrum.comap r w ≤ (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 F)) := by
    intro a (ha : r a ∈ w.asIdeal)
    have hb : w.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    rw [hb, Ideal.mem_bot] at ha
    have hr : Function.Injective r :=
      (algebraMap F Ω).injective.comp (FaithfulSMul.algebraMap_injective (𝓞 F) F)
    rw [(map_eq_zero_iff r hr).mp ha]
    exact zero_mem _
  exact (PrimeSpectrum.le_iff_specializes _ _).mp h2

private theorem tor_es_generic {X S : Scheme.{u}} (p : X ⟶ S) [IsProper p] (ψ : X ⟶ X)
    [LocallyOfFiniteType ψ] (hψ : ψ ≫ p = p) (v : S)
    (hv : ∀ x, p x = v → ψ x = x) (x : X) (hx : p x ⤳ v) : ψ.QuasiFiniteAt x := by
  by_contra hn
  have hcl : IsClosed (p '' (ψ.quasiFiniteLocus : Set X)ᶜ) :=
    p.isClosedMap _ ψ.quasiFiniteLocus.isOpen.isClosed_compl
  obtain ⟨y, hy, hyv⟩ := hx.mem_closed hcl ⟨x, hn, rfl⟩
  refine hy (tor_es_qf ψ y fun z hz ↦ ?_)
  have hpz : p z = v := by
    rw [← hψ, Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, hψ, hyv]
  rw [← hv z hpz, hz, hv y hyv]

end tor_es

section TorBT

open MonoidalCategory CartesianMonoidalCategory MonObj

variable {S S' : Scheme.{u}} {g : S' ⟶ S}

/-- The product of two maps covering `g`. -/
private def tor_bt_prod {A B : Over S} {A' B' : Over S'} (a : A'.left ⟶ A.left)
    (b : B'.left ⟶ B.left) (ha : a ≫ A.hom = A'.hom ≫ g) (hb : b ≫ B.hom = B'.hom ≫ g) :
    (A' ⊗ B').left ⟶ (A ⊗ B).left :=
  pullback.map A'.hom B'.hom A.hom B.hom a b g ha.symm hb.symm

private theorem tor_bt_prod_fst {A B : Over S} {A' B' : Over S'} (a : A'.left ⟶ A.left)
    (b : B'.left ⟶ B.left) (ha : a ≫ A.hom = A'.hom ≫ g) (hb : b ≫ B.hom = B'.hom ≫ g) :
    tor_bt_prod a b ha hb ≫ (fst A B).left = (fst A' B').left ≫ a :=
  pullback.lift_fst _ _ _

private theorem tor_bt_prod_snd {A B : Over S} {A' B' : Over S'} (a : A'.left ⟶ A.left)
    (b : B'.left ⟶ B.left) (ha : a ≫ A.hom = A'.hom ≫ g) (hb : b ≫ B.hom = B'.hom ≫ g) :
    tor_bt_prod a b ha hb ≫ (snd A B).left = (snd A' B').left ≫ b :=
  pullback.lift_snd _ _ _

private theorem tor_bt_hom_ext {A B : Over S} {Z : Scheme.{u}} {x y : Z ⟶ (A ⊗ B).left}
    (h₁ : x ≫ (fst A B).left = y ≫ (fst A B).left)
    (h₂ : x ≫ (snd A B).left = y ≫ (snd A B).left) : x = y :=
  pullback.hom_ext h₁ h₂

private theorem tor_bt_prod_w {A B : Over S} {A' B' : Over S'} (a : A'.left ⟶ A.left)
    (b : B'.left ⟶ B.left) (ha : a ≫ A.hom = A'.hom ≫ g) (hb : b ≫ B.hom = B'.hom ≫ g) :
    tor_bt_prod a b ha hb ≫ (A ⊗ B).hom = (A' ⊗ B').hom ≫ g := by
  rw [← Over.w (fst A B), ← Over.w (fst A' B'), ← Category.assoc, tor_bt_prod_fst,
    Category.assoc, Category.assoc, ha]

/-- Products of maps covering `g` are natural in both variables. -/
private theorem tor_bt_prod_natural {A B C D : Over S} {A' B' C' D' : Over S'}
    (a : A'.left ⟶ A.left) (b : B'.left ⟶ B.left) (c : C'.left ⟶ C.left) (d : D'.left ⟶ D.left)
    (ha : a ≫ A.hom = A'.hom ≫ g) (hb : b ≫ B.hom = B'.hom ≫ g)
    (hc : c ≫ C.hom = C'.hom ≫ g) (hd : d ≫ D.hom = D'.hom ≫ g)
    (x : A ⟶ C) (x' : A' ⟶ C') (y : B ⟶ D) (y' : B' ⟶ D')
    (hx : x'.left ≫ c = a ≫ x.left) (hy : y'.left ≫ d = b ≫ y.left) :
    (x' ⊗ₘ y').left ≫ tor_bt_prod c d hc hd = tor_bt_prod a b ha hb ≫ (x ⊗ₘ y).left := by
  apply tor_bt_hom_ext
  · rw [Category.assoc, Category.assoc, tor_bt_prod_fst, ← Over.comp_left, tensorHom_fst,
      Over.comp_left, ← Category.assoc (tor_bt_prod a b ha hb), tor_bt_prod_fst,
      ← Category.assoc, ← Over.comp_left, tensorHom_fst, Over.comp_left, Category.assoc,
      Category.assoc, hx]
  · rw [Category.assoc, Category.assoc, tor_bt_prod_snd, ← Over.comp_left, tensorHom_snd,
      Over.comp_left, ← Category.assoc (tor_bt_prod a b ha hb), tor_bt_prod_snd,
      ← Category.assoc, ← Over.comp_left, tensorHom_snd, Over.comp_left, Category.assoc,
      Category.assoc, hy]

private theorem tor_bt_assoc_snd_fst (A B C : Over S) :
    (α_ A B C).hom.left ≫ (snd A (B ⊗ C)).left ≫ (fst B C).left =
      (fst (A ⊗ B) C).left ≫ (snd A B).left := by
  rw [← Over.comp_left, ← Over.comp_left, associator_hom_snd_fst, Over.comp_left]

private theorem tor_bt_assoc_snd_snd (A B C : Over S) :
    (α_ A B C).hom.left ≫ (snd A (B ⊗ C)).left ≫ (snd B C).left = (snd (A ⊗ B) C).left := by
  rw [← Over.comp_left, ← Over.comp_left, associator_hom_snd_snd]

/-- Reassociation is compatible with products of maps covering `g`. -/
private theorem tor_bt_assoc {A B C : Over S} {A' B' C' : Over S'}
    (a : A'.left ⟶ A.left) (b : B'.left ⟶ B.left) (c : C'.left ⟶ C.left)
    (ha : a ≫ A.hom = A'.hom ≫ g) (hb : b ≫ B.hom = B'.hom ≫ g)
    (hc : c ≫ C.hom = C'.hom ≫ g) :
    (α_ A' B' C').hom.left ≫
        tor_bt_prod a (tor_bt_prod b c hb hc) ha (tor_bt_prod_w b c hb hc) =
      tor_bt_prod (tor_bt_prod a b ha hb) c (tor_bt_prod_w a b ha hb) hc ≫
        (α_ A B C).hom.left := by
  apply tor_bt_hom_ext
  · rw [Category.assoc, Category.assoc, tor_bt_prod_fst, ← Over.comp_left, associator_hom_fst,
      Over.comp_left, ← Category.assoc (tor_bt_prod _ _ _ _), tor_bt_prod_fst, Category.assoc,
      tor_bt_prod_fst, ← Category.assoc, ← Category.assoc, ← Over.comp_left, ← Over.comp_left,
      associator_hom_fst]
  · apply tor_bt_hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        ← Category.assoc (tor_bt_prod a _ _ _), tor_bt_prod_snd, Category.assoc, tor_bt_prod_fst,
        tor_bt_assoc_snd_fst, ← Category.assoc (tor_bt_prod _ _ _ _),
        tor_bt_prod_fst, Category.assoc, tor_bt_prod_snd, ← Category.assoc, ← Category.assoc,
        ← Category.assoc, Category.assoc (α_ A' B' C').hom.left, tor_bt_assoc_snd_fst]
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        ← Category.assoc (tor_bt_prod a _ _ _), tor_bt_prod_snd, Category.assoc, tor_bt_prod_snd,
        tor_bt_assoc_snd_snd, tor_bt_prod_snd, ← Category.assoc, ← Category.assoc,
        Category.assoc (α_ A' B' C').hom.left, tor_bt_assoc_snd_snd]

/-- Base change of an action of a monoid scheme with an equivariant embedding. -/
private theorem tor_bt_action {T X : Over S} {T' X' : Over S'} [MonObj T] [MonObj T']
    (h : T'.left ⟶ T.left) (a : X'.left ⟶ X.left) (hT : IsPullback h T'.hom T.hom g)
    (hX : IsPullback a X'.hom X.hom g)
    (hη : η[T'].left ≫ h = g ≫ η[T].left)
    (hμ : μ[T'].left ≫ h = tor_bt_prod h h hT.w hT.w ≫ μ[T].left)
    (act : T ⊗ X ⟶ X) (embed : T ⟶ X)
    (one_act : (η[T] ▷ X) ≫ act = (λ_ X).hom)
    (mul_act : (μ[T] ▷ X) ≫ act = (α_ T T X).hom ≫ (T ◁ act) ≫ act)
    (hopen : IsOpenImmersion embed.left) (equi : μ[T] ≫ embed = (T ◁ embed) ≫ act) :
    ∃ (act' : T' ⊗ X' ⟶ X') (embed' : T' ⟶ X'),
      (η[T'] ▷ X') ≫ act' = (λ_ X').hom ∧
      (μ[T'] ▷ X') ≫ act' = (α_ T' T' X').hom ≫ (T' ◁ act') ≫ act' ∧
      IsOpenImmersion embed'.left ∧ μ[T'] ≫ embed' = (T' ◁ embed') ≫ act' := by
  let P : (T' ⊗ X').left ⟶ (T ⊗ X).left := tor_bt_prod h a hT.w hX.w
  have hPw : (P ≫ act.left) ≫ X.hom = (T' ⊗ X').hom ≫ g := by
    rw [Category.assoc, Over.w, tor_bt_prod_w]
  have hEw : (h ≫ embed.left) ≫ X.hom = T'.hom ≫ g := by
    rw [Category.assoc, Over.w, hT.w]
  let act' : T' ⊗ X' ⟶ X' := Over.homMk (hX.lift (P ≫ act.left) (T' ⊗ X').hom hPw)
    (hX.lift_snd _ _ _)
  let embed' : T' ⟶ X' := Over.homMk (hX.lift (h ≫ embed.left) T'.hom hEw) (hX.lift_snd _ _ _)
  have hact : act'.left ≫ a = P ≫ act.left := hX.lift_fst _ _ _
  have hemb : embed'.left ≫ a = h ≫ embed.left := hX.lift_fst _ _ _
  have hext {Z : Over S'} {x y : Z ⟶ X'} (hxy : x.left ≫ a = y.left ≫ a) : x = y :=
    Over.OverMorphism.ext (hX.hom_ext hxy ((Over.w x).trans (Over.w y).symm))
  have hid : (Over.Hom.left (𝟙 X')) ≫ a = a ≫ (Over.Hom.left (𝟙 X)) := by
    rw [Over.id_left, Over.id_left, Category.id_comp, Category.comp_id]
  have hidT : (Over.Hom.left (𝟙 T')) ≫ h = h ≫ (Over.Hom.left (𝟙 T)) := by
    rw [Over.id_left, Over.id_left, Category.id_comp, Category.comp_id]
  have hunit : g ≫ (𝟙_ (Over S)).hom = (𝟙_ (Over S')).hom ≫ g :=
    (Category.comp_id g).trans (Category.id_comp g).symm
  refine ⟨act', embed', hext ?_, hext ?_, ?_, hext ?_⟩
  · have e := tor_bt_prod_natural (A := 𝟙_ (Over S)) (A' := 𝟙_ (Over S')) g a h a hunit hX.w
      hT.w hX.w η[T] η[T'] (𝟙 X) (𝟙 X') hη hid
    rw [tensorHom_id, tensorHom_id] at e
    rw [Over.comp_left, Category.assoc, hact, ← Category.assoc, e, Category.assoc,
      ← Over.comp_left, one_act, leftUnitor_hom, leftUnitor_hom, tor_bt_prod_snd]
  · have e := tor_bt_prod_natural (tor_bt_prod h h hT.w hT.w) a h a (tor_bt_prod_w _ _ _ _) hX.w
      hT.w hX.w μ[T] μ[T'] (𝟙 X) (𝟙 X') hμ hid
    have e' := tor_bt_prod_natural h P h a hT.w (tor_bt_prod_w _ _ _ _)
      hT.w hX.w (𝟙 T) (𝟙 T') act act' hidT hact
    rw [tensorHom_id, tensorHom_id] at e
    rw [id_tensorHom, id_tensorHom] at e'
    rw [Over.comp_left, Category.assoc, hact, ← Category.assoc, e, Category.assoc,
      ← Over.comp_left, mul_act, Over.comp_left, Over.comp_left, Over.comp_left, Over.comp_left,
      Category.assoc, Category.assoc, hact, ← Category.assoc (T' ◁ act').left, e',
      ← Category.assoc, ← tor_bt_assoc h h a hT.w hT.w hX.w]
    simp only [Category.assoc, P]
  · have hp : IsPullback h embed'.left embed.left a :=
      IsPullback.of_bot (by
        rw [Over.w, Over.w]
        exact hT) hemb.symm hX
    exact MorphismProperty.of_isPullback hp hopen
  · have e' := tor_bt_prod_natural h h h a hT.w hT.w hT.w hX.w (𝟙 T) (𝟙 T') embed embed' hidT hemb
    rw [id_tensorHom, id_tensorHom] at e'
    rw [Over.comp_left, Category.assoc, hemb, ← Category.assoc, hμ, Category.assoc,
      ← Over.comp_left, equi, Over.comp_left, Over.comp_left, Category.assoc, hact,
      ← Category.assoc, ← Category.assoc, e']

end TorBT
section TorBTTorus

open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct AlgebraMonoidAlgebra

variable (k K : Type u) [Field k] [Field K] [Algebra k K] (d : ℕ)

/-- Extension of scalars on Laurent polynomials. -/
private def tor_bt_scalar : AddMonoidAlgebra k (Fin d → ℤ) →+* AddMonoidAlgebra K (Fin d → ℤ) :=
  AddMonoidAlgebra.mapRingHom (Fin d → ℤ) (algebraMap k K)

private theorem tor_bt_scalar_single (m : Fin d → ℤ) (r : k) :
    tor_bt_scalar k K d (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single m (algebraMap k K r) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

private theorem tor_bt_torus_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (tor_bt_scalar k K d))) (splitTorus K d).hom
      (splitTorus k d).hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  have h : Algebra.IsPushout k (AddMonoidAlgebra k (Fin d → ℤ)) K
      (AddMonoidAlgebra K (Fin d → ℤ)) := inferInstance
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k (AddMonoidAlgebra k (Fin d → ℤ)) K
      (AddMonoidAlgebra K (Fin d → ℤ)))

private theorem tor_bt_torus_one :
    η[splitTorus K d].left ≫ Spec.map (CommRingCat.ofHom (tor_bt_scalar k K d)) =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ η[splitTorus k d].left := by
  have e : (Bialgebra.counitAlgHom K (AddMonoidAlgebra K (Fin d → ℤ))).toRingHom.comp
      (tor_bt_scalar k K d) = (algebraMap k K).comp
        (Bialgebra.counitAlgHom k (AddMonoidAlgebra k (Fin d → ℤ))).toRingHom := by
    refine AddMonoidAlgebra.ringHom_ext (fun r ↦ ?_) (fun m ↦ ?_)
    · simp [tor_bt_scalar_single]
    · simp [tor_bt_scalar_single]
  have e' := congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) e
  simp only [CommRingCat.ofHom_comp, Spec.map_comp] at e'
  exact e'

/-- Extension of scalars on the tensor square of the Laurent polynomials. -/
private def tor_bt_scalarTwo :
    AddMonoidAlgebra k (Fin d → ℤ) ⊗[k] AddMonoidAlgebra k (Fin d → ℤ) →+*
      AddMonoidAlgebra K (Fin d → ℤ) ⊗[K] AddMonoidAlgebra K (Fin d → ℤ) :=
  (Algebra.TensorProduct.lift (R := k) (S := k)
    (C := AddMonoidAlgebra K (Fin d → ℤ) ⊗[K] AddMonoidAlgebra K (Fin d → ℤ))
    { toRingHom := (Algebra.TensorProduct.includeLeftRingHom).comp (tor_bt_scalar k K d)
      commutes' := fun r ↦ congrArg (· ⊗ₜ[K] _) (tor_bt_scalar_single k K d 0 r) }
    { toRingHom := (Algebra.TensorProduct.includeRight :
        AddMonoidAlgebra K (Fin d → ℤ) →ₐ[K] _).toRingHom.comp (tor_bt_scalar k K d)
      commutes' := fun r ↦ by
        have h : tor_bt_scalar k K d (algebraMap k _ r) = algebraMap K _ (algebraMap k K r) :=
          tor_bt_scalar_single k K d 0 r
        exact (congrArg (Algebra.TensorProduct.includeRight :
          AddMonoidAlgebra K (Fin d → ℤ) →ₐ[K] AddMonoidAlgebra K (Fin d → ℤ) ⊗[K]
            AddMonoidAlgebra K (Fin d → ℤ)) h).trans (AlgHom.commutes _ _) }
    (fun _ _ ↦ Commute.all _ _)).toRingHom

private theorem tor_bt_scalarTwo_tmul (x y : AddMonoidAlgebra k (Fin d → ℤ)) :
    tor_bt_scalarTwo k K d (x ⊗ₜ[k] y) = tor_bt_scalar k K d x ⊗ₜ[K] tor_bt_scalar k K d y := by
  refine (Algebra.TensorProduct.lift_tmul (R := k) (S := k) _ _ _ x y).trans ?_
  refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_
  rw [_root_.mul_one, _root_.one_mul]

private theorem tor_bt_torus_mul :
    μ[splitTorus K d].left ≫ Spec.map (CommRingCat.ofHom (tor_bt_scalar k K d)) =
      tor_bt_prod (A := splitTorus k d) (B := splitTorus k d) (A' := splitTorus K d)
        (B' := splitTorus K d) _ _ (tor_bt_torus_isPullback k K d).w
        (tor_bt_torus_isPullback k K d).w ≫ μ[splitTorus k d].left := by
  let A := AddMonoidAlgebra k (Fin d → ℤ)
  let A' := AddMonoidAlgebra K (Fin d → ℤ)
  have e : (Bialgebra.comulAlgHom K A').toRingHom.comp (tor_bt_scalar k K d) =
      (tor_bt_scalarTwo k K d).comp (Bialgebra.comulAlgHom k A).toRingHom := by
    refine AddMonoidAlgebra.ringHom_ext (fun r ↦ ?_) (fun m ↦ ?_)
    · simp [A, A', tor_bt_scalar_single, tor_bt_scalarTwo_tmul]
    · simp [A, A', tor_bt_scalar_single, tor_bt_scalarTwo_tmul]
  have e' := congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) e
  simp only [CommRingCat.ofHom_comp, Spec.map_comp] at e'
  have hp : Spec.map (CommRingCat.ofHom (tor_bt_scalarTwo k K d)) ≫ (pullbackSpecIso k A A).inv =
      (pullbackSpecIso K A' A').inv ≫
        tor_bt_prod (A := splitTorus k d) (B := splitTorus k d) (A' := splitTorus K d)
          (B' := splitTorus K d) _ _ (tor_bt_torus_isPullback k K d).w
          (tor_bt_torus_isPullback k K d).w := by
    refine pullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullbackSpecIso_inv_fst k A A))).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg ((pullbackSpecIso K A' A').inv ≫ ·) (pullback.lift_fst _ _ _))).symm)
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ Spec.map (CommRingCat.ofHom (tor_bt_scalar k K d)))
          (pullbackSpecIso_inv_fst K A' A'))).symm
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      refine congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) (RingHom.ext fun x ↦ ?_)
      exact (tor_bt_scalarTwo_tmul k K d x 1).trans
        (congrArg (tor_bt_scalar k K d x ⊗ₜ[K] ·) (map_one _))
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullbackSpecIso_inv_snd k A A))).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg ((pullbackSpecIso K A' A').inv ≫ ·) (pullback.lift_snd _ _ _))).symm)
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ Spec.map (CommRingCat.ofHom (tor_bt_scalar k K d)))
          (pullbackSpecIso_inv_snd K A' A'))).symm
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      refine congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) (RingHom.ext fun x ↦ ?_)
      exact (tor_bt_scalarTwo_tmul k K d 1 x).trans
        (congrArg (· ⊗ₜ[K] tor_bt_scalar k K d x) (map_one _))
  have h₁ : μ[splitTorus K d].left = (pullbackSpecIso K A' A').hom ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom K A').toRingHom) := rfl
  have h₂ : μ[splitTorus k d].left = (pullbackSpecIso k A A).hom ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom k A).toRingHom) := rfl
  rw [h₁, h₂]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e').trans ?_)
  refine (Iso.eq_inv_comp _).mp ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) hp)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).symm

/-- Toricity of a smooth variety over an algebraically closed field passes to field extensions. -/
private theorem tor_bt_isToric [IsAlgClosed k] [CharZero k] {V W : Scheme.{u}}
    {p : V ⟶ Spec (CommRingCat.of k)} {q : W ⟶ Spec (CommRingCat.of K)} {a : W ⟶ V}
    (hW : IsPullback a q p (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (hs : Smooth p) (h : IsToric p) : IsToric q := by
  obtain ⟨hv, -, ⟨T⟩⟩ := h
  have hq : Smooth q := MorphismProperty.of_isPullback hW hs
  have : GeometricallyIrreducible p :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k V p
  have : GeometricallyReduced p := geometricallyReduced_of_isReduced p
  have hgi : GeometricallyIntegral p :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible p
  have hgq : GeometricallyIntegral q := MorphismProperty.of_isPullback hW hgi
  have hint : IsIntegral W := GeometricallyIntegral.isIntegral_of_subsingleton q
  refine ⟨?_, isNormal_of_isRegular W (isRegular_of_smooth_over_field q), ?_⟩
  · have h₁ : IsSeparated q := MorphismProperty.of_isPullback hW hv.toIsSeparated
    have h₂ : LocallyOfFiniteType q := MorphismProperty.of_isPullback hW hv.toLocallyOfFiniteType
    have h₃ : QuasiCompact q := MorphismProperty.of_isPullback hW hv.toQuasiCompact
    exact { }
  · obtain ⟨act, embed, h₁, h₂, h₃, h₄⟩ := tor_bt_action (T' := splitTorus K T.rank)
      (X := Over.mk p) (X' := Over.mk q) _ a (tor_bt_torus_isPullback k K T.rank) hW
      (tor_bt_torus_one k K T.rank) (tor_bt_torus_mul k K T.rank) T.act T.embed T.one_act T.mul_act
      T.isOpenImmersion_embed T.equivariant
    exact ⟨⟨T.rank, act, h₁, h₂, embed, h₃, h₄⟩⟩

end TorBTTorus

section GenericFibreHelpers

/-- A smooth connected quasi-compact scheme over a field is integral. -/
private theorem tor_gf_isIntegral {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f] [QuasiCompact f] [ConnectedSpace X] :
    IsIntegral X := by
  have hn : AlgebraicGeometry.IsNormal X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field f)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : IsNoetherian X := ⟨⟩
  have : IrreducibleSpace X := irreducibleSpace_of_isNormal_of_connectedSpace X hn
  exact isIntegral_of_irreducibleSpace_of_isReduced X

/-- A finitely generated algebra over a field has finite Krull dimension. -/
private theorem tor_gf_ringKrullDim_ne_top {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : ringKrullDim A ≠ ⊤ := by
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType k A›
  have h := ringKrullDim_le_of_surjective g.toRingHom hg
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
  intro ht
  rw [ht, top_le_iff] at h
  exact ENat.natCast_ne_top n (WithBot.coe_injective h)

/-- An irreducible scheme locally of finite type over a field has finite dimension. -/
private theorem tor_gf_exists_dim {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [IrreducibleSpace X] :
    ∃ d : ℕ, topologicalKrullDim X = d := by
  obtain ⟨x⟩ := (IrreducibleSpace.toNonempty (X := X))
  obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hxV, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let : Algebra k Γ(X, V) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ V (by simp)).hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, V) := by
    refine RingHom.finiteType_algebraMap.mp ?_
    have h1 := f.finiteType_appLE (isAffineOpen_top _) hV (by simp)
    exact h1.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  have hd : topologicalKrullDim X = ringKrullDim Γ(X, V) := by
    rw [topologicalKrullDim_eq_of_isOpen k X f (V : Set X) V.is_open' ⟨x, hxV⟩]
    exact (IsHomeomorph.topologicalKrullDim_eq _
      hV.isoSpec.hom.homeomorph.isHomeomorph).trans
        (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, V))
  have : Nontrivial Γ(X, V) := by
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    have : Nonempty (Spec Γ(X, V)) := ⟨hV.isoSpec.hom ⟨x, hxV⟩⟩
    exact PrimeSpectrum.nonempty_iff_nontrivial.mp this
  have hne : ringKrullDim Γ(X, V) ≠ ⊤ := tor_gf_ringKrullDim_ne_top (k := k)
  have h0 : ringKrullDim Γ(X, V) ≠ ⊥ :=
    fun h ↦ absurd (h ▸ ringKrullDim_nonneg_of_nontrivial (R := Γ(X, V))) (by simp)
  rw [hd]
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp h0
  have hm' : m ≠ ⊤ := fun h ↦ hne (hm.symm.trans (congrArg _ h))
  obtain ⟨d, hd'⟩ := ENat.ne_top_iff_exists.mp hm'
  exact ⟨d, hm.symm.trans (congrArg _ hd'.symm)⟩

/-- The cohomology of isomorphic sheaves of modules has the same dimension. -/
private theorem tor_gf_finrank_congr {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) {E G : X.Modules} (e : E ≅ G) (n : ℕ) :
    Nonempty (cohomologyOverField k f E n ≃ₗ[k] cohomologyOverField k f G n) :=
  ⟨((ModuleCat.restrictScalars _).mapIso
    (((SheafOfModules.evaluation X.ringCatSheaf _).rightDerived n).mapIso e)).toLinearEquiv⟩

/-- A proper variety over an algebraically closed field has one-dimensional `H⁰(𝒪)`. -/
private theorem tor_gf_finrank_zero {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] [IsIntegral X] :
    Module.finrank k (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 0) = 1 := by
  have happ : f.appLE ⊤ ⊤ (by simp) = f.appTop := by
    simpa [Scheme.Hom.appTop] using f.appLE_eq_app (U := ⊤)
  set ρ := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom with hρ
  let e := (ModuleCat.restrictScalars ρ).mapIso
    ((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens))).rightDerivedZeroIsoSelf.app
      (SheafOfModules.unit X.ringCatSheaf))
  let M := (ModuleCat.restrictScalars ρ).obj
    ((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens))).obj
      (SheafOfModules.unit X.ringCatSheaf))
  have hfin : ρ.Finite := by
    rw [hρ, happ]
    exact (finite_appTop_of_universallyClosed k f).comp
      (RingHom.Finite.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  let : Algebra k Γ(X, ⊤) := ρ.toAlgebra
  have : Algebra.IsIntegral k Γ(X, ⊤) := ⟨hfin.to_isIntegral⟩
  have hbij : Function.Bijective ρ :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Γ(X, ⊤))
  let φ : k ≃ₗ[k] M := LinearEquiv.ofBijective
    { toFun := fun a => ρ a
      map_add' := fun a b => map_add ρ a b
      map_smul' := fun a b => map_mul ρ a b } hbij
  exact e.toLinearEquiv.finrank_eq.trans (φ.finrank_eq.symm.trans (Module.finrank_self k))

end GenericFibreHelpers

section FrobeniusDegree

/-- The degree of fraction fields of a finite extension of domains. -/
private theorem tor_gd_frac {A' A K' K : Type*} [CommRing A'] [IsDomain A'] [CommRing A]
    [IsDomain A] [Field K'] [Field K] [Algebra A' A] [Algebra A' K'] [Algebra A K] [Algebra K' K]
    [IsFractionRing A' K'] [IsFractionRing A K] [Module.Finite A' A] [FaithfulSMul A' A]
    (hc : ∀ a, algebraMap K' K (algebraMap A' K' a) = algebraMap A K (algebraMap A' A a)) :
    Module.finrank K' K = Module.finrank A' A := by
  let _ : Algebra A' K := ((algebraMap A K).comp (algebraMap A' A)).toAlgebra
  have : IsScalarTower A' A K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A' K' K := IsScalarTower.of_algebraMap_eq fun a ↦ (hc a).symm
  exact IsFractionRing.finrank_eq A' K' A K

/-- Two parallel finite extensions have parallel degrees. -/
private theorem tor_gd_square {K' K L' L : Type*} [Field K'] [Field K] [Field L'] [Field L]
    [Algebra K L] [Algebra K' L'] [Algebra K' K] [Algebra L' L] [Module.Finite K L]
    (eK : K' ≃+* K) (eL : L' ≃+* L)
    (he : ∀ x, eL (algebraMap K' L' x) = algebraMap K L (eK x))
    (hc : ∀ x, algebraMap L' L (algebraMap K' L' x) = algebraMap K L (algebraMap K' K x)) :
    Module.finrank L' L = Module.finrank K' K := by
  let _ : Algebra K' L := ((algebraMap K L).comp (algebraMap K' K)).toAlgebra
  have : IsScalarTower K' K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K' L' L := IsScalarTower.of_algebraMap_eq fun x ↦ (hc x).symm
  have h1 := Module.finrank_mul_finrank K' K L
  have h2 := Module.finrank_mul_finrank K' L' L
  have h3 : Module.finrank K' L' = Module.finrank K L :=
    Algebra.finrank_eq_of_equiv_equiv eK eL (RingHom.ext fun x ↦ (he x).symm)
  have h4 : 0 < Module.finrank K L := Module.finrank_pos
  rw [h3, ← h1, mul_comm] at h2
  exact Nat.eq_of_mul_eq_mul_right h4 h2

open MvPolynomial in
/-- The polynomial ring is free of rank `q ^ d` over itself through `X_i ↦ X_i ^ q`. -/
private theorem tor_gd_expand (k : Type*) [Field k] (d q : ℕ) (hq : 0 < q)
    {A' : Type*} [CommRing A'] [Nontrivial A'] [Algebra A' (MvPolynomial (Fin d) k)]
    (ε : A' ≃+* MvPolynomial (Fin d) k) (hε : ∀ a, algebraMap A' _ a = expand q (ε a)) :
    Module.Finite A' (MvPolynomial (Fin d) k) ∧
      Module.finrank A' (MvPolynomial (Fin d) k) = q ^ d := by
  let A := MvPolynomial (Fin d) k
  have hsm (a : A') (b : A) : a • b = expand q (ε a) * b := by rw [Algebra.smul_def, hε]
  let w (e : Fin d → Fin q) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (e i : ℕ)
  let v (e : Fin d → Fin q) : A := monomial (w e) 1
  have hco (c : A') (m : Fin d →₀ ℕ) (e e' : Fin d → Fin q) :
      (c • v e).coeff (q • m + w e') = if e = e' then (ε c).coeff m else 0 := by
    rw [hsm, coeff_mul_monomial', mul_one]
    split_ifs with h1 h2 h2
    · subst h2
      rw [add_tsub_cancel_right, coeff_expand_smul q hq.ne']
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h2
      refine coeff_expand_of_not_dvd _ (i := i) fun hdvd ↦ hi ?_
      have h3 := h1 i
      have e1 : (q • m + w e' - w e) i = q * m i + (e' i : ℕ) - (e i : ℕ) := by
        simp [w]
      have e2 : (e i : ℕ) ≤ q * m i + (e' i : ℕ) := by simpa [w] using h3
      rw [e1] at hdvd
      have h4 : q * m i + (e' i : ℕ) ≡ (e i : ℕ) [MOD q] :=
        ((Nat.modEq_iff_dvd' e2).mpr hdvd).symm
      have h5 : (e' i : ℕ) % q = (e i : ℕ) % q := by
        rw [← h4]; simp
      rw [Nat.mod_eq_of_lt (e' i).2, Nat.mod_eq_of_lt (e i).2] at h5
      exact Fin.ext h5.symm
    · subst h2
      exact absurd le_add_self h1
    · rfl
  have hli : LinearIndependent A' v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg e
    refine ε.injective ?_
    rw [map_zero]
    ext m
    have h := congrArg (fun p : A ↦ p.coeff (q • m + w e)) hg
    have h' : (∑ i, g i • v i).coeff (q • m + w e) = ∑ i, (g i • v i).coeff (q • m + w e) :=
      MvPolynomial.coeff_sum _ _ _
    simpa only [h', hco, Finset.sum_ite_eq', Finset.mem_univ, ite_true, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using h
  have hsp : ⊤ ≤ Submodule.span A' (Set.range v) := by
    rintro f -
    induction f using MvPolynomial.induction_on' with
    | monomial m a =>
      let e : Fin d → Fin q := fun i ↦ ⟨m i % q, Nat.mod_lt _ hq⟩
      let m' : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ m i / q
      have hm : q • m' + w e = m := by
        ext i
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        exact Nat.div_add_mod (m i) q
      have : monomial m a = ε.symm (monomial m' a) • v e := by
        rw [hsm, RingEquiv.apply_symm_apply, expand_monomial, monomial_mul_monomial, mul_one, hm]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
    | add p r hp hr => exact add_mem hp hr
  refine ⟨Module.Finite.of_basis (Module.Basis.mk hli hsp), ?_⟩
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- The degree of the `q`-power map of a field finitely generated over the field with `q`
elements is `q` to the transcendence degree. -/
private theorem tor_gd_frob {k L : Type*} [Field k] [Finite k] [Field L] [Algebra k L]
    [Algebra.EssFiniteType k L] (q d : ℕ) (hq : Nat.card k = q)
    (t : Fin d → L) (ht : IsTranscendenceBasis k t)
    {L' : Type*} [Field L'] [Algebra L' L] (eL : L' ≃+* L)
    (hφ : ∀ x, algebraMap L' L x = eL x ^ q) :
    Module.finrank L' L = q ^ d := by
  let A := MvPolynomial (Fin d) k
  let K := FractionRing A
  have hq0 : 0 < q := hq ▸ Nat.card_pos
  let φ : L →+* L := (algebraMap L' L).comp eL.symm.toRingHom
  have hφ' (x : L) : φ x = x ^ q := (hφ _).trans (congrArg (· ^ q) (eL.apply_symm_apply x))
  let ε : A →ₐ[k] A := MvPolynomial.expand q
  have hck (c : k) : c ^ q = c := by
    let _ := Fintype.ofFinite k
    rw [← hq, Nat.card_eq_fintype_card, FiniteField.pow_card]
  let i₀ : A →ₐ[k] L := MvPolynomial.aeval t
  have hi₀ : Function.Injective i₀ := ht.1
  let i : K →+* L := IsFractionRing.lift (A := A) (K := K) (g := i₀.toRingHom) hi₀
  have hi (a : A) : i (algebraMap A K a) = i₀ a := IsFractionRing.lift_algebraMap _ a
  have hε (a : A) : i₀ (ε a) = (i₀ a) ^ q := by
    have : (i₀.toRingHom.comp ε.toRingHom) = φ.comp i₀.toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun j ↦ ?_
      · change i₀ (ε (MvPolynomial.C c)) = φ (i₀ (MvPolynomial.C c))
        rw [MvPolynomial.expand_C, hφ', MvPolynomial.aeval_C, ← map_pow, hck]
      · change i₀ (ε (MvPolynomial.X j)) = φ (i₀ (MvPolynomial.X j))
        rw [MvPolynomial.expand_X, hφ', map_pow]
    exact (RingHom.congr_fun this a).trans (hφ' _)
  have hεinj : Function.Injective ((algebraMap A K).comp ε.toRingHom) :=
    (IsFractionRing.injective A K).comp (MvPolynomial.expand_injective hq0)
  let ψ : K →+* K := IsFractionRing.lift (A := A) (K := K) hεinj
  have hψ (a : A) : ψ (algebraMap A K a) = algebraMap A K (ε a) := IsFractionRing.lift_algebraMap _ a
  have hcomm : i.comp ψ = φ.comp i := by
    refine IsFractionRing.ringHom_ext (A := A) fun a ↦ ?_
    rw [RingHom.comp_apply, hψ, hi, hε, RingHom.comp_apply, hi, hφ']
  -- finiteness of `L` over `K`
  have hfin : i.Finite := by
    let _ : Algebra K L := i.toAlgebra
    let _ : Algebra A L := i₀.toRingHom.toAlgebra
    have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun a ↦ (hi a).symm
    have : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq fun c ↦ (i₀.commutes c).symm
    have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun c ↦ by
      rw [IsScalarTower.algebraMap_apply k A K, ← IsScalarTower.algebraMap_apply A K L,
        ← IsScalarTower.algebraMap_apply k A L]
    have : Algebra.EssFiniteType K L := Algebra.EssFiniteType.of_comp k K L
    have : Algebra.IsAlgebraic K L := by
      refine ⟨fun x ↦ ?_⟩
      have h1 := ht.isAlgebraic.isAlgebraic x
      have h2 : IsAlgebraic A x := by
        obtain ⟨p, hp, hpx⟩ := h1
        let e : A ≃ₐ[k] Algebra.adjoin k (Set.range t) := ht.1.aevalEquiv
        refine ⟨p.map e.symm.toRingEquiv.toRingHom, ?_, ?_⟩
        · exact (Polynomial.map_ne_zero_iff e.symm.injective).mpr hp
        · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          rw [Polynomial.aeval_def] at hpx
          convert hpx using 2
          refine RingHom.ext fun y ↦ ?_
          obtain ⟨a, rfl⟩ := e.surjective y
          change i₀ (e.symm (e a)) = (e a : L)
          rw [AlgEquiv.symm_apply_apply]
          exact (ht.1.algebraMap_aevalEquiv a).symm
      exact h2.extendScalars (IsFractionRing.injective A K)
    exact Algebra.finite_of_essFiniteType_of_isAlgebraic
  -- degree of the power map on the rational function field
  let k' := ULift.{0} k
  let A' := MvPolynomial (Fin d) k'
  let K' := FractionRing A'
  let eA : A' ≃+* A := MvPolynomial.mapEquiv (Fin d) ULift.ringEquiv
  let eK : K' ≃+* K := IsFractionRing.ringEquivOfRingEquiv eA
  have heK (a : A') : eK (algebraMap A' K' a) = algebraMap A K (eA a) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap eA a
  let _ : Algebra A' A := (ε.toRingHom.comp eA.toRingHom).toAlgebra
  let _ : Algebra K' K := (ψ.comp eK.toRingHom).toAlgebra
  obtain ⟨_, hexp⟩ : Module.Finite A' A ∧ Module.finrank A' A = q ^ d :=
    tor_gd_expand k d q hq0 eA fun _ ↦ rfl
  have : FaithfulSMul A' A := (faithfulSMul_iff_algebraMap_injective A' A).mpr
    ((MvPolynomial.expand_injective hq0).comp eA.injective)
  have hdegK : Module.finrank K' K = q ^ d := by
    rw [← hexp]
    refine tor_gd_frac fun a ↦ ?_
    exact (congrArg ψ (heK a)).trans (hψ _)
  rw [← hdegK]
  let _ : Algebra K L := i.toAlgebra
  let _ : Algebra K' L' := ((eL.symm.toRingHom.comp i).comp eK.toRingHom).toAlgebra
  have : Module.Finite K L := hfin
  refine tor_gd_square eK eL (fun x ↦ eL.apply_symm_apply _) fun x ↦ ?_
  exact (RingHom.congr_fun hcomm (eK x)).symm

end FrobeniusDegree

section ResidueRank

/-- A finite flat morphism with one reduced fibre point has rank equal to the residue degree. -/
private theorem tor_gd_rank {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] (x : X)
    (hf : ∀ x', f x' = f x → x' = x) (hred : IsReduced (f.fiber (f x))) :
    f.finrank (f x) = f.residueDegree x := by
  let g := f.fiberToSpecResidueField (f x)
  let a := f.asFiberHom x
  have hsub : Subsingleton (f.fiber (f x)) := by
    have : Subsingleton (f ⁻¹' {f x}) :=
      ⟨fun a b ↦ Subtype.ext ((hf _ a.2).trans (hf _ b.2).symm)⟩
    exact (f.fiberHomeo (f x)).injective.subsingleton
  have hsurj : Surjective a := ⟨fun z ↦ ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩⟩
  have hcl : IsClosedImmersion a :=
    IsClosedImmersion.of_isPreimmersion a (by
      rw [Set.range_eq_univ.mpr a.surjective]; exact isClosed_univ)
  have hiso : IsIso a := isIso_of_isClosedImmersion_of_surjective a
  have hgf : IsFinite g := inferInstanceAs (IsFinite (pullback.snd _ _))
  have hgfl : Flat g := inferInstanceAs (Flat (pullback.snd _ _))
  have hag : a ≫ g = Spec.map (f.residueFieldMap x) := f.asFiberHom_fiberToSpecResidueField x
  let z : Spec (Y.residueField (f x)) := IsLocalRing.closedPoint _
  have h1 : g.finrank z = f.finrank (f x) :=
    (Scheme.Hom.finrank_pullback_snd f (Y.fromSpecResidueField (f x)) z).trans
      (congrArg f.finrank (Y.fromSpecResidueField_apply (f x) z))
  have h2 : (Spec.map (f.residueFieldMap x)).finrank = g.finrank := by
    rw [← hag, Scheme.Hom.finrank_comp_left_of_isIso]
  rw [← h1, ← h2]
  let _ := (f.residueFieldMap x).hom.toAlgebra
  have hfin : Module.Finite (Y.residueField (f x)) (X.residueField x) := by
    have : IsFinite (Spec.map (f.residueFieldMap x)) := by rw [← hag]; infer_instance
    exact (IsFinite.SpecMap_iff _).mp this
  refine (Scheme.Hom.finrank_SpecMap_algebraMap (Y.residueField (f x)) (X.residueField x) z).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  rfl

private theorem tor_gd_fiber_reduced {X Y : Scheme.{u}} [IsIntegral Y] [IsReduced X] (f : X ⟶ Y)
    (x : X) (hx : f x = genericPoint Y) (hf : ∀ x', f x' = f x → x' = x) :
    IsReduced (f.fiber (f x)) := by
  have hsub : Subsingleton (f.fiber (f x)) := by
    have : Subsingleton (f ⁻¹' {f x}) :=
      ⟨fun a b ↦ Subtype.ext ((hf _ a.2).trans (hf _ b.2).symm)⟩
    exact (f.fiberHomeo (f x)).injective.subsingleton
  have hfld : IsField (Y.presheaf.stalk (f x)) := by
    rw [hx]; exact Field.toIsField Y.functionField
  have hred : _root_.IsReduced ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) := by
    have e := AlgebraicGeometry.quotientStalkEquivFiberStalk f x
    rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp hfld, Ideal.map_bot] at e
    exact isReduced_of_injective (e.symm.trans (RingEquiv.quotientBot _)).toRingHom
      (e.symm.trans (RingEquiv.quotientBot _)).injective
  have : ∀ z, _root_.IsReduced ((f.fiber (f x)).presheaf.stalk z) := fun z ↦ by
    rw [Subsingleton.elim z (f.asFiber x)]; exact hred
  exact isReduced_of_isReduced_stalk _

/-- Residue degrees agree along a commutative square inducing isomorphisms of residue fields. -/
private theorem tor_gd_square_degree {X' Y' X Y : Scheme.{u}} (g : X' ⟶ Y') (f : X ⟶ Y)
    (a : X' ⟶ X) (b : Y' ⟶ Y) (h : g ≫ b = a ≫ f) (x : X')
    [IsIso (a.residueFieldMap x)] [IsIso (b.residueFieldMap (g x))] :
    g.residueDegree x = f.residueDegree (a x) := by
  have hy : b (g x) = f (a x) := by
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  have h1 := Scheme.Hom.residueFieldMap_congr h x
  rw [Scheme.residueFieldMap_comp, Scheme.residueFieldMap_comp] at h1
  let _ := (g.residueFieldMap x).hom.toAlgebra
  let _ := (f.residueFieldMap (a x)).hom.toAlgebra
  let i : Y.residueField (f (a x)) ≅ Y'.residueField (g x) :=
    (Y.residueFieldCongr hy).symm ≪≫ asIso (b.residueFieldMap (g x))
  have h2 : i.hom ≫ g.residueFieldMap x = f.residueFieldMap (a x) ≫ a.residueFieldMap x := by
    dsimp only [i, Iso.trans_hom, asIso_hom, Iso.symm_hom]
    rw [Category.assoc, h1]
    exact (Y.residueFieldCongr hy).inv_hom_id_assoc _
  exact (Algebra.finrank_eq_of_equiv_equiv i.commRingCatIsoToRingEquiv
    (asIso (a.residueFieldMap x)).commRingCatIsoToRingEquiv
    (congrArg CommRingCat.Hom.hom h2)).symm

private theorem tor_gd_restrict {P Y' X Y : Scheme.{u}} {a : P ⟶ X} {φ : P ⟶ Y'} {ψ : X ⟶ Y}
    {b : Y' ⟶ Y} (H : IsPullback a φ ψ b) (W : Y.Opens) :
    ∃ l, IsPullback l (φ ∣_ (b ⁻¹ᵁ W)) (ψ ∣_ W) (b ∣_ W) := by
  have h1 : IsPullback ((φ ⁻¹ᵁ (b ⁻¹ᵁ W)).ι ≫ a) (φ ∣_ (b ⁻¹ᵁ W)) ψ ((b ⁻¹ᵁ W).ι ≫ b) :=
    (isPullback_morphismRestrict φ (b ⁻¹ᵁ W)).flip.paste_horiz H
  have h2 : (b ⁻¹ᵁ W).ι ≫ b = (b ∣_ W) ≫ W.ι := (morphismRestrict_ι b W).symm
  rw [h2] at h1
  let l := (isPullback_morphismRestrict ψ W).flip.lift ((φ ⁻¹ᵁ (b ⁻¹ᵁ W)).ι ≫ a)
    (φ ∣_ (b ⁻¹ᵁ W) ≫ b ∣_ W) (by rw [h1.w, Category.assoc])
  refine ⟨l, IsPullback.of_right (h₁₂ := (ψ ⁻¹ᵁ W).ι) ?_ ?_
    (isPullback_morphismRestrict ψ W).flip⟩
  · rw [IsPullback.lift_fst]; exact h1
  · exact IsPullback.lift_snd _ _ _ _

private theorem tor_gd_restrict_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (W : Y.Opens)
    (z : (f ⁻¹ᵁ W).toScheme) : W.ι ((f ∣_ W) z) = f ((f ⁻¹ᵁ W).ι z) :=
  congrArg (fun m : (f ⁻¹ᵁ W).toScheme ⟶ Y ↦ m z) (morphismRestrict_ι f W)

/-- The rank of a finite flat restriction at a generic point is the residue degree. -/
private theorem tor_gd_open {P Y : Scheme.{u}} [IsIntegral Y] [IsReduced P] (φ : P ⟶ Y)
    (W : Y.Opens) [IsFinite (φ ∣_ W)] [Flat (φ ∣_ W)] (x : P) (hx : φ x = genericPoint Y)
    (hφ : ∀ x', φ x' = φ x → x' = x) (hW : φ x ∈ W) :
    φ.residueDegree x = (φ ∣_ W).finrank ⟨φ x, hW⟩ := by
  let x' : (φ ⁻¹ᵁ W).toScheme := ⟨x, hW⟩
  have hx' : W.ι ((φ ∣_ W) x') = φ x := tor_gd_restrict_apply φ W x'
  have : Nonempty W.toScheme := ⟨⟨φ x, hW⟩⟩
  have hgen : (φ ∣_ W) x' = genericPoint W.toScheme := by
    refine W.ι.injective ?_
    rw [hx', hx, genericPoint_eq_of_isOpenImmersion]
  have huniq : ∀ z, (φ ∣_ W) z = (φ ∣_ W) x' → z = x' := fun z hz ↦ by
    refine (φ ⁻¹ᵁ W).ι.injective (hφ _ ?_)
    exact (tor_gd_restrict_apply φ W z).symm.trans ((congrArg W.ι hz).trans hx')
  have h4 := tor_gd_rank (φ ∣_ W) x' huniq (tor_gd_fiber_reduced _ x' hgen huniq)
  have h5 : (φ ∣_ W).residueDegree x' = φ.residueDegree x :=
    tor_gd_square_degree _ φ (φ ⁻¹ᵁ W).ι W.ι (morphismRestrict_ι φ W) x'
  rw [← h5, ← h4]
  exact congrArg (φ ∣_ W).finrank (W.ι.injective hx')

/-- The rank of a finite flat restriction computes residue degrees at generic points after base
change. -/
private theorem tor_gd_base {P Y' X Y : Scheme.{u}} [IsIntegral Y'] [IsReduced P]
    {a : P ⟶ X} {φ : P ⟶ Y'} {ψ : X ⟶ Y} {b : Y' ⟶ Y} (H : IsPullback a φ ψ b)
    (W : Y.Opens) [IsFinite (ψ ∣_ W)] [Flat (ψ ∣_ W)] (x : P) (hx : φ x = genericPoint Y')
    (hφ : ∀ x', φ x' = φ x → x' = x) (hW : b (φ x) ∈ W) :
    φ.residueDegree x = (ψ ∣_ W).finrank ⟨b (φ x), hW⟩ := by
  obtain ⟨l, h3⟩ := tor_gd_restrict H W
  have : IsFinite (φ ∣_ (b ⁻¹ᵁ W)) := MorphismProperty.of_isPullback (P := @IsFinite) h3 inferInstance
  have : Flat (φ ∣_ (b ⁻¹ᵁ W)) := MorphismProperty.of_isPullback (P := @Flat) h3 inferInstance
  refine (tor_gd_open φ (b ⁻¹ᵁ W) x hx hφ hW).trans
    ((Scheme.Hom.finrank_of_isPullback _ _ _ _ h3 _).trans ?_)
  exact congrArg (ψ ∣_ W).finrank (W.ι.injective (tor_gd_restrict_apply b W _))

end ResidueRank

section FlatLocus

/-- Fibral flatness at a fixed point whose fibre local ring is a field. -/
private theorem tor_gd_flatAt {X S : Scheme.{u}} (p : X ⟶ S) (ψ : X ⟶ X) (hψ : ψ ≫ p = p)
    [IsLocallyNoetherian X] [IsLocallyNoetherian S] [Flat p] (x : X)
    (hfld : IsField ((p.fiber (p (ψ x))).presheaf.stalk (p.asFiber (ψ x)))) :
    (ψ.stalkMap x).hom.Flat := by
  let R := S.presheaf.stalk (p (ψ x))
  let B := X.presheaf.stalk (ψ x)
  let M := X.presheaf.stalk x
  let _ : Algebra R B := (p.stalkMap (ψ x)).hom.toAlgebra
  let _ : Algebra B M := (ψ.stalkMap x).hom.toAlgebra
  let _ : Algebra R M := ((ψ.stalkMap x).hom.comp (p.stalkMap (ψ x)).hom).toAlgebra
  have : IsScalarTower R B M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalHom (algebraMap R B) := inferInstanceAs (IsLocalHom (p.stalkMap (ψ x)).hom)
  have : IsLocalHom (algebraMap B M) := inferInstanceAs (IsLocalHom (ψ.stalkMap x).hom)
  have hRM : Module.Flat R M := by
    have h1 : (p.stalkMap (ψ x) ≫ ψ.stalkMap x).hom.Flat := by
      rw [← Scheme.Hom.stalkMap_comp]
      have : Flat (ψ ≫ p) := by rw [hψ]; infer_instance
      exact Flat.stalkMap (ψ ≫ p) x
    exact h1
  have hq : IsField (B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B)) :=
    (AlgebraicGeometry.quotientStalkEquivFiberStalk p (ψ x)).toMulEquiv.isField hfld
  have hmax : ((IsLocalRing.maximalIdeal R).map (algebraMap R B)).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ hq
  have hfib : Module.Flat (B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B))
      (M ⧸ ((IsLocalRing.maximalIdeal R).map (algebraMap R B) • (⊤ : Submodule B M))) := by
    let _ : Field (B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B)) := Ideal.Quotient.field _
    exact Module.Flat.of_free
  exact (Module.flat_and_flat_of_flat_quotient_maximalIdeal_of_flat (R := R) (S := B) (S' := M)
    (M := M)).2

private theorem tor_gd_of_mono {X Y Z : Scheme.{u}} (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] (h : P (f ≫ g)) : P f := by
  have h1 : IsPullback (𝟙 X) f (f ≫ g) g :=
    ⟨⟨by rw [Category.id_comp]⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ c.fst)
      (fun c ↦ Category.comp_id _)
      (fun c ↦ by rw [← cancel_mono g, Category.assoc, c.condition])
      (fun c m h _ ↦ by rw [← h, Category.comp_id])⟩⟩
  exact MorphismProperty.of_isPullback h1 h

/-- A proper endomorphism is finite and flat over a neighbourhood of a totally fixed point. -/
private theorem tor_gd_locus {X Y : Scheme.{u}} (ψ : X ⟶ Y) [IsProper ψ]
    [LocallyOfFinitePresentation ψ] (x : X) (hx : ∀ y, ψ y = ψ x → y = x)
    (hfl : (ψ.stalkMap x).hom.Flat) (hqf : ψ.QuasiFiniteAt x) :
    ∃ W : Y.Opens, ψ x ∈ W ∧ IsFinite (ψ ∣_ W) ∧ Flat (ψ ∣_ W) := by
  let L : Set X := {y | IsFlatAt ψ.toLRSHom.toShHom y}
  have hL : IsOpen L := isOpen_setOf_isFlatAt ψ
  let W : Y.Opens := ⟨(ψ '' ((ψ.quasiFiniteLocus : Set X) ∩ L)ᶜ)ᶜ,
    (ψ.isClosedMap _ (ψ.quasiFiniteLocus.isOpen.inter hL).isClosed_compl).isOpen_compl⟩
  have hW : ∀ y, ψ y ∈ W → y ∈ ψ.quasiFiniteLocus ∧ y ∈ L := fun y hy ↦ by
    by_contra h
    exact hy ⟨y, h, rfl⟩
  have hrest : (ψ ∣_ W) ≫ W.ι = (ψ ⁻¹ᵁ W).ι ≫ ψ := morphismRestrict_ι ψ W
  refine ⟨W, ?_, ?_, ?_⟩
  · rintro ⟨y, hy, hyx⟩
    rw [hx y hyx] at hy
    exact hy ⟨hqf, hfl⟩
  · have hle : ψ ⁻¹ᵁ W ≤ ψ.quasiFiniteLocus := fun y hy ↦ (hW y hy).1
    have h1 : LocallyQuasiFinite ((ψ ∣_ W) ≫ W.ι) := by
      rw [hrest, ← X.homOfLE_ι hle, Category.assoc]
      infer_instance
    have : LocallyQuasiFinite (ψ ∣_ W) := tor_gd_of_mono @LocallyQuasiFinite _ W.ι h1
    exact IsFinite.of_isProper_of_locallyQuasiFinite _
  · refine tor_gd_of_mono @Flat _ W.ι ?_
    rw [hrest]
    exact flat_of_subset_setOf_isFlatAt ψ _ fun y hy ↦ (hW y hy).2

end FlatLocus

section Dimension

private theorem tor_gd_essFinite {k : Type u} [Field k] {X : Scheme.{u}}
    (pX : X ⟶ Spec (.of k)) [LocallyOfFiniteType pX] (x : X) :
    letI : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ pX.appTop ≫ X.Γevaluation x).hom.toAlgebra
    Algebra.EssFiniteType k (X.residueField x) := by
  let _ : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ pX.appTop ≫ X.Γevaluation x).hom.toAlgebra
  let φ₁ : k →+* (Spec (.of k)).residueField (pX x) :=
    (Scheme.Spec.residueFieldIsoOfField (pX x)).inv.hom
  let φ₂ : (Spec (.of k)).residueField (pX x) →+* X.residueField x :=
    (pX.residueFieldMap x).hom
  have h₁ : φ₁.EssFiniteType :=
    (RingHom.FiniteType.of_surjective φ₁
      (Scheme.Spec.residueFieldIsoOfField (pX x)).symm.commRingCatIsoToRingEquiv.surjective).essFiniteType
  have h₂ : φ₂.EssFiniteType :=
    RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap pX x)
  have hcomp : φ₂.comp φ₁ = algebraMap k (X.residueField x) :=
    congrArg CommRingCat.Hom.hom (pX.residueFieldIsoOfField_inv_residueFieldMap x)
  exact RingHom.essFiniteType_algebraMap.mp (hcomp ▸ RingHom.EssFiniteType.comp h₁ h₂)

/-- Dimension of an integral scheme with a smooth open part of relative dimension `n`. -/
private theorem tor_gd_dim {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [IsIntegral X] (n : ℕ) (U : X.Opens) (x : X) (hx : x ∈ U)
    [SmoothOfRelativeDimension n (U.ι ≫ s)] :
    topologicalKrullDim X = n := by
  let z : U.toScheme := ⟨x, hx⟩
  have : Nonempty U.toScheme := ⟨z⟩
  have h1 := topologicalKrullDim_eq_of_isOpen k X s U U.isOpen ⟨x, hx⟩
  have : LocallyOfFiniteType (U.ι ≫ s) := inferInstance
  have h2 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k U.toScheme (U.ι ≫ s) z
  have h3 := fiberDimensionAt_eq_of_smoothOfRelativeDimension (U.ι ≫ s) n z
  let g := U.ι ≫ s
  have hsub : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have huniv : g ⁻¹' {g z} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim (α := Spec (CommRingCat.of k)) _ _
  let e : g.fiber (g z) ≃ₜ U.toScheme :=
    (g.fiberHomeo (g z)).trans ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ _))
  have he : e (g.asFiber z) = z := g.fiberι_asFiber z
  have h4 := topologicalKrullDimAt_eq_of_homeomorph e (g.asFiber z)
  rw [he] at h4
  exact h1.trans (h2.trans (h4.symm.trans h3))

/-- The residue field at the generic point has a transcendence basis of the right size. -/
private theorem tor_gd_trdeg {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [IsIntegral X] (n : ℕ) (hd : topologicalKrullDim X = n) :
    letI : Algebra k (X.residueField (genericPoint X)) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop ≫ X.Γevaluation (genericPoint X)).hom.toAlgebra
    ∃ t : Fin n → X.residueField (genericPoint X), IsTranscendenceBasis k t := by
  let _ : Algebra k (X.residueField (genericPoint X)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop ≫ X.Γevaluation (genericPoint X)).hom.toAlgebra
  have h1 := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X s (genericPoint X)
  rw [← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X s, hd] at h1
  have h2 : ringKrullDim (X.presheaf.stalk (genericPoint X)) = 0 :=
    ringKrullDim_eq_zero_of_field X.functionField
  rw [h2, add_zero] at h1
  have h3 : Cardinal.toENat (Algebra.trdeg k (X.residueField (genericPoint X))) = (n : ℕ∞) := by
    exact_mod_cast h1.symm
  have h4 : Algebra.trdeg k (X.residueField (genericPoint X)) = n :=
    Cardinal.toENat_eq_natCast.mp h3
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis k (X.residueField (genericPoint X))
  have h5 : Cardinal.mk T = n := by rw [hT.cardinalMk_eq_trdeg, h4]
  have : Fintype T := (Cardinal.lt_aleph0_iff_fintype.mp (h5 ▸ Cardinal.natCast_lt_aleph0)).some
  have h6 : Fintype.card T = n := by
    rw [Cardinal.mk_fintype] at h5; exact_mod_cast h5
  let e : Fin n ≃ T := (Fintype.equivFinOfCardEq h6).symm
  exact ⟨fun i ↦ (e i : X.residueField (genericPoint X)), hT.comp_equiv e⟩

/-- The residue field map of a power Frobenius is the power map. -/
private theorem tor_gd_frob_residue {X : Scheme.{u}} {q : ℕ} {f : X ⟶ X} (hf : IsPowerFrobenius q f)
    (x : X) (y : X.residueField (f x)) :
    f.residueFieldMap x y = ((X.residueFieldCongr (hf.1 x)).hom y) ^ q := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq b
  have hxU : x ∈ U := by rw [← hf.1 x]; exact hU
  have h1 : f.residueFieldMap x (X.evaluation U (f x) hU s) =
      X.evaluation (f ⁻¹ᵁ U) x hU (f.app U s) := Scheme.evaluation_naturality_apply f x hU s
  have hle : U ≤ f ⁻¹ᵁ U := fun y hy ↦ show f y ∈ U by rw [hf.1]; exact hy
  have h2 : X.evaluation (f ⁻¹ᵁ U) x hU (f.app U s) =
      X.evaluation U x hxU (f.appLE U U hle s) := by
    have : f.appLE U U hle = f.app U ≫ X.presheaf.map (homOfLE hle).op := rfl
    rw [this, CommRingCat.comp_apply]
    exact congrArg (X.residue x) (X.presheaf.germ_res_apply (homOfLE hle) x hxU _).symm
  have h3 : (X.residueFieldCongr (hf.1 x)).hom (X.evaluation U (f x) hU s) =
      X.evaluation U x hxU s := by
    have aux : ∀ (w : X) (h : w = x) (hw : w ∈ U), (X.residueFieldCongr h).hom
        (X.evaluation U w hw s) = X.evaluation U x hxU s := by
      rintro w rfl hw; rfl
    exact aux _ (hf.1 x) hU
  refine h1.trans (h2.trans ?_)
  rw [hf.2 U s, map_pow]
  exact congrArg (· ^ q) h3.symm

/-- The residue degree of Frobenius at the generic point of a variety over a finite field. -/
private theorem tor_gd_frob_degree {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsIntegral X] (n q : ℕ)
    (hd : topologicalKrullDim X = n) (hq : Nat.card k = q) {f : X ⟶ X}
    (hf : IsPowerFrobenius q f) : f.residueDegree (genericPoint X) = q ^ n := by
  let η := genericPoint X
  let _ : Algebra k (X.residueField η) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop ≫ X.Γevaluation η).hom.toAlgebra
  have : Algebra.EssFiniteType k (X.residueField η) := tor_gd_essFinite s η
  obtain ⟨t, ht⟩ := tor_gd_trdeg s n hd
  let _ : Algebra (X.residueField (f η)) (X.residueField η) := (f.residueFieldMap η).hom.toAlgebra
  exact tor_gd_frob q n hq t ht (X.residueFieldCongr (hf.1 η)).commRingCatIsoToRingEquiv
    (tor_gd_frob_residue hf η)

end Dimension

section SpecialFibre

/-- Points of a fibre product with a common residue point specialise as in the fibre. -/
private theorem tor_gd_fiber_field {X S T : Scheme.{u}} {P : Scheme.{u}} {p : X ⟶ S} {r : T ⟶ S}
    {a : P ⟶ X} {t : P ⟶ T} (H : IsPullback a t p r) [Smooth p] [QuasiCompact p]
    [GeometricallyConnected p] [IsIntegral P] (hr : ∀ w : T, r w = p (a (genericPoint P))) :
    IsField ((p.fiber (p (a (genericPoint P)))).presheaf.stalk
      (p.asFiber (a (genericPoint P)))) := by
  let ξ := a (genericPoint P)
  let G := p.fiber (p ξ)
  let g : G ⟶ Spec (S.residueField (p ξ)) := p.fiberToSpecResidueField (p ξ)
  have hsq : IsPullback (p.fiberι (p ξ)) g p (S.fromSpecResidueField (p ξ)) :=
    IsPullback.of_hasPullback _ _
  have : Smooth g := MorphismProperty.of_isPullback (P := @Smooth) hsq inferInstance
  have : QuasiCompact g := MorphismProperty.of_isPullback (P := @QuasiCompact) hsq inferInstance
  have : GeometricallyConnected g :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) hsq inferInstance
  have : ConnectedSpace G := GeometricallyConnected.connectedSpace_of_subsingleton g
  have : IsIntegral G := tor_gf_isIntegral (k := S.residueField (p ξ)) g
  have hsp (z : G) : p.asFiber ξ ⤳ z := by
    rw [← (p.fiberι (p ξ)).isEmbedding.isInducing.specializes_iff, Scheme.Hom.fiberι_asFiber]
    have h1 : p (p.fiberι (p ξ) z) = p ξ := (p.fiberHomeo (p ξ) z).2
    have h2 : p.fiberι (p ξ) z ∈ Set.range a := by
      obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback H _ (t (genericPoint P))
        (h1.trans (hr _).symm)
      exact ⟨w, hw⟩
    obtain ⟨w, hw⟩ := h2
    rw [← hw]
    exact ((genericPoint_spec P).specializes (Set.mem_univ w)).map a.continuous
  have he : p.asFiber ξ = genericPoint G :=
    ((hsp _).antisymm ((genericPoint_spec G).specializes (Set.mem_univ _))).eq
  change IsField (G.presheaf.stalk (p.asFiber ξ))
  rw [he]
  exact Field.toIsField G.functionField

/-- A smooth morphism has a relative dimension near every point. This is the argument of
`Smooth.exists_smoothOfRelativeDimension_nbhd` in StacksFrontier, whose module is not compiled. -/
private theorem tor_gd_nbhd {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ ∃ n : ℕ, SmoothOfRelativeDimension n (V.ι ≫ f) := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ := Smooth.exists_isStandardSmooth f x
  obtain ⟨n, hn⟩ : ∃ n, (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n := by
    let := (f.appLE U V e).hom.toAlgebra
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hf.toAlgebra.out
    exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have : (RingHom.toMorphismProperty
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n))).RespectsIso :=
    RingHom.toMorphismProperty_respectsIso_iff.mp
      (HasRingHomProperty.isLocal_ringHomProperty (@SmoothOfRelativeDimension n)).respectsIso
  have h : SmoothOfRelativeDimension n (f.resLE U V e) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)]
    exact (MorphismProperty.arrow_mk_iso_iff (RingHom.toMorphismProperty
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)))
      (arrowResLEAppIso f U V e)).mpr
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hn)
  refine ⟨V, hx, n, ?_⟩
  rw [← Scheme.Hom.resLE_comp_ι f e]
  exact inferInstanceAs (SmoothOfRelativeDimension (n + 0) _)

/-- Relative dimension of a base change near a point. -/
private theorem tor_gd_dim_base {k : Type u} [Field k] {X S P : Scheme.{u}} {p : X ⟶ S}
    {r : Spec (CommRingCat.of k) ⟶ S} {a : P ⟶ X} {t : P ⟶ Spec (CommRingCat.of k)}
    (H : IsPullback a t p r) [LocallyOfFiniteType t] [IsIntegral P] (n : ℕ) (U : X.Opens)
    [hU : SmoothOfRelativeDimension n (U.ι ≫ p)] (x : P) (hx : a x ∈ U) :
    topologicalKrullDim P = n := by
  have h1 : IsPullback (a ∣_ U) ((a ⁻¹ᵁ U).ι ≫ t) (U.ι ≫ p) r :=
    (isPullback_morphismRestrict a U).paste_vert H
  have : SmoothOfRelativeDimension n ((a ⁻¹ᵁ U).ι ≫ t) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) h1 hU
  exact tor_gd_dim t n (a ⁻¹ᵁ U) x hx

/-- A finite surjective endomorphism of an integral scheme fixes the generic point and nothing
else lies over it. -/
private theorem tor_gd_generic_fixed {V : Scheme.{u}} [IsIntegral V] (φ : V ⟶ V) [IsFinite φ]
    (hs : Function.Surjective φ) : φ (genericPoint V) = genericPoint V ∧
      ∀ x, φ x = φ (genericPoint V) → x = genericPoint V := by
  have hη (z : V) : genericPoint V ⤳ z := (genericPoint_spec V).specializes (Set.mem_univ z)
  refine ⟨?_, fun x hx ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hs (genericPoint V)
    have h1 : φ (genericPoint V) ⤳ genericPoint V := by
      have := (hη y).map φ.continuous
      rwa [hy] at this
    exact (h1.antisymm (hη _)).eq
  · have hd := φ.isDiscrete_preimage_singleton (φ (genericPoint V))
    obtain ⟨U, hU, hUy⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd x hx
    have hxU : x ∈ U := (hUy.ge rfl).1
    have h2 : genericPoint V ∈ U ∩ φ ⁻¹' {φ (genericPoint V)} := ⟨(hη x).mem_open hU hxU, rfl⟩
    rw [hUy] at h2
    exact (Set.mem_singleton_iff.mp h2).symm

private theorem tor_gd_endo_isPullback {X S P T : Scheme.{u}} {p : X ⟶ S} {r : T ⟶ S} {a : P ⟶ X}
    {t : P ⟶ T} (H : IsPullback a t p r) {ψ : X ⟶ X} (hψ : ψ ≫ p = p) {f : P ⟶ P}
    (hfa : f ≫ a = a ≫ ψ) (hft : f ≫ t = t) : IsPullback a f ψ a :=
  IsPullback.of_bot (by rw [hft, hψ]; exact H) hfa.symm H

end SpecialFibre

/-! ### Section B.5.1: the geometric generic fibre -/

section GenericFibre

variable (F : Type u) [Field F] [NumberField F] (Ω : Type u) [Field Ω] [Algebra F Ω]

/-- Paper: Complete §B.5.1, p. 613. The structure morphism of `V = 𝒳_{F̄}` over `F̄`. -/
@[expose] def geomGenericFiberMap (X : SmoothProjectiveFullLambdaScheme F) :
    geomGenericFiber F Ω X.scheme ⟶ Spec (CommRingCat.of Ω) :=
  pullback.snd (X.scheme ↘ specA F) (specOmegaToSpecA F Ω)

variable [IsAlgClosure F Ω]

/-- Paper: Complete §B.5.1, p. 613. The geometric generic fibre is a proper variety. -/
theorem geomGenericFiber_isProperVariety (X : SmoothProjectiveFullLambdaScheme F) :
    IsProperVariety Ω (geomGenericFiberMap F Ω X) := by
  have hsq := IsPullback.of_hasPullback (X.scheme ↘ specA F) (specOmegaToSpecA F Ω)
  have hs : Smooth (geomGenericFiberMap F Ω X) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (self := smooth_isStableUnderBaseChange) hsq X.smooth
  have hp : IsProper (geomGenericFiberMap F Ω X) :=
    MorphismProperty.of_isPullback (P := @IsProper) hsq X.isProper
  have hc : GeometricallyConnected (geomGenericFiberMap F Ω X) :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) hsq X.geometricallyConnected
  have : ConnectedSpace (geomGenericFiber F Ω X.scheme) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (geomGenericFiberMap F Ω X)
  have : IsIntegral (geomGenericFiber F Ω X.scheme) :=
    tor_gf_isIntegral (geomGenericFiberMap F Ω X)
  have : IsVariety Ω (geomGenericFiberMap F Ω X) := {}
  exact {}

/-- Paper: Complete §B.5.1, p. 613. The geometric generic fibre has finite dimension `d`. -/
theorem exists_geomGenericFiber_dim (X : SmoothProjectiveFullLambdaScheme F) :
    ∃ d : ℕ, topologicalKrullDim (geomGenericFiber F Ω X.scheme) = d := by
  have := geomGenericFiber_isProperVariety F Ω X
  exact tor_gf_exists_dim (geomGenericFiberMap F Ω X)

/-- Paper: Complete §B.5.1, equation (B.5.1.1), p. 613. The equality `ψ_v^* H ≡ q_v H` up to numerical equivalence:
for the pullback `H` to `V` of a line bundle on `𝒳`, the degree of `ψ_v^* H` on every proper curve
`c : C ⟶ V` is `q_v` times the degree of `H`.

Deviation: the manuscript states this for a relatively ample line bundle. Its argument, in which
`ψ_v` induces the `q_v`-power Frobenius on the `v`-fibre, applies to every line bundle on `𝒳`. This
general identity is kept as a helper; the printed polarization statement, with the ampleness
hypothesis, is `lineDegree_psi_of_isAmple`, and the degree and ampleness assertions of the same page
are `genericDegree` and `genericAmplification`. -/
theorem lineDegree_psi (X : SmoothProjectiveFullLambdaScheme F) (v : HeightOneSpectrum (𝓞 F))
    (H : X.scheme.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.scheme.presheaf
      X.scheme.ringCatSheaf.property H]
    {C : Scheme.{u}} (c : C ⟶ geomGenericFiber F Ω X.scheme)
    (hC : IsCurve Ω (c ≫ geomGenericFiberMap F Ω X))
    (hproper : IsProper (c ≫ geomGenericFiberMap F Ω X)) :
    let j := pullback.fst (X.scheme ↘ specA F) (specOmegaToSpecA F Ω)
    let ψ := geomGenericFiberEndo F Ω (X.lambda.psi (primeIdeal v))
    lineDegree (c ≫ geomGenericFiberMap F Ω X)
        ((Scheme.Modules.pullback (c ≫ ψ ≫ j)).obj H) =
      Ideal.absNorm v.asIdeal * lineDegree (c ≫ geomGenericFiberMap F Ω X)
        ((Scheme.Modules.pullback (c ≫ j)).obj H) := by
  sorry

/-- Paper: Complete §B.5.1, p. 613. The endomorphism of `V` induced by each lift `ψ_v` is finite
and surjective. -/
theorem geomGenericFiberEndo_finite_surjective (X : SmoothProjectiveFullLambdaScheme F)
    (v : HeightOneSpectrum (𝓞 F)) :
    IsFinite (geomGenericFiberEndo F Ω (X.lambda.psi (primeIdeal v))) ∧
      Function.Surjective (geomGenericFiberEndo F Ω (X.lambda.psi (primeIdeal v))) := by
  let p := X.scheme ↘ specA F
  let q := specOmegaToSpecA F Ω
  let j : geomGenericFiber F Ω X.scheme ⟶ X.scheme := pullback.fst p q
  let s : geomGenericFiber F Ω X.scheme ⟶ specOmega Ω := pullback.snd p q
  let ψ : X.scheme ⟶ X.scheme := (X.lambda.psi (primeIdeal v)).asHom.left
  let φ := geomGenericFiberEndo F Ω (X.lambda.psi (primeIdeal v))
  have hp : IsProper p := X.isProper
  have hψ : ψ ≫ p = p := Over.w (X.lambda.psi (primeIdeal v)).asHom
  have hφj : φ ≫ j = j ≫ ψ := pullback.lift_fst _ _ _
  have hφs : φ ≫ s = s := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have H : IsPullback j s p q := IsPullback.of_hasPullback _ _
  have hψp : IsProper ψ := by
    have : IsProper (ψ ≫ p) := by rw [hψ]; exact hp
    exact IsProper.of_comp ψ p
  have hs : IsProper s := MorphismProperty.of_isPullback (P := @IsProper) H hp
  have hφp : IsProper φ := by
    have : IsProper (φ ≫ s) := by rw [hφs]; exact hs
    exact IsProper.of_comp φ s
  let vp : specA F := (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 F))
  have hvr : vp ∈ Set.range (specResidueToSpecA F v) := by
    have h := range_comap_of_surjective _ (Ideal.Quotient.mk v.asIdeal)
      Ideal.Quotient.mk_surjective
    have h2 : vp ∈ PrimeSpectrum.zeroLocus (RingHom.ker (Ideal.Quotient.mk v.asIdeal)) := by
      rw [Ideal.mk_ker]; exact le_refl v.asIdeal
    rw [← h] at h2
    exact h2
  have hlqf : LocallyQuasiFinite φ := by
    refine tor_es_lqf H ψ hψ φ hφj hφs fun z ↦ tor_es_generic p ψ hψ vp (fun x hx ↦
      tor_es_fix F _ v _ (X.lambda.frobenius v) x (by rw [← hx] at hvr; exact hvr)) _ ?_
    have h1 : p (j z) = q (s z) := by
      rw [← Scheme.Hom.comp_apply, H.w, Scheme.Hom.comp_apply]
    rw [h1]
    exact tor_es_spec F Ω v _
  refine ⟨IsFinite.of_isProper_of_locallyQuasiFinite φ, ?_⟩
  have hvar := geomGenericFiber_isProperVariety F Ω X
  have : IsIntegral (geomGenericFiber F Ω X.scheme) := hvar.toIsVariety.toIsIntegral
  obtain ⟨d, hd⟩ := exists_geomGenericFiber_dim F Ω X
  refine tor_es_surj d hd φ φ.continuous φ.isClosedMap fun x y hxy he ↦ ?_
  have hd := φ.isDiscrete_preimage_singleton (φ x)
  obtain ⟨U, hU, hUy⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd y he.symm
  have hyU : y ∈ U := (hUy.ge rfl).1
  have hxy : x ∈ U ∩ φ ⁻¹' {φ x} := ⟨hxy.mem_open hU hyU, rfl⟩
  rw [hUy] at hxy
  rw [Set.mem_singleton_iff.mp hxy]

/-- Paper: Complete §B.5.1, equation (B.5.1.1), p. 613. The printed polarization identity: for a
relatively ample line bundle `H` on `𝒳` (the base `Spec 𝓞_F` is affine, so this is ampleness of `H`
on `𝒳`), the degree of `ψ_v^* H` on every proper curve `c : C ⟶ V` is `q_v` times the degree of
`H`. See `lineDegree_psi` for the general identity. -/
theorem lineDegree_psi_of_isAmple (X : SmoothProjectiveFullLambdaScheme F)
    (v : HeightOneSpectrum (𝓞 F)) (H : X.scheme.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.scheme.presheaf
      X.scheme.ringCatSheaf.property H]
    (_hH : Scheme.Modules.IsAmple X.scheme H)
    {C : Scheme.{u}} (c : C ⟶ geomGenericFiber F Ω X.scheme)
    (hC : IsCurve Ω (c ≫ geomGenericFiberMap F Ω X))
    (hproper : IsProper (c ≫ geomGenericFiberMap F Ω X)) :
    let j := pullback.fst (X.scheme ↘ specA F) (specOmegaToSpecA F Ω)
    let ψ := geomGenericFiberEndo F Ω (X.lambda.psi (primeIdeal v))
    lineDegree (c ≫ geomGenericFiberMap F Ω X)
        ((Scheme.Modules.pullback (c ≫ ψ ≫ j)).obj H) =
      Ideal.absNorm v.asIdeal * lineDegree (c ≫ geomGenericFiberMap F Ω X)
        ((Scheme.Modules.pullback (c ≫ j)).obj H) :=
  lineDegree_psi F Ω X v H c hC hproper

/-- Paper: Complete §B.5.1, p. 613. If `V` has dimension `d`, the endomorphism `ψ_v` of `V` is finite,
fixes the generic point of `V`, and its residue degree there is `q_v ^ d` (so it has degree `q_v ^ d`;
on `ℙ¹ × ℙ¹` at `v = 2` the degree is `4`). -/
theorem genericDegree (X : SmoothProjectiveFullLambdaScheme F) (v : HeightOneSpectrum (𝓞 F))
    (d : ℕ) (hd : topologicalKrullDim (geomGenericFiber F Ω X.scheme) = d) :
    let V := geomGenericFiber F Ω X.scheme
    let ψ := geomGenericFiberEndo F Ω (X.lambda.psi (primeIdeal v))
    IsFinite ψ ∧ ∀ η : V, IsGenericPoint η (Set.univ : Set V) →
      ψ η = η ∧ ψ.residueDegree η = Ideal.absNorm v.asIdeal ^ d := by
  intro V φ
  obtain ⟨hfin, hsurj⟩ := geomGenericFiberEndo_finite_surjective F Ω X v
  refine ⟨hfin, fun η hη ↦ ?_⟩
  let p := X.scheme ↘ specA F
  let q := specOmegaToSpecA F Ω
  let r := specResidueToSpecA F v
  let j : V ⟶ X.scheme := pullback.fst p q
  let s : V ⟶ specOmega Ω := pullback.snd p q
  let P := residueFiber F X.scheme v
  let a : P ⟶ X.scheme := pullback.fst p r
  let t : P ⟶ specResidue F v := pullback.snd p r
  let ψ : X.scheme ⟶ X.scheme := (X.lambda.psi (primeIdeal v)).asHom.left
  let f : P ⟶ P := residueFiberEndo F (X.lambda.psi (primeIdeal v)) v
  have hf : IsPowerFrobenius (Ideal.absNorm v.asIdeal) f := X.lambda.frobenius v
  have hp : IsProper p := X.isProper
  have hps : Smooth p := X.smooth
  have hpc : GeometricallyConnected p := X.geometricallyConnected
  have hψ : ψ ≫ p = p := Over.w (X.lambda.psi (primeIdeal v)).asHom
  have HV : IsPullback j s p q := IsPullback.of_hasPullback _ _
  have HP : IsPullback a t p r := IsPullback.of_hasPullback _ _
  have hvar := geomGenericFiber_isProperVariety F Ω X
  have hVint : IsIntegral V := hvar.toIsVariety.toIsIntegral
  have hVft : LocallyOfFiniteType s :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) HV inferInstance
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hfk : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hts : Smooth t := MorphismProperty.of_isPullback (P := @Smooth) HP inferInstance
  have htq : QuasiCompact t := MorphismProperty.of_isPullback (P := @QuasiCompact) HP inferInstance
  have htc : GeometricallyConnected t :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) HP inferInstance
  have hsub : Subsingleton (specResidue F v) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (𝓞 F ⧸ v.asIdeal)))
  have : Nonempty (specResidue F v) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (𝓞 F ⧸ v.asIdeal)))
  have : ConnectedSpace P := GeometricallyConnected.connectedSpace_of_subsingleton t
  let t' : P ⟶ Spec (CommRingCat.of (𝓞 F ⧸ v.asIdeal)) := t
  have hts' : Smooth t' := hts
  have htq' : QuasiCompact t' := htq
  have hPint : IsIntegral P := tor_gf_isIntegral t'
  have hη' : η = genericPoint V := (genericPoint_spec V).eq hη |>.symm
  subst hη'
  obtain ⟨hfix, huniq⟩ := tor_gd_generic_fixed φ hsurj
  refine ⟨hfix, ?_⟩
  -- the generic point of the special fibre
  let ξ : X.scheme := a (genericPoint P)
  have hpa (w : P) : p (a w) = r (t w) := by
    rw [← Scheme.Hom.comp_apply, HP.w, Scheme.Hom.comp_apply]
  have hψfix (x : X.scheme) (hx : p x ∈ Set.range r) : ψ x = x :=
    tor_es_fix F _ v _ (X.lambda.frobenius v) x hx
  have hξr : p ξ ∈ Set.range r := ⟨_, (hpa _).symm⟩
  have hξ : ψ ξ = ξ := hψfix ξ hξr
  have hψu (y : X.scheme) (hy : ψ y = ψ ξ) : y = ξ := by
    have h1 : p y = p ξ := by
      have h2 := congrArg p hy
      rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hψ] at h2
    rw [← hψfix y (h1 ▸ hξr), hy, hξ]
  have : IsLocallyNoetherian (specA F) := inferInstanceAs (IsLocallyNoetherian (Spec _))
  have : IsLocallyNoetherian X.scheme := LocallyOfFiniteType.isLocallyNoetherian p
  have hψp : IsProper ψ := by
    have : IsProper (ψ ≫ p) := by rw [hψ]; exact hp
    exact IsProper.of_comp ψ p
  have hψfp : LocallyOfFinitePresentation ψ := by
    have : LocallyOfFinitePresentation (ψ ≫ p) := by rw [hψ]; infer_instance
    exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hfld := tor_gd_fiber_field HP fun w ↦
    (congrArg r (Subsingleton.elim w _)).trans (hpa (genericPoint P)).symm
  have hfl : (ψ.stalkMap ξ).hom.Flat := tor_gd_flatAt p ψ hψ ξ (by rw [hξ]; exact hfld)
  obtain ⟨W, hξW, _, _⟩ := tor_gd_locus ψ ξ hψu hfl (tor_es_qf ψ ξ hψu)
  rw [hξ] at hξW
  -- the geometric generic point specialises to `ξ`
  have hjξ : j (genericPoint V) ⤳ ξ := by
    have h1 : p (j (genericPoint V)) ⤳ p ξ := by
      have h2 : p (j (genericPoint V)) = q (s (genericPoint V)) := by
        rw [← Scheme.Hom.comp_apply, HV.w, Scheme.Hom.comp_apply]
      have h3 : p ξ = (show specA F from (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 F))) := by
        rw [hpa]
        let w : PrimeSpectrum (𝓞 F ⧸ v.asIdeal) := t (genericPoint P)
        have hb : w.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
        refine PrimeSpectrum.ext ?_
        change Ideal.comap (Ideal.Quotient.mk v.asIdeal) w.asIdeal = v.asIdeal
        rw [hb]
        exact Ideal.mk_ker
      rw [h2, h3]
      exact tor_es_spec F Ω v _
    obtain ⟨ζ, hζ, hpζ⟩ := (Flat.generalizingMap p) h1
    obtain ⟨z, rfl, _⟩ := Scheme.exists_preimage_of_isPullback HV ζ (s (genericPoint V))
      (hpζ.trans (by rw [← Scheme.Hom.comp_apply, HV.w, Scheme.Hom.comp_apply]))
    exact (((genericPoint_spec V).specializes (Set.mem_univ z)).map j.continuous).trans hζ
  -- compare ranks
  have HVφ : IsPullback j φ ψ j := tor_gd_endo_isPullback HV hψ (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _))
  have HPf : IsPullback a f ψ a := tor_gd_endo_isPullback HP hψ (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _))
  have hjW : j (genericPoint V) ∈ W := hjξ.mem_open W.isOpen hξW
  have e1 := tor_gd_base HVφ W (genericPoint V) hfix huniq (by rw [hfix]; exact hjW)
  have hfg : f (genericPoint P) = genericPoint P := hf.1 _
  have e2 := tor_gd_base HPf W (genericPoint P) hfg
    (fun x hx ↦ by rwa [hf.1, hf.1] at hx) (by rw [hfg]; exact hξW)
  have hlc := (ψ ∣_ W).isLocallyConstant_finrank
  have e3 : (ψ ∣_ W).finrank ⟨j (φ (genericPoint V)), by rw [hfix]; exact hjW⟩ =
      (ψ ∣_ W).finrank ⟨a (f (genericPoint P)), by rw [hfg]; exact hξW⟩ := by
    have h5 : (⟨j (φ (genericPoint V)), by rw [hfix]; exact hjW⟩ : W.toScheme) ⤳
        ⟨a (f (genericPoint P)), by rw [hfg]; exact hξW⟩ := by
      refine W.ι.isEmbedding.isInducing.specializes_iff.mp ?_
      change j (φ (genericPoint V)) ⤳ a (f (genericPoint P))
      rw [hfix, hfg]
      exact hjξ
    exact h5.mem_open (hlc.isOpen_fiber _) rfl
  -- dimensions
  obtain ⟨U, hξU, n, hU⟩ := tor_gd_nbhd p ξ
  let s' : V ⟶ Spec (CommRingCat.of Ω) := s
  have : LocallyOfFiniteType s' := hVft
  have hdV := tor_gd_dim_base (t := s') (r := q) HV n U (genericPoint V) (hjξ.mem_open U.isOpen hξU)
  have hdP := tor_gd_dim_base (t := t') (r := r) HP n U (genericPoint P) hξU
  have hnd : n = d := by
    have h6 := hdV.symm.trans hd
    exact_mod_cast h6
  subst hnd
  rw [e1, e3, ← e2]
  exact tor_gd_frob_degree t' n _ hdP
    (Ideal.absNorm_eq_natCard v.asIdeal).symm hf

/-- Paper: Complete §B.5.1, p. 613. For a relatively ample line bundle `H` on `𝒳`, `ψ_v^* H - H` is
ample on `V`: there is an ample line bundle `L` on `V` with `L ⊗ H|_V ≅ ψ_v^* H|_V`. (On `ℙ¹` with
`H = 𝒪(1)` and `v = 2` the difference is `𝒪(1)`.) -/
theorem genericAmplification (X : SmoothProjectiveFullLambdaScheme F)
    (v : HeightOneSpectrum (𝓞 F)) (H : X.scheme.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.scheme.presheaf
      X.scheme.ringCatSheaf.property H]
    (hH : Scheme.Modules.IsAmple X.scheme H) :
    let V := geomGenericFiber F Ω X.scheme
    let j := pullback.fst (X.scheme ↘ specA F) (specOmegaToSpecA F Ω)
    let ψ := geomGenericFiberEndo F Ω (X.lambda.psi (primeIdeal v))
    ∃ (L : V.Modules) (_ : AlgebraicGeometry.SheafOfModules.IsInvertible V.presheaf
      V.ringCatSheaf.property L), Scheme.Modules.IsAmple V L ∧
      Nonempty ((Stacks.RelativeVeryAmple.tensorModules V L ((Scheme.Modules.pullback j).obj H)) ≅
        (Scheme.Modules.pullback (ψ ≫ j)).obj H) := by
  sorry

/-- Paper: Complete Proposition B.5.1.1, p. 613. If `χ(V, 𝒪_V) ≠ 0`, then `V` is of Fano type. -/
theorem isFanoType_of_euler_ne_zero (X : SmoothProjectiveFullLambdaScheme F)
    (h : structureSheafEuler (geomGenericFiberMap F Ω X) ≠ 0) :
    IsFanoType (geomGenericFiberMap F Ω X) := by
  sorry

/-- Paper: Complete Proposition B.5.1.1, p. 613. If `χ(V, 𝒪_V) ≠ 0`, then `V` is rationally
connected. -/
theorem isRationallyConnected_of_euler_ne_zero (X : SmoothProjectiveFullLambdaScheme F)
    (h : structureSheafEuler (geomGenericFiberMap F Ω X) ≠ 0) :
    IsRationallyConnected (geomGenericFiberMap F Ω X) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  exact (isFanoType_of_euler_ne_zero F Ω X h).isRationallyConnected

/-- Paper: Complete Proposition B.5.1.1, p. 613. If `χ(V, 𝒪_V) ≠ 0`, then `V` has trivial
geometric étale fundamental group. -/
theorem isEtaleSimplyConnected_of_euler_ne_zero (X : SmoothProjectiveFullLambdaScheme F)
    (h : structureSheafEuler (geomGenericFiberMap F Ω X) ≠ 0) :
    IsEtaleSimplyConnected (geomGenericFiber F Ω X.scheme) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  exact (isFanoType_of_euler_ne_zero F Ω X h).isEtaleSimplyConnected

/-- Paper: Complete Proposition B.5.1.1, proof, p. 613. Diagonal Hodge numbers give
`χ(V, 𝒪_V) = 1`. -/
theorem euler_eq_one_of_hasDiagonalHodge (X : SmoothProjectiveFullLambdaScheme F)
    (h : HasDiagonalHodge (geomGenericFiberMap F Ω X)) :
    structureSheafEuler (geomGenericFiberMap F Ω X) = 1 := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have := geomGenericFiber_isProperVariety F Ω X
  have hz (n : ℕ) (hn : n ≠ 0) : Module.finrank Ω (cohomologyOverField Ω
      (geomGenericFiberMap F Ω X)
      (SheafOfModules.unit (geomGenericFiber F Ω X.scheme).ringCatSheaf) n) = 0 := by
    have h0 := h 0 n hn.symm
    rw [Nat.cast_zero] at h0
    obtain ⟨e⟩ := tor_gf_finrank_congr (geomGenericFiberMap F Ω X)
      (Scheme.Hom.relativeDifferentialFormsZeroIso (geomGenericFiberMap F Ω X)) n
    rw [← e.finrank_eq]
    exact Module.finrank_zero_of_subsingleton
  unfold structureSheafEuler sheafEuler
  rw [finsum_eq_single _ 0 fun n hn ↦ by rw [hz n hn, Nat.cast_zero, mul_zero]]
  rw [tor_gf_finrank_zero (geomGenericFiberMap F Ω X), pow_zero, one_mul, Nat.cast_one]

/-- Paper: Complete Proposition B.5.1.1, p. 613. The three conclusions hold in particular if the
Hodge numbers are diagonal. -/
theorem positivity_of_hasDiagonalHodge (X : SmoothProjectiveFullLambdaScheme F)
    (h : HasDiagonalHodge (geomGenericFiberMap F Ω X)) :
    IsFanoType (geomGenericFiberMap F Ω X) ∧ IsRationallyConnected (geomGenericFiberMap F Ω X) ∧
      IsEtaleSimplyConnected (geomGenericFiber F Ω X.scheme) := by
  have hχ : structureSheafEuler (geomGenericFiberMap F Ω X) ≠ 0 := by
    rw [euler_eq_one_of_hasDiagonalHodge F Ω X h]
    exact one_ne_zero
  exact ⟨isFanoType_of_euler_ne_zero F Ω X hχ, isRationallyConnected_of_euler_ne_zero F Ω X hχ,
    isEtaleSimplyConnected_of_euler_ne_zero F Ω X hχ⟩

/-- Paper: Complete §B.5.1, p. 613. If `F` has no CM subfield, the Hodge numbers of `V` are
diagonal, by Theorem B.4.2.1.

Deviation: stated on `V` itself instead of `V_ℂ`. The proof in `CohomologyDetection.lean`
(`hodge_vanishing_of_jointInputs`) still takes the comparison data `JointGeometricInputs` as a
hypothesis, which the manuscript obtains from the literature. -/
theorem hasDiagonalHodge_of_noCMSubfield (hF : ¬ ContainsCMSubfield F)
    (X : SmoothProjectiveFullLambdaScheme F) :
    HasDiagonalHodge (geomGenericFiberMap F Ω X) := by
  sorry

/-! ### Section B.5.2: toricity -/

/-- Paper: Complete Theorem B.5.2.1, p. 614. If `V` has dimension at most `n` and trivial étale
fundamental group, it is toric under the lifting conjecture in dimension at most `n`. -/
theorem isToric_of_isEtaleSimplyConnected {n : ℕ} (hAWZ : AWZInDimension.{u} n)
    (X : SmoothProjectiveFullLambdaScheme F)
    (hdim : topologicalKrullDim (geomGenericFiber F Ω X.scheme) ≤ n)
    (h : IsEtaleSimplyConnected (geomGenericFiber F Ω X.scheme)) :
    IsToric (geomGenericFiberMap F Ω X) := by
  sorry

/-- Paper: Complete Theorem B.5.2.1, p. 614. A toric geometric generic fibre has
`χ(V, 𝒪_V) ≠ 0`. This implication needs no conjecture. -/
theorem euler_ne_zero_of_isToric (X : SmoothProjectiveFullLambdaScheme F)
    (h : IsToric (geomGenericFiberMap F Ω X)) :
    structureSheafEuler (geomGenericFiberMap F Ω X) ≠ 0 := by
  have hs : Smooth (geomGenericFiberMap F Ω X) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (self := smooth_isStableUnderBaseChange)
      (IsPullback.of_hasPullback (X.scheme ↘ specA F) (specOmegaToSpecA F Ω)) X.smooth
  have hp : IsProper (geomGenericFiberMap F Ω X) :=
    (geomGenericFiber_isProperVariety F Ω X).toIsProper
  rw [IsToric.structureSheafEuler_eq_one (geomGenericFiberMap F Ω X) hs hp h]
  exact one_ne_zero

/-- Paper: Complete Theorem B.5.2.1, (B.5.2.1), p. 614. Under the lifting conjecture `V` is toric
if and only if `χ(V, 𝒪_V) ≠ 0`. See the `Deviation:` note on `AWZInDimension` for the form of the
conjecture. -/
theorem isToric_iff_euler_ne_zero (hAWZ : AWZSimplyConnected.{u})
    (X : SmoothProjectiveFullLambdaScheme F) :
    IsToric (geomGenericFiberMap F Ω X) ↔
      structureSheafEuler (geomGenericFiberMap F Ω X) ≠ 0 := by
  obtain ⟨d, hd⟩ := exists_geomGenericFiber_dim F Ω X
  exact ⟨euler_ne_zero_of_isToric F Ω X, fun h ↦ isToric_of_isEtaleSimplyConnected F Ω (hAWZ d) X
    hd.le (isEtaleSimplyConnected_of_euler_ne_zero F Ω X h)⟩

/-- Paper: Complete Theorem B.5.2.1, (B.5.2.1), p. 614. Under the lifting conjecture
`χ(V, 𝒪_V) ≠ 0` if and only if the étale fundamental group of `V` is trivial. -/
theorem euler_ne_zero_iff_isEtaleSimplyConnected (hAWZ : AWZSimplyConnected.{u})
    (X : SmoothProjectiveFullLambdaScheme F) :
    structureSheafEuler (geomGenericFiberMap F Ω X) ≠ 0 ↔
      IsEtaleSimplyConnected (geomGenericFiber F Ω X.scheme) := by
  obtain ⟨d, hd⟩ := exists_geomGenericFiber_dim F Ω X
  exact ⟨isEtaleSimplyConnected_of_euler_ne_zero F Ω X, fun h ↦ euler_ne_zero_of_isToric F Ω X
    (isToric_of_isEtaleSimplyConnected F Ω (hAWZ d) X hd.le h)⟩

/-- Paper: Complete Theorem B.5.2.1, p. 614. In dimension at most two the equivalences of
(B.5.2.1) hold without the conjecture. -/
theorem toricity_of_dim_le_two (X : SmoothProjectiveFullLambdaScheme F)
    (hdim : topologicalKrullDim (geomGenericFiber F Ω X.scheme) ≤ (2 : ℕ)) :
    (IsToric (geomGenericFiberMap F Ω X) ↔
      structureSheafEuler (geomGenericFiberMap F Ω X) ≠ 0) ∧
    (structureSheafEuler (geomGenericFiberMap F Ω X) ≠ 0 ↔
      IsEtaleSimplyConnected (geomGenericFiber F Ω X.scheme)) :=
  ⟨⟨euler_ne_zero_of_isToric F Ω X, fun h ↦ isToric_of_isEtaleSimplyConnected F Ω
      awzInDimension_two X hdim (isEtaleSimplyConnected_of_euler_ne_zero F Ω X h)⟩,
    ⟨isEtaleSimplyConnected_of_euler_ne_zero F Ω X, fun h ↦ euler_ne_zero_of_isToric F Ω X
      (isToric_of_isEtaleSimplyConnected F Ω awzInDimension_two X hdim h)⟩⟩

/-- Paper: Complete Theorem B.5.2.1, p. 614. If `F` contains no CM subfield, `V` is toric under
the lifting conjecture. -/
theorem isToric_of_noCMSubfield (hAWZ : AWZSimplyConnected.{u}) (hF : ¬ ContainsCMSubfield F)
    (X : SmoothProjectiveFullLambdaScheme F) : IsToric (geomGenericFiberMap F Ω X) := by
  refine (isToric_iff_euler_ne_zero F Ω hAWZ X).mpr ?_
  rw [euler_eq_one_of_hasDiagonalHodge F Ω X (hasDiagonalHodge_of_noCMSubfield F Ω hF X)]
  exact one_ne_zero

/-- Paper: Complete §B.5.2, p. 615, after Example B.5.2.3. If `F` contains no CM subfield, the
geometric generic fibre of a smooth projective full `Λ`-scheme of relative dimension two is toric,
without the conjecture. -/
theorem isToric_of_noCMSubfield_of_dim_eq_two (hF : ¬ ContainsCMSubfield F)
    (X : SmoothProjectiveFullLambdaScheme F)
    (hdim : topologicalKrullDim (geomGenericFiber F Ω X.scheme) = (2 : ℕ)) :
    IsToric (geomGenericFiberMap F Ω X) := by
  refine (toricity_of_dim_le_two F Ω X hdim.le).1.mpr ?_
  rw [euler_eq_one_of_hasDiagonalHodge F Ω X (hasDiagonalHodge_of_noCMSubfield F Ω hF X)]
  exact one_ne_zero

end GenericFibre

/-- Paper: Complete Theorem B.5.2.1, p. 614. If `F` contains no CM subfield, then under the lifting
conjecture the complex fibre of `𝒳` is toric and its integral Betti cohomology ring is generated
by the classes of torus-invariant divisors, for every toric structure. -/
theorem betti_generated_of_noCMSubfield (F Ω : Type) [Field F] [NumberField F] [Field Ω]
    [Algebra F Ω] [IsAlgClosure F Ω] (hAWZ : AWZSimplyConnected.{0})
    (hF : ¬ ContainsCMSubfield F) (X : SmoothProjectiveFullLambdaScheme F) (ι : Ω →+* ℂ) :
    IsToric (complexGenericFiberMap F Ω X ι) ∧
      ∀ T : ToricStructure (complexGenericFiberMap F Ω X ι),
        IsCohomologyGeneratedBy (complexGenericFiberMap F Ω X ι) T.invariantDivisors := by
  have hs : Smooth (geomGenericFiberMap F Ω X) :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (X.scheme ↘ specA F) (specOmegaToSpecA F Ω)) X.smooth
  have hp : IsProper (geomGenericFiberMap F Ω X) :=
    (geomGenericFiber_isProperVariety F Ω X).toIsProper
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  let : Algebra Ω ℂ := ι.toAlgebra
  have hW := IsPullback.of_hasPullback (X.scheme ↘ specA F)
    (Spec.map (CommRingCat.ofHom ι) ≫ specOmegaToSpecA F Ω)
  have hV := IsPullback.of_hasPullback (X.scheme ↘ specA F) (specOmegaToSpecA F Ω)
  have hw : pullback.fst (X.scheme ↘ specA F)
      (Spec.map (CommRingCat.ofHom ι) ≫ specOmegaToSpecA F Ω) ≫ (X.scheme ↘ specA F) =
      (pullback.snd (X.scheme ↘ specA F)
        (Spec.map (CommRingCat.ofHom ι) ≫ specOmegaToSpecA F Ω) ≫
          Spec.map (CommRingCat.ofHom ι)) ≫ specOmegaToSpecA F Ω :=
    pullback.condition.trans (Category.assoc _ _ _).symm
  have hB : IsPullback (hV.lift _ _ hw) (complexGenericFiberMap F Ω X ι)
      (geomGenericFiberMap F Ω X) (Spec.map (CommRingCat.ofHom (algebraMap Ω ℂ))) :=
    IsPullback.of_right
      ((congrArg (fun t ↦ IsPullback t _ _ _) (hV.lift_fst _ _ hw)).mpr hW) (hV.lift_snd _ _ _) hV
  have ht := tor_bt_isToric Ω ℂ hB hs (isToric_of_noCMSubfield F Ω hAWZ hF X)
  exact ⟨ht, fun T ↦ T.isCohomologyGeneratedBy _ (MorphismProperty.of_isPullback hB hs)
    (MorphismProperty.of_isPullback hB hp) ht⟩

/-! ### Example B.5.2.2: Hirzebruch surfaces -/

section Hirzebruch

/-- Paper: Complete Example B.5.2.2, p. 614. A separated `R`-scheme covered by open monoid charts
`Spec R[S_i]`, for submonoids `S_i` of the character lattice `ℤ^d`, which agree on the torus
`Spec R[ℤ^d]`. Separatedness determines the overlaps, so this is the toric scheme of the fan whose
maximal cones have the `S_i` as monoids of characters.

Restriction: arbitrary submonoids `S_i` do not give a toric scheme (for `d = 1` and `S = {0}` the
chart is the base and the torus map is no embedding). The structure is used only for
`HirzebruchModel`, where the `S_i` are the four dual cones of `hirzebruchMonoid`, which span the
lattice `ℤ²`. -/
structure MonoidChartModel (R : Type u) [CommRing R] (d : ℕ) {ι : Type}
    (S : ι → AddSubmonoid (Fin d → ℤ)) where
  /-- The underlying scheme. -/
  scheme : Scheme.{u}
  /-- The structure morphism. -/
  toBase : scheme ⟶ Spec (CommRingCat.of R)
  /-- The scheme is separated over the base. -/
  isSeparated : IsSeparated toBase
  /-- The chart of a cone. -/
  chart (i : ι) : Spec (CommRingCat.of (AddMonoidAlgebra R (S i))) ⟶ scheme
  /-- Charts are open immersions. -/
  isOpenImmersion (i : ι) : IsOpenImmersion (chart i)
  /-- Charts are morphisms over the base. -/
  chart_toBase (i : ι) : chart i ≫ toBase =
    Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R (S i))))
  /-- The charts agree on the torus. -/
  torus_compat (i j : ι) :
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R (S i).subtype)) ≫ chart i =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R (S j).subtype)) ≫ chart j
  /-- The charts cover the scheme. -/
  cover (x : scheme) : ∃ i, x ∈ Set.range (chart i)

/-- Paper: Complete Example B.5.2.2, p. 614. The power map `χ^u ↦ χ^{q u}` on a monoid algebra. -/
@[expose] def powerRingHom (R : Type u) [CommRing R] {d : ℕ} (S : AddSubmonoid (Fin d → ℤ))
    (q : ℕ) : AddMonoidAlgebra R S →+* AddMonoidAlgebra R S :=
  AddMonoidAlgebra.mapDomainRingHom R (nsmulAddMonoidHom q : S →+ S)

/-- Paper: Complete Example B.5.2.2, p. 614. The power map sends `r χ^u` to `r χ^{q u}`. -/
theorem powerRingHom_single (R : Type u) [CommRing R] {d : ℕ} (S : AddSubmonoid (Fin d → ℤ))
    (q : ℕ) (m : S) (r : R) :
    powerRingHom R S q (AddMonoidAlgebra.single m r) = AddMonoidAlgebra.single (q • m) r := by
  simp only [powerRingHom, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, nsmulAddMonoidHom_apply]

/-- Paper: Complete Example B.5.2.2, p. 614. The four rays `(1,0), (0,1), (-1,n), (0,-1)` of the
fan of the Hirzebruch surface `𝔽_n`, in cyclic order. -/
@[expose] def hirzebruchRay (n : ℕ) : Fin 4 → Fin 2 → ℤ :=
  ![![1, 0], ![0, 1], ![-1, n], ![0, -1]]

/-- Paper: Complete Example B.5.2.2, p. 614. The characters which are nonnegative on the cone
spanned by the `i`-th and the next ray of the fan of `𝔽_n`. -/
@[expose] def hirzebruchMonoid (n : ℕ) (i : Fin 4) : AddSubmonoid (Fin 2 → ℤ) where
  carrier := {m | 0 ≤ hirzebruchRay n i ⬝ᵥ m ∧ 0 ≤ hirzebruchRay n (i + 1) ⬝ᵥ m}
  zero_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, dotProduct_add] at *
    exact ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2 hb.2⟩

/-- Paper: Complete Example B.5.2.2, p. 614. The split toric scheme `𝔽_n` over `R`.

Deviation: the manuscript writes `𝔽_n` as the projective bundle `ℙ(𝒪 ⊕ 𝒪(n))` over `ℙ¹`. Here it
is given by the monoid charts used in the example, for the fan of [CLS, Example 3.1.16]. The
identification of the monoid-chart scheme with the projective bundle is the content of
`nonempty_hirzebruchModel`, `HirzebruchModel.existsUnique_iso` and
`HirzebruchModel.smooth_projective`, and is the identification used in `HirzebruchModel.isToric`. -/
@[expose] def HirzebruchModel (R : Type u) [CommRing R] (n : ℕ) :=
  MonoidChartModel R 2 (hirzebruchMonoid n)

/-- Paper: Complete Example B.5.2.2, p. 614. The invariant divisor of the `i`-th ray: in each chart
whose cone contains the ray it is the zero locus of the characters positive on the ray. The rays
`0` and `2` give the invariant fibres, the ray `1` gives the section of self-intersection `-n`, and
the ray `3` gives the other invariant section. -/
@[expose] def HirzebruchModel.rayDivisor {R : Type u} [CommRing R] {n : ℕ}
    (M : HirzebruchModel R n) (i : Fin 4) : Set M.scheme :=
  {x | ∃ (c : Fin 4) (z : Spec (CommRingCat.of (AddMonoidAlgebra R (hirzebruchMonoid n c)))),
    (c = i ∨ c + 1 = i) ∧ M.chart c z = x ∧
      ∀ m : hirzebruchMonoid n c, 0 < hirzebruchRay n i ⬝ᵥ (m : Fin 2 → ℤ) →
        AddMonoidAlgebra.single m (1 : R) ∈ z.asIdeal}

section HirzebruchGluing

variable {G : Type} [AddCommGroup G]

/-- The ring map of monoid algebras induced by an inclusion of submonoids. -/
private def tor_hn_map (R : Type u) [CommRing R] {S T : AddSubmonoid G} (h : S ≤ T) :
    AddMonoidAlgebra R S →+* AddMonoidAlgebra R T :=
  AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion h)

private theorem tor_hn_map_single (R : Type u) [CommRing R] {S T : AddSubmonoid G} (h : S ≤ T)
    (m : S) (r : R) : tor_hn_map R h (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single (AddSubmonoid.inclusion h m) r := by
  simp only [tor_hn_map, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]

private theorem tor_hn_map_comp (R : Type u) [CommRing R] {S T U : AddSubmonoid G} (h : S ≤ T)
    (h' : T ≤ U) : (tor_hn_map R h').comp (tor_hn_map R h) = tor_hn_map R (h.trans h') :=
  (AddMonoidAlgebra.mapDomainRingHom_comp (R := R) (AddSubmonoid.inclusion h')
    (AddSubmonoid.inclusion h)).symm

private theorem tor_hn_map_self (R : Type u) [CommRing R] (S : AddSubmonoid G) :
    tor_hn_map R (le_refl S) = RingHom.id _ :=
  AddMonoidAlgebra.mapDomainRingHom_id

private theorem tor_hn_subtype_comp (R : Type u) [CommRing R] {S T : AddSubmonoid G} (h : S ≤ T) :
    (AddMonoidAlgebra.mapDomainRingHom R T.subtype).comp (tor_hn_map R h) =
      AddMonoidAlgebra.mapDomainRingHom R S.subtype :=
  (AddMonoidAlgebra.mapDomainRingHom_comp (R := R) T.subtype (AddSubmonoid.inclusion h)).symm

private theorem tor_hn_map_algebraMap (R : Type u) [CommRing R] {S T : AddSubmonoid G}
    (h : S ≤ T) : (tor_hn_map R h).comp (algebraMap R (AddMonoidAlgebra R S)) =
      algebraMap R (AddMonoidAlgebra R T) :=
  AddMonoidAlgebra.mapDomainRingHom_comp_algebraMap (AddSubmonoid.inclusion h)

private theorem tor_hn_map_injective (R : Type u) [CommRing R] {S T : AddSubmonoid G}
    (h : S ≤ T) : Function.Injective (tor_hn_map R h) :=
  AddMonoidAlgebra.mapDomain_injective (AddSubmonoid.inclusion_injective h)

/-- If `T` is obtained from `S` by inverting the character `c`, the monoid algebra of `T` is a
localization. -/
private theorem tor_hn_isLocalization (R : Type u) [CommRing R] {S T : AddSubmonoid G}
    (h : S ≤ T) (c : G) (hc : c ∈ S) (hc' : -c ∈ T)
    (hT : ∀ m ∈ T, ∃ N : ℕ, m + N • c ∈ S) :
    letI : Algebra (AddMonoidAlgebra R S) (AddMonoidAlgebra R T) := (tor_hn_map R h).toAlgebra
    IsLocalization.Away (AddMonoidAlgebra.single ⟨c, hc⟩ 1 : AddMonoidAlgebra R S)
      (AddMonoidAlgebra R T) := by
  let : Algebra (AddMonoidAlgebra R S) (AddMonoidAlgebra R T) := (tor_hn_map R h).toAlgebra
  let x : AddMonoidAlgebra R S := AddMonoidAlgebra.single ⟨c, hc⟩ 1
  have hx : ∀ N : ℕ, tor_hn_map R h (x ^ N) =
      AddMonoidAlgebra.single (N • ⟨c, h hc⟩ : T) 1 := by
    intro N
    rw [AddMonoidAlgebra.single_pow, one_pow, tor_hn_map_single]
    rfl
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, N, rfl⟩
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (N • ⟨-c, hc'⟩ : T) 1) ?_
    change tor_hn_map R h (x ^ N) * _ = 1
    rw [hx, AddMonoidAlgebra.single_mul_single, one_mul, ← nsmul_add]
    have : (⟨c, h hc⟩ + ⟨-c, hc'⟩ : T) = 0 := Subtype.ext (add_neg_cancel c)
    rw [this, nsmul_zero, AddMonoidAlgebra.one_def]
  · intro z
    suffices H : ∃ (N : ℕ) (y : AddMonoidAlgebra R S),
        z * tor_hn_map R h (x ^ N) = tor_hn_map R h y by
      obtain ⟨N, y, e⟩ := H
      exact ⟨⟨y, ⟨_, N, rfl⟩⟩, e⟩
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by rw [zero_mul, map_zero]⟩
    | add f g hf hg =>
      obtain ⟨N, y, e⟩ := hf
      obtain ⟨N', y', e'⟩ := hg
      refine ⟨N + N', y * x ^ N' + y' * x ^ N, ?_⟩
      rw [pow_add, map_mul, map_add, map_mul, map_mul, ← e, ← e']
      ring
    | single m r =>
      obtain ⟨N, hN⟩ := hT m m.2
      refine ⟨N, AddMonoidAlgebra.single ⟨_, hN⟩ r, ?_⟩
      rw [hx, AddMonoidAlgebra.single_mul_single, mul_one, tor_hn_map_single]
      rfl
  · intro a b e
    exact ⟨1, congrArg _ (tor_hn_map_injective R h e)⟩

/-- The chart of a localization is open. -/
private theorem tor_hn_isOpenImmersion (R : Type u) [CommRing R] {S T : AddSubmonoid G}
    (h : S ≤ T) (c : G) (hc : c ∈ S) (hc' : -c ∈ T)
    (hT : ∀ m ∈ T, ∃ N : ℕ, m + N • c ∈ S) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (tor_hn_map R h))) := by
  let : Algebra (AddMonoidAlgebra R S) (AddMonoidAlgebra R T) := (tor_hn_map R h).toAlgebra
  have := tor_hn_isLocalization R h c hc hc' hT
  exact IsOpenImmersion.of_isLocalization
    (AddMonoidAlgebra.single ⟨c, hc⟩ 1 : AddMonoidAlgebra R S)

/-- The chart of a localization consists of the points where the character is invertible. -/
private theorem tor_hn_exists_preimage (R : Type u) [CommRing R] {S T : AddSubmonoid G}
    (h : S ≤ T) (c : G) (hc : c ∈ S) (hc' : -c ∈ T)
    (hT : ∀ m ∈ T, ∃ N : ℕ, m + N • c ∈ S) (y : PrimeSpectrum (AddMonoidAlgebra R S))
    (hy : AddMonoidAlgebra.single ⟨c, hc⟩ 1 ∉ y.asIdeal) :
    ∃ x, PrimeSpectrum.comap (tor_hn_map R h) x = y := by
  let : Algebra (AddMonoidAlgebra R S) (AddMonoidAlgebra R T) := (tor_hn_map R h).toAlgebra
  have := tor_hn_isLocalization R h c hc hc' hT
  have e := PrimeSpectrum.localization_away_comap_range (AddMonoidAlgebra R T)
    (AddMonoidAlgebra.single ⟨c, hc⟩ 1 : AddMonoidAlgebra R S)
  have : y ∈ Set.range (PrimeSpectrum.comap
      (algebraMap (AddMonoidAlgebra R S) (AddMonoidAlgebra R T))) := by
    rw [e]
    exact hy
  exact this

private theorem tor_hn_single_notMem (R : Type u) [CommRing R] {S T : AddSubmonoid G}
    (h : S ≤ T) (c : G) (hc : c ∈ S) (hc' : -c ∈ T) (x : PrimeSpectrum (AddMonoidAlgebra R T)) :
    AddMonoidAlgebra.single ⟨c, hc⟩ 1 ∉ (PrimeSpectrum.comap (tor_hn_map R h) x).asIdeal := by
  intro hx
  have hx : tor_hn_map R h (AddMonoidAlgebra.single ⟨c, hc⟩ 1) ∈ x.asIdeal := hx
  refine x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
  have := x.asIdeal.mul_mem_right (AddMonoidAlgebra.single ⟨-c, hc'⟩ 1) hx
  rw [tor_hn_map_single, AddMonoidAlgebra.single_mul_single, one_mul] at this
  have e : AddSubmonoid.inclusion h ⟨c, hc⟩ + ⟨-c, hc'⟩ = 0 := Subtype.ext (add_neg_cancel c)
  rwa [e, ← AddMonoidAlgebra.one_def] at this

private theorem tor_hn_isIso (R : Type u) [CommRing R] {S T : AddSubmonoid G}
    (h : S ≤ T) (h' : T ≤ S) :
    IsIso (Spec.map (CommRingCat.ofHom (tor_hn_map R h))) := by
  obtain rfl := le_antisymm h h'
  rw [tor_hn_map_self]
  exact inferInstanceAs (IsIso (Spec.map (𝟙 _)))

open TensorProduct in
/-- The product of the charts of `S` and `T` contains the chart of `U ≤ S ⊔ T` as a closed
subscheme. -/
private theorem tor_hn_isClosedImmersion (R : Type u) [CommRing R] {S T U : AddSubmonoid G}
    (h : S ≤ U) (h' : T ≤ U) (hU : U ≤ S ⊔ T) {a : Spec (CommRingCat.of (AddMonoidAlgebra R S)) ⟶
      Spec (CommRingCat.of R)} {b : Spec (CommRingCat.of (AddMonoidAlgebra R T)) ⟶
      Spec (CommRingCat.of R)}
    (ha : a = Spec.map (CommRingCat.ofHom (algebraMap R _)))
    (hb : b = Spec.map (CommRingCat.ofHom (algebraMap R _)))
    (c : Spec (CommRingCat.of (AddMonoidAlgebra R U)) ⟶ pullback a b)
    (hc : c ≫ pullback.fst a b = Spec.map (CommRingCat.ofHom (tor_hn_map R h)))
    (hc' : c ≫ pullback.snd a b = Spec.map (CommRingCat.ofHom (tor_hn_map R h'))) :
    IsClosedImmersion c := by
  subst ha hb
  let f : AddMonoidAlgebra R S →ₐ[R] AddMonoidAlgebra R U :=
    { tor_hn_map R h with commutes' := fun r ↦ RingHom.congr_fun (tor_hn_map_algebraMap R h) r }
  let g : AddMonoidAlgebra R T →ₐ[R] AddMonoidAlgebra R U :=
    { tor_hn_map R h' with commutes' := fun r ↦ RingHom.congr_fun (tor_hn_map_algebraMap R h') r }
  let F : AddMonoidAlgebra R S ⊗[R] AddMonoidAlgebra R T →ₐ[R] AddMonoidAlgebra R U :=
    Algebra.TensorProduct.lift f g (fun _ _ ↦ .all _ _)
  have hF : Function.Surjective F := by
    intro z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero F⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add F x y⟩
    | single m r =>
      obtain ⟨y, hy, z, hz, e⟩ := AddSubmonoid.mem_sup.mp (hU m.2)
      refine ⟨AddMonoidAlgebra.single ⟨y, hy⟩ r ⊗ₜ AddMonoidAlgebra.single ⟨z, hz⟩ 1, ?_⟩
      refine (Algebra.TensorProduct.lift_tmul f g _ _ _).trans ?_
      change tor_hn_map R h _ * tor_hn_map R h' _ = _
      rw [tor_hn_map_single, tor_hn_map_single, AddMonoidAlgebra.single_mul_single, mul_one]
      exact congrArg (AddMonoidAlgebra.single · r) (Subtype.ext e)
  have key : c = Spec.map (CommRingCat.ofHom F.toRingHom) ≫ (pullbackSpecIso R _ _).inv := by
    apply pullback.hom_ext
    · rw [hc, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      refine RingHom.ext fun x ↦ ?_
      exact ((Algebra.TensorProduct.lift_tmul f g (fun _ _ ↦ .all _ _) x 1).trans
        ((congrArg (f x * ·) (map_one g)).trans (mul_one _))).symm
    · rw [hc', Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      refine RingHom.ext fun x ↦ ?_
      exact ((Algebra.TensorProduct.lift_tmul f g (fun _ _ ↦ .all _ _) 1 x).trans
        ((congrArg (· * g x) (map_one f)).trans (one_mul _))).symm
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom F.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hF
  rw [key]
  infer_instance

/-- Separatedness can be checked on the pairwise intersections of an open cover. -/
private theorem tor_hn_isSeparated {X Y : Scheme.{u}} (p : X ⟶ Y) (𝒰 : X.OpenCover)
    (h : ∀ i j, IsClosedImmersion (pullback.lift (pullback.fst (𝒰.f i) (𝒰.f j))
      (pullback.snd (𝒰.f i) (𝒰.f j)) (by
        rw [← Category.assoc, pullback.condition, Category.assoc]) :
        pullback (𝒰.f i) (𝒰.f j) ⟶ pullback (𝒰.f i ≫ p) (𝒰.f j ≫ p))) :
    IsSeparated p := by
  refine ⟨IsZariskiLocalAtTarget.of_openCover (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 _ _) ?_⟩
  intro ⟨i, j⟩
  dsimp [Scheme, Scheme.Cover.pullbackHom]
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (f := (pullbackDiagonalMapIdIso ..).inv) _).mp ?_
  have h' := h i j
  have key : (pullbackDiagonalMapIdIso (𝒰.f i) (𝒰.f j) p).inv ≫ pullback.snd _ _ =
      pullback.lift (pullback.fst (𝒰.f i) (𝒰.f j)) (pullback.snd (𝒰.f i) (𝒰.f j)) (by
        rw [← Category.assoc, pullback.condition, Category.assoc]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackDiagonalMapIdIso_inv_snd_fst, pullback.lift_fst]
    · rw [Category.assoc, pullbackDiagonalMapIdIso_inv_snd_snd, pullback.lift_snd]
  rw [← key] at h'
  exact h'

/-- The submonoid of a nonempty set of cones. -/
private def tor_hn_sup {ι : Type} (S : ι → AddSubmonoid G)
    (A : {A : Finset ι // A.Nonempty}ᵒᵈ) : AddSubmonoid G :=
  ⨆ i : (OrderDual.ofDual A).1, S i

private theorem tor_hn_sup_le {ι : Type} (S : ι → AddSubmonoid G)
    {A B : {A : Finset ι // A.Nonempty}ᵒᵈ} (h : A ≤ B) : tor_hn_sup S B ≤ tor_hn_sup S A :=
  iSup_le fun i ↦ le_iSup (fun i : (OrderDual.ofDual A).1 ↦ S i) ⟨i.1, h i.2⟩

/-- The character `c` inverts the chart of the larger set of cones. -/
private theorem tor_hn_exists_char {ι : Type} (S : ι → AddSubmonoid G) (χ : ι → ι → G)
    (h₁ : ∀ i j, χ i j ∈ S i) (h₂ : ∀ i j, -χ i j ∈ S j)
    (h₃ : ∀ i j, ∀ m ∈ S j, ∃ N : ℕ, m + N • χ i j ∈ S i)
    (A B : {A : Finset ι // A.Nonempty}ᵒᵈ) :
    ∃ c ∈ tor_hn_sup S B, -c ∈ tor_hn_sup S A ∧
      ∀ m ∈ tor_hn_sup S A, ∃ N : ℕ, m + N • c ∈ tor_hn_sup S B := by
  classical
  obtain ⟨i, hi⟩ := (OrderDual.ofDual B).2
  have hB : S i ≤ tor_hn_sup S B := le_iSup (fun i : (OrderDual.ofDual B).1 ↦ S i) ⟨i, hi⟩
  refine ⟨∑ j ∈ (OrderDual.ofDual A).1, χ i j, hB (sum_mem fun j _ ↦ h₁ i j), ?_, fun m hm ↦ ?_⟩
  · rw [← Finset.sum_neg_distrib]
    exact sum_mem fun j hj ↦ le_iSup (fun i : (OrderDual.ofDual A).1 ↦ S i) ⟨j, hj⟩ (h₂ i j)
  · refine AddSubmonoid.iSup_induction _ (motive := fun m ↦
      ∃ N : ℕ, m + N • ∑ j ∈ (OrderDual.ofDual A).1, χ i j ∈ tor_hn_sup S B) hm ?_ ?_ ?_
    · rintro ⟨j, hj⟩ x hx
      obtain ⟨N, hN⟩ := h₃ i j x hx
      refine ⟨N, hB ?_⟩
      rw [← Finset.add_sum_erase _ _ hj, nsmul_add, ← add_assoc]
      exact add_mem hN (nsmul_mem (sum_mem fun j _ ↦ h₁ i j) N)
    · exact ⟨0, by rw [zero_nsmul, add_zero]; exact zero_mem _⟩
    · rintro x y ⟨N, hN⟩ ⟨N', hN'⟩
      refine ⟨N + N', ?_⟩
      rw [add_nsmul, add_add_add_comm]
      exact add_mem hN hN'

/-- The diagram of charts, indexed by the nonempty sets of cones ordered by reverse inclusion. -/
private def tor_hn_diagram (R : Type u) [CommRing R] {ι : Type} (S : ι → AddSubmonoid G) :
    {A : Finset ι // A.Nonempty}ᵒᵈ ⥤ Scheme.{u} where
  obj A := Spec (CommRingCat.of (AddMonoidAlgebra R (tor_hn_sup S A)))
  map h := Spec.map (CommRingCat.ofHom (tor_hn_map R (tor_hn_sup_le S (leOfHom h))))
  map_id A := by
    rw [tor_hn_map_self]
    exact Spec.map_id _
  map_comp f g := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, tor_hn_map_comp]

/-- A point of a chart at which two characters are invertible lies in the common refinement. -/
private theorem tor_hn_isLocallyDirected (R : Type u) [CommRing R] {ι : Type}
    (S : ι → AddSubmonoid G) (χ : ι → ι → G)
    (h₁ : ∀ i j, χ i j ∈ S i) (h₂ : ∀ i j, -χ i j ∈ S j)
    (h₃ : ∀ i j, ∀ m ∈ S j, ∃ N : ℕ, m + N • χ i j ∈ S i) :
    (tor_hn_diagram R S ⋙ Scheme.forget).IsLocallyDirected := by
  classical
  refine ⟨fun {A B C} f g x y e ↦ ?_⟩
  obtain ⟨c, hc, hc', hcT⟩ := tor_hn_exists_char S χ h₁ h₂ h₃ A C
  obtain ⟨d, hd, hd', hdT⟩ := tor_hn_exists_char S χ h₁ h₂ h₃ B C
  let L : {A : Finset ι // A.Nonempty}ᵒᵈ := OrderDual.toDual
    ⟨(OrderDual.ofDual A).1 ∪ (OrderDual.ofDual B).1,
      (OrderDual.ofDual A).2.mono Finset.subset_union_left⟩
  have hA : L ≤ A := show (OrderDual.ofDual A).1 ⊆ _ from Finset.subset_union_left
  have hB : L ≤ B := show (OrderDual.ofDual B).1 ⊆ _ from Finset.subset_union_right
  have hL : tor_hn_sup S L ≤ tor_hn_sup S A ⊔ tor_hn_sup S B := by
    refine iSup_le fun ⟨i, hi⟩ ↦ ?_
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (le_iSup (fun i : (OrderDual.ofDual A).1 ↦ S i) ⟨i, hi⟩).trans le_sup_left
    · exact (le_iSup (fun i : (OrderDual.ofDual B).1 ↦ S i) ⟨i, hi⟩).trans le_sup_right
  let x' : PrimeSpectrum (AddMonoidAlgebra R (tor_hn_sup S A)) := x
  let y' : PrimeSpectrum (AddMonoidAlgebra R (tor_hn_sup S B)) := y
  have e' : PrimeSpectrum.comap (tor_hn_map R (tor_hn_sup_le S (leOfHom f))) x' =
      PrimeSpectrum.comap (tor_hn_map R (tor_hn_sup_le S (leOfHom g))) y' := e
  have hx := tor_hn_single_notMem R (tor_hn_sup_le S (leOfHom f)) c hc hc' x'
  have hy := tor_hn_single_notMem R (tor_hn_sup_le S (leOfHom g)) d hd hd' y'
  rw [← e'] at hy
  have hLC := tor_hn_sup_le S (hA.trans (leOfHom f))
  obtain ⟨z, hz⟩ := tor_hn_exists_preimage R hLC (c + d) (add_mem hc hd)
    (by
      rw [neg_add]
      exact add_mem (tor_hn_sup_le S hA hc') (tor_hn_sup_le S hB hd'))
    (fun m hm ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubmonoid.mem_sup.mp (hL hm)
      obtain ⟨N, hN⟩ := hcT a ha
      obtain ⟨M, hM⟩ := hdT b hb
      refine ⟨N + M, ?_⟩
      have : a + b + (N + M) • (c + d) = (a + N • c) + (b + M • d) + (M • c + N • d) := by
        simp only [add_nsmul, nsmul_add]
        abel
      rw [this]
      exact add_mem (add_mem hN hM) (add_mem (nsmul_mem hc M) (nsmul_mem hd N)))
    (PrimeSpectrum.comap (tor_hn_map R (tor_hn_sup_le S (leOfHom f))) x') (by
      have : (AddMonoidAlgebra.single ⟨c + d, add_mem hc hd⟩ 1 :
          AddMonoidAlgebra R (tor_hn_sup S C)) =
          AddMonoidAlgebra.single ⟨c, hc⟩ 1 * AddMonoidAlgebra.single ⟨d, hd⟩ 1 := by
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        rfl
      rw [this]
      exact fun h ↦ ((PrimeSpectrum.isPrime _).mem_or_mem h).elim hx hy)
  have inj (A : {A : Finset ι // A.Nonempty}ᵒᵈ) (f : A ⟶ C) : Function.Injective
      (PrimeSpectrum.comap (tor_hn_map R (tor_hn_sup_le S (leOfHom f)))) := by
    obtain ⟨c, hc, hc', hcT⟩ := tor_hn_exists_char S χ h₁ h₂ h₃ A C
    have := tor_hn_isOpenImmersion R (tor_hn_sup_le S (leOfHom f)) c hc hc' hcT
    exact (Spec.map (CommRingCat.ofHom
      (tor_hn_map R (tor_hn_sup_le S (leOfHom f))))).isOpenEmbedding.injective
  refine ⟨L, homOfLE hA, homOfLE hB, z, ?_, ?_⟩
  · refine inj A f (Eq.trans ?_ hz)
    refine (PrimeSpectrum.comap_comp_apply _ _ _).symm.trans ?_
    exact congrArg (fun φ ↦ PrimeSpectrum.comap φ z) (tor_hn_map_comp R _ _)
  · refine inj B g ((Eq.trans ?_ hz).trans e')
    refine (PrimeSpectrum.comap_comp_apply _ _ _).symm.trans ?_
    exact congrArg (fun φ ↦ PrimeSpectrum.comap φ z) (tor_hn_map_comp R _ _)

/-- The glued scheme of a finite family of cones with separating characters. -/
private theorem tor_hn_nonempty_model (R : Type u) [CommRing R] {d : ℕ} {ι : Type} [Fintype ι]
    (S : ι → AddSubmonoid (Fin d → ℤ)) (χ : ι → ι → Fin d → ℤ)
    (h₁ : ∀ i j, χ i j ∈ S i) (h₂ : ∀ i j, -χ i j ∈ S j)
    (h₃ : ∀ i j, ∀ m ∈ S j, ∃ N : ℕ, m + N • χ i j ∈ S i) :
    Nonempty (MonoidChartModel R d S) := by
  classical
  let J := {A : Finset ι // A.Nonempty}ᵒᵈ
  let D : J ⥤ Scheme.{u} := tor_hn_diagram R S
  have hD {A B : J} (f : A ⟶ B) : IsOpenImmersion (D.map f) := by
    obtain ⟨c, hc, hc', hcT⟩ := tor_hn_exists_char S χ h₁ h₂ h₃ A B
    exact tor_hn_isOpenImmersion R _ c hc hc' hcT
  have : (D ⋙ Scheme.forget).IsLocallyDirected := tor_hn_isLocallyDirected R S χ h₁ h₂ h₃
  have : Finite J := inferInstanceAs (Finite {A : Finset ι // A.Nonempty})
  have : Small.{u} J := inferInstance
  let X : Scheme.{u} := colimit D
  let s (A : J) : D.obj A ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R (tor_hn_sup S A))))
  have hs {A B : J} (f : A ⟶ B) : D.map f ≫ s B = s A := by
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    rw [← CommRingCat.ofHom_comp, tor_hn_map_algebraMap]
  let sc : Cocone D := Cocone.mk (Spec (CommRingCat.of R))
    { app := s
      naturality := fun _ _ f ↦ Eq.trans (hs f) (Category.comp_id (s _)).symm }
  let p : X ⟶ Spec (CommRingCat.of R) := colimit.desc D sc
  have hp (A : J) : colimit.ι D A ≫ p = s A := colimit.ι_desc sc A
  let 𝒰 : X.OpenCover := Scheme.IsLocallyDirected.openCover D
  have hsep : IsSeparated p := by
    refine tor_hn_isSeparated p 𝒰 fun (A B : J) ↦ ?_
    let L : J := OrderDual.toDual ⟨(OrderDual.ofDual A).1 ∪ (OrderDual.ofDual B).1,
      (OrderDual.ofDual A).2.mono Finset.subset_union_left⟩
    have hA : L ≤ A := show (OrderDual.ofDual A).1 ⊆ _ from Finset.subset_union_left
    have hB : L ≤ B := show (OrderDual.ofDual B).1 ⊆ _ from Finset.subset_union_right
    let α : D.obj L ⟶ pullback (colimit.ι D A) (colimit.ι D B) :=
      pullback.lift (D.map (homOfLE hA)) (D.map (homOfLE hB)) (by
        rw [colimit.w, colimit.w])
    have hα₁ : α ≫ pullback.fst _ _ = D.map (homOfLE hA) := pullback.lift_fst _ _ _
    have hα₂ : α ≫ pullback.snd _ _ = D.map (homOfLE hB) := pullback.lift_snd _ _ _
    have : IsOpenImmersion α := by
      have : IsOpenImmersion (α ≫ pullback.fst (colimit.ι D A) (colimit.ι D B)) := by
        rw [hα₁]
        infer_instance
      exact .of_comp _ (pullback.fst _ _)
    have hsurj : Function.Surjective α := by
      intro z
      have hz : colimit.ι D A (pullback.fst (colimit.ι D A) (colimit.ι D B) z) =
          colimit.ι D B (pullback.snd (colimit.ι D A) (colimit.ι D B) z) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
      obtain ⟨K, f, g, w, hw, -⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff D).mp hz
      have hK : K ≤ L := show _ ⊆ (OrderDual.ofDual K).1 from
        Finset.union_subset (leOfHom f) (leOfHom g)
      refine ⟨D.map (homOfLE hK) w,
        (pullback.fst (colimit.ι D A) (colimit.ι D B)).isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hα₁, ← Scheme.Hom.comp_apply, ← D.map_comp]
      exact hw
    have : Surjective α := ⟨hsurj⟩
    have : IsIso α := (isIso_iff_isOpenImmersion_and_surjective α).mpr ⟨‹_›, ‹_›⟩
    have hL : tor_hn_sup S L ≤ tor_hn_sup S A ⊔ tor_hn_sup S B := by
      refine iSup_le fun ⟨i, hi⟩ ↦ ?_
      rcases Finset.mem_union.mp hi with hi | hi
      · exact (le_iSup (fun i : (OrderDual.ofDual A).1 ↦ S i) ⟨i, hi⟩).trans le_sup_left
      · exact (le_iSup (fun i : (OrderDual.ofDual B).1 ↦ S i) ⟨i, hi⟩).trans le_sup_right
    refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) (f := α) _).mp ?_
    refine tor_hn_isClosedImmersion R (tor_hn_sup_le S hA) (tor_hn_sup_le S hB) hL
      (hp A) (hp B) _ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (α ≫ ·) (pullback.lift_fst _ _ _)).trans hα₁)
    · exact (Category.assoc _ _ _).trans ((congrArg (α ≫ ·) (pullback.lift_snd _ _ _)).trans hα₂)
  let σ (i : ι) : J := OrderDual.toDual ⟨{i}, Finset.singleton_nonempty i⟩
  have hσ (i : ι) : tor_hn_sup S (σ i) ≤ S i := iSup_le fun ⟨j, hj⟩ ↦
    (congrArg S (Finset.mem_singleton.mp hj)).le
  have hσ' (i : ι) : S i ≤ tor_hn_sup S (σ i) :=
    le_iSup (fun j : (OrderDual.ofDual (σ i)).1 ↦ S j) ⟨i, Finset.mem_singleton_self i⟩
  let q (i : ι) : Spec (CommRingCat.of (AddMonoidAlgebra R (S i))) ⟶ D.obj (σ i) :=
    Spec.map (CommRingCat.ofHom (tor_hn_map R (hσ i)))
  have hq (i : ι) : IsIso (q i) := tor_hn_isIso R (hσ i) (hσ' i)
  let t (A : J) : Spec (CommRingCat.of (AddMonoidAlgebra R (Fin d → ℤ))) ⟶ D.obj A :=
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R (tor_hn_sup S A).subtype))
  have ht {A B : J} (f : A ⟶ B) : t A ≫ D.map f = t B := by
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    rw [← CommRingCat.ofHom_comp, tor_hn_subtype_comp]
  have htq (i : ι) : Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom R (S i).subtype)) ≫ q i = t (σ i) := by
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    rw [← CommRingCat.ofHom_comp, tor_hn_subtype_comp]
  have htι (i j : ι) : t (σ i) ≫ colimit.ι D (σ i) = t (σ j) ≫ colimit.ι D (σ j) := by
    let T : J := OrderDual.toDual ⟨Finset.univ, ⟨i, Finset.mem_univ i⟩⟩
    have h (k : ι) : T ≤ σ k := show ({k} : Finset ι) ⊆ Finset.univ from Finset.subset_univ _
    rw [← ht (homOfLE (h i)), ← ht (homOfLE (h j)), Category.assoc, Category.assoc, colimit.w,
      colimit.w]
  exact ⟨{
    scheme := X
    toBase := p
    isSeparated := hsep
    chart := fun i ↦ q i ≫ colimit.ι D (σ i)
    isOpenImmersion := fun i ↦ inferInstance
    chart_toBase := fun i ↦ by
      rw [Category.assoc, hp]
      refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
      rw [← CommRingCat.ofHom_comp, tor_hn_map_algebraMap]
    torus_compat := fun i j ↦ by
      rw [← Category.assoc, ← Category.assoc, htq, htq, htι i j]
    cover := fun x ↦ by
      obtain ⟨A, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective D x
      obtain ⟨i, hi⟩ := (OrderDual.ofDual A).2
      have h : A ≤ σ i := show ({i} : Finset ι) ⊆ _ from Finset.singleton_subset_iff.mpr hi
      refine ⟨i, inv (q i) (D.map (homOfLE h) y), ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id_assoc,
        colimit.w] }⟩

/-- Characters separating the cones of the fan of the Hirzebruch surface. -/
private def tor_hn_char (n : ℕ) : Fin 4 → Fin 4 → Fin 2 → ℤ :=
  ![![0, ![1, 0], ![n + 1, 1], ![0, 1]],
    ![![-1, 0], 0, ![n, 1], ![-1, 1]],
    ![![-n - 1, -1], ![-n, -1], 0, ![-1, 0]],
    ![![0, -1], ![1, -1], ![1, 0], 0]]

private theorem tor_hn_mem (n : ℕ) (m : Fin 2 → ℤ) (i : Fin 4) : m ∈ hirzebruchMonoid n i ↔
    0 ≤ hirzebruchRay n i 0 * m 0 + hirzebruchRay n i 1 * m 1 ∧
      0 ≤ hirzebruchRay n (i + 1) 0 * m 0 + hirzebruchRay n (i + 1) 1 * m 1 := by
  refine Iff.trans (b := 0 ≤ hirzebruchRay n i ⬝ᵥ m ∧ 0 ≤ hirzebruchRay n (i + 1) ⬝ᵥ m) Iff.rfl ?_
  rw [dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]

end HirzebruchGluing

/-- Paper: Complete Example B.5.2.2, p. 614. The toric scheme `𝔽_n` exists over every base ring, in
particular over `ℤ`. -/
theorem nonempty_hirzebruchModel (R : Type u) [CommRing R] (n : ℕ) :
    Nonempty (HirzebruchModel R n) := by
  refine tor_hn_nonempty_model R (hirzebruchMonoid n) (tor_hn_char n) ?_ ?_ ?_
  · intro i j
    rw [tor_hn_mem]
    fin_cases i <;> fin_cases j <;> simp [hirzebruchRay, tor_hn_char] <;> omega
  · intro i j
    rw [tor_hn_mem]
    fin_cases i <;> fin_cases j <;> simp [hirzebruchRay, tor_hn_char] <;> omega
  · intro i j m hm
    refine ⟨(m 0).natAbs + (n + 1) * (m 1).natAbs, ?_⟩
    rw [tor_hn_mem] at hm ⊢
    have a₁ := le_abs_self (m 0)
    have a₂ := neg_le_abs (m 0)
    have b₁ := le_abs_self (m 1)
    have b₂ := neg_le_abs (m 1)
    have a₀ := abs_nonneg (m 0)
    have b₀ := abs_nonneg (m 1)
    have n₀ : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg _
    have c₁ := mul_le_mul_of_nonneg_left b₁ n₀
    have c₂ := mul_le_mul_of_nonneg_left b₂ n₀
    have c₃ := mul_nonneg n₀ a₀
    have c₄ := mul_nonneg n₀ b₀
    have c₅ := mul_nonneg n₀ c₄
    obtain ⟨hm₁, hm₂⟩ := hm
    fin_cases i <;> fin_cases j <;>
      simp [hirzebruchRay, tor_hn_char] at hm₁ hm₂ ⊢ <;> constructor <;> linarith

section ToricGluing

variable {R : Type u} [CommRing R] {d : ℕ}

/-- The inclusion of the open torus in the chart of a monoid. -/
private abbrev tor_hc_torus (R : Type u) [CommRing R] {d : ℕ} (S : AddSubmonoid (Fin d → ℤ)) :
    Spec (CommRingCat.of (AddMonoidAlgebra R (Fin d → ℤ))) ⟶
      Spec (CommRingCat.of (AddMonoidAlgebra R S)) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R S.subtype))

/-- The monoid algebra of a submonoid of a lattice over a domain is a domain. -/
private theorem tor_hc_isDomain [IsDomain R] (S : AddSubmonoid (Fin d → ℤ)) :
    IsDomain (AddMonoidAlgebra R S) := by
  have hinj : Function.Injective (AddMonoidAlgebra.mapDomainRingHom R S.subtype) :=
    AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  have h : IsDomain (AddMonoidAlgebra R (Fin d → ℤ)) := NoZeroDivisors.to_isDomain _
  exact hinj.isDomain _

/-- The torus is dense in the chart. -/
private theorem tor_hc_isDominant (S : AddSubmonoid (Fin d → ℤ)) :
    IsDominant (tor_hc_torus R S) := by
  refine ⟨?_⟩
  refine (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr ?_
  have hinj : Function.Injective (AddMonoidAlgebra.mapDomainRingHom R S.subtype) :=
    AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  exact ((RingHom.injective_iff_ker_eq_bot _).mp hinj).le.trans bot_le

/-- A dominant morphism factoring through an open immersion is dominant onto its source. -/
private theorem tor_hc_isDominant_lift {T W C : Scheme.{u}} (t : T ⟶ W) (j : W ⟶ C)
    [IsOpenImmersion j] (h : IsDominant (t ≫ j)) : IsDominant t := by
  refine ⟨dense_iff_inter_open.mpr ?_⟩
  rintro U hU ⟨w, hw⟩
  obtain ⟨_, ⟨w', hw', rfl⟩, ⟨x, hx⟩⟩ := dense_iff_inter_open.mp h.denseRange _
    (j.isOpenEmbedding.isOpenMap U hU) ⟨j w, w, hw, rfl⟩
  have e : t x = w' := j.isOpenEmbedding.injective
    ((Scheme.Hom.comp_apply t j x).symm.trans hx)
  exact ⟨t x, e ▸ hw', x, rfl⟩

variable {ι : Type} {S : ι → AddSubmonoid (Fin d → ℤ)}

/-- The open cover of a monoid chart model by its charts. -/
private def tor_hc_cover (M : MonoidChartModel R d S) : Scheme.OpenCover.{0} M.scheme where
  I₀ := ι
  X i := Spec (CommRingCat.of (AddMonoidAlgebra R (S i)))
  f i := M.chart i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨M.cover, M.isOpenImmersion⟩

/-- Morphisms from a monoid chart model are determined on the charts. -/
private theorem tor_hc_hom_ext (M : MonoidChartModel R d S) {Y : Scheme.{u}}
    {f g : M.scheme ⟶ Y} (h : ∀ i, M.chart i ≫ f = M.chart i ≫ g) : f = g :=
  (tor_hc_cover M).hom_ext f g h

/-- Morphisms on the charts to a separated scheme glue if they agree on the torus. -/
private theorem tor_hc_glue [IsDomain R] (M : MonoidChartModel R d S) {Y B : Scheme.{u}}
    (s : Y ⟶ B) [IsSeparated s] (g : M.scheme ⟶ B)
    (f : ∀ i, Spec (CommRingCat.of (AddMonoidAlgebra R (S i))) ⟶ Y)
    (hs : ∀ i, f i ≫ s = M.chart i ≫ g)
    (ht : ∀ i j, tor_hc_torus R (S i) ≫ f i = tor_hc_torus R (S j) ≫ f j) :
    ∃ h : M.scheme ⟶ Y, ∀ i, M.chart i ≫ h = f i := by
  have key (i j : ι) : pullback.fst (M.chart i) (M.chart j) ≫ f i =
      pullback.snd (M.chart i) (M.chart j) ≫ f j := by
    have := M.isOpenImmersion i
    have := M.isOpenImmersion j
    have := tor_hc_isDomain (R := R) (S i)
    have : IsReduced (Spec (CommRingCat.of (AddMonoidAlgebra R (S i)))) := inferInstance
    have : IsReduced (pullback (M.chart i) (M.chart j)) :=
      isReduced_of_isOpenImmersion (pullback.fst (M.chart i) (M.chart j))
    let t : Spec (CommRingCat.of (AddMonoidAlgebra R (Fin d → ℤ))) ⟶
        pullback (M.chart i) (M.chart j) :=
      pullback.lift (tor_hc_torus R (S i)) (tor_hc_torus R (S j)) (M.torus_compat i j)
    have h1 : t ≫ pullback.fst (M.chart i) (M.chart j) = tor_hc_torus R (S i) :=
      pullback.lift_fst _ _ _
    have h2 : t ≫ pullback.snd (M.chart i) (M.chart j) = tor_hc_torus R (S j) :=
      pullback.lift_snd _ _ _
    have : IsDominant t := tor_hc_isDominant_lift t (pullback.fst (M.chart i) (M.chart j))
      (h1 ▸ tor_hc_isDominant (S i))
    refine ext_of_isDominant_of_isSeparated s ?_ t ?_
    · rw [Category.assoc, Category.assoc, hs, hs, pullback.condition_assoc]
    · rw [← Category.assoc, h1, ← Category.assoc, h2, ht]
  exact ⟨(tor_hc_cover M).glueMorphisms f key, fun i ↦ (tor_hc_cover M).ι_glueMorphisms f key i⟩

/-- Two monoid chart models with the same monoids are uniquely isomorphic. -/
private theorem tor_hc_existsUnique_iso [IsDomain R] (M N : MonoidChartModel R d S) :
    ∃! e : M.scheme ≅ N.scheme, ∀ i, M.chart i ≫ e.hom = N.chart i := by
  have := M.isSeparated
  have := N.isSeparated
  obtain ⟨f, hf⟩ := tor_hc_glue M N.toBase M.toBase N.chart
    (fun i ↦ (N.chart_toBase i).trans (M.chart_toBase i).symm) N.torus_compat
  obtain ⟨g, hg⟩ := tor_hc_glue N M.toBase N.toBase M.chart
    (fun i ↦ (M.chart_toBase i).trans (N.chart_toBase i).symm) M.torus_compat
  refine ⟨⟨f, g, tor_hc_hom_ext M fun i ↦ ?_, tor_hc_hom_ext N fun i ↦ ?_⟩, hf, fun e he ↦ ?_⟩
  · rw [← Category.assoc, hf, hg, Category.comp_id]
  · rw [← Category.assoc, hg, hf, Category.comp_id]
  · exact Iso.ext (tor_hc_hom_ext M fun i ↦ (he i).trans (hf i).symm)

/-- Power maps on a chart and on the torus are compatible. -/
private theorem tor_hc_torus_power (S : AddSubmonoid (Fin d → ℤ)) (q : ℕ) :
    tor_hc_torus R S ≫ Spec.map (CommRingCat.ofHom (powerRingHom R S q)) =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R
        (nsmulAddMonoidHom q : (Fin d → ℤ) →+ (Fin d → ℤ)))) ≫ tor_hc_torus R S := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine AddMonoidAlgebra.ringHom_ext (fun r ↦ ?_) (fun m ↦ ?_) <;>
  simp only [RingHom.comp_apply, powerRingHom_single, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, nsmulAddMonoidHom_apply, map_nsmul]

/-- The power map on a chart is linear over the base. -/
private theorem tor_hc_power_base (S : AddSubmonoid (Fin d → ℤ)) (q : ℕ) :
    Spec.map (CommRingCat.ofHom (powerRingHom R S q)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R S))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R S))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun r ↦ ?_
  refine (powerRingHom_single R S q 0 _).trans ?_
  rw [smul_zero]
  rfl

/-- The power endomorphism of a monoid chart model. -/
private theorem tor_hc_exists_power [IsDomain R] (M : MonoidChartModel R d S) (q : ℕ) :
    ∃ h : M.scheme ⟶ M.scheme, ∀ i,
      M.chart i ≫ h = Spec.map (CommRingCat.ofHom (powerRingHom R (S i) q)) ≫ M.chart i := by
  have := M.isSeparated
  refine tor_hc_glue M M.toBase M.toBase _ (fun i ↦ ?_) (fun i j ↦ ?_)
  · rw [Category.assoc, M.chart_toBase, tor_hc_power_base]
  · rw [← Category.assoc, tor_hc_torus_power, ← Category.assoc, tor_hc_torus_power,
      Category.assoc, Category.assoc]
    exact congrArg _ (M.torus_compat i j)

private theorem tor_hc_power_one (S : AddSubmonoid (Fin d → ℤ)) :
    powerRingHom R S 1 = RingHom.id _ := by
  refine AddMonoidAlgebra.ringHom_ext (fun r ↦ ?_) (fun m ↦ ?_) <;>
  rw [powerRingHom_single, one_smul, RingHom.id_apply]

private theorem tor_hc_power_mul (S : AddSubmonoid (Fin d → ℤ)) (a b : ℕ) :
    powerRingHom R S (a * b) = (powerRingHom R S b).comp (powerRingHom R S a) := by
  refine AddMonoidAlgebra.ringHom_ext (fun r ↦ ?_) (fun m ↦ ?_) <;>
  rw [RingHom.comp_apply, powerRingHom_single, powerRingHom_single, powerRingHom_single,
    mul_comm a b, mul_smul]

end ToricGluing

section ToricFrobenius

/-- The power Frobenius commutes with morphisms between schemes on which it exists. -/
private theorem tor_hc_frob_natural {X Y : Scheme.{u}} {q : ℕ}
    {f : X ⟶ X} {g : Y ⟶ Y} (hf : IsPowerFrobenius q f) (hg : IsPowerFrobenius q g)
    (h : X ⟶ Y) : f ≫ h = h ≫ g := by
  obtain ⟨hf, hfApp⟩ := hf
  obtain ⟨hg, hgApp⟩ := hg
  have hbase : (f ≫ h).base = (h ≫ g).base := by
    apply TopCat.ext
    intro x
    exact (Scheme.Hom.comp_apply f h x).trans
      ((congrArg h (hf x)).trans ((hg (h x)).symm.trans (Scheme.Hom.comp_apply h g x).symm))
  apply Scheme.Hom.ext hbase
  intro U
  let V := (h ≫ g) ⁻¹ᵁ U
  have e : V = h ⁻¹ᵁ U := by
    ext x
    change (h ≫ g) x ∈ U ↔ h x ∈ U
    rw [Scheme.Hom.comp_apply, hg]
  have hv : V ≤ h ⁻¹ᵁ U := e.le
  have hfV : V ≤ f ⁻¹ᵁ V := fun x hx ↦ show f x ∈ V by rw [hf]; exact hx
  have hgU : U ≤ g ⁻¹ᵁ U := fun x hx ↦ show g x ∈ U by rw [hg]; exact hx
  have preEq : V = (f ≫ h) ⁻¹ᵁ U :=
    congrArg (fun b : (X : TopCat) ⟶ (Y : TopCat) ↦ (TopologicalSpace.Opens.map b).obj U)
      hbase.symm
  have hleft := Scheme.Hom.appLE_comp_appLE f h U V V hv hfV
  have hright := Scheme.Hom.appLE_comp_appLE h g U U V hgU hv
  have heq : (f ≫ h).appLE U V preEq.le = (h ≫ g).appLE U V le_rfl := by
    rw [← hleft, ← hright]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply, hfApp, hgApp, map_pow]
  rw [← Scheme.Hom.appLE_eq_app (f := h ≫ g)]
  exact heq

/-- The absolute Frobenius in characteristic `p` has the stated section maps for all iterates. -/
private theorem tor_hc_exists_frob_iterate (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : Stacks.Frobenius.IsInCharacteristic X p) (n : ℕ) :
    ∃ f : X ⟶ X, IsPowerFrobenius (p ^ n) f := by
  induction n with
  | zero =>
    refine ⟨𝟙 X, fun x ↦ show (𝟙 X) x = x from rfl, fun U s ↦ ?_⟩
    have heq : (𝟙 X : X ⟶ X).appLE U U le_rfl = 𝟙 _ := by
      simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
      exact (Category.id_comp _).trans (X.presheaf.map_id _)
    rw [pow_zero, pow_one, heq, CommRingCat.id_apply]
  | succ n ih =>
    obtain ⟨f, hf, hfApp⟩ := ih
    let g : X ⟶ X := Stacks.Frobenius.absoluteFrobenius X p hX
    have hg : ∀ x : X, g x = x := Stacks.Frobenius.absoluteFrobenius_apply X p hX
    refine ⟨f ≫ g, fun x ↦ by rw [Scheme.Hom.comp_apply, hg, hf], fun U s ↦ ?_⟩
    have hfU : U ≤ f ⁻¹ᵁ U := fun x hx ↦ show f x ∈ U by rw [hf]; exact hx
    have hgU : U ≤ g ⁻¹ᵁ U := fun x hx ↦ show g x ∈ U by rw [hg]; exact hx
    have hgApp (t : Γ(X, U)) : g.appLE U U hgU t = t ^ p :=
      Stacks.Frobenius.absoluteFrobenius_appLE_apply X p hX U hgU t
    rw [← Scheme.Hom.appLE_comp_appLE f g U U U hgU hfU, CommRingCat.comp_apply,
      hgApp, hfApp, ← pow_mul, mul_comm p, ← pow_succ]

/-- A power Frobenius raises global functions to the given power. -/
private theorem tor_hc_frob_appTop {Z : Scheme.{u}} {q : ℕ} {g : Z ⟶ Z} (hg : IsPowerFrobenius q g)
    (x : Γ(Z, ⊤)) : g.appTop.hom x = x ^ q := by
  obtain ⟨_, h⟩ := hg
  refine Eq.trans ?_ (h ⊤ x)
  exact congrArg (fun k ↦ k.hom x) (Scheme.Hom.appLE_eq_app (f := g) (U := ⊤)).symm

/-- The ring map of global functions attached to a morphism to an affine scheme. -/
private def tor_hc_global {Z : Scheme.{u}} {B : CommRingCat.{u}} (c : Z ⟶ Spec B) :
    B →+* Γ(Z, ⊤) :=
  ((Scheme.ΓSpecIso B).inv ≫ c.appTop).hom

private theorem tor_hc_global_comp {Z : Scheme.{u}} {A B : CommRingCat.{u}} (c : Z ⟶ Spec B)
    (φ : A ⟶ B) : tor_hc_global (c ≫ Spec.map φ) = (tor_hc_global c).comp φ.hom := by
  unfold tor_hc_global
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rfl

private theorem tor_hc_global_ext {Z : Scheme.{u}} {B : CommRingCat.{u}} {c c' : Z ⟶ Spec B}
    (h : tor_hc_global c = tor_hc_global c') : c = c' :=
  ext_of_isAffine ((cancel_epi (Scheme.ΓSpecIso B).inv).mp (CommRingCat.hom_ext h))

private theorem tor_hc_global_frob {Z : Scheme.{u}} {B : CommRingCat.{u}} (c : Z ⟶ Spec B) {q : ℕ}
    {g : Z ⟶ Z} (hg : IsPowerFrobenius q g) (b : B) :
    tor_hc_global (g ≫ c) b = tor_hc_global c b ^ q := by
  unfold tor_hc_global
  rw [Scheme.Hom.comp_appTop, ← Category.assoc]
  exact tor_hc_frob_appTop hg _

variable (F : Type u) [Field F] [NumberField F]

private theorem tor_hc_residue_pow (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F ⧸ v.asIdeal) :
    x ^ Ideal.absNorm v.asIdeal = x := by
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

/-- The power Frobenius is a morphism over the residue field. -/
private theorem tor_hc_frob_residue (v : HeightOneSpectrum (𝓞 F)) {Z : Scheme.{u}} {g : Z ⟶ Z}
    (hg : IsPowerFrobenius (Ideal.absNorm v.asIdeal) g) (t : Z ⟶ specResidue F v) : g ≫ t = t := by
  refine tor_hc_global_ext (B := CommRingCat.of (𝓞 F ⧸ v.asIdeal)) (RingHom.ext fun x ↦ ?_)
  refine (tor_hc_global_frob (B := CommRingCat.of (𝓞 F ⧸ v.asIdeal)) t hg x).trans ?_
  rw [← map_pow]
  exact congrArg _ (tor_hc_residue_pow F v x)

/-- A scheme over a residue field has a power Frobenius at the norm of the prime. -/
private theorem tor_hc_exists_frob (v : HeightOneSpectrum (𝓞 F)) {Z : Scheme.{u}}
    (t : Z ⟶ specResidue F v) : ∃ g : Z ⟶ Z, IsPowerFrobenius (Ideal.absNorm v.asIdeal) g := by
  let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  let : Fact p.Prime := ⟨hp⟩
  have hq : Ideal.absNorm v.asIdeal = p ^ (n : ℕ) := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card, hcard]
  rw [hq]
  exact tor_hc_exists_frob_iterate _ p (Stacks.Frobenius.isInCharacteristic_of_over (Over.mk t)) n

/-- On a scheme over the residue field, the power map of a monoid chart is the Frobenius. -/
private theorem tor_hc_frob_chart (v : HeightOneSpectrum (𝓞 F)) {Z : Scheme.{u}} {g : Z ⟶ Z}
    (hg : IsPowerFrobenius (Ideal.absNorm v.asIdeal) g) (t : Z ⟶ specResidue F v) {d : ℕ}
    (S : AddSubmonoid (Fin d → ℤ)) (c : Z ⟶ Spec (CommRingCat.of (AddMonoidAlgebra (𝓞 F) S)))
    (hc : c ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) (AddMonoidAlgebra (𝓞 F) S))) =
      t ≫ specResidueToSpecA F v) :
    c ≫ Spec.map (CommRingCat.ofHom (powerRingHom (𝓞 F) S (Ideal.absNorm v.asIdeal))) = g ≫ c := by
  let B := CommRingCat.of (AddMonoidAlgebra (𝓞 F) S)
  have hκ (r : 𝓞 F) : tor_hc_global (B := B) c (AddMonoidAlgebra.single 0 r) =
      tor_hc_global (B := CommRingCat.of (𝓞 F ⧸ v.asIdeal)) t (Ideal.Quotient.mk _ r) := by
    have h1 := tor_hc_global_comp (B := B) c (CommRingCat.ofHom (algebraMap (𝓞 F) _))
    have h2 := tor_hc_global_comp (B := CommRingCat.of (𝓞 F ⧸ v.asIdeal)) t
      (CommRingCat.ofHom (Ideal.Quotient.mk v.asIdeal))
    exact congrArg (fun k : 𝓞 F →+* Γ(Z, ⊤) ↦ k r) (h1.symm.trans ((congrArg _ hc).trans h2))
  refine tor_hc_global_ext (B := B) ((tor_hc_global_comp (B := B) c _).trans ?_)
  refine AddMonoidAlgebra.ringHom_ext (fun r ↦ ?_) (fun m ↦ ?_)
  · refine Eq.trans ?_ (tor_hc_global_frob (B := B) c hg _).symm
    refine (congrArg (tor_hc_global (B := B) c) (powerRingHom_single (𝓞 F) S _ 0 r)).trans ?_
    rw [smul_zero, hκ, ← map_pow]
    exact congrArg _ (tor_hc_residue_pow F v _).symm
  · refine Eq.trans ?_ (tor_hc_global_frob (B := B) c hg _).symm
    refine (congrArg (tor_hc_global (B := B) c) (powerRingHom_single (𝓞 F) S _ m 1)).trans ?_
    rw [← map_pow, AddMonoidAlgebra.single_pow, one_pow]

end ToricFrobenius

section ToricLambda

variable (F : Type u) [Field F] [NumberField F] {d : ℕ} {ι : Type}
  {S : ι → AddSubmonoid (Fin d → ℤ)}

/-- The norm-power endomorphism of a monoid chart model induces Frobenius on the fibre. -/
private theorem tor_hc_frobenius (M : MonoidChartModel (𝓞 F) d S) (v : HeightOneSpectrum (𝓞 F))
    (h : M.scheme ⟶ M.scheme)
    (hh : ∀ i, M.chart i ≫ h = Spec.map (CommRingCat.ofHom
      (powerRingHom (𝓞 F) (S i) (Ideal.absNorm v.asIdeal))) ≫ M.chart i) :
    letI : M.scheme.Over (specA F) := ⟨M.toBase⟩
    ∀ ψ : End (M.scheme.asOver (specA F)), ψ.asHom.left = h →
      IsPowerFrobenius (Ideal.absNorm v.asIdeal) (residueFiberEndo F ψ v) := by
  let _ : M.scheme.Over (specA F) := ⟨M.toBase⟩
  intro ψ hψ
  let π : residueFiber F M.scheme v ⟶ M.scheme :=
    pullback.fst (M.scheme ↘ specA F) (specResidueToSpecA F v)
  let t : residueFiber F M.scheme v ⟶ specResidue F v :=
    pullback.snd (M.scheme ↘ specA F) (specResidueToSpecA F v)
  have hcond : π ≫ M.toBase = t ≫ specResidueToSpecA F v := pullback.condition
  obtain ⟨g, hg⟩ := tor_hc_exists_frob F v t
  suffices residueFiberEndo F ψ v = g from this ▸ hg
  refine pullback.hom_ext ?_ ?_
  · refine (pullback.lift_fst _ _ _).trans ?_
    rw [hψ]
    change π ≫ h = g ≫ π
    have key (i : ι) : pullback.fst π (M.chart i) ≫ π ≫ h = pullback.fst π (M.chart i) ≫ g ≫ π := by
      let j : pullback π (M.chart i) ⟶ residueFiber F M.scheme v := pullback.fst π (M.chart i)
      let c : pullback π (M.chart i) ⟶ Spec (CommRingCat.of (AddMonoidAlgebra (𝓞 F) (S i))) :=
        pullback.snd π (M.chart i)
      have hjc : j ≫ π = c ≫ M.chart i := pullback.condition
      obtain ⟨g', hg'⟩ := tor_hc_exists_frob F v (j ≫ t)
      have h1 : g' ≫ j = j ≫ g := tor_hc_frob_natural hg' hg j
      have h2 := tor_hc_frob_chart F v hg' (j ≫ t) (S i) c (by
        rw [← M.chart_toBase i, ← Category.assoc, ← hjc, Category.assoc, hcond]
        exact (Category.assoc _ _ _).symm)
      change j ≫ π ≫ h = j ≫ g ≫ π
      rw [← Category.assoc j, hjc, Category.assoc, hh, ← Category.assoc, h2, ← Category.assoc, ← h1,
        Category.assoc, Category.assoc, hjc]
    exact Scheme.Cover.hom_ext ((tor_hc_cover M).pullback₁ π) _ _ key
  · exact (pullback.lift_snd _ _ _).trans
      ((Category.comp_id _).trans (tor_hc_frob_residue F v hg t).symm)

/-- The norm powers define the lifts on a monoid chart model. -/
private theorem tor_hc_exists_psi (M : MonoidChartModel (𝓞 F) d S) :
    letI : M.scheme.Over (specA F) := ⟨M.toBase⟩
    ∃ ψ : nonZeroDivisors (Ideal (𝓞 F)) →* End (M.scheme.asOver (specA F)), ∀ a i,
      M.chart i ≫ (ψ a).asHom.left = Spec.map (CommRingCat.ofHom
        (powerRingHom (𝓞 F) (S i) (Ideal.absNorm a.val))) ≫ M.chart i := by
  let _ : M.scheme.Over (specA F) := ⟨M.toBase⟩
  choose h hh using fun q ↦ tor_hc_exists_power M q
  have hbase (q : ℕ) : h q ≫ M.toBase = M.toBase := tor_hc_hom_ext M fun i ↦ by
    rw [← Category.assoc, hh, Category.assoc, M.chart_toBase, tor_hc_power_base]
  let e (q : ℕ) : End (M.scheme.asOver (specA F)) := .of (Over.homMk (h q) (hbase q))
  refine ⟨{ toFun := fun a ↦ e (Ideal.absNorm a.val), map_one' := ?_, map_mul' := ?_ },
    fun a i ↦ hh _ i⟩
  · refine End.ext (Over.OverMorphism.ext (tor_hc_hom_ext M fun i ↦ ?_))
    refine (hh _ i).trans ?_
    rw [Submonoid.coe_one, map_one, tor_hc_power_one]
    exact (congrArg (· ≫ M.chart i) (Spec.map_id _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  · intro a b
    refine End.ext (Over.OverMorphism.ext (tor_hc_hom_ext M fun i ↦ ?_))
    change M.chart i ≫ h _ = M.chart i ≫ h (Ideal.absNorm b.val) ≫ h (Ideal.absNorm a.val)
    rw [hh, ← Category.assoc, hh, Category.assoc, hh, Submonoid.coe_mul, map_mul,
      tor_hc_power_mul, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

end ToricLambda

section ModelBaseChange

open scoped AlgebraMonoidAlgebra in
/-- Monoid algebras over a pushout square of scalars form a pullback square of spectra. -/
private theorem tor_hr_chart_isPullback {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R')
    {d : ℕ} (S : AddSubmonoid (Fin d → ℤ)) :
    IsPullback (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom S φ)))
      (Spec.map (CommRingCat.ofHom (algebraMap R' (AddMonoidAlgebra R' S))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R S))))
      (Spec.map (CommRingCat.ofHom φ)) := by
  let : Algebra R R' := φ.toAlgebra
  have h : Algebra.IsPushout R (AddMonoidAlgebra R S) R' (AddMonoidAlgebra R' S) := inferInstance
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout R _ R' _)

variable {R R' : Type u} [CommRing R] [CommRing R'] {φ : R →+* R'} {d : ℕ} {ι : Type}
    {S : ι → AddSubmonoid (Fin d → ℤ)}

/-- The chart of the base change of a monoid chart model. -/
private def tor_hr_chart (M : MonoidChartModel R d S) {P : Scheme.{u}}
    {fst : P ⟶ M.scheme} {snd : P ⟶ Spec (CommRingCat.of R')}
    (h : IsPullback fst snd M.toBase (Spec.map (CommRingCat.ofHom φ))) (i : ι) :
    Spec (CommRingCat.of (AddMonoidAlgebra R' (S i))) ⟶ P :=
  h.lift (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom (S i) φ)) ≫ M.chart i)
    (Spec.map (CommRingCat.ofHom (algebraMap R' (AddMonoidAlgebra R' (S i)))))
    (by rw [Category.assoc, M.chart_toBase]; exact (tor_hr_chart_isPullback φ (S i)).w)

private theorem tor_hr_chart_fst (M : MonoidChartModel R d S) {P : Scheme.{u}}
    {fst : P ⟶ M.scheme} {snd : P ⟶ Spec (CommRingCat.of R')}
    (h : IsPullback fst snd M.toBase (Spec.map (CommRingCat.ofHom φ))) (i : ι) :
    tor_hr_chart M h i ≫ fst =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom (S i) φ)) ≫ M.chart i :=
  h.lift_fst _ _ _

private theorem tor_hr_chart_snd (M : MonoidChartModel R d S) {P : Scheme.{u}}
    {fst : P ⟶ M.scheme} {snd : P ⟶ Spec (CommRingCat.of R')}
    (h : IsPullback fst snd M.toBase (Spec.map (CommRingCat.ofHom φ))) (i : ι) :
    tor_hr_chart M h i ≫ snd =
      Spec.map (CommRingCat.ofHom (algebraMap R' (AddMonoidAlgebra R' (S i)))) :=
  h.lift_snd _ _ _

private theorem tor_hr_chart_pullback (M : MonoidChartModel R d S) {P : Scheme.{u}}
    {fst : P ⟶ M.scheme} {snd : P ⟶ Spec (CommRingCat.of R')}
    (h : IsPullback fst snd M.toBase (Spec.map (CommRingCat.ofHom φ))) (i : ι) :
    IsPullback (tor_hr_chart M h i)
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom (S i) φ))) fst (M.chart i) := by
  refine IsPullback.of_right ?_ (tor_hr_chart_fst M h i) h.flip
  rw [tor_hr_chart_snd, M.chart_toBase]
  exact (tor_hr_chart_isPullback φ (S i)).flip

private theorem tor_hr_torus_compat (M : MonoidChartModel R d S) {P : Scheme.{u}}
    {fst : P ⟶ M.scheme} {snd : P ⟶ Spec (CommRingCat.of R')}
    (h : IsPullback fst snd M.toBase (Spec.map (CommRingCat.ofHom φ))) (i j : ι) :
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R' (S i).subtype)) ≫
        tor_hr_chart M h i =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R' (S j).subtype)) ≫
        tor_hr_chart M h j := by
  have key (k : ι) : CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom (S k) φ) ≫
      CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R' (S k).subtype) =
      CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R (S k).subtype) ≫
        CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom (Fin d → ℤ) φ) := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg CommRingCat.ofHom
      (AddMonoidAlgebra.mapRingHom_comp_mapDomainRingHom φ (S k).subtype).symm
  have key' (k : ι) : CommRingCat.ofHom (algebraMap R' (AddMonoidAlgebra R' (S k))) ≫
      CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R' (S k).subtype) =
        CommRingCat.ofHom (algebraMap R' (AddMonoidAlgebra R' (Fin d → ℤ))) := by
    rw [← CommRingCat.ofHom_comp]
    exact congrArg CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom_comp_algebraMap (S k).subtype)
  refine h.hom_ext ?_ ?_
  · rw [Category.assoc, tor_hr_chart_fst, Category.assoc, tor_hr_chart_fst, ← Category.assoc,
      ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, key, key, Spec.map_comp, Spec.map_comp,
      Category.assoc, Category.assoc, M.torus_compat i j]
  · rw [Category.assoc, tor_hr_chart_snd, Category.assoc, tor_hr_chart_snd, ← Spec.map_comp,
      ← Spec.map_comp, key', key']

private theorem tor_hr_cover (M : MonoidChartModel R d S) {P : Scheme.{u}}
    {fst : P ⟶ M.scheme} {snd : P ⟶ Spec (CommRingCat.of R')}
    (h : IsPullback fst snd M.toBase (Spec.map (CommRingCat.ofHom φ))) (x : P) :
    ∃ i, x ∈ Set.range (tor_hr_chart M h i) := by
  obtain ⟨i, y, hy⟩ := M.cover (fst x)
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (tor_hr_chart_pullback M h i) x y hy.symm
  exact ⟨i, z, hz⟩

/-- Monoid chart models are stable under base change of the coefficient ring. -/
private def tor_hr_baseChange (M : MonoidChartModel R d S) {P : Scheme.{u}}
    {fst : P ⟶ M.scheme} {snd : P ⟶ Spec (CommRingCat.of R')}
    (h : IsPullback fst snd M.toBase (Spec.map (CommRingCat.ofHom φ))) :
    MonoidChartModel R' d S where
  scheme := P
  toBase := snd
  isSeparated := MorphismProperty.of_isPullback h M.isSeparated
  chart := tor_hr_chart M h
  isOpenImmersion i :=
    MorphismProperty.of_isPullback (tor_hr_chart_pullback M h i).flip (M.isOpenImmersion i)
  chart_toBase := tor_hr_chart_snd M h
  torus_compat := tor_hr_torus_compat M h
  cover := tor_hr_cover M h

end ModelBaseChange

/-- Paper: Complete Example B.5.2.2, p. 614. The monoid charts determine the toric scheme `𝔽_n`
over a domain up to a unique isomorphism. -/
theorem HirzebruchModel.existsUnique_iso {R : Type u} [CommRing R] [IsDomain R] {n : ℕ}
    (M N : HirzebruchModel R n) :
    ∃! e : M.scheme ≅ N.scheme, ∀ i, M.chart i ≫ e.hom = N.chart i :=
  tor_hc_existsUnique_iso M N

section HirzebruchSmoothConnected

open scoped Pointwise in
/-- The monoids of the fan of `𝔽_n` are free on two generators. -/
private theorem tor_sp_free (n : ℕ) (i : Fin 4) :
    ∃ _ : hirzebruchMonoid n i ≃+ (Fin 2 →₀ ℕ), True := by
  have mk (u v : Fin 2 → ℤ) (f g : (Fin 2 → ℤ) →+ ℤ)
      (hS : ∀ m, m ∈ hirzebruchMonoid n i ↔ 0 ≤ f m ∧ 0 ≤ g m)
      (h : ∀ m, m = f m • u + g m • v) (fu : f u = 1) (fv : f v = 0) (gu : g u = 0)
      (gv : g v = 1) : ∃ _ : hirzebruchMonoid n i ≃+ (Fin 2 →₀ ℕ), True := by
    have hval (c : Fin 2 →₀ ℕ) : f ((c 0 : ℤ) • u + (c 1 : ℤ) • v) = c 0 ∧
        g ((c 0 : ℤ) • u + (c 1 : ℤ) • v) = c 1 := by
      simp only [map_add, map_zsmul, fu, fv, gu, gv, smul_eq_mul, mul_one, mul_zero, add_zero,
        zero_add, and_self]
    refine ⟨AddEquiv.symm
      { toFun := fun c ↦ ⟨(c 0 : ℤ) • u + (c 1 : ℤ) • v, (hS _).mpr
          ⟨(Int.natCast_nonneg _).trans_eq (hval c).1.symm,
            (Int.natCast_nonneg _).trans_eq (hval c).2.symm⟩⟩
        invFun := fun m ↦ Finsupp.equivFunOnFinite.symm ![(f m).toNat, (g m).toNat]
        left_inv := fun c ↦ ?_
        right_inv := fun m ↦ ?_
        map_add' := fun c c' ↦ ?_ }, trivial⟩
    · ext j
      fin_cases j
      · exact (congrArg Int.toNat (hval c).1).trans (Int.toNat_natCast _)
      · exact (congrArg Int.toNat (hval c).2).trans (Int.toNat_natCast _)
    · obtain ⟨h1, h2⟩ := (hS m.1).mp m.2
      refine Subtype.ext ?_
      change (((f m).toNat : ℕ) : ℤ) • u + (((g m).toNat : ℕ) : ℤ) • v = m.1
      rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
      exact (h m.1).symm
    · refine Subtype.ext ?_
      change ((c 0 + c' 0 : ℕ) : ℤ) • u + ((c 1 + c' 1 : ℕ) : ℤ) • v =
        ((c 0 : ℤ) • u + (c 1 : ℤ) • v) + ((c' 0 : ℤ) • u + (c' 1 : ℤ) • v)
      push_cast
      rw [add_smul, add_smul]
      abel
  let p (a b : ℤ) : (Fin 2 → ℤ) →+ ℤ :=
    a • Pi.evalAddMonoidHom (fun _ ↦ ℤ) 0 + b • Pi.evalAddMonoidHom (fun _ ↦ ℤ) 1
  have hp (a b : ℤ) (m : Fin 2 → ℤ) : p a b m = a * m 0 + b * m 1 := rfl
  have hmem (m : Fin 2 → ℤ) : m ∈ hirzebruchMonoid n i ↔
      0 ≤ hirzebruchRay n i ⬝ᵥ m ∧ 0 ≤ hirzebruchRay n (i + 1) ⬝ᵥ m := Iff.rfl
  fin_cases i
  · refine mk ![1, 0] ![0, 1] (p 1 0) (p 0 1) (fun m ↦ ?_) (fun m ↦ ?_) ?_ ?_ ?_ ?_
    · rw [hmem]; simp [hp, hirzebruchRay, dotProduct, Fin.sum_univ_two]
    · ext j; fin_cases j <;> simp [hp]
    all_goals simp [hp]
  · refine mk ![n, 1] ![-1, 0] (p 0 1) (p (-1) n) (fun m ↦ ?_) (fun m ↦ ?_) ?_ ?_ ?_ ?_
    · rw [hmem]; simp [hp, hirzebruchRay, dotProduct, Fin.sum_univ_two]
    · ext j; fin_cases j <;> simp [hp]; ring
    all_goals simp [hp]
  · refine mk ![-1, 0] ![-n, -1] (p (-1) n) (p 0 (-1)) (fun m ↦ ?_) (fun m ↦ ?_) ?_ ?_ ?_ ?_
    · rw [hmem]; simp [hp, hirzebruchRay, dotProduct, Fin.sum_univ_two]
    · ext j; fin_cases j <;> simp [hp]; ring
    all_goals simp [hp]
  · refine mk ![0, -1] ![1, 0] (p 0 (-1)) (p 1 0) (fun m ↦ ?_) (fun m ↦ ?_) ?_ ?_ ?_ ?_
    · rw [hmem]; simp [hp, hirzebruchRay, dotProduct, Fin.sum_univ_two]
    · ext j; fin_cases j <;> simp [hp]
    all_goals simp [hp]

/-- The monoid charts of `𝔽_n` are affine planes, hence smooth. -/
private theorem tor_sp_algebra_smooth (R : Type u) [CommRing R] (n : ℕ) (i : Fin 4) :
    Algebra.Smooth R (AddMonoidAlgebra R (hirzebruchMonoid n i)) := by
  obtain ⟨e, -⟩ := tor_sp_free n i
  have : Algebra.Smooth R (MvPolynomial (Fin 2) R) := inferInstance
  exact Algebra.Smooth.of_equiv (A := MvPolynomial (Fin 2) R)
    (AddMonoidAlgebra.domCongr R R e.symm)

private theorem tor_sp_smooth {R : Type u} [CommRing R] {n : ℕ} (M : HirzebruchModel R n) :
    Smooth M.toBase := by
  let P : MorphismProperty Scheme.{u} := @Smooth
  have hP : HasRingHomProperty P RingHom.Smooth := inferInstanceAs (HasRingHomProperty @Smooth _)
  have key (i : Fin 4) : P (M.chart i ≫ M.toBase) := by
    rw [M.chart_toBase]
    exact (HasRingHomProperty.Spec_iff (P := P)).mpr
      (RingHom.smooth_algebraMap.mpr (tor_sp_algebra_smooth R n i))
  exact (IsZariskiLocalAtSource.iff_of_openCover (P := P) (tor_hc_cover M)).mpr key

/-- A nonempty monoid chart model over a field is connected. -/
private theorem tor_sp_connected {K : Type u} [Field K] {n : ℕ} (M : HirzebruchModel K n) :
    ConnectedSpace M.scheme := by
  have hT : IsDomain (AddMonoidAlgebra K (Fin 2 → ℤ)) := NoZeroDivisors.to_isDomain _
  let t : Spec (CommRingCat.of (AddMonoidAlgebra K (Fin 2 → ℤ))) := Classical.arbitrary _
  let y (i : Fin 4) : M.scheme := M.chart i (tor_hc_torus K (hirzebruchMonoid n i) t)
  have hy (i j : Fin 4) : y i = y j := by
    have h := M.torus_compat i j
    have := congrArg (fun f : Spec (CommRingCat.of (AddMonoidAlgebra K (Fin 2 → ℤ))) ⟶
      M.scheme ↦ f t) h
    simpa only [Scheme.Hom.comp_apply] using this
  have hc (i : Fin 4) : _root_.IsPreconnected (Set.range (M.chart i)) := by
    have := tor_hc_isDomain (R := K) (hirzebruchMonoid n i)
    have : IrreducibleSpace (Spec (CommRingCat.of (AddMonoidAlgebra K (hirzebruchMonoid n i)))) :=
      PrimeSpectrum.irreducibleSpace
    exact isPreconnected_range (M.chart i).continuous
  have huniv : (⋃ i, Set.range (M.chart i)) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (M.cover x)
  have : PreconnectedSpace M.scheme := by
    refine ⟨huniv ▸ isPreconnected_iUnion ⟨y 0, Set.mem_iInter.mpr fun i ↦ ?_⟩ hc⟩
    exact hy i 0 ▸ ⟨_, rfl⟩
  exact { toNonempty := ⟨y 0⟩ }

private theorem tor_sp_geometricallyConnected {R : Type u} [CommRing R] {n : ℕ}
    (M : HirzebruchModel R n) : GeometricallyConnected M.toBase := by
  refine ⟨fun K _ y Z fst snd h ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  exact tor_sp_connected (n := n) (tor_hr_baseChange (φ := φ.hom) M h)

end HirzebruchSmoothConnected

section HirzebruchProjective

open Stacks.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The vertices of the trapezoid of `𝔽_n`, followed by the two lattice points next to the long
edge's vertices. -/
private def tor_sp_pt (n : ℕ) : Fin 6 → Fin 2 → ℤ :=
  ![![0, 0], ![1, 0], ![n + 1, 1], ![0, 1], ![1, 1], ![n, 1]]

/-- The vertex of the cone `i`. -/
private def tor_sp_v (i : Fin 4) : Fin 6 := Fin.castLE (by norm_num) i

private theorem tor_sp_mem_iff (n : ℕ) (i : Fin 4) (m : Fin 2 → ℤ) :
    m ∈ hirzebruchMonoid n i ↔
      0 ≤ hirzebruchRay n i ⬝ᵥ m ∧ 0 ≤ hirzebruchRay n (i + 1) ⬝ᵥ m := Iff.rfl

private theorem tor_sp_pt_mem (n : ℕ) (i : Fin 4) (j : Fin 6) :
    tor_sp_pt n j - tor_sp_pt n (tor_sp_v i) ∈ hirzebruchMonoid n i := by
  rw [tor_sp_mem_iff]
  fin_cases i <;> fin_cases j <;>
    simp [tor_sp_pt, tor_sp_v, hirzebruchRay, dotProduct, Fin.sum_univ_two] <;> omega

/-- The chart monoid is generated by differences of the chosen lattice points. -/
private theorem tor_sp_generated (n : ℕ) (i : Fin 4) (m : Fin 2 → ℤ)
    (hm : m ∈ hirzebruchMonoid n i) : ∃ (a b : Fin 6) (k l : ℕ),
      m = k • (tor_sp_pt n a - tor_sp_pt n (tor_sp_v i)) +
        l • (tor_sp_pt n b - tor_sp_pt n (tor_sp_v i)) := by
  rw [tor_sp_mem_iff] at hm
  have key (a b : Fin 6) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (h : m = x • (tor_sp_pt n a - tor_sp_pt n (tor_sp_v i)) +
        y • (tor_sp_pt n b - tor_sp_pt n (tor_sp_v i))) : ∃ (a b : Fin 6) (k l : ℕ),
      m = k • (tor_sp_pt n a - tor_sp_pt n (tor_sp_v i)) +
        l • (tor_sp_pt n b - tor_sp_pt n (tor_sp_v i)) := by
    refine ⟨a, b, x.toNat, y.toNat, ?_⟩
    rw [← natCast_zsmul, ← natCast_zsmul, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
    exact h
  fin_cases i <;> simp [hirzebruchRay, dotProduct, Fin.sum_univ_two] at hm
  · refine key 1 3 (m 0) (m 1) hm.1 hm.2 ?_
    ext j; fin_cases j <;> simp [tor_sp_pt, tor_sp_v]
  · refine key 0 2 (n * m 1 - m 0) (m 1) (by linarith [hm.2]) hm.1 ?_
    ext j; fin_cases j <;> simp [tor_sp_pt, tor_sp_v]; ring
  · refine key 5 1 (n * m 1 - m 0) (-m 1) (by linarith [hm.1]) (by linarith [hm.2]) ?_
    ext j; fin_cases j <;> simp [tor_sp_pt, tor_sp_v]; ring
  · refine key 4 0 (m 0) (-m 1) hm.2 (by linarith [hm.1]) ?_
    ext j; fin_cases j <;> simp [tor_sp_pt, tor_sp_v]

variable (R : Type u) [CommRing R] (n : ℕ)

/-- Dehomogenization at the vertex of the cone `i`. -/
private def tor_sp_hom (i : Fin 4) :
    MvPolynomial (Fin (5 + 1)) R →+* AddMonoidAlgebra R (hirzebruchMonoid n i) :=
  MvPolynomial.eval₂Hom (algebraMap R (AddMonoidAlgebra R (hirzebruchMonoid n i)))
    fun j ↦ AddMonoidAlgebra.single ⟨_, tor_sp_pt_mem n i j⟩ 1

/-- Dehomogenization at the vertex of the cone `i`, on the torus. -/
private def tor_sp_torusHom (i : Fin 4) :
    MvPolynomial (Fin (5 + 1)) R →+* AddMonoidAlgebra R (Fin 2 → ℤ) :=
  MvPolynomial.eval₂Hom (algebraMap R (AddMonoidAlgebra R (Fin 2 → ℤ)))
    fun j ↦ AddMonoidAlgebra.single (tor_sp_pt n j - tor_sp_pt n (tor_sp_v i)) 1

private theorem tor_sp_torusHom_eq (i : Fin 4) :
    (AddMonoidAlgebra.mapDomainRingHom R (hirzebruchMonoid n i).subtype).comp (tor_sp_hom R n i) =
      tor_sp_torusHom R n i := by
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
  · rw [RingHom.comp_apply, tor_sp_hom, tor_sp_torusHom, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_C]
    exact RingHom.congr_fun
      (AddMonoidAlgebra.mapDomainRingHom_comp_algebraMap (hirzebruchMonoid n i).subtype) r
  · rw [RingHom.comp_apply, tor_sp_hom, tor_sp_torusHom, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_X', AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]
    rfl

private theorem tor_sp_hom_vertex (i : Fin 4) :
    tor_sp_hom R n i (MvPolynomial.X (tor_sp_v i)) = 1 := by
  rw [tor_sp_hom, MvPolynomial.eval₂Hom_X', AddMonoidAlgebra.one_def]
  congr 1
  exact Subtype.ext (sub_self _)

/-- Every function on a chart is the dehomogenization of a form. -/
private theorem tor_sp_hom_surj (i : Fin 4) (a : AddMonoidAlgebra R (hirzebruchMonoid n i)) :
    ∃ (d : ℕ) (f : MvPolynomial (Fin (5 + 1)) R), f ∈ polyGrading R 5 d ∧
      tor_sp_hom R n i f = a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, zero_mem _, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨d, f, hf, rfl⟩ := ha
    obtain ⟨e, g, hg, rfl⟩ := hb
    refine ⟨d + e, f * MvPolynomial.X (tor_sp_v i) ^ e + MvPolynomial.X (tor_sp_v i) ^ d * g,
      add_mem ?_ ?_, ?_⟩
    · exact MvPolynomial.IsHomogeneous.mul hf (MvPolynomial.isHomogeneous_X_pow _ _)
    · exact MvPolynomial.IsHomogeneous.mul (MvPolynomial.isHomogeneous_X_pow _ _) hg
    · simp only [map_add, map_mul, map_pow, tor_sp_hom_vertex, one_pow, one_mul, mul_one]
  | single m r =>
    obtain ⟨a, b, k, l, h⟩ := tor_sp_generated n i m.1 m.2
    refine ⟨0 + k + l, MvPolynomial.C r * MvPolynomial.X a ^ k * MvPolynomial.X b ^ l,
      ((MvPolynomial.isHomogeneous_C _ r).mul (MvPolynomial.isHomogeneous_X_pow _ _)).mul
        (MvPolynomial.isHomogeneous_X_pow _ _), ?_⟩
    have hr : algebraMap R (AddMonoidAlgebra R (hirzebruchMonoid n i)) r =
        AddMonoidAlgebra.single 0 r := rfl
    rw [map_mul, map_mul, map_pow, map_pow, tor_sp_hom, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_pow, hr, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, one_pow, one_pow, mul_one, mul_one, zero_add]
    congr 1
    exact Subtype.ext h.symm

private theorem tor_sp_irrelevant {X : Scheme.{u}} (f : MvPolynomial (Fin (5 + 1)) R →+* Γ(X, ⊤))
    (j : Fin 6) (h : IsUnit (f (MvPolynomial.X j))) :
    (HomogeneousIdeal.irrelevant (polyGrading R 5)).toIdeal.map f = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f
    (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (X_mem_one R 5 j))) h

/-- The dehomogenization as a map to global functions of the chart. -/
private def tor_sp_sec (i : Fin 4) : MvPolynomial (Fin (5 + 1)) R →+*
    Γ(Spec (CommRingCat.of (AddMonoidAlgebra R (hirzebruchMonoid n i))), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra R (hirzebruchMonoid n i)))).inv.hom.comp
    (tor_sp_hom R n i)

private theorem tor_sp_sec_vertex (i : Fin 4) :
    tor_sp_sec R n i (MvPolynomial.X (tor_sp_v i)) = 1 :=
  (congrArg (Scheme.ΓSpecIso (CommRingCat.of
    (AddMonoidAlgebra R (hirzebruchMonoid n i)))).inv.hom (tor_sp_hom_vertex R n i)).trans
      (map_one _)

private theorem tor_sp_sec_top (i : Fin 4) :
    (HomogeneousIdeal.irrelevant (polyGrading R 5)).toIdeal.map (tor_sp_sec R n i) = ⊤ :=
  tor_sp_irrelevant R _ (tor_sp_v i) (tor_sp_sec_vertex R n i ▸ isUnit_one)

/-- The map of a chart to projective space. -/
private def tor_sp_map (i : Fin 4) :
    Spec (CommRingCat.of (AddMonoidAlgebra R (hirzebruchMonoid n i))) ⟶ Proj (polyGrading R 5) :=
  Proj.fromOfGlobalSections (polyGrading R 5) (tor_sp_sec R n i) (tor_sp_sec_top R n i)

private theorem tor_sp_map_base (i : Fin 4) : tor_sp_map R n i ≫ projToSpecCoeff R 5 =
    Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R (hirzebruchMonoid n i)))) := by
  rw [tor_sp_map, projToSpecCoeff, Proj.fromOfGlobalSections_toSpecZero_assoc,
    ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
  have h1 : ((GradedRing.projZeroRingHom' (polyGrading R 5)
      (algebraMap R (MvPolynomial (Fin (5 + 1)) R) r) : polyGrading R 5 0) :
        MvPolynomial (Fin (5 + 1)) R) = MvPolynomial.C r :=
    DirectSum.decompose_of_mem_same _
      ((MvPolynomial.mem_homogeneousSubmodule 0 _).2 (MvPolynomial.isHomogeneous_C _ r))
  have h2 : tor_sp_hom R n i (MvPolynomial.C r) =
      algebraMap R (AddMonoidAlgebra R (hirzebruchMonoid n i)) r := MvPolynomial.eval₂Hom_C _ _ _
  refine (congrArg (fun z ↦ (Scheme.ΓSpecIso _).hom.hom (tor_sp_sec R n i z)) h1).trans ?_
  exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Iso.inv_hom_id (Scheme.ΓSpecIso
    (CommRingCat.of (AddMonoidAlgebra R (hirzebruchMonoid n i)))))) _).trans h2

private theorem tor_sp_torus_compat (i j : Fin 4) :
    tor_hc_torus R (hirzebruchMonoid n i) ≫ tor_sp_map R n i =
      tor_hc_torus R (hirzebruchMonoid n j) ≫ tor_sp_map R n j := by
  let T := Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra R (Fin 2 → ℤ)))
  let g (i : Fin 4) := T.inv.hom.comp (tor_sp_torusHom R n i)
  have hg (i : Fin 4) : (tor_hc_torus R (hirzebruchMonoid n i)).appTop.hom.comp
      (tor_sp_sec R n i) = g i := by
    have h := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R (hirzebruchMonoid n i).subtype))
    have h' := congrArg CommRingCat.Hom.hom h
    change _ = T.inv.hom.comp (tor_sp_torusHom R n i)
    rw [← tor_sp_torusHom_eq]
    exact congrArg (fun f ↦ RingHom.comp f (tor_sp_hom R n i)) h'.symm
  have hgt (i : Fin 4) : (HomogeneousIdeal.irrelevant (polyGrading R 5)).toIdeal.map (g i) = ⊤ := by
    refine tor_sp_irrelevant R _ (tor_sp_v i) ?_
    rw [← hg, RingHom.comp_apply, tor_sp_sec_vertex, map_one]
    exact isUnit_one
  have hm (i : Fin 4) : tor_hc_torus R (hirzebruchMonoid n i) ≫ tor_sp_map R n i =
      Proj.fromOfGlobalSections (polyGrading R 5) (g i) (hgt i) := by
    rw [tor_sp_map, Proj.comp_fromOfGlobalSections _ _ _ _ (by rw [hg]; exact hgt i)]
    congr 1
    exact hg i
  rw [hm, hm]
  let w (i j : Fin 4) : AddMonoidAlgebra R (Fin 2 → ℤ) :=
    AddMonoidAlgebra.single (tor_sp_pt n (tor_sp_v i) - tor_sp_pt n (tor_sp_v j)) 1
  have hw (i j : Fin 4) : w i j * w j i = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, sub_add_sub_cancel, sub_self, one_mul,
      AddMonoidAlgebra.one_def]
  let u : (AddMonoidAlgebra R (Fin 2 → ℤ))ˣ := ⟨w i j, w j i, hw i j, hw j i⟩
  refine Proj.fromOfGlobalSections_congr_unit (polyGrading R 5) (g i) (g j)
    (Units.map T.inv.hom.toMonoidHom u) (fun d a ha ↦ ?_) _ _
  have hk : tor_sp_torusHom R n j a = w i j ^ d * tor_sp_torusHom R n i a := by
    rw [tor_sp_torusHom, tor_sp_torusHom, ← MvPolynomial.IsHomogeneous.eval₂Hom_const_mul ha]
    congr 2
    funext k
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    abel
  exact (congrArg T.inv.hom hk).trans ((map_mul _ _ _).trans (congrArg (· * _) (map_pow _ _ _)))

private theorem tor_sp_comp_closed {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsClosedImmersion f) (hg : IsClosedImmersion g) : IsClosedImmersion (f ≫ g) :=
  inferInstance

private theorem tor_sp_iso_restrict_closed {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (U : Y.Opens) :
    IsClosedImmersion (f ∣_ U) :=
  IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) inferInstance U

/-- A chart morphism to `Proj` is a closed immersion if every function is a dehomogenized form. -/
private theorem tor_sp_chart_closed {X : Scheme.{u}} [IsAffine X]
    (f : MvPolynomial (Fin (5 + 1)) R →+* Γ(X, ⊤)) (j : Fin (5 + 1))
    (h1 : f (MvPolynomial.X j) = 1)
    (hf : ∀ a, ∃ (d : ℕ) (F : MvPolynomial (Fin (5 + 1)) R), F ∈ polyGrading R 5 d ∧ f F = a) :
    IsClosedImmersion (Proj.toBasicOpenOfGlobalSections (polyGrading R 5) f
      (rfl : f (MvPolynomial.X j) = _) one_pos (X_mem_one R 5 j)) := by
  have hsurj : Function.Surjective ((IsLocalization.map (M := .powers (MvPolynomial.X j))
      (T := .powers (f (MvPolynomial.X j))) (Localization.Away (f (MvPolynomial.X j))) f
      (by rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])).comp
        (algebraMap (HomogeneousLocalization.Away (polyGrading R 5) (MvPolynomial.X j))
          (Localization.Away (MvPolynomial.X j : MvPolynomial (Fin (5 + 1)) R)))) := by
    intro z
    obtain ⟨⟨a, s, k, hk⟩, rfl⟩ := IsLocalization.mk'_surjective
      (Submonoid.powers (f (MvPolynomial.X j))) z
    obtain ⟨d, F, hF, rfl⟩ := hf a
    refine ⟨HomogeneousLocalization.Away.mk (polyGrading R 5) (X_mem_one R 5 j) d F
      (by rwa [smul_eq_mul, mul_one]), ?_⟩
    rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
      HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
    congr 1
    refine Subtype.ext ?_
    change f (MvPolynomial.X j ^ d) = s
    have hk' : f (MvPolynomial.X j) ^ k = s := hk
    rw [← hk', map_pow, h1, one_pow, one_pow]
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom _) hsurj
  unfold Proj.toBasicOpenOfGlobalSections
  exact tor_sp_comp_closed (tor_sp_comp_closed inferInstance (tor_sp_comp_closed
    (tor_sp_iso_restrict_closed X.toSpecΓ _) (tor_sp_comp_closed inferInstance this))) inferInstance

private theorem tor_sp_sec_surj (i : Fin 4) (a) : ∃ (d : ℕ) (F : MvPolynomial (Fin (5 + 1)) R),
    F ∈ polyGrading R 5 d ∧ tor_sp_sec R n i F = a := by
  let T := Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra R (hirzebruchMonoid n i)))
  obtain ⟨d, F, hF, h⟩ := tor_sp_hom_surj R n i (T.hom.hom a)
  refine ⟨d, F, hF, (congrArg T.inv.hom h).trans ?_⟩
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom T.hom_inv_id) a

/-- The standard open of projective space at the vertex of the cone `i`. -/
private def tor_sp_open (i : Fin 4) :
    (AlgebraicGeometry.Proj (polyGrading R 5)).Opens :=
  Proj.basicOpen (polyGrading R 5) (MvPolynomial.X (tor_sp_v i))

private theorem tor_sp_map_preimage (i : Fin 4) : tor_sp_map R n i ⁻¹ᵁ tor_sp_open R i = ⊤ := by
  rw [tor_sp_map, tor_sp_open, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos
    (X_mem_one R 5 _), tor_sp_sec_vertex]
  exact Scheme.basicOpen_of_isUnit _ isUnit_one

private theorem tor_sp_map_closed (i : Fin 4) :
    IsClosedImmersion (tor_sp_map R n i ∣_ tor_sp_open R i) := by
  have h := tor_sp_chart_closed R (tor_sp_sec R n i) (tor_sp_v i) (tor_sp_sec_vertex R n i)
    (tor_sp_sec_surj R n i)
  have e := Proj.fromOfGlobalSections_morphismRestrict (polyGrading R 5) (tor_sp_sec R n i)
    (tor_sp_sec_top R n i) one_pos (X_mem_one R 5 (tor_sp_v i))
  change IsClosedImmersion (Proj.fromOfGlobalSections (polyGrading R 5) (tor_sp_sec R n i)
    (tor_sp_sec_top R n i) ∣_ Proj.basicOpen (polyGrading R 5) (MvPolynomial.X (tor_sp_v i)))
  rw [e]
  infer_instance

/-- The two binomial equations which put the image in the union of the vertex charts. -/
private def tor_sp_eq : Fin 2 → MvPolynomial (Fin (5 + 1)) R :=
  ![MvPolynomial.X 4 ^ (n + 1) - MvPolynomial.X 3 ^ n * MvPolynomial.X 2,
    MvPolynomial.X 5 ^ (n + 1) - MvPolynomial.X 3 * MvPolynomial.X 2 ^ n]

private theorem tor_sp_eq_mem (e : Fin 2) : tor_sp_eq R n e ∈ polyGrading R 5 (n + 1) := by
  fin_cases e
  · exact Submodule.sub_mem _ (MvPolynomial.isHomogeneous_X_pow _ _)
      ((MvPolynomial.isHomogeneous_X_pow _ _).mul (MvPolynomial.isHomogeneous_X _ _))
  · refine Submodule.sub_mem _ (MvPolynomial.isHomogeneous_X_pow _ _) ?_
    have := (MvPolynomial.isHomogeneous_X R (3 : Fin (5 + 1))).mul
      (MvPolynomial.isHomogeneous_X_pow (R := R) (2 : Fin (5 + 1)) n)
    rwa [add_comm 1 n] at this

private theorem tor_sp_hom_eq (i : Fin 4) (e : Fin 2) : tor_sp_hom R n i (tor_sp_eq R n e) = 0 := by
  fin_cases e
  · change tor_sp_hom R n i (MvPolynomial.X 4 ^ (n + 1) - MvPolynomial.X 3 ^ n * MvPolynomial.X 2) = 0
    simp only [tor_sp_hom, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
      AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
    rw [sub_eq_zero]
    congr 1
    refine Subtype.ext ?_
    change (n + 1) • (tor_sp_pt n 4 - _) = n • (tor_sp_pt n 3 - _) + (tor_sp_pt n 2 - _)
    ext j
    fin_cases j <;> simp [tor_sp_pt] <;> ring
  · change tor_sp_hom R n i (MvPolynomial.X 5 ^ (n + 1) - MvPolynomial.X 3 * MvPolynomial.X 2 ^ n) = 0
    simp only [tor_sp_hom, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
      AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
    rw [sub_eq_zero]
    congr 1
    refine Subtype.ext ?_
    change (n + 1) • (tor_sp_pt n 5 - _) = (tor_sp_pt n 3 - _) + n • (tor_sp_pt n 2 - _)
    ext j
    fin_cases j <;> simp [tor_sp_pt] <;> ring

private theorem tor_sp_cover (x : AlgebraicGeometry.Proj (polyGrading R 5)) :
    (∃ i, x ∈ tor_sp_open R i) ∨
      ∃ e, x ∈ Proj.basicOpen (polyGrading R 5) (tor_sp_eq R n e) := by
  by_contra! H
  obtain ⟨H1, H2⟩ := H
  simp only [tor_sp_open, Proj.mem_basicOpen, not_not] at H1 H2
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin (5 + 1)) R) ∈ x.asHomogeneousIdeal.toIdeal :=
    H1 0
  have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin (5 + 1)) R) ∈ x.asHomogeneousIdeal.toIdeal :=
    H1 1
  have h2 : (MvPolynomial.X 2 : MvPolynomial (Fin (5 + 1)) R) ∈ x.asHomogeneousIdeal.toIdeal :=
    H1 2
  have h3 : (MvPolynomial.X 3 : MvPolynomial (Fin (5 + 1)) R) ∈ x.asHomogeneousIdeal.toIdeal :=
    H1 3
  have h4 : (MvPolynomial.X 4 : MvPolynomial (Fin (5 + 1)) R) ∈ x.asHomogeneousIdeal.toIdeal := by
    refine x.isPrime.mem_of_pow_mem (n + 1) ?_
    have e : (MvPolynomial.X 4 ^ (n + 1) : MvPolynomial (Fin (5 + 1)) R) =
        tor_sp_eq R n 0 + MvPolynomial.X 3 ^ n * MvPolynomial.X 2 := (sub_add_cancel _ _).symm
    rw [e]
    exact add_mem (H2 0) (Ideal.mul_mem_left _ _ h2)
  have h5 : (MvPolynomial.X 5 : MvPolynomial (Fin (5 + 1)) R) ∈ x.asHomogeneousIdeal.toIdeal := by
    refine x.isPrime.mem_of_pow_mem (n + 1) ?_
    have e : (MvPolynomial.X 5 ^ (n + 1) : MvPolynomial (Fin (5 + 1)) R) =
        tor_sp_eq R n 1 + MvPolynomial.X 3 * MvPolynomial.X 2 ^ n := (sub_add_cancel _ _).symm
    rw [e]
    exact add_mem (H2 1) (Ideal.mul_mem_right _ _ h3)
  have hx : x ∈ ⨆ j, Proj.basicOpen (polyGrading R 5) (MvPolynomial.X j) :=
    (Proj.iSup_basicOpen_eq_top' (polyGrading R 5) MvPolynomial.X (fun j ↦ ⟨1, X_mem_one R 5 j⟩)
      (adjoin_range_X_eq_top R 5)).symm ▸ trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  fin_cases j
  exacts [hj h0, hj h1, hj h2, hj h3, hj h4, hj h5]

end HirzebruchProjective

section HirzebruchClosed

open Stacks.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {n : ℕ}

/-- A closed immersion on a dense open chart identifies the chart with the preimage. -/
private theorem tor_sp_restrict_closed {C X Y : Scheme.{u}} (j : C ⟶ X) [IsOpenImmersion j]
    (h : X ⟶ Y) [IsSeparated h] (U : Y.Opens) (hU : (j ≫ h) ⁻¹ᵁ U = ⊤)
    (hc : IsClosedImmersion ((j ≫ h) ∣_ U))
    (hd : ∀ V : X.Opens, (V : Set X).Nonempty → ((V : Set X) ∩ Set.range j).Nonempty) :
    IsClosedImmersion (h ∣_ U) := by
  have hr : Set.range j ⊆ Set.range (h ⁻¹ᵁ U).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨c, rfl⟩
    have : c ∈ (j ≫ h) ⁻¹ᵁ U := hU ▸ trivial
    exact this
  let k := IsOpenImmersion.lift (h ⁻¹ᵁ U).ι j hr
  have hk : k ≫ (h ⁻¹ᵁ U).ι = j := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion k := by
    have : IsOpenImmersion (k ≫ (h ⁻¹ᵁ U).ι) := hk ▸ inferInstance
    exact IsOpenImmersion.of_comp k (h ⁻¹ᵁ U).ι
  have hiso : IsIso ((j ≫ h) ⁻¹ᵁ U).ι := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, ⟨fun c ↦ ?_⟩⟩
    have : c ∈ Set.range ((j ≫ h) ⁻¹ᵁ U).ι := by
      rw [Scheme.Opens.range_ι, hU]; trivial
    exact this
  have hq : ((j ≫ h) ⁻¹ᵁ U).ι ≫ k ≫ (h ∣_ U) = (j ≫ h) ∣_ U := by
    rw [← cancel_mono U.ι]
    simp only [Category.assoc, morphismRestrict_ι]
    rw [reassoc_of% hk]
  have hq' : IsClosedImmersion (k ≫ (h ∣_ U)) := by
    rw [← IsIso.eq_inv_comp] at hq
    rw [hq]
    infer_instance
  have : IsSeparated (h ∣_ U) := IsZariskiLocalAtTarget.restrict ‹_› U
  have hkc : IsClosedImmersion k := IsClosedImmersion.of_comp k (h ∣_ U)
  have hks : IsIso k := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, ⟨fun c ↦ ?_⟩⟩
    by_contra hcr
    let V' : (h ⁻¹ᵁ U).toScheme.Opens := ⟨(Set.range k)ᶜ, hkc.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, ⟨c', hc'⟩⟩ := hd ((h ⁻¹ᵁ U).ι ''ᵁ V') ⟨_, c, hcr, rfl⟩
    refine hw ⟨c', (h ⁻¹ᵁ U).ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hk, hc']
    rfl
  rw [← IsIso.eq_inv_comp] at hq
  have : h ∣_ U = inv k ≫ k ≫ (h ∣_ U) := (IsIso.inv_hom_id_assoc _ _).symm
  rw [this]
  infer_instance

/-- A chart meets every nonempty open subset. -/
private theorem tor_sp_dense [IsDomain R] (M : HirzebruchModel R n) (i : Fin 4) (V : M.scheme.Opens)
    (hV : (V : Set M.scheme).Nonempty) : ((V : Set M.scheme) ∩ Set.range (M.chart i)).Nonempty := by
  obtain ⟨x, hx⟩ := hV
  obtain ⟨j, y, rfl⟩ := M.cover x
  obtain ⟨_, hz, t, rfl⟩ := (tor_hc_isDominant (R := R) (hirzebruchMonoid n j)).denseRange.inter_open_nonempty
    _ (V.isOpen.preimage (M.chart j).continuous) ⟨y, hx⟩
  refine ⟨_, hz, tor_hc_torus R (hirzebruchMonoid n i) t, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
  exact congrArg (fun f : Spec (CommRingCat.of (AddMonoidAlgebra R (Fin 2 → ℤ))) ⟶
    M.scheme ↦ f t) (M.torus_compat i j)

/-- The surface `𝔽_n` over a domain is a closed subscheme of `ℙ⁵`, given on each chart by six
lattice points of the trapezoid of `s + (n + 1) b`. -/
private theorem tor_gj_embed [IsDomain R] (M : HirzebruchModel R n) :
    ∃ h : M.scheme ⟶ AlgebraicGeometry.Proj (polyGrading R 5),
      (∀ i, M.chart i ≫ h = tor_sp_map R n i) ∧ h ≫ projToSpecCoeff R 5 = M.toBase ∧
        IsClosedImmersion h := by
  have hs : IsSeparated (projToSpecCoeff R 5) := by
    have h : projCompare R 5 ≫ (projectiveSpaceOver 5 (Spec (CommRingCat.of R)) ↘
        Spec (CommRingCat.of R)) = projToSpecCoeff R 5 := projCompare_fst R 5
    have := isProper_projectiveSpaceOver 5 (Spec (CommRingCat.of R))
    rw [← h]
    infer_instance
  obtain ⟨h, hh⟩ := tor_hc_glue M (projToSpecCoeff R 5) M.toBase (tor_sp_map R n)
    (fun i ↦ (tor_sp_map_base R n i).trans (M.chart_toBase i).symm) (tor_sp_torus_compat R n)
  have hb : h ≫ projToSpecCoeff R 5 = M.toBase := tor_hc_hom_ext M fun i ↦ by
    rw [← Category.assoc, hh, tor_sp_map_base, M.chart_toBase]
  have hMs := M.isSeparated
  have hsep : IsSeparated h := by
    have : IsSeparated (h ≫ projToSpecCoeff R 5) := hb ▸ hMs
    exact IsSeparated.of_comp h (projToSpecCoeff R 5)
  have hclosed : IsClosedImmersion h := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
      (Sum.elim (tor_sp_open R)
        fun e : Fin 2 ↦ Proj.basicOpen (polyGrading R 5) (tor_sp_eq R n e)) ?_ ?_
    · refine top_le_iff.mp fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_
      rcases tor_sp_cover R n x with ⟨i, hi⟩ | ⟨e, he⟩
      exacts [⟨Sum.inl i, hi⟩, ⟨Sum.inr e, he⟩]
    · rintro (i | e)
      · have := M.isOpenImmersion i
        refine tor_sp_restrict_closed (M.chart i) h (tor_sp_open R i) ?_ ?_
          (tor_sp_dense M i)
        · rw [hh]; exact tor_sp_map_preimage R n i
        · rw [hh]; exact tor_sp_map_closed R n i
      · have : IsEmpty (h ⁻¹ᵁ Proj.basicOpen (polyGrading R 5) (tor_sp_eq R n e)).toScheme := by
          refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
          obtain ⟨i, y, rfl⟩ := M.cover x
          have hy : y ∈ tor_sp_map R n i ⁻¹ᵁ Proj.basicOpen (polyGrading R 5) (tor_sp_eq R n e) := by
            rw [← hh]; exact hx
          rw [tor_sp_map, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ n.succ_pos
            (tor_sp_eq_mem R n e)] at hy
          have h0 : tor_sp_sec R n i (tor_sp_eq R n e) = 0 :=
            (congrArg (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra R
              (hirzebruchMonoid n i)))).inv.hom (tor_sp_hom_eq R n i e)).trans (map_zero _)
          rw [h0, Scheme.basicOpen_zero] at hy
          exact hy
        exact inferInstanceAs (IsClosedImmersion
          (h ∣_ Proj.basicOpen (polyGrading R 5) (tor_sp_eq R n e)))
  exact ⟨h, hh, hb, hclosed⟩

private theorem tor_sp_isProjective [IsDomain R] (M : HirzebruchModel R n) :
    IsProjective M.toBase := by
  obtain ⟨h, -, hb, hclosed⟩ := tor_gj_embed M
  refine IsProjectiveMorphism.isProjective ⟨5, h ≫ projCompare R 5, ?_, ?_⟩
  · exact inferInstanceAs (IsClosedImmersion (h ≫ projCompare R 5))
  · exact (Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (projCompare_fst R 5)).trans hb)

end HirzebruchClosed

/-- Paper: Complete Example B.5.2.2, p. 614. The split toric scheme `𝔽_n` over a domain is smooth
and projective with geometrically connected fibres. -/
theorem HirzebruchModel.smooth_projective {R : Type u} [CommRing R] [IsDomain R] {n : ℕ}
    (M : HirzebruchModel R n) :
    Smooth M.toBase ∧ IsProjective M.toBase ∧ GeometricallyConnected M.toBase :=
  ⟨tor_sp_smooth M, tor_sp_isProjective M, tor_sp_geometricallyConnected M⟩

/-- Paper: Complete Example B.5.2.2, p. 614. Over a field `𝔽_n` is a toric surface with diagonal
Hodge numbers. -/
theorem HirzebruchModel.isToric {k : Type u} [Field k] {n : ℕ} (M : HirzebruchModel k n) :
    IsToric M.toBase ∧ topologicalKrullDim M.scheme = (2 : ℕ) ∧ HasDiagonalHodge M.toBase := by
  sorry

/-- Paper: Complete Example B.5.2.2, p. 614. Over `𝓞_F` the rule `χ^u ↦ χ^{N(𝔞) u}` on each monoid
chart defines the norm-power full `Λ`-structure on `𝔽_n`. -/
theorem HirzebruchModel.exists_fullLambda (F : Type u) [Field F] [NumberField F] {n : ℕ}
    (M : HirzebruchModel (𝓞 F) n) :
    ∃ (X : SmoothProjectiveFullLambdaScheme F) (e : X.scheme ≅ M.scheme),
      e.hom ≫ M.toBase = (X.scheme ↘ specA F) ∧
      ∀ (a : nonZeroDivisors (Ideal (𝓞 F))) (i : Fin 4),
        M.chart i ≫ e.inv ≫ (X.lambda.psi a).asHom.left =
          Spec.map (CommRingCat.ofHom
            (powerRingHom (𝓞 F) (hirzebruchMonoid n i) (Ideal.absNorm a.val))) ≫
              M.chart i ≫ e.inv := by
  obtain ⟨hsmooth, hproj, hconn⟩ := HirzebruchModel.smooth_projective M
  have hproper : IsProper M.toBase := hproj.isProper
  have hflat : Flat M.toBase := inferInstance
  have hsep : IsSeparated M.toBase := inferInstance
  have hft : LocallyOfFiniteType M.toBase := inferInstance
  have hqc : QuasiCompact M.toBase := inferInstance
  let _ : M.scheme.Over (specA F) := ⟨M.toBase⟩
  obtain ⟨ψ, hψ⟩ := tor_hc_exists_psi F M
  let X : SmoothProjectiveFullLambdaScheme F :=
    { scheme := M.scheme
      «over» := ⟨M.toBase⟩
      flat := hflat
      separated := hsep
      locallyOfFiniteType := hft
      quasiCompact := hqc
      lambda := ⟨hflat, hsep, ψ, fun v ↦
        tor_hc_frobenius F M v _ (hψ (primeIdeal v)) (ψ (primeIdeal v)) rfl⟩
      smooth := hsmooth
      projective := hproj
      geometricallyConnected := hconn }
  refine ⟨X, Iso.refl M.scheme, Category.id_comp _, fun a i ↦ ?_⟩
  refine ((congrArg (M.chart i ≫ ·) (Category.id_comp _)).trans (hψ a i)).trans ?_
  exact congrArg _ (Category.comp_id _).symm

section Orientation

open Masullo.ADI.Scholze Opposite
open scoped Simplicial

variable {n : ℕ} (M : HirzebruchModel ℂ n)

/-- Paper: Complete Example B.5.2.2, p. 614. The singular class `a` of degree `d` is supported on the
set `D` and is positive there, with the complex orientation: some cocycle `φ` representing `a`
vanishes on every simplex all of whose points lie outside `D`, and takes the value `1` on a singular
simplex `σ` which, inside the chart of the cone `0`, is the transverse simplex given by the
normal coordinates `z : Δᵈ → ℂ²`. This fixes the integral `∫ s b = 1` of (B.5.2.2): for
`d = 2` the support is a divisor and the simplex is a positively oriented transverse disc, and for
`d = 4` it is a neighbourhood of the intersection point of the two divisors, with the complex
orientation defining the trace. -/
@[expose] def PositiveAt (D : Set M.scheme) {d : ℕ}
    (a : singularCohomologyInt (complexPointSpace M.toBase) d)
    (z : Convexity.StdSimplex ℝ (Fin (d + 1)) → ℂ × ℂ) : Prop :=
  let X := complexPointSpace M.toBase
  let α := CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ (hirzebruchMonoid n 0)))
  ∃ (φ : (singularChainsInt X).X d →ₗ[ℤ] ℤ) (σ : (TopCat.toSSet.obj X).obj (op ⦋d⦌)),
    RepresentsClass φ a ∧
    (∀ τ, (∀ t, (TopCat.toSSetObjEquiv X _ τ t).1 default ∉ D) →
      φ (simplexChain X d τ) = 0) ∧
    (∀ t, ∃ y : ComplexPointSet (Spec.map α),
      y.1 ≫ M.chart 0 = (TopCat.toSSetObjEquiv X _ σ t).1 ∧
      ∀ m : hirzebruchMonoid n 0, affineComplexEval α y (AddMonoidAlgebra.single m 1) =
        (z t).1 ^ (m.val 0).toNat * (z t).2 ^ (m.val 1).toNat) ∧
    φ (simplexChain X d σ) = 1

/-- Paper: Complete Example B.5.2.2, p. 614. The normal coordinate `(t_i - t₀) + √-1 (t_j - t₀)` of
a point `t` of the standard simplex, used for the transverse simplices of `PositiveAt`. In barycentric
coordinates the real Jacobian of `(t_i - t₀)_{i = 1…d}` has determinant `d + 1` and its unique zero
is interior. -/
@[expose] def normalCoord {d : ℕ} (t : Convexity.StdSimplex ℝ (Fin (d + 1)))
    (i j : Fin (d + 1)) : ℂ :=
  ((t.weights i - t.weights 0 : ℝ) : ℂ) + Complex.I * ((t.weights j - t.weights 0 : ℝ) : ℂ)

end Orientation

open Masullo.ADI.Scholze in
/-- Paper: Complete Example B.5.2.2, (B.5.2.2), p. 614. The integral cohomology of `𝔽_n(ℂ)` is
`ℤ[s, b] / (b², s² + n s b)`, where `s` is the class of the section of self-intersection `-n` and
`b` is the class of a fibre. In terms of bases, `1`, `(s, b)` and `s b` are bases in degrees zero,
two and four, the other groups vanish, `b² = 0` and `s² = -n s b`. Both invariant fibres have class
`b` and the other invariant section has class `s + n b`.

The orientation `∫ s b = 1` is carried by the `PositiveAt` clauses: the classes `s`, `b` and `e` are
positive, with the complex orientation, at their divisors and at the intersection point of the
divisors of the rays `0` and `1` (the chart of the cone `0` has coordinates `x`, `y` with `y = 0`
the equation of ray `1` and `x = 0` that of ray `0`). -/
theorem HirzebruchModel.cohomologyRing {n : ℕ} (M : HirzebruchModel ℂ n) :
    ∃ (one : singularCohomologyInt (complexPointSpace M.toBase) 0)
      (s b : singularCohomologyInt (complexPointSpace M.toBase) 2)
      (e : singularCohomologyInt (complexPointSpace M.toBase) (2 + 2)),
      IsUnitClass one ∧
      PositiveAt M (M.rayDivisor 1) s (fun t ↦ (0, normalCoord t 1 2)) ∧
      PositiveAt M (M.rayDivisor 0) b (fun t ↦ (normalCoord t 1 2, 0)) ∧
      PositiveAt M (M.rayDivisor 0 ∩ M.rayDivisor 1) e
        (fun t ↦ (normalCoord t 1 2, normalCoord t 3 4)) ∧
      IsSupportedOn M.toBase (M.rayDivisor 1) s ∧
      IsSupportedOn M.toBase (M.rayDivisor 0) b ∧ IsSupportedOn M.toBase (M.rayDivisor 2) b ∧
      IsSupportedOn M.toBase (M.rayDivisor 3) (s + (n : ℤ) • b) ∧
      IsCupProduct s b e ∧ IsCupProduct b s e ∧ IsCupProduct b b 0 ∧
      IsCupProduct s s (-(n : ℤ) • e) ∧
      (∀ a, ∃! m : ℤ, a = m • one) ∧ (∀ a, ∃! m : ℤ × ℤ, a = m.1 • s + m.2 • b) ∧
      (∀ a, ∃! m : ℤ, a = m • e) ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 →
        Subsingleton (singularCohomologyInt (complexPointSpace M.toBase) i) := by
  sorry

/-- Paper: Complete Example B.5.2.2, p. 614. Adjunction gives `(-K) · s = 2 - n` for the section
`s` of self-intersection `-n`. The left side is the negative of the degree of `Ω²` restricted to
the section. -/
theorem HirzebruchModel.anticanonical_degree {k : Type u} [Field k] {n : ℕ}
    (M : HirzebruchModel k n) :
    let s := (Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure (M.rayDivisor 1))).subschemeι
    (-lineDegree (s ≫ M.toBase)
      ((Scheme.Modules.pullback s).obj (M.toBase.relativeDifferentialForms 2)) : ℤ) = 2 - n := by
  sorry

section NotFano

section Chart

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  {A : Type u} [CommRing A] [IsDomain A] (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]

/-- Functions on an affine chart as sections of the structure sheaf on its image. -/
private def tor_nf_sec : CommRingCat.of A ≅ Γ(X, j ''ᵁ ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).symm ≪≫ (j.appIso ⊤).symm

private theorem tor_nf_nonempty : Nonempty ((j ''ᵁ ⊤ : X.Opens)) :=
  ⟨⟨j (genericPoint _), ⟨_, trivial, rfl⟩⟩⟩

private theorem tor_nf_mem (x : X) (h : x ∈ Set.range j) : x ∈ j ''ᵁ ⊤ := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q, trivial, rfl⟩

private theorem tor_nf_basicOpen (a : A) (q : Spec (CommRingCat.of A)) :
    j q ∈ X.basicOpen ((tor_nf_sec j).hom a) ↔ a ∉ q.asIdeal := by
  have h1 : X.basicOpen ((tor_nf_sec j).hom a) = j ''ᵁ (Spec (CommRingCat.of A)).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := (Scheme.image_basicOpen j _).symm
  rw [h1, basicOpen_eq_of_affine]
  constructor
  · rintro ⟨q', hq', h⟩
    rwa [← j.isOpenEmbedding.injective h]
  · exact fun h ↦ ⟨q, h, rfl⟩

/-- Functions on an affine chart as rational functions. -/
private def tor_nf_fn : A →+* FunctionFieldOver p :=
  have := tor_nf_nonempty j
  ((tor_nf_sec j).hom ≫ X.germToFunctionField (j ''ᵁ ⊤)).hom

private theorem tor_nf_fn_injective : Function.Injective (tor_nf_fn p j) := by
  have := tor_nf_nonempty j
  exact (X.germToFunctionField_injective (j ''ᵁ ⊤)).comp
    (ConcreteCategory.bijective_of_isIso (tor_nf_sec j).hom).1

private theorem tor_nf_mem_local (q : Spec (CommRingCat.of A)) (f : FunctionFieldOver p) :
    f ∈ localSubalgebra p (j q) ↔
      ∃ a s, s ∉ q.asIdeal ∧ tor_nf_fn p j s * f = tor_nf_fn p j a := by
  have hne := tor_nf_nonempty j
  have hm : j q ∈ j ''ᵁ ⊤ := ⟨q, trivial, rfl⟩
  have hU : IsAffineOpen (j ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion j
  let γ : X.presheaf.stalk (j q) →+* FunctionFieldOver p :=
    algebraMap (X.presheaf.stalk (j q)) X.functionField
  have hg (a : A) : tor_nf_fn p j a = γ
      (X.presheaf.germ _ (j q) hm ((tor_nf_sec j).hom a)) :=
    (Scheme.algebraMap_germ_eq_germToFunctionField X hm _).symm
  have hu (s : A) : s ∉ q.asIdeal ↔ IsUnit (X.presheaf.germ _ (j q) hm ((tor_nf_sec j).hom s)) := by
    rw [← tor_nf_basicOpen j, Scheme.mem_basicOpen _ _ _ hm]
  constructor
  · rintro ⟨t, rfl⟩
    let : Algebra Γ(X, j ''ᵁ ⊤) (X.presheaf.stalk (j q)) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨j q, hm⟩ : (j ''ᵁ ⊤ : X.Opens))
    have : IsLocalization.AtPrime (X.presheaf.stalk (j q))
      (hU.primeIdealOf ⟨j q, hm⟩).asIdeal := hU.isLocalization_stalk ⟨j q, hm⟩
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (hU.primeIdealOf ⟨j q, hm⟩).asIdeal.primeCompl t
    obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (tor_nf_sec j).hom).2 a
    obtain ⟨s, hs⟩ := s
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (tor_nf_sec j).hom).2 s
    refine ⟨a, s, ?_, ?_⟩
    · rw [← tor_nf_basicOpen j]
      exact (hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨j q, hm⟩ _).mpr hs
    · refine Eq.trans (?_ : _ = γ _ * γ t) ((map_mul γ _ _).symm.trans
        (congrArg γ ((mul_comm _ _).trans h)) |>.trans (hg a).symm)
      rw [hg]
      rfl
  · rintro ⟨a, s, hs, h⟩
    obtain ⟨w, hw⟩ := (hu s).mp hs
    refine ⟨X.presheaf.germ _ (j q) hm ((tor_nf_sec j).hom a) * ↑w⁻¹, ?_⟩
    have h0 : tor_nf_fn p j s ≠ 0 :=
      (map_ne_zero_iff _ (tor_nf_fn_injective p j)).mpr fun h ↦ hs (h ▸ zero_mem _)
    refine mul_left_cancel₀ (M₀ := FunctionFieldOver p) h0 (Eq.trans ?_ h.symm)
    rw [hg, hg, ← hw]
    refine (map_mul γ _ _).symm.trans (congrArg γ ?_)
    rw [mul_left_comm, Units.mul_inv, mul_one]

private theorem tor_nf_fn_algebraMap [Algebra k A]
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A))) (c : k) :
    tor_nf_fn p j (algebraMap k A c) = algebraMap k (FunctionFieldOver p) c := by
  have hne := tor_nf_nonempty j
  have key : CommRingCat.ofHom (algebraMap k A) ≫ (tor_nf_sec j).hom =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫ X.presheaf.map (homOfLE le_top).op := by
    rw [← cancel_mono (j.appIso ⊤).hom]
    have h1 : (tor_nf_sec j).hom ≫ (j.appIso ⊤).hom = (Scheme.ΓSpecIso (CommRingCat.of A)).inv := by
      simp [tor_nf_sec]
    rw [Category.assoc, h1, Scheme.ΓSpecIso_inv_naturality, Category.assoc, Category.assoc,
      Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, ← hj, Scheme.Hom.comp_appTop]
    exact congrArg (fun φ ↦ (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫ φ)
      (Scheme.Hom.app_eq_appLE j)
  have h2 := congrArg (fun φ ↦ (φ ≫ X.germToFunctionField (j ''ᵁ ⊤)) c) key
  refine h2.trans ?_
  rw [Category.assoc, Category.assoc]
  exact congrArg (fun φ ↦ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫ φ) c)
    (X.presheaf.germ_res _ _ _)

private theorem tor_nf_germ_stalkMap {Y Z : Scheme.{u}} (f : Y ⟶ Z) (U : Z.Opens) (V : Y.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (y : Y) (hy : y ∈ V) (hfy : f y ∈ U) :
    Z.presheaf.germ U (f y) hfy ≫ f.stalkMap y = f.appLE U V e ≫ Y.presheaf.germ V y hy := by
  rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE, Category.assoc]
  exact congrArg (f.app U ≫ ·) (Y.presheaf.germ_res (homOfLE e) y hy).symm

private theorem tor_nf_sec_appLE {B : Type u} [CommRing B] (g : A →+* B)
    (e : ⊤ ≤ (Spec.map (CommRingCat.ofHom g) ≫ j) ⁻¹ᵁ (j ''ᵁ ⊤)) :
    (tor_nf_sec j).hom ≫ (Spec.map (CommRingCat.ofHom g) ≫ j).appLE (j ''ᵁ ⊤) ⊤ e =
      CommRingCat.ofHom g ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv := by
  have h1 : (tor_nf_sec j).hom ≫ j.appLE (j ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq j ⊤).ge =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv := by
    rw [← Scheme.Hom.appIso_hom']
    simp [tor_nf_sec]
  rw [← Scheme.Hom.appLE_comp_appLE _ _ _ ⊤ _ (Scheme.Hom.preimage_image_eq j ⊤).ge le_top,
    reassoc_of% h1, Scheme.ΓSpecIso_inv_naturality]
  exact congrArg (_ ≫ ·) (Scheme.Hom.app_eq_appLE _).symm

/-- Restriction of rational functions along a dominant map from an affine scheme. -/
private theorem tor_nf_restrict {B : Type u} [CommRing B] [IsDomain B]
    (t : Spec (CommRingCat.of B) ⟶ X)
    (ht : t (genericPoint (Spec (CommRingCat.of B))) = genericPoint X) :
    ∃ (L : Type u) (_ : Field L) (ρ : FunctionFieldOver p →+* L) (i : B →+* L),
      Function.Injective i ∧
      ∀ {A : Type u} [CommRing A] [IsDomain A] (j : Spec (CommRingCat.of A) ⟶ X)
        [IsOpenImmersion j] (g : A →+* B), Spec.map (CommRingCat.ofHom g) ≫ j = t →
        ∀ a, ρ (tor_nf_fn p j a) = i (g a) := by
  refine ⟨(Spec (CommRingCat.of B)).functionField, inferInstance,
    (X.presheaf.stalkSpecializes (specializes_of_eq ht) ≫ t.stalkMap _).hom,
    ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
        (Spec (CommRingCat.of B)).presheaf.germ ⊤ (genericPoint _) trivial).hom,
    (germ_injective_of_isIntegral _ _ _).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv).1, ?_⟩
  intro A _ _ j _ g hg a
  subst hg
  have hne := tor_nf_nonempty j
  let η := genericPoint (Spec (CommRingCat.of B))
  let t := Spec.map (CommRingCat.ofHom g) ≫ j
  have hm : t η ∈ j ''ᵁ ⊤ := ⟨_, trivial, rfl⟩
  have e1 : X.germToFunctionField (j ''ᵁ ⊤) ≫
      X.presheaf.stalkSpecializes (specializes_of_eq ht) = X.presheaf.germ _ (t η) hm :=
    X.presheaf.germ_stalkSpecializes _ _
  have e3 : (tor_nf_sec j).hom ≫ X.germToFunctionField (j ''ᵁ ⊤) ≫
      X.presheaf.stalkSpecializes (specializes_of_eq ht) ≫ t.stalkMap η =
      CommRingCat.ofHom g ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
        (Spec (CommRingCat.of B)).presheaf.germ ⊤ η trivial := by
    have hle : ⊤ ≤ t ⁻¹ᵁ (j ''ᵁ ⊤) := fun x _ ↦ ⟨_, trivial, rfl⟩
    rw [reassoc_of% e1, tor_nf_germ_stalkMap t _ ⊤ hle η trivial hm,
      reassoc_of% tor_nf_sec_appLE j g hle]
  exact congrArg (fun φ ↦ φ a) e3

end Chart

end NotFano

section NotFanoAlgebra

/-- A fraction which is integral at every prime element lies in a factorial ring. -/
private theorem tor_nf_ufd {A K : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [Field K] (θ : A →+* K) (hθ : Function.Injective θ) (h : K)
    (hh : ∃ a b, b ≠ 0 ∧ θ b * h = θ a)
    (hp : ∀ π, Prime π → ∃ a s, ¬ π ∣ s ∧ θ s * h = θ a) : ∃ a, h = θ a := by
  obtain ⟨a, b, hb, hab⟩ := hh
  induction b using UniqueFactorizationMonoid.induction_on_prime generalizing a with
  | h₁ => exact absurd rfl hb
  | h₂ u hu =>
    obtain ⟨u, rfl⟩ := hu
    refine ⟨↑u⁻¹ * a, ?_⟩
    rw [map_mul, ← hab, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  | h₃ b π hb0 hπ ih =>
    obtain ⟨a', s, hs, h'⟩ := hp π hπ
    have e : s * a = π * b * a' := by
      apply hθ
      rw [map_mul, map_mul, ← hab, ← h']
      ring
    have hd : π ∣ a := (hπ.dvd_or_dvd ⟨b * a', by rw [e, mul_assoc]⟩).resolve_left hs
    obtain ⟨c, rfl⟩ := hd
    refine ih c hb0 ?_
    refine mul_left_cancel₀ ((map_ne_zero_iff θ hθ).mpr hπ.ne_zero) ?_
    rw [← mul_assoc, ← map_mul, hab, map_mul]

open MvPolynomial

variable {k : Type u} [Field k]

/-- Restriction of a polynomial in two variables to the first axis. -/
private def tor_nf_axis : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
  aeval ![Polynomial.X, 0]

private theorem tor_nf_axis_X0 : tor_nf_axis (k := k) (X 0) = Polynomial.X := by
  rw [tor_nf_axis, aeval_X]; rfl

private theorem tor_nf_axis_X1 : tor_nf_axis (k := k) (X 1) = 0 := by
  rw [tor_nf_axis, aeval_X]; rfl

private theorem tor_nf_axis_sub (f : MvPolynomial (Fin 2) k) :
    (X 1 : MvPolynomial (Fin 2) k) ∣ f - Polynomial.aeval (X 0) (tor_nf_axis f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes, sub_self]
    exact dvd_zero _
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f i hf =>
    fin_cases i
    · have := hf.mul_right (X 0)
      simp only [Fin.zero_eta, Fin.isValue, map_mul, tor_nf_axis_X0, Polynomial.aeval_X]
      rwa [sub_mul] at this
    · simp only [Fin.mk_one, Fin.isValue, map_mul, tor_nf_axis_X1, mul_zero, map_zero, sub_zero]
      exact dvd_mul_left _ _

private theorem tor_nf_axis_eq_zero {f : MvPolynomial (Fin 2) k} (h : tor_nf_axis f = 0) :
    (X 1 : MvPolynomial (Fin 2) k) ∣ f := by
  have := tor_nf_axis_sub f
  rwa [h, map_zero, sub_zero] at this

/-- Clearing denominators in the coordinate change of the Hirzebruch surface. -/
private theorem tor_nf_clear {K : Type*} [Field K] [Algebra k K] (n : ℕ)
    (ψ ψ' : MvPolynomial (Fin 2) k →ₐ[k] K) (h0 : ψ (X 0) ≠ 0) (h1 : ψ' (X 0) = (ψ (X 0))⁻¹)
    (h2 : ψ' (X 1) = ψ (X 0) ^ n * ψ (X 1)) (P : MvPolynomial (Fin 2) k) :
    ∃ (m : ℕ) (Q : MvPolynomial (Fin 2) k), ψ Q = ψ (X 0) ^ m * ψ' P ∧
      (tor_nf_axis Q).natDegree ≤ m := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, C a, ?_, ?_⟩
    · rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes, pow_zero, one_mul]
    · rw [← algebraMap_eq, AlgHom.commutes]
      exact (Polynomial.natDegree_C a).le
  | add f g hf hg =>
    obtain ⟨m, Q, hQ, hd⟩ := hf
    obtain ⟨m', Q', hQ', hd'⟩ := hg
    refine ⟨m + m', X 0 ^ m' * Q + X 0 ^ m * Q', ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, hQ, hQ']
      ring
    · simp only [map_add, map_mul, map_pow, tor_nf_axis_X0]
      refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
      · refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_X_pow]; omega
      · refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_X_pow]; omega
  | mul_X f i hf =>
    obtain ⟨m, Q, hQ, hd⟩ := hf
    fin_cases i
    · refine ⟨m + 1, Q, ?_, hd.trans (Nat.le_succ m)⟩
      simp only [Fin.zero_eta, map_mul, h1, hQ]
      rw [pow_succ]
      field_simp
    · refine ⟨m, Q * (X 0 ^ n * X 1), ?_, ?_⟩
      · simp only [Fin.mk_one, map_mul, map_pow, h2, hQ]
        ring
      · rw [map_mul, map_mul, tor_nf_axis_X1, mul_zero, mul_zero, Polynomial.natDegree_zero]
        exact Nat.zero_le m

/-- A function regular on both charts along the negative section is constant on it. -/
private theorem tor_nf_const {K : Type*} [Field K] [Algebra k K] (n N : ℕ)
    (ψ ψ' : MvPolynomial (Fin 2) k →ₐ[k] K) (hψ : Function.Injective ψ) (h0 : ψ (X 0) ≠ 0)
    (h1 : ψ' (X 0) = (ψ (X 0))⁻¹) (h2 : ψ' (X 1) = ψ (X 0) ^ n * ψ (X 1))
    (P P' : MvPolynomial (Fin 2) k) (ε : k) (hε : ε ≠ 0)
    (h : ψ' P' = algebraMap k K ε * ψ (X 0) ^ N * ψ P) (hP : tor_nf_axis P ≠ 0) :
    N = 0 ∧ ∃ c : k, c ≠ 0 ∧ (X 1 : MvPolynomial (Fin 2) k) ∣ P - C c := by
  obtain ⟨m, Q, hQ, hd⟩ := tor_nf_clear n ψ ψ' h0 h1 h2 P'
  have e : Q = C ε * X 0 ^ (m + N) * P := by
    apply hψ
    rw [hQ, h, map_mul, map_mul, map_pow, ← algebraMap_eq, AlgHom.commutes]
    ring
  have e2 : tor_nf_axis Q = Polynomial.C ε * (Polynomial.X ^ (m + N) * tor_nf_axis P) := by
    rw [e, map_mul, map_mul, map_pow, tor_nf_axis_X0, ← algebraMap_eq, AlgHom.commutes, mul_assoc]
    rfl
  rw [e2, Polynomial.natDegree_C_mul hε, Polynomial.natDegree_X_pow_mul _ hP] at hd
  have hd0 : (tor_nf_axis P).natDegree = 0 := by omega
  refine ⟨by omega, (tor_nf_axis P).coeff 0, ?_, ?_⟩
  · intro hc
    exact hP ((Polynomial.eq_C_of_natDegree_eq_zero hd0).trans (by rw [hc, map_zero]))
  · have := tor_nf_axis_sub P
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at this
    simpa only [Polynomial.aeval_C, algebraMap_eq] using this

end NotFanoAlgebra

section NotFanoOrders

open MvPolynomial

section Orders

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Coordinates on a localization of a polynomial ring give a basis of differentials. -/
private theorem tor_nf_basis {R : Subalgebra k K} (φ : MvPolynomial (Fin 2) k →ₐ[k] R)
    (M : Submonoid (MvPolynomial (Fin 2) k))
    (hM : @IsLocalization _ _ M R _ φ.toRingHom.toAlgebra) :
    ∃ b : Module.Basis (Fin 2) R Ω[R⁄k], ∀ i, b i = KaehlerDifferential.D k R (φ (X i)) := by
  let : Algebra (MvPolynomial (Fin 2) k) R := φ.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin 2) k) R :=
    .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : IsLocalization M R := hM
  refine ⟨(KaehlerDifferential.mvPolynomialBasis k (Fin 2)).ofIsLocalizedModule R M
    (KaehlerDifferential.map k k (MvPolynomial (Fin 2) k) R), fun i ↦ ?_⟩
  rw [Module.Basis.ofIsLocalizedModule_apply, KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.map_D]
  rfl

private theorem tor_nf_unit_ne {R : Subalgebra k K} (u : Rˣ) : ((u : R) : K) ≠ 0 :=
  fun h ↦ u.ne_zero (Subtype.ext h)

private theorem tor_nf_unit_zpow {R : Subalgebra k K} (x : Rˣ) (i : ℤ) :
    (((x ^ i : Rˣ) : R) : K) = ((x : R) : K) ^ i := by
  have := congrArg Units.val (map_zpow (Units.map (R.val : R →* K)) x i)
  rwa [Units.val_zpow_eq_zpow_val] at this

/-- The order of a rational form is the order of its coefficient in local coordinates. -/
private theorem tor_nf_formOrder {R : Subalgebra k K} (φ : MvPolynomial (Fin 2) k →ₐ[k] R)
    (M : Submonoid (MvPolynomial (Fin 2) k))
    (hM : @IsLocalization _ _ M R _ φ.toRingHom.toAlgebra) {ω : ⋀[K]^2 Ω[K⁄k]} {a : ℤ}
    (h : HasFormOrderAt R ω a) :
    ∃ g, ω = g • exteriorPower.ιMulti K 2 (fun i ↦ KaehlerDifferential.D k K (φ (X i) : K)) ∧
      HasOrderAt R g a := by
  obtain ⟨b, hb⟩ := tor_nf_basis φ M hM
  obtain ⟨b', g', ⟨ϖ, e, hϖ, hg'⟩, h2⟩ := h
  let A : Ω[R⁄k] [⋀^Fin 2]→ₗ[R] ⋀[K]^2 Ω[K⁄k] :=
    { ((exteriorPower.ιMulti K 2).toMultilinearMap.restrictScalars R).compLinearMap
        (fun _ ↦ KaehlerDifferential.map k k R K) with
      map_eq_zero_of_eq' := fun v i j hv hij ↦
        (exteriorPower.ιMulti K 2).map_eq_zero_of_eq _
          (congrArg (KaehlerDifferential.map k k R K) hv) hij }
  have hA (c : Module.Basis (Fin 2) R Ω[R⁄k]) : A c =
      exteriorPower.ιMulti K 2 (fun i ↦ KaehlerDifferential.map k k R K (c i)) := rfl
  have hAb : A b = exteriorPower.ιMulti K 2 (fun i ↦ KaehlerDifferential.D k K (φ (X i) : K)) := by
    rw [hA]
    refine congrArg _ (funext fun i ↦ ?_)
    rw [hb, KaehlerDifferential.map_D]
    rfl
  obtain ⟨u, hu⟩ := b.isUnit_det b'
  have h3 : A b' = ((u : R) : K) • A b := by
    rw [tor_lp_alternating_basis A b b', ← hu]
    exact (algebraMap_smul K (u : R) (A b)).symm
  refine ⟨g' * ((u : R) : K), ?_, ϖ, e * u, hϖ, ?_⟩
  · rw [h2, ← hA, h3, smul_smul, hAb]
  · rw [hg', Units.val_mul, MulMemClass.coe_mul]
    ring

private theorem tor_nf_formOrder_rank {R : Subalgebra k K} [Nontrivial R]
    (φ : MvPolynomial (Fin 2) k →ₐ[k] R) (M : Submonoid (MvPolynomial (Fin 2) k))
    (hM : @IsLocalization _ _ M R _ φ.toRingHom.toAlgebra) {d : ℕ} {ω : ⋀[K]^d Ω[K⁄k]} {a : ℤ}
    (h : HasFormOrderAt R ω a) : d = 2 := by
  obtain ⟨b, -⟩ := tor_nf_basis φ M hM
  obtain ⟨b', -⟩ := h
  simpa only [Fintype.card_fin] using Fintype.card_congr (b'.indexEquiv b)

private theorem tor_nf_order_combine {R : Subalgebra k K} [IsDiscreteValuationRing R]
    {f g : K} {a b : ℤ} (hf : HasOrderAt R f b) (hg : HasOrderAt R g a) (m : ℕ) :
    HasOrderAt R (f * (g ^ m)⁻¹) (b - m * a) := by
  obtain ⟨ϖ, e, hϖ, rfl⟩ := hf
  obtain ⟨ϖ', e', hϖ', rfl⟩ := hg
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.associated_of_irreducible R hϖ hϖ'
  have hϖ0 : (ϖ : K) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hw' : (ϖ' : K) = (ϖ : K) * ((w : R) : K) := (congrArg Subtype.val hw).symm
  refine ⟨ϖ, e * (e' * w ^ a) ^ (-(m : ℤ)), hϖ, ?_⟩
  rw [hw', mul_zpow, Units.val_mul, MulMemClass.coe_mul, tor_nf_unit_zpow, Units.val_mul,
    MulMemClass.coe_mul, tor_nf_unit_zpow, zpow_sub₀ hϖ0, mul_comm (m : ℤ) a, zpow_mul,
    zpow_natCast, zpow_neg, zpow_natCast]
  simp only [mul_pow, mul_inv, div_eq_mul_inv]
  ring

private theorem tor_nf_mem_of_order {R : Subalgebra k K} {h : K} {b : ℤ}
    (hh : HasOrderAt R h b) (hb : 0 ≤ b) : h ∈ R := by
  obtain ⟨ϖ, e, -, rfl⟩ := hh
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  rw [zpow_natCast]
  exact R.mul_mem (e : R).2 (R.pow_mem ϖ.2 _)

private theorem tor_nf_inv_mem_of_order {R : Subalgebra k K} {h : K}
    (hh : HasOrderAt R h 0) : h⁻¹ ∈ R := by
  obtain ⟨ϖ, e, -, rfl⟩ := hh
  rw [zpow_zero, mul_one, ← zpow_neg_one, ← tor_nf_unit_zpow]
  exact Subtype.coe_prop _

private theorem tor_nf_order_eq_zero {R : Subalgebra k K} {h : K} {b : ℤ}
    (hh : HasOrderAt R h b) (h0 : h ≠ 0) (h1 : h ∈ R) (h2 : h⁻¹ ∈ R) : b = 0 := by
  obtain ⟨ϖ, e, hϖ, rfl⟩ := hh
  let w : Rˣ := ⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext (mul_inv_cancel₀ h0),
    Subtype.ext (inv_mul_cancel₀ h0)⟩
  refine tor_lp_zpow_unit hϖ (e⁻¹ * w) ?_
  rw [Units.val_mul, MulMemClass.coe_mul, ← zpow_neg_one, tor_nf_unit_zpow, zpow_neg_one]
  exact (inv_mul_cancel_left₀ (tor_nf_unit_ne e) _).symm

/-- The change of coordinates `(x, y) ↦ (x⁻¹, xⁿ y)` on the top form. -/
private theorem tor_nf_wedge (n : ℕ) (hn : 2 ≤ n) (x y : K) (hx : x ≠ 0) :
    exteriorPower.ιMulti K 2
        (fun i ↦ KaehlerDifferential.D k K ((![x⁻¹, x ^ n * y] : Fin 2 → K) i)) =
      (-x ^ (n - 2)) • exteriorPower.ιMulti K 2
        (fun i ↦ KaehlerDifferential.D k K ((![x, y] : Fin 2 → K) i)) := by
  let D := KaehlerDifferential.D k K
  let W := exteriorPower.ιMulti (M := Ω[K⁄k]) K 2
  have e1 : (fun i ↦ D ((![x⁻¹, x ^ n * y] : Fin 2 → K) i)) =
      ![(-(x⁻¹ ^ 2)) • D x, x ^ n • D y + y • D (x ^ n)] := by
    funext i
    fin_cases i
    · exact D.leibniz_inv x
    · exact D.leibniz _ _
  have e2 : (fun i ↦ D ((![x, y] : Fin 2 → K) i)) = ![D x, D y] := by
    funext i
    fin_cases i <;> rfl
  have hp : D (x ^ n) = ((n : K) * x ^ (n - 1)) • D x := by
    rw [D.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, smul_smul]
  have hsm (a b c : K) : W ![a • D x, b • D y + c • D x] = (a * b) • W ![D x, D y] := by
    have h1 := W.map_update_add ![a • D x, 0] 1 (b • D y) (c • D x)
    have h2 := W.map_update_smul ![a • D x, 0] 1 b (D y)
    have h3 := W.map_update_smul ![a • D x, 0] 1 c (D x)
    have h4 := W.map_update_smul ![0, D y] 0 a (D x)
    have h5 := W.map_update_smul ![0, D x] 0 a (D x)
    have h6 : W ![D x, D x] = 0 := W.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    have u1 (r s t : Ω[K⁄k]) : Function.update ![r, s] 1 t = ![r, t] := by
      funext i; fin_cases i <;> rfl
    have u0 (r s t : Ω[K⁄k]) : Function.update ![r, s] 0 t = ![t, s] := by
      funext i; fin_cases i <;> rfl
    rw [u1, u1, u1] at h1
    rw [u1, u1] at h2 h3
    rw [u0, u0] at h4 h5
    rw [h1, h2, h3, h4, h5, h6, smul_zero, smul_zero, add_zero, smul_smul, mul_comm]
  change W _ = _ • W _
  rw [e1, e2, hp, smul_smul, hsm]
  congr 1
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  field_simp
  ring

end Orders

end NotFanoOrders

section NotFanoGlue

open MvPolynomial

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]

/-- Specialization enlarges local rings. -/
private theorem tor_nf_local_mono {y z : X} (h : y ⤳ z) :
    localSubalgebra p z ≤ localSubalgebra p y := by
  rintro _ ⟨t, rfl⟩
  refine ⟨X.presheaf.stalkSpecializes h t, ?_⟩
  exact congrArg (fun φ : X.presheaf.stalk z ⟶ X.functionField ↦ φ t)
    (X.presheaf.stalkSpecializes_comp ((genericPoint_spec X).specializes trivial) h)

private theorem tor_nf_coheight (j : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ X)
    [IsOpenImmersion j] {π : MvPolynomial (Fin 2) k} (hπ : Prime π)
    (q : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)))
    (hq : q.asIdeal = Ideal.span {π}) : Order.coheight (j q) = 1 := by
  refine (coheight_eq_of_isOpenImmersion j).trans ((idealHeight_eq_coheight _ q).symm.trans ?_)
  refine le_antisymm ?_ ?_
  · refine Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {π}) _ ?_
    have := q.isPrime
    rw [← hq, Ideal.minimalPrimes_eq_subsingleton_self]
    rfl
  · rw [hq]
    exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)

section OneChart

variable (j : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ X) [IsOpenImmersion j]
  (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k))))

/-- Polynomial functions on a chart, as a `k`-algebra map to the function field. -/
private def tor_nf_alg : MvPolynomial (Fin 2) k →ₐ[k] FunctionFieldOver p :=
  { tor_nf_fn p j with commutes' := tor_nf_fn_algebraMap p j hj }

private theorem tor_nf_alg_injective : Function.Injective (tor_nf_alg p j hj) :=
  tor_nf_fn_injective p j

private theorem tor_nf_alg_mem_local (q : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)))
    (f : FunctionFieldOver p) : f ∈ localSubalgebra p (j q) ↔
      ∃ a s, s ∉ q.asIdeal ∧ tor_nf_alg p j hj s * f = tor_nf_alg p j hj a :=
  tor_nf_mem_local p j q f

private theorem tor_nf_alg_mem (q : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)))
    (a : MvPolynomial (Fin 2) k) : tor_nf_alg p j hj a ∈ localSubalgebra p (j q) :=
  (tor_nf_alg_mem_local p j hj q _).mpr
    ⟨a, 1, fun h ↦ q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by rw [map_one, one_mul]⟩

private theorem tor_nf_alg_inv_mem (q : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)))
    {a : MvPolynomial (Fin 2) k} (ha : a ∉ q.asIdeal) :
    (tor_nf_alg p j hj a)⁻¹ ∈ localSubalgebra p (j q) :=
  (tor_nf_alg_mem_local p j hj q _).mpr ⟨1, a, ha, by
    rw [map_one]
    exact mul_inv_cancel₀ ((map_ne_zero_iff _ (tor_nf_alg_injective p j hj)).mpr
      fun h ↦ ha (h ▸ zero_mem _))⟩

private theorem tor_nf_alg_not_mem (q : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)))
    {a : MvPolynomial (Fin 2) k} (ha0 : a ≠ 0)
    (ha : (tor_nf_alg p j hj a)⁻¹ ∈ localSubalgebra p (j q)) : a ∉ q.asIdeal := by
  obtain ⟨b, s, hs, h⟩ := (tor_nf_alg_mem_local p j hj q _).mp ha
  intro haq
  refine hs ?_
  have h1 : s = b * a := by
    apply tor_nf_alg_injective p j hj
    rw [map_mul, ← h, mul_assoc, inv_mul_cancel₀, mul_one]
    exact (map_ne_zero_iff _ (tor_nf_alg_injective p j hj)).mpr ha0
  rw [h1]
  exact Ideal.mul_mem_left _ _ haq

/-- The coordinate ring of a chart inside the local ring of a point. -/
private def tor_nf_loc (q : Spec (CommRingCat.of (MvPolynomial (Fin 2) k))) :
    MvPolynomial (Fin 2) k →ₐ[k] localSubalgebra p (j q) :=
  (tor_nf_alg p j hj).codRestrict _ (tor_nf_alg_mem p j hj q)

private theorem tor_nf_isLocalization (q : Spec (CommRingCat.of (MvPolynomial (Fin 2) k))) :
    have := q.isPrime
    @IsLocalization _ _ q.asIdeal.primeCompl (localSubalgebra p (j q)) _
      (tor_nf_loc p j hj q).toRingHom.toAlgebra := by
  intro _
  let : Algebra (MvPolynomial (Fin 2) k) (localSubalgebra p (j q)) :=
    (tor_nf_loc p j hj q).toRingHom.toAlgebra
  have hinj := tor_nf_alg_injective p j hj
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    refine IsUnit.of_mul_eq_one ⟨_, tor_nf_alg_inv_mem p j hj q hs⟩ (Subtype.ext ?_)
    refine mul_inv_cancel₀ ((map_ne_zero_iff _ hinj).mpr fun h ↦ hs ?_)
    rw [show s = 0 from h]
    exact zero_mem _
  · rintro ⟨f, hf⟩
    obtain ⟨a, s, hs, h⟩ := (tor_nf_alg_mem_local p j hj q _).mp hf
    exact ⟨(a, ⟨s, hs⟩), Subtype.ext ((mul_comm _ _).trans h)⟩
  · intro a b h
    exact ⟨1, congrArg _ (hinj (congrArg Subtype.val h))⟩

/-- The order of `f / gᵐ` along a prime divisor of the chart, if `g` is the coefficient of a form
with divisor `K`. -/
private theorem tor_nf_chart_order [IsNormal X] [LocallyOfFiniteType p]
    {ω : ⋀[FunctionFieldOver p]^2 Ω[FunctionFieldOver p⁄k]} (hω : ω ≠ 0) {K E : AlgebraicCycle X ℚ}
    (hK : IsDivisorOfForm p ω K) {f : FunctionFieldOver p} {m : ℕ}
    (hE : ∀ y : X, Order.coheight y = 1 → ∃ b : ℤ, HasOrderAt (localSubalgebra p y) f b ∧
      E y = b + m * (-(K + 0)) y) {g : FunctionFieldOver p}
    (hg : ω = g • exteriorPower.ιMulti (FunctionFieldOver p) 2 (fun i ↦
      KaehlerDifferential.D k (FunctionFieldOver p) (tor_nf_alg p j hj (MvPolynomial.X i))))
    (y : X) (hyj : y ∈ Set.range j) (hy : Order.coheight y = 1) :
    ∃ b : ℤ, HasOrderAt (localSubalgebra p y) (f * (g ^ m)⁻¹) b ∧ E y = b := by
  obtain ⟨q, rfl⟩ := hyj
  obtain ⟨-, -, hdom, hdvr⟩ := tor_lp_isGeometricDivisorRing p _ hy
  obtain ⟨a, ha, hKa⟩ := hK.2.2 _ hy
  obtain ⟨b, hb, hEb⟩ := hE _ hy
  obtain ⟨g', hg', ho⟩ := tor_nf_formOrder (tor_nf_loc p j hj q) _
    (tor_nf_isLocalization p j hj q) ha
  have hgg : g = g' := by
    refine smul_left_injective (FunctionFieldOver p) (fun h0 ↦ hω ?_) (hg.symm.trans hg')
    rw [hg, h0, smul_zero]
  subst hgg
  refine ⟨_, tor_nf_order_combine hb ho m, ?_⟩
  have hn : (-(K + 0)) (j q) = -(K (j q) + 0) := rfl
  rw [hEb, hn, hKa]
  push_cast
  ring

/-- A rational function without poles along the prime divisors of the chart is regular on it. -/
private theorem tor_nf_chart_regular {h : FunctionFieldOver p}
    (hh : ∀ y ∈ Set.range j, Order.coheight y = 1 → h ∈ localSubalgebra p y) :
    ∃ a, h = tor_nf_alg p j hj a := by
  have key (π : MvPolynomial (Fin 2) k) (hπ : Prime π) :
      ∃ a s, ¬ π ∣ s ∧ tor_nf_alg p j hj s * h = tor_nf_alg p j hj a := by
    let q : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) :=
      ⟨Ideal.span {π}, (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ⟩
    obtain ⟨a, s, hs, h'⟩ := (tor_nf_alg_mem_local p j hj q _).mp
      (hh _ ⟨q, rfl⟩ (tor_nf_coheight j hπ q rfl))
    exact ⟨a, s, fun hd ↦ hs (Ideal.mem_span_singleton.mpr hd), h'⟩
  refine tor_nf_ufd (tor_nf_alg p j hj).toRingHom
    (tor_nf_alg_injective p j hj) h ?_ key
  obtain ⟨a, s, hs, h'⟩ := key _ (MvPolynomial.prime_X (R := k) (i := (0 : Fin 2)))
  exact ⟨a, s, fun h ↦ hs (h ▸ dvd_zero _), h'⟩

/-- If `f / gᵐ` is a nonzero constant along `y = 0` in the chart, the divisor `E` avoids it. -/
private theorem tor_nf_chart_avoid {E : AlgebraicCycle X ℚ} (hEW : E.IsWeilDivisor)
    {h : FunctionFieldOver p}
    (hh : ∀ y ∈ Set.range j, Order.coheight y = 1 →
      ∃ b : ℤ, HasOrderAt (localSubalgebra p y) h b ∧ E y = b)
    {P : MvPolynomial (Fin 2) k} (hP : h = tor_nf_alg p j hj P) {c : k} (hc : c ≠ 0)
    (hPc : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∣ P - C c)
    (q : Spec (CommRingCat.of (MvPolynomial (Fin 2) k))) (hq : MvPolynomial.X 1 ∈ q.asIdeal)
    (y : X) (hy : y ⤳ j q) : E y = 0 := by
  by_contra hne
  have hyj : y ∈ Set.range j :=
    hy.mem_open j.isOpenEmbedding.isOpen_range ⟨q, rfl⟩
  obtain ⟨b, hb, hEb⟩ := hh y hyj (hEW.coheight_eq_one hne)
  have hPq : P ∉ q.asIdeal := by
    intro hPq
    have h1 : C c ∈ q.asIdeal := by
      have := sub_mem hPq (Ideal.mem_of_dvd _ hPc hq)
      rwa [sub_sub_cancel] at this
    refine q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 ?_)
    exact (isUnit_iff_ne_zero.mpr hc).map C
  have hP0 : h ≠ 0 := by
    rw [hP]
    exact (map_ne_zero_iff _ (tor_nf_alg_injective p j hj)).mpr fun h ↦ hPq (h ▸ zero_mem _)
  refine hne ?_
  rw [hEb, tor_nf_order_eq_zero hb hP0 (tor_nf_local_mono p hy (hP ▸ tor_nf_alg_mem p j hj q P))
    (tor_nf_local_mono p hy (hP ▸ tor_nf_alg_inv_mem p j hj q hPq)), Int.cast_zero]

end OneChart

/-- A closed irreducible subset of a proper scheme contained in an affine open set is a point. -/
private theorem tor_nf_affine_point [IsProper p] (U : X.Opens) (hU : IsAffineOpen U) (ξ o : X)
    (hξ : closure {ξ} ⊆ (U : Set X)) (ho : ξ ⤳ o) : o = ξ := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨closure {ξ}, isClosed_closure⟩ :
    TopologicalSpace.Closeds X)
  let i : I.subscheme ⟶ X := I.subschemeι
  have hr : Set.range i = closure {ξ} := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hle : Set.range i ⊆ Set.range U.ι := by
    rw [hr, Scheme.Opens.range_ι]
    exact hξ
  let l : I.subscheme ⟶ U := IsOpenImmersion.lift U.ι i hle
  have hl : l ≫ U.ι = i := IsOpenImmersion.lift_fac _ _ _
  have hcl : IsClosedImmersion (l ≫ U.ι) := hl ▸ (inferInstance : IsClosedImmersion I.subschemeι)
  have : IsClosedImmersion l := IsClosedImmersion.of_comp l U.ι
  have : IsAffine U := hU
  have : IsAffine I.subscheme := isAffine_of_isAffineHom l
  have hfin : IsFinite (i ≫ p) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨a, ha⟩ : ξ ∈ Set.range i := hr ▸ subset_closure rfl
  obtain ⟨b, hb⟩ : o ∈ Set.range i := hr ▸ ho.mem_closure
  have hab : a ⤳ b := by
    rw [← I.subschemeι.isClosedEmbedding.isInducing.specializes_iff]
    change i a ⤳ i b
    rwa [ha, hb]
  have : a = b := by
    have hd := ((i ≫ p).isDiscrete_preimage_singleton ((i ≫ p) a)).to_subtype
    have hs : (i ≫ p) b = (i ≫ p) a := Subsingleton.elim (α := PrimeSpectrum k) _ _
    have h1 : (⟨a, rfl⟩ : (i ≫ p) ⁻¹' {(i ≫ p) a}) ⤳ ⟨b, hs⟩ :=
      Topology.IsInducing.subtypeVal.specializes_iff.mp hab
    exact congrArg Subtype.val h1.eq
  rw [← ha, ← hb, this]

/-- The Fano condition fails on a proper normal surface with two affine planes glued along
`(x, y) ↦ (x⁻¹, xⁿ y)`, `n ≥ 2`, if the curve `y = 0` lies in them. -/
private theorem tor_nf_core [IsNormal X] [IsProper p] (n : ℕ) (hn : 2 ≤ n)
    (j₀ j₁ : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ X)
    [IsOpenImmersion j₀] [IsOpenImmersion j₁]
    (hj₀ : j₀ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k))))
    (hj₁ : j₁ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k))))
    (h1 : tor_nf_alg p j₁ hj₁ (MvPolynomial.X 0) = (tor_nf_alg p j₀ hj₀ (MvPolynomial.X 0))⁻¹)
    (h2 : tor_nf_alg p j₁ hj₁ (MvPolynomial.X 1) =
      tor_nf_alg p j₀ hj₀ (MvPolynomial.X 0) ^ n * tor_nf_alg p j₀ hj₀ (MvPolynomial.X 1))
    (hcov : ∀ z : X, z ∈ Set.range j₀ ∨ z ∈ Set.range j₁ ∨
      ∃ r : ℕ, (tor_nf_alg p j₀ hj₀ (MvPolynomial.X 0 ^ r * MvPolynomial.X 1))⁻¹ ∈
        localSubalgebra p z) :
    ¬ IsAntiLogCanonicalAmple p 0 := by
  rintro ⟨d, ω, K, hω, hK, hA⟩
  let ψ₀ := tor_nf_alg p j₀ hj₀
  let ψ₁ := tor_nf_alg p j₁ hj₁
  have hψ₀ : Function.Injective ψ₀ := tor_nf_alg_injective p j₀ hj₀
  have hψ₁ : Function.Injective ψ₁ := tor_nf_alg_injective p j₁ hj₁
  have hX (i : Fin 2) : (MvPolynomial.X i : MvPolynomial (Fin 2) k) ≠ 0 := MvPolynomial.X_ne_zero i
  have hx0 : ψ₀ (MvPolynomial.X 0) ≠ 0 := (map_ne_zero_iff _ hψ₀).mpr (hX 0)
  -- the generic point of the curve `y = 0`
  let a : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k := tor_nf_axis
  have hker : RingHom.ker a = Ideal.span {MvPolynomial.X 1} := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    refine ⟨tor_nf_axis_eq_zero, ?_⟩
    rintro ⟨g, rfl⟩
    rw [map_mul]
    exact (congrArg (· * a g) tor_nf_axis_X1).trans (zero_mul _)
  let qξ : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) := ⟨RingHom.ker a, RingHom.ker_isPrime _⟩
  let ξ : X := j₀ qξ
  have hξ1 : Order.coheight ξ = 1 := tor_nf_coheight j₀ MvPolynomial.prime_X qξ hker
  have hx0q : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∉ qξ.asIdeal := fun h ↦
    Polynomial.X_ne_zero (tor_nf_axis_X0.symm.trans h)
  have hyξ : (ψ₀ (MvPolynomial.X 1))⁻¹ ∉ localSubalgebra p ξ := fun h ↦
    tor_nf_alg_not_mem p j₀ hj₀ qξ (hX 1) h tor_nf_axis_X1
  have hxξ : ψ₀ (MvPolynomial.X 0) ∈ localSubalgebra p ξ := tor_nf_alg_mem p j₀ hj₀ qξ _
  have hxξ' : (ψ₀ (MvPolynomial.X 0))⁻¹ ∈ localSubalgebra p ξ :=
    tor_nf_alg_inv_mem p j₀ hj₀ qξ hx0q
  have hxyξ (r : ℕ) : (ψ₀ (MvPolynomial.X 0) ^ r * ψ₀ (MvPolynomial.X 1))⁻¹ ∉
      localSubalgebra p ξ := by
    intro h
    refine hyξ ?_
    have := mul_mem (pow_mem hxξ r) h
    rwa [mul_inv, mul_inv_cancel_left₀ (pow_ne_zero r hx0)] at this
  have hψ₁ξ (f : MvPolynomial (Fin 2) k) : ψ₁ f ∈ localSubalgebra p ξ := by
    induction f using MvPolynomial.induction_on with
    | C c => exact (ψ₁.commutes c).symm ▸ (localSubalgebra p ξ).algebraMap_mem c
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul]
      refine mul_mem hf ?_
      fin_cases i
      · exact (h1.symm ▸ hxξ' : ψ₁ (MvPolynomial.X 0) ∈ _)
      · exact (h2.symm ▸ mul_mem (pow_mem hxξ n) (tor_nf_alg_mem p j₀ hj₀ qξ _) :
          ψ₁ (MvPolynomial.X 1) ∈ _)
  -- the form in the two charts
  obtain ⟨nξ, hnξ, -⟩ := hK.2.2 ξ hξ1
  obtain rfl : d = 2 := tor_nf_formOrder_rank (tor_nf_loc p j₀ hj₀ qξ) _
    (tor_nf_isLocalization p j₀ hj₀ qξ) hnξ
  obtain ⟨-, -, hA⟩ := hA
  obtain ⟨-, m, f, E, U, hm, hf, hEW, hE0, hE, hU, hξU, hUa⟩ := hA ξ
  obtain ⟨g₀, hg₀, -⟩ := tor_nf_formOrder (tor_nf_loc p j₀ hj₀ qξ) _
    (tor_nf_isLocalization p j₀ hj₀ qξ) hnξ
  let qη : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) :=
    ⟨Ideal.span {MvPolynomial.X 1}, (Ideal.span_singleton_prime (hX 1)).mpr
      MvPolynomial.prime_X⟩
  obtain ⟨nη, hnη, -⟩ := hK.2.2 _ (tor_nf_coheight j₁ MvPolynomial.prime_X qη rfl)
  obtain ⟨g₁, hg₁, -⟩ := tor_nf_formOrder (tor_nf_loc p j₁ hj₁ qη) _
    (tor_nf_isLocalization p j₁ hj₁ qη) hnη
  replace hg₀ : ω = g₀ • exteriorPower.ιMulti (FunctionFieldOver p) 2 (fun i ↦
      KaehlerDifferential.D k (FunctionFieldOver p) (ψ₀ (MvPolynomial.X i))) := hg₀
  replace hg₁ : ω = g₁ • exteriorPower.ιMulti (FunctionFieldOver p) 2 (fun i ↦
      KaehlerDifferential.D k (FunctionFieldOver p) (ψ₁ (MvPolynomial.X i))) := hg₁
  have hgg : g₀ = g₁ * (-ψ₀ (MvPolynomial.X 0) ^ (n - 2)) := by
    have hw := tor_nf_wedge (k := k) n hn (ψ₀ (MvPolynomial.X 0)) (ψ₀ (MvPolynomial.X 1)) hx0
    have e1 : (fun i ↦ KaehlerDifferential.D k (FunctionFieldOver p) (ψ₁ (MvPolynomial.X i))) =
        (fun i ↦ KaehlerDifferential.D k (FunctionFieldOver p)
          ((![(ψ₀ (MvPolynomial.X 0))⁻¹, ψ₀ (MvPolynomial.X 0) ^ n * ψ₀ (MvPolynomial.X 1)] :
            Fin 2 → FunctionFieldOver p) i)) := by
      funext i
      fin_cases i
      · exact congrArg _ h1
      · exact congrArg _ h2
    have e0 : (fun i ↦ KaehlerDifferential.D k (FunctionFieldOver p) (ψ₀ (MvPolynomial.X i))) =
        (fun i ↦ KaehlerDifferential.D k (FunctionFieldOver p)
          ((![ψ₀ (MvPolynomial.X 0), ψ₀ (MvPolynomial.X 1)] :
            Fin 2 → FunctionFieldOver p) i)) := by
      funext i
      fin_cases i <;> rfl
    have hg₁' := hg₁
    rw [e1, hw, ← e0, smul_smul] at hg₁'
    refine smul_left_injective (FunctionFieldOver p) (fun h0 ↦ hω ?_) (hg₀.symm.trans hg₁')
    rw [hg₀, h0, smul_zero]
  have hg₀0 : g₀ ≠ 0 := by
    rintro rfl
    exact hω (by rw [hg₀, zero_smul])
  have hg₁0 : g₁ ≠ 0 := by
    rintro rfl
    exact hω (by rw [hg₁, zero_smul])
  let H₀ := f * (g₀ ^ m)⁻¹
  let H₁ := f * (g₁ ^ m)⁻¹
  have hH₀ := tor_nf_chart_order p j₀ hj₀ hω hK hE hg₀
  have hH₁ := tor_nf_chart_order p j₁ hj₁ hω hK hE hg₁
  have hreg {h : FunctionFieldOver p} {y : X} (hb : ∃ b : ℤ,
      HasOrderAt (localSubalgebra p y) h b ∧ E y = b) : h ∈ localSubalgebra p y := by
    obtain ⟨b, hb, hEb⟩ := hb
    refine tor_nf_mem_of_order hb ?_
    have : (0 : ℚ) ≤ E y := hE0 y
    rw [hEb] at this
    exact_mod_cast this
  obtain ⟨P₀, hP₀⟩ := tor_nf_chart_regular p j₀ hj₀ (h := H₀) fun y hy hy1 ↦ hreg (hH₀ y hy hy1)
  obtain ⟨P₁, hP₁⟩ := tor_nf_chart_regular p j₁ hj₁ (h := H₁) fun y hy hy1 ↦ hreg (hH₁ y hy hy1)
  have hHH : H₁ = algebraMap k _ ((-1) ^ m) * ψ₀ (MvPolynomial.X 0) ^ ((n - 2) * m) * H₀ := by
    have hne : (ψ₀ (MvPolynomial.X 0)) ^ ((n - 2) * m) ≠ 0 := pow_ne_zero _ hx0
    have hs : ((-1 : FunctionFieldOver p) ^ m) * (-1) ^ m = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hgm : (g₀ ^ m)⁻¹ =
        (g₁ ^ m)⁻¹ * ((-1) ^ m * (ψ₀ (MvPolynomial.X 0) ^ ((n - 2) * m))⁻¹) := by
      rw [hgg, mul_pow, neg_pow, ← pow_mul, mul_inv, mul_inv, inv_eq_of_mul_eq_one_left hs]
    change f * (g₁ ^ m)⁻¹ = _ * (f * (g₀ ^ m)⁻¹)
    rw [hgm, map_pow, map_neg, map_one]
    calc f * (g₁ ^ m)⁻¹ = (((-1 : FunctionFieldOver p) ^ m) * (-1) ^ m) *
          (ψ₀ (MvPolynomial.X 0) ^ ((n - 2) * m) * (ψ₀ (MvPolynomial.X 0) ^ ((n - 2) * m))⁻¹) *
            (f * (g₁ ^ m)⁻¹) := by rw [hs, mul_inv_cancel₀ hne, one_mul, one_mul]
      _ = _ := by ring
  -- the function is a unit at the generic point of the curve
  have hEξ : E ξ = 0 := (hU ξ).mp hξU ξ (specializes_refl ξ)
  have hH₀inv : H₀⁻¹ ∈ localSubalgebra p ξ := by
    obtain ⟨b, hb, hEb⟩ := hH₀ ξ ⟨qξ, rfl⟩ hξ1
    rw [hEξ] at hEb
    obtain rfl : b = 0 := by exact_mod_cast hEb.symm
    exact tor_nf_inv_mem_of_order hb
  have hP₀ξ : tor_nf_axis P₀ ≠ 0 := by
    intro h0
    exact tor_nf_alg_not_mem p j₀ hj₀ qξ (a := P₀)
      (fun h ↦ mul_ne_zero hf (inv_ne_zero (pow_ne_zero m hg₀0)) (hP₀.trans (by rw [h, map_zero])))
      (hP₀ ▸ hH₀inv) h0
  obtain ⟨hN, c₀, hc₀, hPc₀⟩ := tor_nf_const n ((n - 2) * m) ψ₀ ψ₁ hψ₀ hx0 h1 h2 P₀ P₁ ((-1) ^ m)
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (by rw [← hP₀, ← hP₁]; exact hHH) hP₀ξ
  rw [hN, pow_zero, mul_one] at hHH
  have hεε : algebraMap k (FunctionFieldOver p) ((-1) ^ m) * algebraMap k _ ((-1) ^ m) = 1 := by
    rw [← map_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, map_one]
  have hP₁ξ : tor_nf_axis P₁ ≠ 0 := by
    intro h0
    obtain ⟨r, rfl⟩ := tor_nf_axis_eq_zero h0
    refine hxyξ n ?_
    have hH1 : H₁ ≠ 0 := mul_ne_zero hf (inv_ne_zero (pow_ne_zero m hg₁0))
    have h3 : H₁⁻¹ ∈ localSubalgebra p ξ := by
      rw [hHH, mul_inv, inv_eq_of_mul_eq_one_left hεε]
      exact mul_mem ((localSubalgebra p ξ).algebraMap_mem _) hH₀inv
    have h4 : H₁ = (ψ₀ (MvPolynomial.X 0) ^ n * ψ₀ (MvPolynomial.X 1)) * ψ₁ r := by
      rw [hP₁, map_mul, h2]
    have h5 : (ψ₀ (MvPolynomial.X 0) ^ n * ψ₀ (MvPolynomial.X 1))⁻¹ = ψ₁ r * H₁⁻¹ := by
      rw [h4] at hH1 ⊢
      rw [mul_inv (_ * _) (ψ₁ r), mul_left_comm, mul_inv_cancel₀ (right_ne_zero_of_mul hH1),
        mul_one]
    rw [h5]
    exact mul_mem (hψ₁ξ r) h3
  have hx1 : ψ₁ (MvPolynomial.X 0) ≠ 0 := (map_ne_zero_iff _ hψ₁).mpr (hX 0)
  have h1' : ψ₀ (MvPolynomial.X 0) = (ψ₁ (MvPolynomial.X 0))⁻¹ := by
    rw [h1, inv_inv]
  have h2' : ψ₀ (MvPolynomial.X 1) = ψ₁ (MvPolynomial.X 0) ^ n * ψ₁ (MvPolynomial.X 1) := by
    rw [h1, h2, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n hx0)]
  obtain ⟨-, c₁, hc₁, hPc₁⟩ := tor_nf_const n 0 ψ₁ ψ₀ hψ₁ hx1 h1' h2' P₁ P₀ ((-1) ^ m)
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (by rw [← hP₀, ← hP₁, hHH, pow_zero, mul_one, ← mul_assoc, hεε, one_mul]) hP₁ξ
  -- hence the whole curve lies in the affine open set `U`
  have hsub : closure {ξ} ⊆ (U : Set X) := by
    intro z hz
    have hz : ξ ⤳ z := specializes_iff_mem_closure.mpr hz
    refine (hU z).mpr fun y hy ↦ ?_
    rcases hcov z with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨r, hr⟩
    · refine tor_nf_chart_avoid p j₀ hj₀ hEW hH₀ hP₀ hc₀ hPc₀ q ?_ y hy
      by_contra hq
      exact hyξ (tor_nf_local_mono p hz (tor_nf_alg_inv_mem p j₀ hj₀ q hq))
    · refine tor_nf_chart_avoid p j₁ hj₁ hEW hH₁ hP₁ hc₁ hPc₁ q ?_ y hy
      by_contra hq
      refine hxyξ n ?_
      have := tor_nf_local_mono p hz (tor_nf_alg_inv_mem p j₁ hj₁ q hq)
      rwa [h2] at this
    · refine absurd (tor_nf_local_mono p hz hr) ?_
      rw [map_mul, map_pow]
      exact hxyξ r
  let qo : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) :=
    ⟨RingHom.ker (Polynomial.constantCoeff.comp (a : _ →+* Polynomial k)), RingHom.ker_isPrime _⟩
  have hspec : ξ ⤳ j₀ qo := by
    refine Specializes.map ?_ j₀.continuous
    refine (PrimeSpectrum.le_iff_specializes _ _).mp ?_
    intro f hf
    change Polynomial.constantCoeff (a f) = 0
    rw [show a f = 0 from hf, map_zero]
  have heq := j₀.isOpenEmbedding.injective (tor_nf_affine_point p U hUa ξ _ hsub hspec)
  refine hx0q (heq ▸ ?_)
  change Polynomial.constantCoeff (a (MvPolynomial.X 0)) = 0
  rw [show a (MvPolynomial.X 0) = Polynomial.X from tor_nf_axis_X0]
  simp

end NotFanoGlue

section NotFanoModel

private theorem tor_nf_mem_zero (n : ℕ) (m : Fin 2 → ℤ) :
    m ∈ hirzebruchMonoid n 0 ↔ 0 ≤ m 0 ∧ 0 ≤ m 1 := by
  change (0 ≤ hirzebruchRay n 0 ⬝ᵥ m ∧ 0 ≤ hirzebruchRay n 1 ⬝ᵥ m) ↔ _
  simp [hirzebruchRay, dotProduct, Fin.sum_univ_two]

private theorem tor_nf_mem_one (n : ℕ) (m : Fin 2 → ℤ) :
    m ∈ hirzebruchMonoid n 1 ↔ 0 ≤ m 1 ∧ 0 ≤ -m 0 + n * m 1 := by
  change (0 ≤ hirzebruchRay n 1 ⬝ᵥ m ∧ 0 ≤ hirzebruchRay n 2 ⬝ᵥ m) ↔ _
  simp [hirzebruchRay, dotProduct, Fin.sum_univ_two]

private theorem tor_nf_mem_two (n : ℕ) (m : Fin 2 → ℤ) :
    m ∈ hirzebruchMonoid n 2 ↔ 0 ≤ -m 0 + n * m 1 ∧ 0 ≤ -m 1 := by
  change (0 ≤ hirzebruchRay n 2 ⬝ᵥ m ∧ 0 ≤ hirzebruchRay n 3 ⬝ᵥ m) ↔ _
  simp [hirzebruchRay, dotProduct, Fin.sum_univ_two]

private theorem tor_nf_mem_three (n : ℕ) (m : Fin 2 → ℤ) :
    m ∈ hirzebruchMonoid n 3 ↔ 0 ≤ -m 1 ∧ 0 ≤ m 0 := by
  change (0 ≤ hirzebruchRay n 3 ⬝ᵥ m ∧ 0 ≤ hirzebruchRay n 0 ⬝ᵥ m) ↔ _
  simp [hirzebruchRay, dotProduct, Fin.sum_univ_two]

/-- The characters of the zeroth chart are the monomials in `x` and `y`. -/
private def tor_nf_equiv_zero (n : ℕ) : (Fin 2 →₀ ℕ) ≃+ hirzebruchMonoid n 0 where
  toFun f := ⟨![(f 0 : ℤ), f 1], (tor_nf_mem_zero n _).mpr
    ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩⟩
  invFun m := Finsupp.equivFunOnFinite.symm ![(m.val 0).toNat, (m.val 1).toNat]
  left_inv f := by
    ext i
    fin_cases i <;> simp
  right_inv m := by
    obtain ⟨h0, h1⟩ := (tor_nf_mem_zero n _).mp m.2
    refine Subtype.ext (funext fun i ↦ ?_)
    fin_cases i
    · exact Int.toNat_of_nonneg h0
    · exact Int.toNat_of_nonneg h1
  map_add' f g := by
    refine Subtype.ext (funext fun i ↦ ?_)
    fin_cases i <;> simp

/-- The characters of the first chart are the monomials in `x⁻¹` and `xⁿ y`. -/
private def tor_nf_equiv_one (n : ℕ) : (Fin 2 →₀ ℕ) ≃+ hirzebruchMonoid n 1 where
  toFun f := ⟨![-(f 0 : ℤ) + n * f 1, f 1], (tor_nf_mem_one n _).mpr ⟨Int.natCast_nonneg _, by
    simp⟩⟩
  invFun m := Finsupp.equivFunOnFinite.symm ![(-m.val 0 + n * m.val 1).toNat, (m.val 1).toNat]
  left_inv f := by
    ext i
    fin_cases i <;> simp
  right_inv m := by
    obtain ⟨h0, h1⟩ := (tor_nf_mem_one n _).mp m.2
    refine Subtype.ext (funext fun i ↦ ?_)
    fin_cases i
    · change -(((-m.val 0 + n * m.val 1).toNat : ℕ) : ℤ) + n * (((m.val 1).toNat : ℕ) : ℤ) = m.val 0
      rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1]
      ring
    · exact Int.toNat_of_nonneg h0
  map_add' f g := by
    refine Subtype.ext (funext fun i ↦ ?_)
    fin_cases i
    · simp
      ring
    · simp

variable {k : Type u} [Field k]

/-- The monoid algebra of the lattice is a domain. -/
private theorem tor_nf_torus_domain : IsDomain (AddMonoidAlgebra k (Fin 2 → ℤ)) :=
  inferInstance

private theorem tor_nf_incl_injective (S : AddSubmonoid (Fin 2 → ℤ)) :
    Function.Injective (AddMonoidAlgebra.mapDomainRingHom k S.subtype) :=
  AddMonoidAlgebra.mapDomain_injective Subtype.val_injective

/-- Polynomial coordinates on a chart. -/
private def tor_nf_coord {S : AddSubmonoid (Fin 2 → ℤ)} (E : (Fin 2 →₀ ℕ) ≃+ S) :
    MvPolynomial (Fin 2) k ≃ₐ[k] AddMonoidAlgebra k S :=
  AddMonoidAlgebra.domCongr k k E

private theorem tor_nf_coord_X {S : AddSubmonoid (Fin 2 → ℤ)} (E : (Fin 2 →₀ ℕ) ≃+ S) (i : Fin 2) :
    tor_nf_coord (k := k) E (MvPolynomial.X i) =
      AddMonoidAlgebra.single (E (Finsupp.single i 1)) 1 :=
  AddMonoidAlgebra.domCongr_single ..

/-- A chart of the model in polynomial coordinates. -/
private def tor_nf_plane {n : ℕ} (M : HirzebruchModel k n) (c : Fin 4)
    (E : (Fin 2 →₀ ℕ) ≃+ hirzebruchMonoid n c) :
    Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ M.scheme :=
  Spec.map (CommRingCat.ofHom (tor_nf_coord (k := k) E).symm.toRingEquiv.toRingHom) ≫ M.chart c

private theorem tor_nf_plane_isOpenImmersion {n : ℕ} (M : HirzebruchModel k n) (c : Fin 4)
    (E : (Fin 2 →₀ ℕ) ≃+ hirzebruchMonoid n c) : IsOpenImmersion (tor_nf_plane M c E) := by
  have h1 : IsIso (CommRingCat.ofHom (tor_nf_coord (k := k) E).symm.toRingEquiv.toRingHom) :=
    (RingEquiv.toCommRingCatIso (tor_nf_coord (k := k) E).symm.toRingEquiv).isIso_hom
  have := M.isOpenImmersion c
  exact IsOpenImmersion.comp _ _

private theorem tor_nf_plane_toBase {n : ℕ} (M : HirzebruchModel k n) (c : Fin 4)
    (E : (Fin 2 →₀ ℕ) ≃+ hirzebruchMonoid n c) : tor_nf_plane M c E ≫ M.toBase =
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k))) := by
  rw [tor_nf_plane, Category.assoc, M.chart_toBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
    (RingHom.ext (tor_nf_coord (k := k) E).symm.commutes)

private theorem tor_nf_plane_range {n : ℕ} (M : HirzebruchModel k n) (c : Fin 4)
    (E : (Fin 2 →₀ ℕ) ≃+ hirzebruchMonoid n c) :
    Set.range (M.chart c) ⊆ Set.range (tor_nf_plane M c E) := by
  rintro _ ⟨q, rfl⟩
  have h1 : IsIso (CommRingCat.ofHom (tor_nf_coord (k := k) E).symm.toRingEquiv.toRingHom) :=
    (RingEquiv.toCommRingCatIso (tor_nf_coord (k := k) E).symm.toRingEquiv).isIso_hom
  obtain ⟨q', rfl⟩ := (Spec.map (CommRingCat.ofHom
    (tor_nf_coord (k := k) E).symm.toRingEquiv.toRingHom)).surjective q
  exact ⟨q', Scheme.Hom.comp_apply _ _ _⟩

private theorem tor_nf_plane_torus {n : ℕ} (M : HirzebruchModel k n) (c : Fin 4)
    (E : (Fin 2 →₀ ℕ) ≃+ hirzebruchMonoid n c) :
    Spec.map (CommRingCat.ofHom ((AddMonoidAlgebra.mapDomainRingHom k
      (hirzebruchMonoid n c).subtype).comp (tor_nf_coord (k := k) E).toRingEquiv.toRingHom)) ≫
        tor_nf_plane M c E =
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (hirzebruchMonoid n c).subtype)) ≫ M.chart c := by
  rw [tor_nf_plane, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ) ≫ M.chart c) (RingHom.ext fun a ↦ ?_)
  exact congrArg (AddMonoidAlgebra.mapDomainRingHom k (hirzebruchMonoid n c).subtype)
    ((tor_nf_coord (k := k) E).apply_symm_apply a)

end NotFanoModel

/-- Paper: Complete Example B.5.2.2, p. 614. For `n ≥ 2` the anticanonical divisor of `𝔽_n` fails
to be ample. -/
theorem HirzebruchModel.not_isFanoVariety {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} (hn : 2 ≤ n) (M : HirzebruchModel k n) : ¬ IsFanoVariety M.toBase := by
  rintro ⟨hv, hA⟩
  have hsmooth : Smooth M.toBase := M.smooth_projective.1
  have hnorm : IsNormal M.scheme := isNormal_of_isRegular _ (isRegular_of_smooth_over_field M.toBase)
  have hdomT : IsDomain (AddMonoidAlgebra k (Fin 2 → ℤ)) := tor_nf_torus_domain
  have hdom (c : Fin 4) : IsDomain (AddMonoidAlgebra k (hirzebruchMonoid n c)) :=
    (tor_nf_incl_injective (hirzebruchMonoid n c)).isDomain
  let T : Spec (CommRingCat.of (AddMonoidAlgebra k (Fin 2 → ℤ))) ⟶ M.scheme :=
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (hirzebruchMonoid n 0).subtype)) ≫ M.chart 0
  have hT (c : Fin 4) : Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (hirzebruchMonoid n c).subtype)) ≫ M.chart c = T := M.torus_compat c 0
  have hopen (c : Fin 4) : IsOpenImmersion (M.chart c) := M.isOpenImmersion c
  let j₀ := tor_nf_plane M 0 (tor_nf_equiv_zero n)
  let j₁ := tor_nf_plane M 1 (tor_nf_equiv_one n)
  have ho₀ : IsOpenImmersion j₀ := tor_nf_plane_isOpenImmersion M 0 _
  have ho₁ : IsOpenImmersion j₁ := tor_nf_plane_isOpenImmersion M 1 _
  have hj₀ := tor_nf_plane_toBase M 0 (tor_nf_equiv_zero n)
  have hj₁ := tor_nf_plane_toBase M 1 (tor_nf_equiv_one n)
  have hgen : T (genericPoint (Spec (CommRingCat.of (AddMonoidAlgebra k (Fin 2 → ℤ))))) =
      genericPoint M.scheme := by
    rw [← genericPoint_eq_of_isOpenImmersion (M.chart 0)]
    refine (Scheme.Hom.comp_apply _ _ _).trans (congrArg (M.chart 0) ?_)
    rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext
      ((RingHom.injective_iff_ker_eq_bot _).mp (tor_nf_incl_injective (hirzebruchMonoid n 0)))
  obtain ⟨L, _, ρ, i, hi, hρ⟩ := tor_nf_restrict M.toBase T hgen
  let χ (u : Fin 2 → ℤ) : L := i (AddMonoidAlgebra.single u 1)
  have hχ (u v : Fin 2 → ℤ) : χ u * χ v = χ (u + v) := by
    change i _ * i _ = i _
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
  have hχ0 : χ 0 = 1 := map_one i
  have hχp (u : Fin 2 → ℤ) (r : ℕ) : χ u ^ r = χ (r • u) := by
    change i _ ^ r = i _
    rw [← map_pow, AddMonoidAlgebra.single_pow, one_pow]
  have hρ₀ (e : Fin 2) : ρ (tor_nf_alg M.toBase j₀ hj₀ (MvPolynomial.X e)) =
      χ (tor_nf_equiv_zero n (Finsupp.single e 1)) := by
    refine (hρ j₀ _ ((tor_nf_plane_torus M 0 _).trans (hT 0)) _).trans (congrArg i ?_)
    refine (congrArg (AddMonoidAlgebra.mapDomainRingHom k (hirzebruchMonoid n 0).subtype)
      (tor_nf_coord_X (tor_nf_equiv_zero n) e)).trans ?_
    exact AddMonoidAlgebra.mapDomain_single
  have hρ₁ (e : Fin 2) : ρ (tor_nf_alg M.toBase j₁ hj₁ (MvPolynomial.X e)) =
      χ (tor_nf_equiv_one n (Finsupp.single e 1)) := by
    refine (hρ j₁ _ ((tor_nf_plane_torus M 1 _).trans (hT 1)) _).trans (congrArg i ?_)
    refine (congrArg (AddMonoidAlgebra.mapDomainRingHom k (hirzebruchMonoid n 1).subtype)
      (tor_nf_coord_X (tor_nf_equiv_one n) e)).trans ?_
    exact AddMonoidAlgebra.mapDomain_single
  have hρc (c : Fin 4) (u : hirzebruchMonoid n c) :
      ρ (tor_nf_fn M.toBase (M.chart c) (AddMonoidAlgebra.single u 1)) = χ u :=
    (hρ (M.chart c) _ (hT c) _).trans (congrArg i AddMonoidAlgebra.mapDomain_single)
  have e00 : ((tor_nf_equiv_zero n (Finsupp.single 0 1) : hirzebruchMonoid n 0) : Fin 2 → ℤ) =
      ![1, 0] := by
    funext e
    fin_cases e <;> simp [tor_nf_equiv_zero]
  have e01 : ((tor_nf_equiv_zero n (Finsupp.single 1 1) : hirzebruchMonoid n 0) : Fin 2 → ℤ) =
      ![0, 1] := by
    funext e
    fin_cases e <;> simp [tor_nf_equiv_zero]
  have e10 : ((tor_nf_equiv_one n (Finsupp.single 0 1) : hirzebruchMonoid n 1) : Fin 2 → ℤ) =
      ![-1, 0] := by
    funext e
    fin_cases e <;> simp [tor_nf_equiv_one]
  have e11 : ((tor_nf_equiv_one n (Finsupp.single 1 1) : hirzebruchMonoid n 1) : Fin 2 → ℤ) =
      ![(n : ℤ), 1] := by
    funext e
    fin_cases e <;> simp [tor_nf_equiv_one]
  -- the inverse of `xʳ y` on the remaining charts
  have hfar (c : Fin 4) (r : ℕ) (hu : ![-(r : ℤ), -1] ∈ hirzebruchMonoid n c) (z : M.scheme)
      (hz : z ∈ Set.range (M.chart c)) :
      (tor_nf_alg M.toBase j₀ hj₀ (MvPolynomial.X 0 ^ r * MvPolynomial.X 1))⁻¹ ∈
        localSubalgebra M.toBase z := by
    obtain ⟨q, rfl⟩ := hz
    refine (tor_nf_mem_local M.toBase (M.chart c) q _).mpr
      ⟨AddMonoidAlgebra.single ⟨_, hu⟩ 1, 1, fun h ↦ q.isPrime.ne_top
        ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
    rw [map_one, one_mul]
    refine inv_eq_of_mul_eq_one_left (ρ.injective ?_)
    rw [map_mul, hρc, map_mul, map_mul, map_pow, map_pow, hρ₀, hρ₀, e00, e01, hχp, hχ, hχ, map_one,
      ← hχ0]
    congr 1
    funext e
    fin_cases e <;> simp
  refine tor_nf_core M.toBase n hn j₀ j₁ hj₀ hj₁ ?_ ?_ ?_ hA
  · refine eq_inv_of_mul_eq_one_left (ρ.injective ?_)
    rw [map_mul, hρ₀, hρ₁, e00, e10, hχ, map_one, ← hχ0]
    congr 1
    funext e
    fin_cases e <;> simp
  · refine ρ.injective ?_
    rw [map_mul, map_pow, hρ₀, hρ₀, hρ₁, e00, e01, e11, hχp, hχ]
    congr 1
    funext e
    fin_cases e <;> simp
  · intro z
    obtain ⟨c, hc⟩ := M.cover z
    fin_cases c
    · exact .inl (tor_nf_plane_range M 0 _ hc)
    · exact .inr (.inl (tor_nf_plane_range M 1 _ hc))
    · exact .inr (.inr ⟨n, hfar 2 n ((tor_nf_mem_two n _).mpr (by simp)) z hc⟩)
    · exact .inr (.inr ⟨0, hfar 3 0 ((tor_nf_mem_three n _).mpr (by simp)) z hc⟩)

section ModelFibres

/-- A smooth projective full `Λ`-scheme isomorphic to `𝔽_n` has every base change a model of
`𝔽_n`. -/
private theorem tor_hr_fibre (F : Type u) [Field F] [NumberField F] {n : ℕ}
    (M : HirzebruchModel (𝓞 F) n) (X : SmoothProjectiveFullLambdaScheme F)
    (e : X.scheme ≅ M.scheme) (he : e.hom ≫ M.toBase = (X.scheme ↘ specA F))
    {k : Type u} [Field k] (g : Spec (CommRingCat.of k) ⟶ specA F) :
    ∃ N : HirzebruchModel k n, ∃ h : N.scheme = pullback (X.scheme ↘ specA F) g,
      N.toBase = eqToHom h ≫ pullback.snd (X.scheme ↘ specA F) g := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  have h : IsPullback (pullback.fst (X.scheme ↘ specA F) (Spec.map φ) ≫ e.hom)
      (pullback.snd (X.scheme ↘ specA F) (Spec.map φ)) M.toBase
      (Spec.map (CommRingCat.ofHom φ.hom)) :=
    (IsPullback.of_hasPullback (X.scheme ↘ specA F) (Spec.map φ)).of_iso (Iso.refl _) e
      (Iso.refl _) (Iso.refl _) (by simp) (by simp) ((Category.comp_id _).trans he.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact ⟨tor_hr_baseChange M h, rfl, (Category.id_comp _).symm⟩

/-- Transport of the properties of models of `𝔽_n` to a fibre. -/
private theorem tor_hr_transport {k : Type u} [Field k] {n : ℕ} {P : Scheme.{u}}
    {f : P ⟶ Spec (CommRingCat.of k)}
    (hN : ∃ N : HirzebruchModel k n, ∃ h : N.scheme = P, N.toBase = eqToHom h ≫ f) :
    ∃ N : HirzebruchModel k n, ∀ Q : ∀ Y : Scheme.{u}, (Y ⟶ Spec (CommRingCat.of k)) → Prop,
      Q N.scheme N.toBase → Q P f := by
  obtain ⟨N, rfl, h⟩ := hN
  refine ⟨N, fun Q hQ ↦ ?_⟩
  rwa [h, eqToHom_refl, Category.id_comp] at hQ

end ModelFibres

/-- Paper: Complete Example B.5.2.2, p. 614. An integral `Λ`-structure with diagonal cohomology
does not imply the Fano condition: over the integers of every number field there is a smooth
projective full `Λ`-scheme with diagonal Hodge numbers whose geometric generic fibre is not Fano. -/
theorem exists_hasDiagonalHodge_not_isFanoVariety (F : Type u) [Field F] [NumberField F]
    (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] :
    ∃ X : SmoothProjectiveFullLambdaScheme F,
      HasDiagonalHodge (geomGenericFiberMap F Ω X) ∧
        ¬ IsFanoVariety (geomGenericFiberMap F Ω X) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  obtain ⟨M⟩ := nonempty_hirzebruchModel (𝓞 F) 2
  obtain ⟨X, e, he, -⟩ := M.exists_fullLambda F
  obtain ⟨N, hN⟩ := tor_hr_transport (tor_hr_fibre F M X e he (specOmegaToSpecA F Ω))
  exact ⟨X, hN (fun _ f ↦ HasDiagonalHodge f) N.isToric.2.2,
    hN (fun _ f ↦ ¬ IsFanoVariety f) (N.not_isFanoVariety le_rfl)⟩

end Hirzebruch

section ToricTransport

open MonoidalCategory CartesianMonoidalCategory MonObj

/-- The étale fundamental group of a scheme isomorphic to a simply connected one is trivial. -/
private theorem tor_bn_simplyConnected {X Y : Scheme.{u}} (e : X ≅ Y)
    (h : IsEtaleSimplyConnected Y) : IsEtaleSimplyConnected X := by
  obtain ⟨hY, h⟩ := h
  have hX : ConnectedSpace X := e.inv.homeomorph.surjective.connectedSpace e.inv.continuous
  refine ⟨hX, fun x ↦ ⟨fun σ τ ↦ ?_⟩⟩
  have hστ : etaleFundamentalGroupMonoidHom e.hom x σ = etaleFundamentalGroupMonoidHom e.hom x τ :=
    (h (x.map e.hom)).elim _ _
  refine Aut.ext (Iso.ext (NatTrans.ext (funext fun T ↦ ?_)))
  let Z : FiniteEtaleOver Y := MorphismProperty.Over.mk ⊤ (T.hom ≫ e.hom)
    ((MorphismProperty.cancel_right_of_respectsIso finiteEtale T.hom e.hom).mpr T.prop)
  let g : T ⟶ (finiteEtaleBaseChange e.hom).obj Z :=
    MorphismProperty.Over.homMk (pullback.lift (𝟙 T.left) T.hom (Category.id_comp _))
      (pullback.lift_snd _ _ _)
  have hg : g.left ≫ pullback.fst (T.hom ≫ e.hom) e.hom = 𝟙 T.left := pullback.lift_fst _ _ _
  have hinj : Function.Injective ((finiteEtaleFiberFunctor x).map g) := by
    intro a b hab
    have h₁ : a.val ≫ g.left = b.val ≫ g.left := congrArg Subtype.val hab
    refine Subtype.ext ?_
    have hc (c : finiteEtaleFiber x T) :
        (c.val ≫ g.left) ≫ pullback.fst (T.hom ≫ e.hom) e.hom = c.val :=
      (Category.assoc _ _ _).trans ((congrArg (c.val ≫ ·) hg).trans (Category.comp_id _))
    exact (hc a).symm.trans
      ((congrArg (· ≫ pullback.fst (T.hom ≫ e.hom) e.hom) h₁).trans (hc b))
  have key (z : finiteEtaleFiber x ((finiteEtaleBaseChange e.hom).obj Z)) :
      (σ.asIso.app _).hom z = (τ.asIso.app _).hom z := by
    obtain ⟨q, rfl⟩ := (finiteEtaleFiberProjectionEquiv e.hom x Z).symm.surjective z
    refine (finiteEtaleFiberProjectionEquiv e.hom x Z).injective ?_
    have h₁ := etaleFundamentalGroupMonoidHom_app_apply e.hom x Z σ q
    have h₂ := etaleFundamentalGroupMonoidHom_app_apply e.hom x Z τ q
    rw [hστ] at h₁
    exact h₁.symm.trans h₂
  ext a
  refine hinj ?_
  have nσ := congrArg (fun f ↦ f a) (σ.asIso.hom.naturality g)
  have nτ := congrArg (fun f ↦ f a) (τ.asIso.hom.naturality g)
  exact nσ.symm.trans ((key ((finiteEtaleFiberFunctor x).map g a)).trans nτ)

/-- A toric structure is carried along an isomorphism over the base field. -/
private theorem tor_bn_toricStructure {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)} (e : X ≅ Y)
    (he : e.hom ≫ q = p) (T : ToricStructure p) : Nonempty (ToricStructure q) := by
  let ε : Over.mk p ≅ Over.mk q := Over.isoMk e he
  have := T.isOpenImmersion_embed
  have hε : IsIso ε.hom.left := inferInstanceAs (IsIso e.hom)
  refine ⟨{ rank := T.rank
            act := (splitTorus k T.rank ◁ ε.inv) ≫ T.act ≫ ε.hom
            one_act := ?_
            mul_act := ?_
            embed := T.embed ≫ ε.hom
            isOpenImmersion_embed := ?_
            equivariant := ?_ }⟩
  · rw [← whisker_exchange_assoc, ← Category.assoc (η ▷ _), T.one_act, ← Category.assoc,
      leftUnitor_naturality, Category.assoc, ε.inv_hom_id, Category.comp_id]
  · rw [← whisker_exchange_assoc, ← Category.assoc (μ ▷ _), T.mul_act]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whiskerLeft_hom_inv_assoc, associator_naturality_right_assoc]
  · rw [Over.comp_left]
    infer_instance
  · rw [← Category.assoc, T.equivariant]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]

/-- Toricity is invariant under isomorphisms over the base field. -/
private theorem tor_bn_isToric {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)} (e : X ≅ Y)
    (he : e.hom ≫ q = p) (h : IsToric p) : IsToric q := by
  obtain ⟨hv, hn, ⟨T⟩⟩ := h
  have hq : q = e.inv ≫ p := by rw [← he, e.inv_hom_id_assoc]
  have : Nonempty Y := ⟨e.hom (Classical.arbitrary X)⟩
  have hi : IsIntegral Y := isIntegral_of_isOpenImmersion e.inv
  refine ⟨?_, isNormal_of_openCover
    (Scheme.coverOfIsIso.{u, u} (P := @IsOpenImmersion) e.hom) fun _ ↦ hn,
    tor_bn_toricStructure e he T⟩
  have h₁ : IsSeparated q := by rw [hq]; infer_instance
  have h₂ : LocallyOfFiniteType q := by rw [hq]; infer_instance
  have h₃ : QuasiCompact q := by rw [hq]; infer_instance
  exact { }

end ToricTransport

/-- Paper: Complete Theorem B.5.2.1, p. 614. Joint non-vacuity witness over `ℚ`: there is an
embedding `ι : ℚ̄ → ℂ` and a smooth projective full `Λ`-scheme over `ℤ` whose geometric generic
fibre is a surface, étale simply connected and (with `ι`) toric over `ℂ`, while `ℚ` contains no CM
subfield and the unconditional dimension-two case of the lifting conjecture holds. -/
theorem concreteJoint :
    ∃ (ι : AlgebraicClosure ℚ →+* ℂ) (X : SmoothProjectiveFullLambdaScheme ℚ),
      ¬ ContainsCMSubfield ℚ ∧ AWZInDimension.{0} 2 ∧
      topologicalKrullDim (geomGenericFiber ℚ (AlgebraicClosure ℚ) X.scheme) = (2 : ℕ) ∧
      IsEtaleSimplyConnected (geomGenericFiber ℚ (AlgebraicClosure ℚ) X.scheme) ∧
      IsToric (complexGenericFiberMap ℚ (AlgebraicClosure ℚ) X ι) := by
  let Ω := AlgebraicClosure ℚ
  let ι : Ω →+* ℂ := (IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨M⟩ := nonempty_hirzebruchModel (𝓞 ℚ) 2
  obtain ⟨X, e, he, -⟩ := M.exists_fullLambda ℚ
  obtain ⟨N, hN⟩ := tor_hr_transport (tor_hr_fibre ℚ M X e he (specOmegaToSpecA ℚ Ω))
  obtain ⟨N', hN'⟩ := tor_hr_transport (tor_hr_fibre ℚ M X e he
    (Spec.map (CommRingCat.ofHom ι) ≫ specOmegaToSpecA ℚ Ω))
  have hT : IsToric (geomGenericFiberMap ℚ Ω X) := hN (fun _ f ↦ IsToric f) N.isToric.1
  exact ⟨ι, X, not_containsCMSubfield_of_exists_isReal ℚ
      ⟨_, Rat.isReal_infinitePlace⟩,
    awzInDimension_two,
    hN (fun Y _ ↦ topologicalKrullDim Y = (2 : ℕ)) N.isToric.2.1,
    isEtaleSimplyConnected_of_euler_ne_zero ℚ Ω X (euler_ne_zero_of_isToric ℚ Ω X hT),
    hN' (fun _ f ↦ IsToric f) N'.isToric.1⟩

section HirzebruchLine

open Stacks.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R k : Type u} [CommRing R] [Field k] (φ : R →+* k)

/-- The coordinates of the fibre of the ray `0`. -/
private def tor_gj_coord (k : Type u) [Field k] : Fin (5 + 1) → MvPolynomial (Fin (1 + 1)) k :=
  ![MvPolynomial.X 0, 0, 0, MvPolynomial.X 1, 0, 0]

private theorem tor_gj_coord_hom (j : Fin (5 + 1)) :
    (tor_gj_coord k j).IsHomogeneous 1 := by
  fin_cases j
  · exact MvPolynomial.isHomogeneous_X _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _
  · exact MvPolynomial.isHomogeneous_X _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

private def tor_gj_psi : polyGrading R 5 →+*ᵍ polyGrading k 1 where
  toRingHom := MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ) (tor_gj_coord k)
  map_mem {d x} hx := by
    have h := MvPolynomial.IsHomogeneous.eval₂ (n := 1) hx (MvPolynomial.C.comp φ) (tor_gj_coord k)
      (fun r ↦ MvPolynomial.isHomogeneous_C _ _) tor_gj_coord_hom
    rw [one_mul] at h
    exact h

private theorem tor_gj_psi_X (j : Fin (5 + 1)) :
    tor_gj_psi φ (MvPolynomial.X j) = tor_gj_coord k j := MvPolynomial.eval₂Hom_X' _ _ _

private theorem tor_gj_psi_C (r : R) :
    tor_gj_psi φ (MvPolynomial.C r) = MvPolynomial.C (φ r) := MvPolynomial.eval₂Hom_C _ _ _

private theorem tor_gj_one : (HomogeneousIdeal.irrelevant (polyGrading k 1)).toIdeal ≤
    Ideal.span (tor_gj_psi φ '' ((polyGrading R 5 1 : Set (MvPolynomial (Fin (5 + 1)) R)))) := by
  refine (irrelevant_le_span_X k 1).trans (Ideal.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨MvPolynomial.X 0, X_mem_one R 5 0, tor_gj_psi_X φ 0⟩
  · exact ⟨MvPolynomial.X 3, X_mem_one R 5 3, tor_gj_psi_X φ 3⟩

private theorem tor_gj_irr : HomogeneousIdeal.irrelevant (polyGrading k 1) ≤
    (HomogeneousIdeal.irrelevant (polyGrading R 5)).map (tor_gj_psi φ) := by
  refine (tor_gj_one φ).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos hx)

/-- The line in `ℙ⁵`. -/
private def tor_gj_line :
    AlgebraicGeometry.Proj (polyGrading k 1) ⟶ AlgebraicGeometry.Proj (polyGrading R 5) :=
  Proj.map (tor_gj_psi φ) (tor_gj_irr φ)

private theorem tor_gj_twist : Nonempty ((Scheme.Modules.pullback (tor_gj_line φ)).obj
    (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R 5) 1) ≅
      ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k 1) 1) := by
  have h := Stacks.AlgebraicGeometry.TwistChartLocality.isIso_projTwistComparison
    (polyGrading R 5) (polyGrading k 1) (tor_gj_psi φ) (tor_gj_irr φ) 1 (tor_gj_one φ)
  exact ⟨@asIso _ _ _ _ _ h⟩

private theorem tor_gj_coeff_zero (A : Type u) [CommRing A] (m : ℕ) (r : A) :
    ((GradedRing.projZeroRingHom' (polyGrading A m)
      (algebraMap A (MvPolynomial (Fin (m + 1)) A) r) : polyGrading A m 0) :
        MvPolynomial (Fin (m + 1)) A) = MvPolynomial.C r :=
  DirectSum.decompose_of_mem_same _
    ((MvPolynomial.mem_homogeneousSubmodule 0 _).2 (MvPolynomial.isHomogeneous_C _ r))

private theorem tor_gj_line_base : tor_gj_line φ ≫ projToSpecCoeff R 5 =
    projToSpecCoeff k 1 ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [tor_gj_line, projToSpecCoeff, projToSpecCoeff, Proj.map_toSpecZero_assoc, Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext ?_)
  refine (congrArg (tor_gj_psi φ) (tor_gj_coeff_zero R 5 r)).trans ?_
  exact (tor_gj_psi_C φ r).trans (tor_gj_coeff_zero k 1 (φ r)).symm

/-- The generic point of the line. -/
private abbrev tor_gj_K (k : Type u) [Field k] : Type u :=
  FractionRing (MvPolynomial (Fin (1 + 1)) k)

private abbrev tor_gj_inc (k : Type u) [Field k] : MvPolynomial (Fin (1 + 1)) k →+* tor_gj_K k :=
  algebraMap _ _

private theorem tor_gj_inc_ne {f : MvPolynomial (Fin (1 + 1)) k} : tor_gj_inc k f ≠ 0 ↔ f ≠ 0 :=
  map_ne_zero_iff _ (IsFractionRing.injective _ _)

private theorem tor_gj_inc_X : tor_gj_inc k (MvPolynomial.X 0) ≠ 0 :=
  tor_gj_inc_ne.mpr (MvPolynomial.X_ne_zero 0)

private def tor_gj_gen (k : Type u) [Field k] : Spec (CommRingCat.of (tor_gj_K k)) ⟶
    AlgebraicGeometry.Proj (polyGrading k 1) :=
  Proj.fromOfGlobalSections (polyGrading k 1)
    ((Scheme.ΓSpecIso (CommRingCat.of (tor_gj_K k))).inv.hom.comp
      (algebraMap (MvPolynomial (Fin (1 + 1)) k) (tor_gj_K k))) (by
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (X_mem_one k 1 0))) ?_
    refine IsUnit.map (Scheme.ΓSpecIso (CommRingCat.of (tor_gj_K k))).inv.hom (isUnit_iff_ne_zero.mpr ?_)
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 0))

private theorem tor_gj_basicOpen (K : Type u) [Field K]
    (x : Spec (CommRingCat.of K)) (a : K) :
    x ∈ (Spec (CommRingCat.of K)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) ↔
      a ≠ 0 := by
  constructor
  · rintro h rfl
    rw [map_zero, Scheme.basicOpen_zero] at h
    exact h
  · intro h
    have hu : IsUnit ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) :=
      (isUnit_iff_ne_zero.mpr h).map _
    rw [Scheme.basicOpen_of_isUnit _ hu]
    trivial

private theorem tor_gj_gen_mem (x : Spec (CommRingCat.of (tor_gj_K k))) {d : ℕ} (hd : 0 < d)
    {f : MvPolynomial (Fin (1 + 1)) k} (hf : f ∈ polyGrading k 1 d) :
    tor_gj_gen k x ∈ Proj.basicOpen (polyGrading k 1) f ↔ f ≠ 0 := by
  have h := Proj.fromOfGlobalSections_preimage_basicOpen (polyGrading k 1)
    ((Scheme.ΓSpecIso (CommRingCat.of (tor_gj_K k))).inv.hom.comp
      (algebraMap (MvPolynomial (Fin (1 + 1)) k) (tor_gj_K k))) (by
        exact (by
          refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _
            (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (X_mem_one k 1 0))) ?_
          refine IsUnit.map (Scheme.ΓSpecIso (CommRingCat.of (tor_gj_K k))).inv.hom
            (isUnit_iff_ne_zero.mpr ?_)
          exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 0)))
      hd hf
  have h2 : tor_gj_gen k x ∈ Proj.basicOpen (polyGrading k 1) f ↔
      x ∈ (Spec (CommRingCat.of (tor_gj_K k))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of (tor_gj_K k))).inv.hom (algebraMap _ (tor_gj_K k) f)) :=
    iff_of_eq (congrArg (x ∈ ·) h)
  rw [h2, tor_gj_basicOpen]
  exact map_ne_zero_iff _ (IsFractionRing.injective _ _)

/-- Two points of `Proj` in the same standard opens agree. -/
private theorem tor_gj_ext (x y : AlgebraicGeometry.Proj (polyGrading R 5)) (j : Fin (5 + 1))
    (hx : x ∈ Proj.basicOpen (polyGrading R 5) (MvPolynomial.X j))
    (hy : y ∈ Proj.basicOpen (polyGrading R 5) (MvPolynomial.X j))
    (h : ∀ (d : ℕ), 0 < d → ∀ f ∈ polyGrading R 5 d,
      (x ∈ Proj.basicOpen (polyGrading R 5) f ↔ y ∈ Proj.basicOpen (polyGrading R 5) f)) :
    x = y := by
  have key (z : AlgebraicGeometry.Proj (polyGrading R 5))
      (hz : z ∈ Proj.basicOpen (polyGrading R 5) (MvPolynomial.X j)) (f) :
      f ∈ z.asHomogeneousIdeal ↔ MvPolynomial.X j * f ∈ z.asHomogeneousIdeal :=
    ⟨fun hf ↦ Ideal.mul_mem_left _ _ hf, fun hf ↦ (z.isPrime.mem_or_mem hf).resolve_left hz⟩
  refine ProjectiveSpectrum.ext (HomogeneousIdeal.ext' fun d f hf ↦ ?_)
  rw [key x hx, key y hy]
  exact not_iff_not.mp (h (1 + d) (by omega) _ (SetLike.mul_mem_graded (X_mem_one R 5 j) hf))

variable (R) in
/-- The characters of the chart `0`, restricted to the generic point of the line. -/
private def tor_gj_char (n : ℕ) : Multiplicative (hirzebruchMonoid n 0) →* tor_gj_K k where
  toFun m := if m.toAdd.1 0 = 0 then
    (tor_gj_inc k (MvPolynomial.X 1) / tor_gj_inc k (MvPolynomial.X 0)) ^
      (m.toAdd.1 1).toNat else 0
  map_one' := by simp
  map_mul' a b := by
    have ha := (tor_sp_mem_iff n 0 _).mp a.toAdd.2
    have hb := (tor_sp_mem_iff n 0 _).mp b.toAdd.2
    simp [hirzebruchRay, dotProduct, Fin.sum_univ_two] at ha hb
    have h0 : (a * b).toAdd.1 0 = a.toAdd.1 0 + b.toAdd.1 0 := rfl
    have h1 : (a * b).toAdd.1 1 = a.toAdd.1 1 + b.toAdd.1 1 := rfl
    rw [h0, h1]
    by_cases hx : a.toAdd.1 0 = 0
    · by_cases hy : b.toAdd.1 0 = 0
      · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left (by omega), Int.toNat_add ha.2 hb.2, pow_add]
      · rw [ite_eq_right hy, ite_eq_right (by omega), mul_zero]
    · rw [ite_eq_right hx, ite_eq_right (by omega), zero_mul]

private def tor_gj_gam (n : ℕ) : AddMonoidAlgebra R (hirzebruchMonoid n 0) →+* tor_gj_K k :=
  AddMonoidAlgebra.liftNCRingHom ((algebraMap k (tor_gj_K k)).comp φ) (tor_gj_char (k := k) n)
    fun _ _ ↦ Commute.all _ _

private theorem tor_gj_gam_X (n : ℕ) [NeZero n] (j : Fin (5 + 1)) :
    tor_gj_gam φ n (tor_sp_hom R n 0 (MvPolynomial.X j)) =
      (tor_gj_inc k (MvPolynomial.X 0))⁻¹ *
        tor_gj_inc k (tor_gj_coord k j) := by
  have hX := tor_gj_inc_X (k := k)
  have h : tor_gj_gam φ n (tor_sp_hom R n 0 (MvPolynomial.X j)) =
      tor_gj_char (k := k) n (Multiplicative.ofAdd ⟨_, tor_sp_pt_mem n 0 j⟩) := by
    rw [tor_sp_hom, MvPolynomial.eval₂Hom_X', tor_gj_gam]
    refine (AddMonoidAlgebra.liftNC_single _ _ _ _).trans ?_
    simp
  rw [h]
  fin_cases j <;> simp [tor_gj_char, tor_gj_coord, tor_sp_pt, tor_sp_v, hX, div_eq_inv_mul, NeZero.ne n]
  omega

private theorem tor_gj_gam_hom (n : ℕ) [NeZero n] {d : ℕ} {f : MvPolynomial (Fin (5 + 1)) R}
    (hf : f ∈ polyGrading R 5 d) :
    tor_gj_gam φ n (tor_sp_hom R n 0 f) =
      (tor_gj_inc k (MvPolynomial.X 0))⁻¹ ^ d *
        tor_gj_inc k (tor_gj_psi φ f) := by
  let ι : MvPolynomial (Fin (1 + 1)) k →+* tor_gj_K k := tor_gj_inc k
  have h1 : (tor_gj_gam φ n).comp (tor_sp_hom R n 0) =
      MvPolynomial.eval₂Hom ((ι.comp MvPolynomial.C).comp φ)
        fun j ↦ (ι (MvPolynomial.X 0))⁻¹ * ι (tor_gj_coord k j) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · rw [RingHom.comp_apply, tor_sp_hom, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, tor_gj_gam]
      refine (AddMonoidAlgebra.liftNC_single _ _ _ _).trans ?_
      have : (tor_gj_char (k := k) n) (Multiplicative.ofAdd (0 : hirzebruchMonoid n 0)) = 1 :=
        map_one _
      refine (congrArg (_ * ·) this).trans ((mul_one _).trans ?_)
      rfl
    · rw [RingHom.comp_apply, tor_gj_gam_X, MvPolynomial.eval₂Hom_X']
  have h2 : ι.comp (tor_gj_psi φ).toRingHom = MvPolynomial.eval₂Hom ((ι.comp MvPolynomial.C).comp φ)
      fun j ↦ ι (tor_gj_coord k j) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · rw [MvPolynomial.eval₂Hom_C]
      exact congrArg ι (tor_gj_psi_C φ r)
    · rw [MvPolynomial.eval₂Hom_X']
      exact congrArg ι (tor_gj_psi_X φ j)
  refine (RingHom.congr_fun h1 f).trans ?_
  refine (MvPolynomial.IsHomogeneous.eval₂Hom_const_mul hf ..).trans ?_
  exact congrArg (_ * ·) (RingHom.congr_fun h2 f).symm

variable {φ} in
private theorem tor_gj_range {n : ℕ} [NeZero n] (M : HirzebruchModel R n)
    (h : M.scheme ⟶ AlgebraicGeometry.Proj (polyGrading R 5))
    (hh : ∀ i, M.chart i ≫ h = tor_sp_map R n i) (x : Spec (CommRingCat.of (tor_gj_K k))) :
    tor_gj_line φ (tor_gj_gen k x) ∈ Set.range h := by
  let g := Spec.map (CommRingCat.ofHom (tor_gj_gam φ n))
  have hX := tor_gj_inc_X (k := k)
  have h1 {d : ℕ} (hd : 0 < d) {f} (hf : f ∈ polyGrading R 5 d) :
      tor_gj_line φ (tor_gj_gen k x) ∈ Proj.basicOpen (polyGrading R 5) f ↔ tor_gj_psi φ f ≠ 0 :=
    tor_gj_gen_mem x hd ((tor_gj_psi φ).map_mem hf)
  have h2 {d : ℕ} (hd : 0 < d) {f} (hf : f ∈ polyGrading R 5 d) :
      tor_sp_map R n 0 (g x) ∈ Proj.basicOpen (polyGrading R 5) f ↔ tor_gj_psi φ f ≠ 0 := by
    have e1 : g x ∈ tor_sp_map R n 0 ⁻¹ᵁ Proj.basicOpen (polyGrading R 5) f ↔
        g x ∈ (Spec (CommRingCat.of (AddMonoidAlgebra R (hirzebruchMonoid n 0)))).basicOpen
          (tor_sp_sec R n 0 f) := by
      rw [tor_sp_map, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ hd hf]
    refine e1.trans ?_
    have e2 : g x ∈ (Spec (CommRingCat.of (AddMonoidAlgebra R (hirzebruchMonoid n 0)))).basicOpen
          (tor_sp_sec R n 0 f) ↔ x ∈ PrimeSpectrum.basicOpen (tor_gj_gam φ n (tor_sp_hom R n 0 f)) := by
      exact iff_of_eq (congrArg (g x ∈ ·) (basicOpen_eq_of_affine
        (R := CommRingCat.of (AddMonoidAlgebra R (hirzebruchMonoid n 0))) (tor_sp_hom R n 0 f)))
    have e3 : x ∈ PrimeSpectrum.basicOpen (tor_gj_gam φ n (tor_sp_hom R n 0 f)) ↔
        tor_gj_gam φ n (tor_sp_hom R n 0 f) ≠ 0 :=
      (iff_of_eq (congrArg (x ∈ ·) (basicOpen_eq_of_affine
        (R := CommRingCat.of (tor_gj_K k)) (tor_gj_gam φ n (tor_sp_hom R n 0 f))))).symm.trans
          (tor_gj_basicOpen _ x _)
    rw [e2, e3, tor_gj_gam_hom φ n hf]
    rw [mul_ne_zero_iff, tor_gj_inc_ne]
    exact ⟨And.right, fun h ↦ ⟨pow_ne_zero _ (inv_ne_zero hX), h⟩⟩
  have hX0 : tor_gj_psi φ (MvPolynomial.X 0) ≠ 0 := by
    rw [tor_gj_psi_X]; exact MvPolynomial.X_ne_zero 0
  have key : tor_sp_map R n 0 (g x) = tor_gj_line φ (tor_gj_gen k x) :=
    tor_gj_ext _ _ 0 ((h2 one_pos (X_mem_one R 5 0)).mpr hX0)
      ((h1 one_pos (X_mem_one R 5 0)).mpr hX0)
      fun d hd f hf ↦ (h2 hd hf).trans (h1 hd hf).symm
  refine ⟨M.chart 0 (g x), ?_⟩
  rw [← key, ← hh, Scheme.Hom.comp_apply]

private theorem tor_gj_gen_dense (x : Spec (CommRingCat.of (tor_gj_K k)))
    (y : AlgebraicGeometry.Proj (polyGrading k 1)) : y ∈ closure {tor_gj_gen k x} := by
  refine (ProjectiveSpectrum.le_iff_mem_closure _ (tor_gj_gen k x) y).mp ?_
  have h : (tor_gj_gen k x).asHomogeneousIdeal = ⊥ := by
    refine HomogeneousIdeal.ext' fun d f hf ↦ ?_
    have h1 := tor_gj_gen_mem x (d := 1 + d) (by omega)
      (SetLike.mul_mem_graded (X_mem_one k 1 0) hf)
    constructor
    · intro hfx
      have h2 : MvPolynomial.X 0 * f = 0 := by
        by_contra h0
        exact h1.mpr h0 (Ideal.mul_mem_left _ _ hfx)
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 (MvPolynomial.X_ne_zero 0)
      · rw [h3]; exact zero_mem _
    · intro hfx
      have : f = 0 := hfx
      rw [this]; exact zero_mem _
  change (tor_gj_gen k x).asHomogeneousIdeal ≤ y.asHomogeneousIdeal
  rw [h]
  exact bot_le

variable {φ} in
/-- The line lifts to the model. -/
private theorem tor_gj_lift {n : ℕ} [NeZero n] (M : HirzebruchModel R n)
    (h : M.scheme ⟶ AlgebraicGeometry.Proj (polyGrading R 5))
    (hh : ∀ i, M.chart i ≫ h = tor_sp_map R n i) [IsClosedImmersion h] :
    ∃ l : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ M.scheme, l ≫ h = tor_gj_line φ := by
  have hs : Surjective (pullback.snd h (tor_gj_line φ)) := by
    refine ⟨fun y ↦ ?_⟩
    have hc : IsClosed (Set.range (pullback.snd h (tor_gj_line φ))) :=
      (pullback.snd h (tor_gj_line φ)).isClosedEmbedding.isClosed_range
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of (tor_gj_K k))) := inferInstance
    obtain ⟨m, hm⟩ := tor_gj_range (φ := φ) M h hh x
    obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback h (tor_gj_line φ)) m (tor_gj_gen k x) hm
    exact hc.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ⟨z, hz⟩) (tor_gj_gen_dense x y)
  have : IsIso (pullback.snd h (tor_gj_line φ)) := isIso_of_isClosedImmersion_of_surjective _
  exact ⟨inv (pullback.snd h (tor_gj_line φ)) ≫ pullback.fst h (tor_gj_line φ), by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

end HirzebruchLine

section LineDegree

open Stacks.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

private theorem tor_gj_isProper : IsProper (projToSpecCoeff k 1) :=
  Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff (R := k) 1

private theorem tor_gj_isCurve : IsCurve k (projToSpecCoeff k 1) := by
  have := tor_gj_isProper k
  have hv : IsVariety k (projToSpecCoeff k 1) := IsVariety.mk
  refine (isCurve_iff k _).mpr ⟨hv, ?_⟩
  exact (Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 2) two_pos).trans (by norm_num)

private theorem tor_gj_finrank (d : ℤ) (q : ℕ) :
    Module.finrank k (cohomologyOverField k (projToSpecCoeff k 1)
      (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k 1) d) q) =
    Module.finrank k (Stacks.ProjectiveSpace.Cohomology.twistCohomology k 1 d q) :=
  (Stacks.ProjectiveSpace.Cohomology.cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 1
    (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k 1) d) q).toLinearEquiv.finrank_eq

private theorem tor_gj_euler (d : ℕ) :
    sheafEuler (projToSpecCoeff k 1)
      (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k 1) (d : ℤ)) =
    Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 2) k d) := by
  have h0 (q : ℕ) (hq : q ≠ 0) : Module.finrank k (cohomologyOverField k (projToSpecCoeff k 1)
      (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k 1) (d : ℤ)) q) = 0 := by
    rw [tor_gj_finrank]
    have := ModuleCat.subsingleton_of_isZero
      (Stacks.ProjectiveSpace.Cohomology.isZero_twistCohomology k 1 (d : ℤ) q (by omega))
    exact Module.finrank_zero_of_subsingleton
  refine (finsum_eq_single _ 0 fun q hq ↦ by rw [h0 q hq]; simp).trans ?_
  rw [tor_gj_finrank, (Stacks.ProjectiveSpace.Cohomology.twistCohomologyIsoHomogeneous k 1 (d : ℤ)
    (by positivity)).toLinearEquiv.finrank_eq]
  simp

private theorem tor_gj_finrank_zero :
    Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 2) k 0) = 1 := by
  rw [MvPolynomial.homogeneousSubmodule_zero]
  exact (Submodule.one_eq_span (R := k) (A := MvPolynomial (Fin 2) k)) ▸
    finrank_span_singleton one_ne_zero

private theorem tor_gj_finrank_one :
    Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 2) k 1) = 2 := by
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, finrank_span_eq_card]
  · simp
  · exact MvPolynomial.linearIndependent_X ..

private theorem tor_gj_euler_iso {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    {L L' : X.Modules} (e : L ≅ L') : sheafEuler p L = sheafEuler p L' := by
  refine finsum_congr fun n ↦ ?_
  have h : cohomologyOverField k p L n ≅ cohomologyOverField k p L' n :=
    (ModuleCat.restrictScalars _).mapIso (((SheafOfModules.evaluation X.ringCatSheaf
      (Opposite.op (⊤ : X.Opens))).rightDerived n).mapIso e)
  rw [h.toLinearEquiv.finrank_eq]

private theorem tor_gj_lineDegree {L : (AlgebraicGeometry.Proj (polyGrading k 1)).Modules}
    (e : L ≅ ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k 1) 1) :
    lineDegree (projToSpecCoeff k 1) L = 1 := by
  have h1 := tor_gj_euler k 1
  have h0 := tor_gj_euler k 0
  rw [tor_gj_finrank_one] at h1
  rw [tor_gj_finrank_zero] at h0
  have hgen : Algebra.adjoin (polyGrading k 1 0)
      ((polyGrading k 1 1 : Set (MvPolynomial (Fin (1 + 1)) k))) = ⊤ := by
    refine top_le_iff.mp ((adjoin_range_X_eq_top k 1).ge.trans (Algebra.adjoin_mono ?_))
    rintro _ ⟨i, rfl⟩
    exact X_mem_one k 1 i
  have hu := tor_gj_euler_iso k (projToSpecCoeff k 1)
    (Stacks.AlgebraicGeometry.ProjTwistPowers.unitModuleIsoTwistingSheafZero (polyGrading k 1) hgen)
  have hL := tor_gj_euler_iso k (projToSpecCoeff k 1) e
  change sheafEuler _ L - sheafEuler _ _ = 1
  rw [hL]
  refine (congrArg₂ (· - ·) h1 (hu.trans h0)).trans (by norm_num)

end LineDegree

section GenericJoint

open Stacks.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A model of `𝔽_n`, `n ≠ 0`, carries an ample line bundle of degree one on a line in each
fibre over a field. -/
private theorem tor_gj_ample {R : Type u} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n]
    (M : HirzebruchModel R n) {Y : Scheme.{u}} (e : Y ≅ M.scheme) :
    ∃ (H : Y.Modules) (_ : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf
        Y.ringCatSheaf.property H), Scheme.Modules.IsAmple Y H ∧
      ∀ (k : Type u) [Field k] (φ : R →+* k),
        ∃ l : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y,
          l ≫ e.hom ≫ M.toBase = projToSpecCoeff k 1 ≫ Spec.map (CommRingCat.ofHom φ) ∧
          lineDegree (projToSpecCoeff k 1) ((Scheme.Modules.pullback l).obj H) = 1 := by
  obtain ⟨h, hh, hb, hc⟩ := tor_gj_embed M
  have hi : IsClosedImmersion (e.hom ≫ h) := inferInstance
  have hinv := Stacks.ProjAmple.isInvertible_twistingModule_one_polyGrading R 5
  let L : (AlgebraicGeometry.Proj (polyGrading R 5)).Modules :=
    ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R 5) 1
  have hL : Stacks.SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj (polyGrading R 5)).presheaf
      (structureSheafRing (AlgebraicGeometry.Proj (polyGrading R 5)).toRingedSpace).property L :=
    hinv
  have hH := Stacks.Modules.isInvertible_pullback (e.hom ≫ h) L
  have hLa : Stacks.Ample.IsAmple _ L := (Stacks.AmpleBridge.isAmple_iff_isAmple _ L).mpr
    (Stacks.ProjAmple.isAmple_twistingModule_one_polyGrading R 5)
  refine ⟨(Scheme.Modules.pullback (e.hom ≫ h)).obj L, hH,
    (Stacks.AmpleBridge.isAmple_iff_isAmple _ _).mp
      (Stacks.AmplePullback.isAmple_modulePullback_of_isClosedImmersion (e.hom ≫ h) L hLa),
    fun k _ φ ↦ ?_⟩
  obtain ⟨l, hl⟩ := tor_gj_lift (φ := φ) M h hh
  have hl' : (l ≫ e.inv) ≫ e.hom ≫ h = tor_gj_line φ := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, hl]
  refine ⟨l ≫ e.inv, ?_, ?_⟩
  · rw [Category.assoc, Iso.inv_hom_id_assoc, ← hb, ← Category.assoc, hl, tor_gj_line_base]
  · obtain ⟨t⟩ := tor_gj_twist φ
    exact tor_gj_lineDegree k ((Scheme.Modules.pullbackComp (l ≫ e.inv) (e.hom ≫ h)).app _ ≪≫
      (Scheme.Modules.pullbackCongr hl').app _ ≪≫ t)

/-- Paper: Complete Proposition B.5.1.1, Theorem B.5.2.1 and Example B.5.2.2, pp. 613–614. Joint
non-vacuity witness for the generic fibre. Take `𝔽₂` over `ℤ` with the norm maps, and `H = s + 3 b`
on a fibre curve (degree one): over every number field without CM subfield there is a smooth
projective full `Λ`-scheme whose geometric generic fibre is a toric surface, étale simply connected,
with `χ = 1` and diagonal Hodge numbers but not Fano, together with a prime, an ample line bundle
`H` on `𝒳`, and a proper curve in the fibre on which `H` has degree one. -/
theorem genericJoint (F : Type u) [Field F] [NumberField F]
    (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (hF : ¬ ContainsCMSubfield F) :
    ∃ X : SmoothProjectiveFullLambdaScheme F,
      let f := geomGenericFiberMap F Ω X
      topologicalKrullDim (geomGenericFiber F Ω X.scheme) = (2 : ℕ) ∧
      IsToric f ∧ IsEtaleSimplyConnected (geomGenericFiber F Ω X.scheme) ∧
      structureSheafEuler f = 1 ∧ HasDiagonalHodge f ∧ ¬ IsFanoVariety f ∧
      ∃ (v : HeightOneSpectrum (𝓞 F)) (H : X.scheme.Modules)
        (_ : AlgebraicGeometry.SheafOfModules.IsInvertible X.scheme.presheaf
          X.scheme.ringCatSheaf.property H), Scheme.Modules.IsAmple X.scheme H ∧
        ∃ (C : Scheme.{u}) (c : C ⟶ geomGenericFiber F Ω X.scheme),
          IsCurve Ω (c ≫ f) ∧ IsProper (c ≫ f) ∧
          lineDegree (c ≫ f) ((Scheme.Modules.pullback
            (c ≫ pullback.fst (X.scheme ↘ specA F) (specOmegaToSpecA F Ω))).obj H) = 1 := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  obtain ⟨M⟩ := nonempty_hirzebruchModel (𝓞 F) 2
  obtain ⟨X, e, he, -⟩ := M.exists_fullLambda F
  obtain ⟨N, hN⟩ := tor_hr_transport (tor_hr_fibre F M X e he (specOmegaToSpecA F Ω))
  have hT : IsToric (geomGenericFiberMap F Ω X) := hN (fun _ f ↦ IsToric f) N.isToric.1
  have hH : HasDiagonalHodge (geomGenericFiberMap F Ω X) :=
    hN (fun _ f ↦ HasDiagonalHodge f) N.isToric.2.2
  obtain ⟨p, hp⟩ := Ideal.exists_maximal (𝓞 F)
  let v : HeightOneSpectrum (𝓞 F) := ⟨p, hp.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField F)⟩
  obtain ⟨H, hinv, hamp, hline⟩ := tor_gj_ample M e
  let φ : 𝓞 F →+* Ω := (algebraMap F Ω).comp (algebraMap (𝓞 F) F)
  have hφ : specOmegaToSpecA F Ω = Spec.map (CommRingCat.ofHom φ) := (Spec.map_comp _ _).symm
  obtain ⟨l, hl, hd⟩ := hline Ω φ
  have hw : l ≫ (X.scheme ↘ specA F) = projToSpecCoeff Ω 1 ≫ specOmegaToSpecA F Ω := by
    rw [← he, hφ]; exact hl
  let c : AlgebraicGeometry.Proj (polyGrading Ω 1) ⟶ geomGenericFiber F Ω X.scheme :=
    pullback.lift l (projToSpecCoeff Ω 1) hw
  have h1 : c ≫ geomGenericFiberMap F Ω X = projToSpecCoeff Ω 1 := pullback.lift_snd _ _ _
  have h2 : c ≫ pullback.fst (X.scheme ↘ specA F) (specOmegaToSpecA F Ω) = l :=
    pullback.lift_fst _ _ _
  refine ⟨X, hN (fun Y _ ↦ topologicalKrullDim Y = (2 : ℕ)) N.isToric.2.1, hT,
    isEtaleSimplyConnected_of_euler_ne_zero F Ω X (euler_ne_zero_of_isToric F Ω X hT),
    euler_eq_one_of_hasDiagonalHodge F Ω X hH, hH,
    hN (fun _ f ↦ ¬ IsFanoVariety f) (N.not_isFanoVariety le_rfl), v, H, hinv, hamp,
    AlgebraicGeometry.Proj (polyGrading Ω 1), c, ?_, ?_, ?_⟩
  · rw [h1]; exact tor_gj_isCurve Ω
  · rw [h1]; exact tor_gj_isProper Ω
  · rw [h1, h2]; exact hd

end GenericJoint

/-! ### Example B.5.2.3: the blow-up of the plane at four points -/

section FourPoints

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Paper: Complete Example B.5.2.3, p. 614. The projective plane over `k`. -/
@[expose] def projPlane (k : Type u) [Field k] : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)

/-- Paper: Complete Example B.5.2.3, p. 614. The structure morphism of the projective plane. -/
@[expose] def projPlaneMap (k : Type u) [Field k] : projPlane k ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 3) k) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin 3) k 0)))

variable {k : Type u} [Field k]

/-- Paper: Complete Example B.5.2.3, p. 614. The zero locus of a form in the projective plane, a
line if the form is linear and nonzero. -/
@[expose] def planeLine (l : MvPolynomial (Fin 3) k) : Set (projPlane k) :=
  {x | l ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 3) k) from
    x).asHomogeneousIdeal}

/-- Paper: Complete Example B.5.2.3, p. 614. Four points in general position: distinct closed
points of the plane, no three of them on a line. -/
@[expose] def IsInGeneralPosition (x : Fin 4 → projPlane k) : Prop :=
  (∀ i, IsClosed {x i}) ∧ Function.Injective x ∧
    ∀ l ∈ MvPolynomial.homogeneousSubmodule (Fin 3) k 1, l ≠ 0 →
      ∀ i j m : Fin 4, i ≠ j → j ≠ m → i ≠ m →
        ¬ (x i ∈ planeLine l ∧ x j ∈ planeLine l ∧ x m ∈ planeLine l)

/-- Paper: Complete Example B.5.2.3, p. 614. The blow-up `W` of the plane in the reduced closed
subscheme supported at the four points. -/
@[expose] def blowUpFourPoints (x : Fin 4 → projPlane k) : Scheme.{u} :=
  blowUp (Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure (Set.range x)))

/-- Paper: Complete Example B.5.2.3, p. 614. The contraction `W ⟶ ℙ²`. -/
@[expose] def blowUpFourPointsToPlane (x : Fin 4 → projPlane k) :
    blowUpFourPoints x ⟶ projPlane k :=
  blowUpToBase (Scheme.IdealSheafData.vanishingIdeal
    (TopologicalSpace.Closeds.closure (Set.range x)))

/-- Paper: Complete Example B.5.2.3, p. 614. The structure morphism of `W`. -/
@[expose] def blowUpFourPointsMap (x : Fin 4 → projPlane k) :
    blowUpFourPoints x ⟶ Spec (CommRingCat.of k) :=
  blowUpFourPointsToPlane x ≫ projPlaneMap k

section PlanePoints

open MvPolynomial in
/-- Restriction of a polynomial to the line through the vector `a`. -/
private def tor_gp_line {k : Type u} [Field k] (a : Fin 3 → k) :
    MvPolynomial (Fin 3) k →+* Polynomial k :=
  (aeval fun i ↦ Polynomial.C (a i) * Polynomial.X : MvPolynomial (Fin 3) k →ₐ[k] _).toRingHom

open MvPolynomial in
private theorem tor_gp_line_of_homog {k : Type u} [Field k] (a : Fin 3 → k)
    {f : MvPolynomial (Fin 3) k} {d : ℕ} (hf : f.IsHomogeneous d) :
    tor_gp_line a f = Polynomial.C (eval a f) * Polynomial.X ^ d := by
  have h : ∀ m ∈ f.support, (∏ i, (Polynomial.C (a i) * Polynomial.X) ^ m i : Polynomial k) =
      Polynomial.C (∏ i, a i ^ m i) * Polynomial.X ^ d := by
    intro m hm
    have hd : ∑ i, m i = d := by
      have h1 : Finsupp.degree m = d :=
        (DFunLike.congr_fun Finsupp.degree_eq_weight_one m).trans (hf (mem_support_iff.mp hm))
      rwa [Finsupp.degree_eq_sum] at h1
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd, map_prod, map_pow]
  change aeval _ f = _
  rw [aeval_def, eval₂_eq', eval_eq', map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [h m hm, map_mul, mul_assoc]
  rfl

open MvPolynomial in
private theorem tor_gp_mem_iff {k : Type u} [Field k] (a : Fin 3 → k)
    {f : MvPolynomial (Fin 3) k} {d : ℕ} (hf : f ∈ homogeneousSubmodule (Fin 3) k d) :
    f ∈ RingHom.ker (tor_gp_line a) ↔ eval a f = 0 := by
  rw [RingHom.mem_ker, tor_gp_line_of_homog a hf, mul_eq_zero, Polynomial.C_eq_zero]
  exact or_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)

open MvPolynomial in
private theorem tor_gp_decompose {k : Type u} [Field k] (f : MvPolynomial (Fin 3) k) (d : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule (Fin 3) k) f d : MvPolynomial (Fin 3) k) =
      homogeneousComponent d f :=
  MvPolynomial.decomposition.decompose'_apply f d

open MvPolynomial in
private theorem tor_gp_homog {k : Type u} [Field k] (a : Fin 3 → k) :
    (RingHom.ker (tor_gp_line a)).IsHomogeneous (homogeneousSubmodule (Fin 3) k) := by
  intro d f hf
  rw [tor_gp_decompose, tor_gp_mem_iff a (homogeneousComponent_mem d f)]
  have h0 : tor_gp_line a f = 0 := hf
  have hsum : tor_gp_line a f = ∑ i ∈ Finset.range (f.totalDegree + 1),
      Polynomial.C (eval a (homogeneousComponent i f)) * Polynomial.X ^ i := by
    conv_lhs => rw [← sum_homogeneousComponent f, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      tor_gp_line_of_homog a (homogeneousComponent_isHomogeneous i f)
  by_cases hle : d ∈ Finset.range (f.totalDegree + 1)
  · have := congrArg (fun q : Polynomial k ↦ q.coeff d) (hsum.symm.trans h0)
    simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hle, ite_true, Polynomial.coeff_zero] using this
  · rw [homogeneousComponent_eq_zero _ _ (by simpa [Nat.lt_succ_iff] using hle), map_zero]

open MvPolynomial in
/-- The point of the plane with homogeneous coordinates `a`. -/
private def tor_gp_point {k : Type u} [Field k] (a : Fin 3 → k) (ha : a ≠ 0) :
    ProjectiveSpectrum (homogeneousSubmodule (Fin 3) k) where
  asHomogeneousIdeal := ⟨RingHom.ker (tor_gp_line a), tor_gp_homog a⟩
  isPrime := RingHom.ker_isPrime _
  not_irrelevant_le h := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    have hX : (X i : MvPolynomial (Fin 3) k) ∈
        HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin 3) k) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ (isHomogeneous_X k i : X i ∈ homogeneousSubmodule _ k 1)
          one_ne_zero]
    have := (tor_gp_mem_iff a (isHomogeneous_X k i)).mp (h hX)
    rw [eval_X] at this
    exact hi this

open MvPolynomial in
private theorem tor_gp_mem_planeLine {k : Type u} [Field k] (a : Fin 3 → k) (ha : a ≠ 0)
    {l : MvPolynomial (Fin 3) k} {d : ℕ} (hl : l ∈ homogeneousSubmodule (Fin 3) k d) :
    (show projPlane k from tor_gp_point a ha) ∈ planeLine l ↔ eval a l = 0 :=
  tor_gp_mem_iff a hl

open MvPolynomial in
private theorem tor_gp_isClosed {k : Type u} [Field k] (a : Fin 3 → k) (ha : a ≠ 0) :
    IsClosed ({tor_gp_point a ha} : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin 3) k))) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  have hle : (tor_gp_point a ha).asHomogeneousIdeal ≤ y.asHomogeneousIdeal :=
    (ProjectiveSpectrum.le_iff_mem_closure _ _ _).mpr hy
  by_contra hne
  have hex : ∃ (d : ℕ) (f : MvPolynomial (Fin 3) k), f ∈ homogeneousSubmodule (Fin 3) k d ∧
      f ∈ y.asHomogeneousIdeal ∧ eval a f ≠ 0 := by
    by_contra! H
    refine hne (ProjectiveSpectrum.ext (le_antisymm ?_ hle))
    intro f hf
    have hc : ∀ d, homogeneousComponent d f ∈ y.asHomogeneousIdeal := by
      intro d
      have := y.asHomogeneousIdeal.isHomogeneous d hf
      rwa [tor_gp_decompose] at this
    change f ∈ RingHom.ker (tor_gp_line a)
    rw [← sum_homogeneousComponent f]
    exact Ideal.sum_mem _ fun d _ ↦ (tor_gp_mem_iff a (homogeneousComponent_mem d f)).mpr
      (H d _ (homogeneousComponent_mem d f) (hc d))
  obtain ⟨d, f, hfd, hfy, hfa⟩ := hex
  have hX : ∀ i, (X i : MvPolynomial (Fin 3) k) ∈ y.asHomogeneousIdeal.toIdeal := by
    intro i
    have hg : C (a i ^ d) * f - C (eval a f) * X i ^ d ∈
        (tor_gp_point a ha).asHomogeneousIdeal.toIdeal := by
      refine (tor_gp_mem_iff a (d := d) ?_).mpr ?_
      · refine Submodule.sub_mem _ ?_ ?_
        · rw [C_mul']; exact Submodule.smul_mem _ _ hfd
        · rw [C_mul']; exact Submodule.smul_mem _ _ (isHomogeneous_X_pow i d)
      · simp only [map_sub, map_mul, eval_C, map_pow, eval_X]
        ring
    have h1 : C (eval a f) * X i ^ d ∈ y.asHomogeneousIdeal.toIdeal := by
      have := sub_mem (Ideal.mul_mem_left _ (C (a i ^ d)) hfy) (hle hg)
      rwa [sub_sub_cancel] at this
    have h2 : (X i : MvPolynomial (Fin 3) k) ^ d ∈ y.asHomogeneousIdeal.toIdeal := by
      have := Ideal.mul_mem_left _ (C (eval a f)⁻¹) h1
      rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hfa, C_1, one_mul] at this
    exact y.isPrime.mem_of_pow_mem _ h2
  refine y.not_irrelevant_le fun f hf ↦ ?_
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    tor_gp_decompose, homogeneousComponent_zero] at hf
  have hspan : f ∈ Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) k)) := by
    rw [← Set.image_univ, mem_ideal_span_X_image]
    intro m hm
    by_contra! hm0
    have : m = 0 := Finsupp.ext fun i ↦ hm0 i (Set.mem_univ i)
    subst this
    exact (mem_support_iff.mp hm) (C_eq_zero.mp hf)
  exact (Ideal.span_le.mpr (Set.range_subset_iff.mpr hX)) hspan

/-- The coordinate frame together with `(1 : 1 : 1)`. -/
private def tor_gp_frame (k : Type u) [Field k] : Fin 4 → Fin 3 → k :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]]

private theorem tor_gp_frame_ne (k : Type u) [Field k] (i : Fin 4) : tor_gp_frame k i ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  fin_cases i <;> simp [tor_gp_frame] at h0 h1 h2

private def tor_gp_pts (k : Type u) [Field k] (i : Fin 4) : projPlane k :=
  show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 3) k) from
    tor_gp_point (tor_gp_frame k i) (tor_gp_frame_ne k i)

/-- If three of the four numbers `c₀, c₁, c₂, c₀ + c₁ + c₂` vanish then so do `c₀, c₁, c₂`. -/
private theorem tor_gp_three {k : Type u} [Field k] (c₀ c₁ c₂ : k) (v : Fin 4 → k)
    (h₀ : v 0 = c₀) (h₁ : v 1 = c₁) (h₂ : v 2 = c₂) (h₃ : v 3 = c₀ + c₁ + c₂) {i j m : Fin 4}
    (hij : i ≠ j) (hjm : j ≠ m) (him : i ≠ m) (hi : v i = 0) (hj : v j = 0) (hm : v m = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hs : ∀ a, a = i ∨ a = j ∨ a = m → v a = 0 := by
    rintro a (rfl | rfl | rfl)
    exacts [hi, hj, hm]
  have hc : ∀ i j m : Fin 4, i ≠ j → j ≠ m → i ≠ m →
      ((0 = i ∨ 0 = j ∨ 0 = m) ∧ (1 = i ∨ 1 = j ∨ 1 = m) ∧ (2 = i ∨ 2 = j ∨ 2 = m)) ∨
      ((3 = i ∨ 3 = j ∨ 3 = m) ∧ (1 = i ∨ 1 = j ∨ 1 = m) ∧ (2 = i ∨ 2 = j ∨ 2 = m)) ∨
      ((0 = i ∨ 0 = j ∨ 0 = m) ∧ (3 = i ∨ 3 = j ∨ 3 = m) ∧ (2 = i ∨ 2 = j ∨ 2 = m)) ∨
      ((0 = i ∨ 0 = j ∨ 0 = m) ∧ (1 = i ∨ 1 = j ∨ 1 = m) ∧ (3 = i ∨ 3 = j ∨ 3 = m)) := by
    intro i j m
    simp only [ne_eq, Fin.ext_iff]
    omega
  rcases hc i j m hij hjm him with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
  · exact ⟨h₀ ▸ hs _ x, h₁ ▸ hs _ y, h₂ ▸ hs _ z⟩
  · have y := h₁ ▸ hs _ y
    have z := h₂ ▸ hs _ z
    have x := h₃ ▸ hs _ x
    rw [y, z, add_zero, add_zero] at x
    exact ⟨x, y, z⟩
  · have x := h₀ ▸ hs _ x
    have z := h₂ ▸ hs _ z
    have y := h₃ ▸ hs _ y
    rw [x, z, zero_add, add_zero] at y
    exact ⟨x, y, z⟩
  · have x := h₀ ▸ hs _ x
    have y := h₁ ▸ hs _ y
    have z := h₃ ▸ hs _ z
    rw [x, y, zero_add, zero_add] at z
    exact ⟨x, y, z⟩

open MvPolynomial in
private theorem tor_gp_linear {k : Type u} [Field k] {l : MvPolynomial (Fin 3) k}
    (hl : l ∈ homogeneousSubmodule (Fin 3) k 1) :
    ∃ c : Fin 3 → k, l = ∑ i, C (c i) * X i := by
  refine ⟨fun i ↦ l.coeff (Finsupp.single i 1), ?_⟩
  ext n
  simp only [coeff_sum, coeff_C_mul, coeff_X]
  by_cases hn : n.degree = 1
  · obtain ⟨i, rfl⟩ : ∃ i, n = Finsupp.single i 1 := by
      have hne : n ≠ 0 := by rintro rfl; simp at hn
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
      refine ⟨i, ?_⟩
      have h1 : Finsupp.single i 1 ≤ n :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
      obtain ⟨r, rfl⟩ := exists_add_of_le h1
      rw [map_add, Finsupp.degree_single, add_eq_left, Finsupp.degree_eq_zero_iff] at hn
      rw [hn, add_zero]
    simp [Finsupp.single_left_inj]
  · rw [IsHomogeneous.coeff_eq_zero hl hn]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact hn (Finsupp.degree_single _ _)

open MvPolynomial in
private theorem tor_gp_general (k : Type u) [Field k] : IsInGeneralPosition (tor_gp_pts k) := by
  have key (a b : Fin 4) (h : tor_gp_pts k a = tor_gp_pts k b) (i j : Fin 3) :
      tor_gp_frame k a i * tor_gp_frame k b j = tor_gp_frame k a j * tor_gp_frame k b i := by
    have hl : C (tor_gp_frame k a i) * X j - C (tor_gp_frame k a j) * X i ∈
        homogeneousSubmodule (Fin 3) k 1 := by
      refine Submodule.sub_mem _ ?_ ?_ <;>
      · rw [C_mul']; exact Submodule.smul_mem _ _ (isHomogeneous_X k _)
    have h1 : tor_gp_pts k a ∈ planeLine _ :=
      (tor_gp_mem_planeLine _ (tor_gp_frame_ne k a) hl).mpr (by simp; ring)
    rw [h] at h1
    have h2 := (tor_gp_mem_planeLine _ (tor_gp_frame_ne k b) hl).mp h1
    simpa [sub_eq_zero] using h2
  refine ⟨fun i ↦ tor_gp_isClosed _ (tor_gp_frame_ne k i), fun a b h ↦ ?_, ?_⟩
  · have h01 := key a b h 0 1
    have h02 := key a b h 0 2
    have h12 := key a b h 1 2
    fin_cases a <;> fin_cases b <;> simp [tor_gp_frame] at h01 h02 h12 ⊢
  · intro l hl hl0 i j m hij hjm him ⟨hi, hj, hm⟩
    have hi := (tor_gp_mem_planeLine _ (tor_gp_frame_ne k i) hl).mp hi
    have hj := (tor_gp_mem_planeLine _ (tor_gp_frame_ne k j) hl).mp hj
    have hm := (tor_gp_mem_planeLine _ (tor_gp_frame_ne k m) hl).mp hm
    obtain ⟨c, rfl⟩ := tor_gp_linear hl
    refine hl0 ?_
    obtain ⟨h0, h1, h2⟩ := tor_gp_three (c 0) (c 1) (c 2)
      (fun i ↦ eval (tor_gp_frame k i) (∑ i, C (c i) * X i))
      (by simp [tor_gp_frame, Fin.sum_univ_three]) (by simp [tor_gp_frame, Fin.sum_univ_three])
      (by simp [tor_gp_frame, Fin.sum_univ_three]) (by simp [tor_gp_frame, Fin.sum_univ_three])
      hij hjm him hi hj hm
    simp only [Fin.sum_univ_three, h0, h1, h2, map_zero, zero_mul, add_zero]

end PlanePoints

/-- Paper: Complete Example B.5.2.3, p. 614. Four points in general position exist, for instance
the coordinate points and the point `(1 : 1 : 1)`. -/
theorem exists_isInGeneralPosition (k : Type u) [Field k] :
    ∃ x : Fin 4 → projPlane k, IsInGeneralPosition x :=
  ⟨_, tor_gp_general k⟩

/-- Paper: Complete Example B.5.2.3, p. 614. Joint non-vacuity witness: the coordinate frame with
`(1 : 1 : 1)` is in general position, and the line `X + Y + Z = 0` is a nonzero linear form missing
all four points (values `1, 1, 1, 3`). -/
theorem frameJoint :
    ∃ (x : Fin 4 → projPlane ℂ) (l : MvPolynomial (Fin 3) ℂ), IsInGeneralPosition x ∧
      l ∈ MvPolynomial.homogeneousSubmodule (Fin 3) ℂ 1 ∧ l ≠ 0 ∧
      ∀ i, x i ∉ planeLine l := by
  have hl : (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∈
      MvPolynomial.homogeneousSubmodule (Fin 3) ℂ 1 :=
    add_mem (add_mem (MvPolynomial.isHomogeneous_X ℂ 0) (MvPolynomial.isHomogeneous_X ℂ 1))
      (MvPolynomial.isHomogeneous_X ℂ 2)
  have hv (i : Fin 4) : MvPolynomial.eval (tor_gp_frame ℂ i)
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ≠ 0 := by
    fin_cases i <;> simp [tor_gp_frame]
    norm_num
  refine ⟨_, _, tor_gp_general ℂ, hl, fun h ↦ hv 0 (by rw [h, map_zero]), fun i h ↦ hv i ?_⟩
  exact (tor_gp_mem_planeLine _ (tor_gp_frame_ne ℂ i) hl).mp h

/-- Paper: Complete Example B.5.2.3, p. 614. The blow-up `W` is a smooth projective surface. -/
theorem blowUpFourPoints_smooth_projective [IsAlgClosed k] (x : Fin 4 → projPlane k)
    (hx : IsInGeneralPosition x) :
    Smooth (blowUpFourPointsMap x) ∧ IsProjective (blowUpFourPointsMap x) ∧
      topologicalKrullDim (blowUpFourPoints x) = (2 : ℕ) := by
  sorry

/-- Paper: Complete Example B.5.2.3, p. 614. The blow-up `W` is simply connected. -/
theorem blowUpFourPoints_isEtaleSimplyConnected [IsAlgClosed k] [CharZero k]
    (x : Fin 4 → projPlane k) (hx : IsInGeneralPosition x) :
    IsEtaleSimplyConnected (blowUpFourPoints x) := by
  sorry

/-- Paper: Complete Example B.5.2.3, p. 614. The blow-up `W` is simply connected as a topological
space: its complex points form a simply connected space. -/
theorem blowUpFourPoints_simplyConnected (x : Fin 4 → projPlane ℂ)
    (hx : IsInGeneralPosition x) :
    SimplyConnectedSpace (Masullo.ADI.Scholze.complexPointSpace (blowUpFourPointsMap x)) := by
  sorry

/-- Paper: Complete Example B.5.2.3, p. 614. Over `ℂ` the integral cohomology ring of `W` is
generated by the pullback of a line and the four exceptional divisors. The line may be any line
missing the four points. -/
theorem blowUpFourPoints_isCohomologyGeneratedBy (x : Fin 4 → projPlane ℂ)
    (hx : IsInGeneralPosition x) (l : MvPolynomial (Fin 3) ℂ)
    (hl : l ∈ MvPolynomial.homogeneousSubmodule (Fin 3) ℂ 1) (hl0 : l ≠ 0)
    (hlx : ∀ i, x i ∉ planeLine l) :
    IsCohomologyGeneratedBy (blowUpFourPointsMap x)
      (insert (blowUpFourPointsToPlane x ⁻¹' planeLine l)
        (Set.range fun i ↦ blowUpFourPointsToPlane x ⁻¹' {x i})) := by
  sorry

/-- Paper: Complete Example B.5.2.3, p. 614. The blow-up `W` is not toric. -/
theorem blowUpFourPoints_not_isToric [IsAlgClosed k] [CharZero k] (x : Fin 4 → projPlane k)
    (hx : IsInGeneralPosition x) : ¬ IsToric (blowUpFourPointsMap x) := by
  sorry

/-- Paper: Complete Example B.5.2.3, pp. 614–615. The unconditional obstruction: for every number
field `F`, the blow-up `W` over `F̄` is not the geometric generic fibre of a smooth projective full
`Λ`-scheme with geometrically connected fibres over `𝓞_F`. -/
theorem blowUpFourPoints_not_geomGenericFiber (F : Type u) [Field F] [NumberField F]
    (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (x : Fin 4 → projPlane Ω)
    (hx : IsInGeneralPosition x) (X : SmoothProjectiveFullLambdaScheme F) :
    ¬ ∃ e : geomGenericFiber F Ω X.scheme ≅ blowUpFourPoints x,
      e.hom ≫ blowUpFourPointsMap x = geomGenericFiberMap F Ω X := by
  rintro ⟨e, he⟩
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have hsc : IsEtaleSimplyConnected (geomGenericFiber F Ω X.scheme) :=
    tor_bn_simplyConnected e (blowUpFourPoints_isEtaleSimplyConnected x hx)
  have hdim : topologicalKrullDim (geomGenericFiber F Ω X.scheme) = (2 : ℕ) :=
    (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans
      (blowUpFourPoints_smooth_projective x hx).2.2
  obtain ⟨h₁, h₂⟩ := toricity_of_dim_le_two F Ω X hdim.le
  exact blowUpFourPoints_not_isToric x hx (tor_bn_isToric e he (h₁.mpr (h₂.mpr hsc)))

end FourPoints

end Masullo.AppendixB
