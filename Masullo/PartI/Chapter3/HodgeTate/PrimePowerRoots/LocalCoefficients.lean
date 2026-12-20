module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeHodgeTate
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots_Imports

/-! Complete, Part I, Chapter 3, §I.3.1.4, p. 79.

The localized cyclotomic coefficients `O = O_m ⊗_ℤ ℤ_(p) = ℤ_(p)[ζ_m]`, the point
`q ↦ ζ_m` of `ℋ` with these coefficients, the conormal line `L = (t)/(t²) ⊗_{O_p} O` of the
cyclotomic divisor and the localized fibre `C_{ℋ,p}(A) = C_ℋ(A) ⊗ᴸ_ℋ O` of (I.3.1.4.2).
No `(q−1)`-adic or `p`-adic completion enters. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" c "]" => algebraMap S Habiro c

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

/-! ### The localized cyclotomic coefficients `O = ℤ_(p)[ζ_m]` (I.3.1.4.1) -/

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. The ideal `(p) ⊂ ℤ` is prime. -/
theorem primeSpan_isPrime (p : Nat.Primes) : (Ideal.span {(p.val : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast p.property.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp p.property)

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. The multiplicative set `ℤ ∖ (p)` inverted in
`ℤ_(p)`. -/
@[expose] def pComplement (p : Nat.Primes) : Submonoid ℤ :=
  @Ideal.primeCompl ℤ _ (Ideal.span {(p.val : ℤ)}) (primeSpan_isPrime p)

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. An integer lies in the inverted set exactly when
`p` does not divide it. -/
theorem mem_pComplement_iff (p : Nat.Primes) (z : ℤ) :
    z ∈ pComplement p ↔ ¬ ((p.val : ℤ) ∣ z) :=
  not_congr Ideal.mem_span_singleton

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. The coefficient ring
`O = O_m ⊗_ℤ ℤ_(p) = ℤ_(p)[ζ_m]` of the local Hodge–Tate comparison: the cyclotomic
ring `O_m = ℤ[ζ_m]` with the integers prime to `p` inverted. No completion is involved. -/
@[expose] def localCycl (p : Nat.Primes) (m : ℕ) [NeZero m] : Type :=
  Localization (Algebra.algebraMapSubmonoid (Om m) (pComplement p))

instance instCommRingLocalCycl (p : Nat.Primes) (m : ℕ) [NeZero m] :
    CommRing (localCycl p m) :=
  inferInstanceAs (CommRing (Localization _))

instance instAlgebraOmLocalCycl (p : Nat.Primes) (m : ℕ) [NeZero m] :
    Algebra (Om m) (localCycl p m) :=
  inferInstanceAs (Algebra (Om m) (Localization _))

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. The characterizing property of `O`: it is the
localization of `O_m` at the image of `ℤ ∖ (p)`. -/
instance instIsLocalizationLocalCycl (p : Nat.Primes) (m : ℕ) [NeZero m] :
    IsLocalization (Algebra.algebraMapSubmonoid (Om m) (pComplement p)) (localCycl p m) :=
  inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid (Om m) (pComplement p))
    (Localization (Algebra.algebraMapSubmonoid (Om m) (pComplement p))))

section LocalizationHelpers

private theorem algebraMapSubmonoid_le_nonZeroDivisors (p : Nat.Primes) (m : ℕ) [NeZero m] :
    Algebra.algebraMapSubmonoid (Om m) (pComplement p) ≤ nonZeroDivisors (Om m) := by
  rintro _ ⟨z, hz, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero ?_
  have hz0 : z ≠ 0 := fun h => (mem_pComplement_iff p z).mp hz (h ▸ dvd_zero _)
  simpa using hz0

end LocalizationHelpers

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. `O` is a domain: a localization of the
domain `O_m` at a set of nonzerodivisors. -/
instance instIsDomainLocalCycl (p : Nat.Primes) (m : ℕ) [NeZero m] :
    IsDomain (localCycl p m) :=
  IsLocalization.isDomain_localization (M := Algebra.algebraMapSubmonoid (Om m)
    (pComplement p)) (algebraMapSubmonoid_le_nonZeroDivisors p m)

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. The root of unity `ζ_m ∈ O`. -/
@[expose] def localZeta (p : Nat.Primes) (m : ℕ) [NeZero m] : localCycl p m :=
  algebraMap (Om m) (localCycl p m) (zetaO m)

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. Non-vacuity: `ζ_m` is an `m`-th root of unity
in `O`. -/
theorem localZeta_pow (p : Nat.Primes) (m : ℕ) [NeZero m] : localZeta p m ^ m = 1 := by
  have hz : zetaO m ^ m = 1 := Subtype.ext (zeta_isPrimitiveRoot m).pow_eq_one
  rw [localZeta, ← map_pow, hz, map_one]

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. The element `π = ζ_m − 1` of `O`. It is a
uniformizer of `O` for `m = p` (`localUnif_irreducible`); for a general order `m` this is only the
definition of the element, and no uniformizer property is claimed. -/
@[expose] def localUnif (p : Nat.Primes) (m : ℕ) [NeZero m] : localCycl p m :=
  localZeta p m - 1

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. `π` is `ζ_m − 1`. -/
theorem localUnif_def (p : Nat.Primes) (m : ℕ) [NeZero m] :
    localUnif p m = localZeta p m - 1 := by rfl

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. The specialization `q ↦ ζ_m` of the scalars,
with the integers prime to `p` inverted. -/
@[expose] def evalLocal (p : Nat.Primes) (m : ℕ) [NeZero m] : S →+* localCycl p m :=
  (algebraMap (Om m) (localCycl p m)).comp (evalZetaO m)

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. The specialization sends `q` to `ζ_m`. -/
theorem evalLocal_X (p : Nat.Primes) (m : ℕ) [NeZero m] :
    evalLocal p m Polynomial.X = localZeta p m := by
  rw [evalLocal, RingHom.comp_apply, evalZetaO, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  rfl

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. `a_m(ζ_m) = 0` in `O`. -/
theorem evalLocal_a (p : Nat.Primes) (m : ℕ) [NeZero m] : evalLocal p m (a m) = 0 := by
  rw [evalLocal, RingHom.comp_apply, evalZetaO_a, map_zero]

/-- Paper: Complete Equation (I.3.1.4.2), p. 79. The point `q ↦ ζ_m` of `ℋ` with coefficients
localized at `p`, through `ℋ → S/(a_m)`. -/
@[expose] def localPoint (p : Nat.Primes) (m : ℕ) [NeZero m] : Habiro →+* localCycl p m :=
  habiroPoint (evalLocal p m) m (evalLocal_a p m)

/-- Paper: Complete Equation (I.3.1.4.2), p. 79. On scalars the point is `q ↦ ζ_m`. -/
theorem localPoint_algebraMap (p : Nat.Primes) (m : ℕ) [NeZero m] (c : S) :
    localPoint p m t[c] = evalLocal p m c :=
  habiroPoint_algebraMap _ _ _ c

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. `O ≠ 0`: `O` is a domain. -/
theorem localCycl_nontrivial (p : Nat.Primes) (m : ℕ) [NeZero m] :
    Nontrivial (localCycl p m) :=
  inferInstance

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. `ζ_m` is a primitive `m`-th root of unity
in `O`: the localization map `O_m → O` is injective. -/
theorem localZeta_isPrimitiveRoot (p : Nat.Primes) (m : ℕ) [NeZero m] :
    IsPrimitiveRoot (localZeta p m) m := by
  have h : IsPrimitiveRoot (zetaO m) m :=
    IsPrimitiveRoot.of_map_of_injective (f := (Om m).val) (zeta_isPrimitiveRoot m)
      Subtype.val_injective
  exact h.map_of_injective (IsLocalization.injective (localCycl p m)
    (algebraMapSubmonoid_le_nonZeroDivisors p m))

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. `O = ℤ_(p)[ζ_{p^a}]` is a discrete
valuation ring. -/
theorem localCycl_isDiscreteValuationRing (p : Nat.Primes) (b : ℕ) (n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) : IsDiscreteValuationRing (localCycl p n) := by
  sorry

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. For `m = p^a`, `π = ζ_{p^a} − 1` is a
uniformizer of `O`. -/
theorem localUnif_irreducible (p : Nat.Primes) (b : ℕ) (n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) : Irreducible (localUnif p n) := by
  sorry

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. The residue field of `O = ℤ_(p)[ζ_p]` is
`𝔽_p`, the quotient being by the uniformizer `π`. -/
theorem localCycl_residueField (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val) :
    Nonempty ((localCycl p n ⧸ Ideal.span {localUnif p n}) ≃+* ZMod p.val) := by
  sorry

/-- Paper: Complete Proposition I.3.1.5.2 (proof), p. 83. For `a ≥ 2` the scalar `[p]_q` at
`q = ζ_{p^a}` has `π`-valuation `p − 1`: it is nonzero and not a unit. -/
theorem qInt_associated_unif_pow (p : Nat.Primes) (b : ℕ) (n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 2)) :
    Associated (evalLocal p n (qInt p.val)) (localUnif p n ^ (p.val - 1)) := by
  sorry

/-! ### The conormal line `L = (t)/(t²) ⊗_{O_p} O` and the localized fibre (I.3.1.4.1) -/

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. For a prime `p` the cyclotomic polynomial and the
`q`-integer agree: `t = Φ_p(q) = [p]_q`. -/
theorem cycl_eq_qInt_of_prime (p : Nat.Primes) : cycl p.val = qInt p.val := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [cycl, Polynomial.cyclotomic_prime, qInt_eq_sum]

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. The specialization kills the cyclotomic
polynomial: `Φ_m(ζ_m) = 0`. -/
theorem evalLocal_cycl (p : Nat.Primes) (m : ℕ) [NeZero m] : evalLocal p m (cycl m) = 0 := by
  have h : IsPrimitiveRoot (zetaO m) m :=
    IsPrimitiveRoot.of_map_of_injective (f := (Om m).val) (zeta_isPrimitiveRoot m)
      Subtype.val_injective
  have hr : (Polynomial.cyclotomic m (Om m)).IsRoot (zetaO m) := h.isRoot_cyclotomic (NeZero.pos m)
  have h0 : evalZetaO m (cycl m) = 0 := by
    rw [evalZetaO, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_eval_map, cycl,
      Polynomial.map_cyclotomic]
    exact hr
  rw [evalLocal, RingHom.comp_apply, h0, map_zero]

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. The cyclotomic divisor `(t) ⊂ S` whose conormal
line is twisted into the comparison. -/
@[expose] def conormalIdeal (m : ℕ) : Ideal S := Ideal.span {cycl m}

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. The divisor is generated by `t = Φ_m(q)`. -/
theorem conormalIdeal_def (m : ℕ) : conormalIdeal m = Ideal.span {cycl m} := by rfl

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. The coefficient map `O_m = S/(t) → O` of the
conormal line, induced by `q ↦ ζ_m` after inverting the integers prime to `p`. -/
@[expose] def conormalBase (p : Nat.Primes) (m : ℕ) [NeZero m] :
    (S ⧸ conormalIdeal m) →+* localCycl p m :=
  Ideal.Quotient.lift _ (evalLocal p m) (fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, evalLocal_cycl, mul_zero])

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. On residues the coefficient map is the
specialization `q ↦ ζ_m`. -/
theorem conormalBase_mk (p : Nat.Primes) (m : ℕ) [NeZero m] (c : S) :
    conormalBase p m (Ideal.Quotient.mk (conormalIdeal m) c) = evalLocal p m c := by rfl

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. The localized conormal line
`L = (t)/(t²) ⊗_{O_p} O` of the cyclotomic divisor, an invertible `O`-module. -/
@[expose] def conormalLine (p : Nat.Primes) (m : ℕ) [NeZero m] :
    ModuleCat.{0} (localCycl p m) :=
  (ModuleCat.extendScalars (conormalBase p m)).obj
    (ModuleCat.of (S ⧸ conormalIdeal m) (conormalIdeal m).Cotangent)

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. The basis of `L` given by `t`: the class of
`t = Φ_m(q)` modulo `t²`, extended to `O`. -/
@[expose] def conormalClass (p : Nat.Primes) (m : ℕ) [NeZero m] : conormalLine p m :=
  (1 : localCycl p m) ⊗ₜ[S ⧸ conormalIdeal m, conormalBase p m]
    (conormalIdeal m).toCotangent ⟨cycl m, Ideal.mem_span_singleton_self _⟩

section ConormalBasisHelpers

private theorem principalCotangent_basis {R : Type} [CommRing R] [IsDomain R]
    (t : R) (ht : t ≠ 0) :
    let I := Ideal.span {t}
    ∃ b : Module.Basis Unit (R ⧸ I) I.Cotangent,
      b () = I.toCotangent ⟨t, Ideal.mem_span_singleton_self t⟩ := by
  intro I
  let x : I := ⟨t, Ideal.mem_span_singleton_self t⟩
  let v := LinearMap.toSpanSingleton (R ⧸ I) I.Cotangent (I.toCotangent x)
  have hv : Function.Bijective v := by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h : I.toCotangent (a • x) = 0 := by
        rw [map_smul]
        exact hy
      have ha : a * t ∈ Ideal.span {t ^ 2} := by
        rw [← Ideal.span_singleton_pow]
        exact (Ideal.toCotangent_eq_zero _ _).mp h
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ha
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      refine Ideal.mem_span_singleton'.mpr ⟨b, mul_right_cancel₀ ht ?_⟩
      rw [mul_assoc, ← pow_two, hb]
    · intro y
      obtain ⟨⟨y, hy⟩, rfl⟩ := I.toCotangent_surjective y
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      exact ⟨Ideal.Quotient.mk I a, (I.toCotangent.map_smul a x).symm⟩
  let e := LinearEquiv.ofBijective v hv
  refine ⟨(Module.Basis.singleton Unit (R ⧸ I)).map e, ?_⟩
  simp only [Module.Basis.map_apply, Module.Basis.singleton_apply, e,
    LinearEquiv.ofBijective_apply, v, LinearMap.toSpanSingleton_apply, one_smul]
  rfl

private theorem extendScalarsCotangent_basis {R T : Type} [CommRing R] [CommRing T]
    (I : Ideal R) (f : (R ⧸ I) →+* T) (x : I.Cotangent)
    (hb : ∃ b : Module.Basis Unit (R ⧸ I) I.Cotangent, b () = x) :
    ∃ b : Module.Basis Unit T
      ((ModuleCat.extendScalars f).obj (ModuleCat.of (R ⧸ I) I.Cotangent)),
      b default = (1 : T) ⊗ₜ[R ⧸ I,f] x := by
  obtain ⟨b, rfl⟩ := hb
  let _ := f.toAlgebra
  exact ⟨b.baseChange T, Module.Basis.baseChange_apply _ b ()⟩

end ConormalBasisHelpers

/-- Paper: Complete Equation (I.3.1.4.1), p. 79. Non-vacuity: `L` is free of rank one on the
class of `t`, so the twists `L^{⊗(−i)}` are invertible. -/
theorem conormalLine_basis (p : Nat.Primes) (m : ℕ) [NeZero m] :
    ∃ b : Module.Basis Unit (localCycl p m) (conormalLine p m), b default = conormalClass p m := by
  exact extendScalarsCotangent_basis (conormalIdeal m) (conormalBase p m) _
    (principalCotangent_basis (cycl m) (Polynomial.cyclotomic_ne_zero _ ℤ))

/-- Paper: Complete Equation (I.3.1.4.2), p. 79. The localized fibre
`C_{ℋ,p}(A) = C_ℋ(A) ⊗ᴸ_ℋ O`, `q ↦ ζ_m`, with coefficients localized at `p`.
The subscript `p` does not denote completion. -/
@[expose] def localFibre (p : Nat.Primes) (m : ℕ) [NeZero m]
    (C : DerivedCategory (ModuleCat.{0} Habiro)) :
    DerivedCategory (ModuleCat.{0} (localCycl p m)) :=
  derivedBaseChange (localPoint p m) C

/-- Paper: Complete Equation (I.3.1.4.2), p. 79. The localized fibre is derived extension of
scalars along the point `q ↦ ζ_m`. -/
theorem localFibre_def (p : Nat.Primes) (m : ℕ) [NeZero m]
    (C : DerivedCategory (ModuleCat.{0} Habiro)) :
    localFibre p m C = derivedBaseChange (localPoint p m) C := by rfl

/-- Paper: Complete Equation (I.3.1.4.2), p. 79. Non-vacuity: the Čech–Alexander complex of a
smooth algebra has a derived cyclotomic completion, hence a localized fibre. -/
theorem exists_localFibre (A : SmoothZ) :
    ∃ C, IsCyclotomicCompletion (derivedTotal habiroData A) C :=
  exists_isCyclotomicCompletion _

end Masullo.ADII.Hab.PrimePower
