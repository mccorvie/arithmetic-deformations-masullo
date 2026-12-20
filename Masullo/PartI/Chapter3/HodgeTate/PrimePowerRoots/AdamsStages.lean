module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.LocalCoefficients

/-! Complete, Part I, Chapter 3, §I.3.1.5, p. 81.

The rings `R_{n,s} = ℤ_(p)[q]/(t_n^s)` of (I.3.1.5.1) along the cyclotomic divisor, their
points of `ℋ`, the reduction `R_{n,s+1} → R_{n,s}` and the identification
`R_{n,1} = ℤ_(p)[ζ_n]` -/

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

/-! ### Proposition I.3.1.5.1: change of envelope at `q = ζ_{p^a}` after localization at `p` -/

/-- Paper: Complete Equation (I.3.1.5.1), p. 81. The local coefficients `ℤ_(p)`. -/
@[expose] def localInts (p : Nat.Primes) : Type := Localization (pComplement p)

instance instCommRingLocalInts (p : Nat.Primes) : CommRing (localInts p) :=
  inferInstanceAs (CommRing (Localization _))

instance instAlgebraIntLocalInts (p : Nat.Primes) : Algebra ℤ (localInts p) :=
  inferInstanceAs (Algebra ℤ (Localization _))

/-- Paper: Complete Equation (I.3.1.5.1), p. 81. The characterizing property of `ℤ_(p)`: it is
the localization of `ℤ` at the integers prime to `p`. -/
instance instIsLocalizationLocalInts (p : Nat.Primes) :
    IsLocalization (pComplement p) (localInts p) :=
  inferInstanceAs (IsLocalization (pComplement p) (Localization (pComplement p)))

/-- Paper: Complete Equation (I.3.1.5.1), p. 81. The ideal `(t_n^s) ⊂ ℤ_(p)[q]` cutting out the
`s`-th order neighbourhood of the cyclotomic divisor. -/
@[expose] def localStageIdeal (p : Nat.Primes) (n s : ℕ) : Ideal (Polynomial (localInts p)) :=
  Ideal.span {((cycl n).map (algebraMap ℤ (localInts p))) ^ s}

/-- Paper: Complete Equation (I.3.1.5.1), p. 81. The ring `R_{n,s} = ℤ_(p)[q]/(t_n^s)`, `s ≥ 1`,
along which the envelopes are compared. -/
@[expose] def localStage (p : Nat.Primes) (n s : ℕ) : Type :=
  Polynomial (localInts p) ⧸ localStageIdeal p n s

instance instCommRingLocalStage (p : Nat.Primes) (n s : ℕ) : CommRing (localStage p n s) :=
  inferInstanceAs (CommRing (Polynomial (localInts p) ⧸ localStageIdeal p n s))

/-- Paper: Complete Equation (I.3.1.5.1), p. 81. The scalars `S = ℤ[q] → R_{n,s}`: localize the
coefficients at `p` and reduce modulo `t_n^s`. -/
@[expose] def toLocalStage (p : Nat.Primes) (n s : ℕ) : S →+* localStage p n s :=
  (Ideal.Quotient.mk (localStageIdeal p n s)).comp
    (Polynomial.mapRingHom (algebraMap ℤ (localInts p)))

instance instAlgebraSLocalStage (p : Nat.Primes) (n s : ℕ) : Algebra S (localStage p n s) :=
  (toLocalStage p n s).toAlgebra

/-- Paper: Complete Equation (I.3.1.5.1), p. 81. The `S`-algebra structure of `R_{n,s}` is the
reduction map. -/
theorem algebraMap_localStage (p : Nat.Primes) (n s : ℕ) :
    algebraMap S (localStage p n s) = toLocalStage p n s := by rfl

/-- Paper: Complete Equation (I.3.1.5.1), p. 81. The divisor dies in `R_{n,s}`: `t_n^s = 0`. -/
theorem toLocalStage_cycl_pow (p : Nat.Primes) (n s : ℕ) :
    toLocalStage p n s (cycl n ^ s) = 0 := by
  show Ideal.Quotient.mk _ (Polynomial.map (algebraMap ℤ (localInts p)) (cycl n ^ s)) = 0
  rw [Polynomial.map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-- Paper: Complete Proposition I.3.1.5.1 (proof), p. 82. The scalar `t_n^s` divides the
factorial scalar `a_{ns}`: the factors `1 − q^{jn}`, `j = 1, …, s`, are each divisible
by `t_n`. -/
theorem cycl_pow_dvd_a (n s : ℕ) (hn : 0 < n) : cycl n ^ s ∣ a (n * s) := by
  induction s with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ s ih =>
    obtain ⟨k, hk⟩ : ∃ k, n * (s + 1) = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hn s.succ_pos).ne'
    have hle : n * s ≤ k := by
      rw [Nat.mul_succ] at hk
      omega
    rw [hk, a_succ, pow_succ]
    refine mul_dvd_mul (ih.trans (Ideal.span_singleton_le_span_singleton.mp
      (habiroSystem.anti hle))) ?_
    rw [← hk, pow_mul, ← neg_sub, dvd_neg]
    exact (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℤ).trans (sub_one_dvd_pow_sub_one _ _)

/-- Paper: Complete Equation (I.3.1.5.1), p. 81. The reduction kills `a_{ns}`, so `R_{n,s}` is a
point of `ℋ`. -/
theorem toLocalStage_a (p : Nat.Primes) (n s : ℕ) [NeZero n] :
    toLocalStage p n s (a (n * s)) = 0 := by
  obtain ⟨b, hb⟩ := cycl_pow_dvd_a n s (NeZero.pos n)
  rw [hb, map_mul, toLocalStage_cycl_pow, zero_mul]

/-- Paper: Complete Equation (I.3.1.5.1), p. 81. The point `ℋ → R_{n,s}` of the Habiro ring. -/
@[expose] def localStagePoint (p : Nat.Primes) (n s : ℕ) [NeZero n] :
    Habiro →+* localStage p n s :=
  habiroPoint (toLocalStage p n s) (n * s) (toLocalStage_a p n s)

/-- Paper: Complete Equation (I.3.1.5.1), p. 81. On scalars the point is the reduction map. -/
theorem localStagePoint_algebraMap (p : Nat.Primes) (n s : ℕ) [NeZero n] (c : S) :
    localStagePoint p n s t[c] = toLocalStage p n s c :=
  habiroPoint_algebraMap _ _ _ c

/-- Paper: Complete Equation (I.3.1.5.1), p. 81. The reduction `R_{n,s+1} → R_{n,s}` along the
divisor, compatible with the points of `ℋ` (`localStageReduction_point`): this is the reduction
for which the equivalences of (I.3.1.5.3) are asserted to be compatible (p. 82). -/
@[expose] def localStageReduction (p : Nat.Primes) (n s : ℕ) :
    localStage p n (s + 1) →+* localStage p n s :=
  Ideal.Quotient.lift _ (Ideal.Quotient.mk (localStageIdeal p n s)) (fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.mpr (pow_dvd_pow _ (Nat.le_succ s))))

section PointCompatibility

/-- Compare two finite-level points using a single polynomial representative at the higher
level. Compatibility of their scalar maps then suffices. -/
private theorem comp_habiroPoint_of_le {R T : Type} [CommRing R] [CommRing T]
    {f : S →+* R} {g : S →+* T} {k m : ℕ} {hf : f (a k) = 0} {hg : g (a m) = 0}
    (φ : R →+* T) (hmk : m ≤ k) (hφ : ∀ c, φ (f c) = g c) :
    φ.comp (habiroPoint f k hf) = habiroPoint g m hg := by
  apply RingHom.ext
  intro x
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (proj k x)
  simp only [habiroPoint, RingHom.comp_apply]
  rw [← proj_compat x hmk, ← hc, Ideal.Quotient.factor_mk, Ideal.Quotient.lift_mk,
    Ideal.Quotient.lift_mk, hφ]

end PointCompatibility

/-- Paper: Complete Proposition I.3.1.5.1, p. 82, first sentence after (I.3.1.5.3). The points
of `ℋ` are compatible with the reduction from `t_n^{s+1}` to `t_n^s`; hence so is every
comparison obtained by base change along them. -/
theorem localStageReduction_point (p : Nat.Primes) (n s : ℕ) [NeZero n] :
    (localStageReduction p n s).comp (localStagePoint p n (s + 1)) =
      localStagePoint p n s := by
  simp only [localStagePoint]
  exact comp_habiroPoint_of_le _ (Nat.mul_le_mul_left n (Nat.le_succ s)) (fun _ => rfl)

section FirstStage

/-- The integral cyclotomic ring is presented by evaluation modulo the minimal polynomial. -/
private theorem evalZetaO_presentation (n : ℕ) [NeZero n] :
    Function.Surjective (evalZetaO n) ∧ RingHom.ker (evalZetaO n) = Ideal.span {cycl n} := by
  have hcoe (f : S) : (evalZetaO n f : CyclotomicField n ℚ) = Polynomial.aeval (zeta n) f :=
    Polynomial.aeval_subalgebra_coe f (Om n) (zetaO n)
  constructor
  · rintro ⟨x, hx⟩
    rw [Om, Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨f, hf⟩ := hx
    exact ⟨f, Subtype.ext ((hcoe f).trans hf)⟩
  · have hz := zeta_isPrimitiveRoot n
    ext f
    rw [RingHom.mem_ker, Subtype.ext_iff, hcoe, Ideal.mem_span_singleton, cycl,
      Polynomial.cyclotomic_eq_minpoly hz (NeZero.pos n)]
    exact minpoly.isIntegrallyClosed_dvd_iff (hz.isIntegral (NeZero.pos n)) f

attribute [local instance] Polynomial.algebra in
/-- Localizing the presentation at the integers prime to `p` preserves the evaluation map. -/
private theorem stage_one_scalars (p : Nat.Primes) (n : ℕ) [NeZero n] :
    ∃ e : localStage p n 1 ≃+* localCycl p n,
      ∀ c : S, e (toLocalStage p n 1 c) = evalLocal p n c := by
  obtain ⟨hsurj, hker⟩ := evalZetaO_presentation n
  let M := (pComplement p).map (Polynomial.C : ℤ →+* S)
  let P := Polynomial (localInts p)
  have : IsLocalization M P := Polynomial.isLocalization (pComplement p) (localInts p)
  have : IsLocalization (M.map (evalZetaO n)) (localCycl p n) := by
    have hM : M.map (evalZetaO n) = Algebra.algebraMapSubmonoid (Om n) (pComplement p) :=
      Algebra.algebraMapSubmonoid_map_eq (pComplement p) (Polynomial.aeval (zetaO n))
    rw [hM]
    exact instIsLocalizationLocalCycl p n
  let g : P →+* localCycl p n := IsLocalization.map _ (evalZetaO n) M.le_comap_map
  have hg : Function.Surjective g :=
    IsLocalization.map_surjective_of_surjective M P (localCycl p n) hsurj
  have hk : RingHom.ker g = localStageIdeal p n 1 := by
    calc
      RingHom.ker g = (RingHom.ker (evalZetaO n)).map (algebraMap S P) :=
        IsLocalization.ker_map (M := M) (localCycl p n) (evalZetaO n) rfl
      _ = localStageIdeal p n 1 := by
        rw [hker, Ideal.map_span, Set.image_singleton, localStageIdeal, pow_one]
        rfl
  let e := (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hg)
  have he (f : P) : e (Ideal.Quotient.mk (localStageIdeal p n 1) f) = g f :=
    (congrArg (RingHom.quotientKerEquivOfSurjective hg) (Ideal.quotEquivOfEq_mk hk.symm f)).trans
      (RingHom.quotientKerEquivOfSurjective_apply_mk hg f)
  refine ⟨e, fun c => (he (algebraMap S P c)).trans ?_⟩
  exact IsLocalization.map_eq («S» := P) (Q := localCycl p n) (g := evalZetaO n)
    (T := M.map (evalZetaO n)) M.le_comap_map c

end FirstStage

/-- Paper: Complete Equation (I.3.1.5.1), p. 81. At order one the stage is the localized
cyclotomic ring, `R_{n,1} = ℤ_(p)[ζ_n]`, and the identification is the one prescribed by the
points: the ring isomorphism carries the point `ℋ → R_{n,1}` of the stage to the point
`q ↦ ζ_n` of `ℋ` with coefficients in `O`. Pinning the points excludes an abstract ring
equivalence that sends `q` to another primitive root (for instance `q ↦ −i` at `n = 4`). -/
theorem stage_one_point (p : Nat.Primes) (n : ℕ) [NeZero n] :
    ∃ e : localStage p n 1 ≃+* localCycl p n,
      e.toRingHom.comp (localStagePoint p n 1) = localPoint p n := by
  obtain ⟨e, he⟩ := stage_one_scalars p n
  refine ⟨e, ?_⟩
  simp only [localStagePoint, localPoint]
  exact comp_habiroPoint_of_le _ (Nat.mul_one n).symm.le he

end Masullo.ADII.Hab.PrimePower
