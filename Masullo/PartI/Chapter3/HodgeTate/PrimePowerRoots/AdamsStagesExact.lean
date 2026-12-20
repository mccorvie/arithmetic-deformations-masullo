module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.AdamsStagesExact_Imports

/-! Complete, Part I, Chapter 3, §I.3.1.5, pp. 81–82. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ChangeOfRings
local notation "S" => Polynomial ℤ
local notation "t[" c "]" => algebraMap S Habiro c

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

section StageScalars

/-- Every element of `ℋ` is a polynomial up to a multiple of any given power of `t_n`. -/
private theorem sw327_35_decomp (n k : ℕ) [NeZero n] (c : Habiro) :
    ∃ (u : S) (w : Habiro), c = t[u] + t[cycl n ^ k] * w := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, c, by rw [pow_zero, map_one, map_zero, one_mul, zero_add]⟩
  have ht : IsTaylorOrCyclotomic (cycl n) := by
    rcases (Nat.succ_le_of_lt (NeZero.pos n)).eq_or_lt with h | h
    · exact Or.inl (by rw [← h]; exact cycl_one)
    · exact Or.inr ⟨n, h, rfl⟩
  obtain ⟨y, hy⟩ := (quotient_bijective ht hk).surjective (Ideal.Quotient.mk _ c)
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
  obtain ⟨w, hw⟩ := hy
  exact ⟨u, w, by rw [← hw, add_sub_cancel]⟩

/-- The kernel of `S → ℋ/(t_n^s)` is `(t_n^s)`. -/
private theorem sw327_35_dvd (n s : ℕ) [NeZero n] {u : S} {w : Habiro}
    (h : t[u] = t[cycl n ^ s] * w) : cycl n ^ s ∣ u := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [pow_zero]; exact one_dvd u
  have ht : IsTaylorOrCyclotomic (cycl n) := by
    rcases (Nat.succ_le_of_lt (NeZero.pos n)).eq_or_lt with h | h
    · exact Or.inl (by rw [← h]; exact cycl_one)
    · exact Or.inr ⟨n, h, rfl⟩
  have hi := (quotient_bijective ht hs).injective
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  apply hi
  rw [Ideal.quotientMap_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨w, h⟩

/-- `t_n` is regular on `ℋ`. -/
private theorem sw327_35_regular (n : ℕ) [NeZero n] : IsRegular t[cycl n] := by
  refine isRegular_of_isTaylorOrCyclotomic ?_
  rcases (Nat.succ_le_of_lt (NeZero.pos n)).eq_or_lt with h | h
  · exact Or.inl (by rw [← h]; exact cycl_one)
  · exact Or.inr ⟨n, h, rfl⟩

private theorem sw327_35_point_pow (p : Nat.Primes) (n s : ℕ) [NeZero n] :
    localStagePoint p n s t[cycl n ^ s] = 0 := by
  rw [localStagePoint_algebraMap, toLocalStage_cycl_pow]

end StageScalars

/-- Paper: Complete Equation (I.3.1.5.1), p. 81. The reduction `R_{n,r+s} → R_{n,r}` from `t_n^{r+s}`
to `t_n^r`. For `s = 1` it is `localStageReduction`. -/
@[expose] def stageReduction (p : Nat.Primes) (n r s : ℕ) :
    localStage p n (r + s) →+* localStage p n r :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow _ (Nat.le_add_right r s)))

/-- Paper: Complete Equation (I.3.1.5.1), p. 81. Multiplication by `t_n^r` as an additive map
`R_{n,s} → R_{n,r+s}`, the kernel of the reduction `R_{n,r+s} → R_{n,r}`. -/
@[expose] def stageDivisor (p : Nat.Primes) (n r s : ℕ) :
    localStage p n s →+ localStage p n (r + s) :=
  ((localStageIdeal p n s).mapQ (localStageIdeal p n (r + s))
    (LinearMap.mulLeft (Polynomial (localInts p)) (((cycl n).map (algebraMap ℤ (localInts p))) ^ r))
    (fun x hx => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      exact Ideal.mem_span_singleton'.mpr ⟨y, by rw [LinearMap.mulLeft_apply, pow_add]; ring⟩)).toAddMonoidHom

theorem stageReduction_one (p : Nat.Primes) (n r : ℕ) :
    stageReduction p n r 1 = localStageReduction p n r := by rfl

theorem stageReduction_toLocalStage (p : Nat.Primes) (n r s : ℕ) (u : S) :
    stageReduction p n r s (toLocalStage p n (r + s) u) = toLocalStage p n r u := by rfl

theorem stageDivisor_mul (p : Nat.Primes) (n r s : ℕ) (u : S) (x : localStage p n s) :
    stageDivisor p n r s (toLocalStage p n s u * x) =
      toLocalStage p n (r + s) u * stageDivisor p n r s x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  congr 1
  rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply]
  ring

theorem stageDivisor_one (p : Nat.Primes) (n r s : ℕ) :
    stageDivisor p n r s 1 = toLocalStage p n (r + s) (cycl n ^ r) := by
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  congr 1
  rw [LinearMap.mulLeft_apply, mul_one, Polynomial.coe_mapRingHom, Polynomial.map_pow]

end Masullo.ADII.Hab.PrimePower
