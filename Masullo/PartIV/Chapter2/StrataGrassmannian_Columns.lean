module

public import Masullo.PartIV.Chapter2.StrataGrassmannian_Lattices
import Masullo.PartIV.Chapter2.StrataGrassmannian_Columns_Imports

/-! Complete IV.2.4.1, pp. 418–419. Column and diagonal lattice calculations. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open scoped Matrix TensorProduct

universe u

local notation "Lat" R:max r:max => Submodule (PowerSeries R) (Fin r → LaurentSeries R)
local notation "Mat" R:max r:max => Matrix (Fin r) (Fin r) R

namespace SmithAux

section Lattices
variable {R S : Type u} [CommRing R] [CommRing S] {r : ℕ}

section ColumnLattices

local notation "ι₀" => algebraMap (PowerSeries R) (LaurentSeries R)

/-- Write a lattice vector as a linear combination of the matrix columns. -/
theorem mem_seriesLattice (C : Mat (LaurentSeries R) r)
    (x : Fin r → LaurentSeries R) :
    x ∈ seriesLattice C ↔ ∃ v : Fin r → PowerSeries R, C *ᵥ (ι₀ ∘ v) = x := by
  rw [seriesLattice, ← Fintype.range_linearCombination, LinearMap.mem_range]
  have he (v : Fin r → PowerSeries R) :
      Fintype.linearCombination (PowerSeries R) (fun j i => C i j) v = C *ᵥ (ι₀ ∘ v) := by
    funext i
    simp only [Fintype.linearCombination_apply, Finset.sum_apply, Algebra.smul_def,
      Pi.mul_apply, Pi.algebraMap_apply, Matrix.mulVec, dotProduct, Function.comp_apply, mul_comm]
  simp only [he]

/-- Multiplication on the left transports the column lattice. -/
theorem seriesLattice_mul_left (A C : Mat (LaurentSeries R) r) :
    seriesLattice (A * C) =
      (seriesLattice C).map (A.mulVecLin.restrictScalars (PowerSeries R)) := by
  ext x
  simp only [mem_seriesLattice, ← Matrix.mulVec_mulVec, Submodule.mem_map,
    LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨_, ⟨v, rfl⟩, hv⟩
  · rintro ⟨_, ⟨v, rfl⟩, hv⟩
    exact ⟨v, hv⟩

/-- Integral basis changes preserve the column lattice. -/
theorem seriesLattice_mul_right (C : Mat (LaurentSeries R) r)
    (B : GL (Fin r) (PowerSeries R)) :
    seriesLattice (C * B.val.map ι₀) = seriesLattice C := by
  ext x
  simp only [mem_seriesLattice, ← Matrix.mulVec_mulVec]
  have he (v : Fin r → PowerSeries R) :
      B.val.map ι₀ *ᵥ (ι₀ ∘ v) = ι₀ ∘ (B.val *ᵥ v) :=
    (funext (RingHom.map_mulVec ι₀ B.val v)).symm
  simp only [he]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨_, hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨B.inv *ᵥ v, ?_⟩
    rwa [Matrix.mulVec_mulVec, B.val_inv, Matrix.one_mulVec]

/-- The Laurent monomials multiply by adding exponents. -/
theorem monomial_add (a b : ℤ) :
    (HahnSeries.single a 1 : LaurentSeries R) * HahnSeries.single b 1 =
      HahnSeries.single (a + b) 1 := by
  rw [HahnSeries.single_mul_single, one_mul]

/-- Diagonal matrix with the specified Laurent monomials. -/
@[expose] def monomialDiagonal (a : Fin r → ℤ) : Mat (LaurentSeries R) r :=
  Matrix.diagonal (fun i => HahnSeries.single (a i) 1)

/-- Multiplication adds the exponents of a monomial diagonal. -/
theorem monomialDiagonal_mul (a b : Fin r → ℤ) :
    monomialDiagonal a * monomialDiagonal b = (monomialDiagonal (a + b) :
      Mat (LaurentSeries R) r) := by
  rw [monomialDiagonal, monomialDiagonal, Matrix.diagonal_mul_diagonal]
  simp only [monomialDiagonal, Pi.add_apply, monomial_add]

/-- The zero exponent vector gives the identity matrix. -/
theorem monomialDiagonal_zero :
    monomialDiagonal (0 : Fin r → ℤ) = (1 : Mat (LaurentSeries R) r) := by
  simp only [monomialDiagonal, Pi.zero_apply, HahnSeries.single_zero_one,
    Matrix.diagonal_one]

/-- Membership in a diagonal lattice is coordinatewise divisibility. -/
theorem seriesLattice_diagonal_mem (a : Fin r → ℤ) (x : Fin r → LaurentSeries R) :
    x ∈ seriesLattice (monomialDiagonal a) ↔
      ∀ i, ∃ v : PowerSeries R, HahnSeries.single (a i) 1 * ι₀ v = x i := by
  simp only [mem_seriesLattice, monomialDiagonal]
  constructor
  · rintro ⟨v, hv⟩ i
    exact ⟨v i, (Matrix.mulVec_diagonal _ _ i).symm.trans (congrFun hv i)⟩
  · intro h
    choose v hv using h
    exact ⟨v, funext fun i => (Matrix.mulVec_diagonal _ _ i).trans (hv i)⟩

private theorem exists_powerSeries_iff (x : LaurentSeries R) :
    (∃ v : PowerSeries R, ι₀ v = x) ↔ ∀ k < 0, x.coeff k = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ k hk
    exact (PowerSeries.coeff_coe v k).trans (ite_eq_left hk)
  · intro h
    refine ⟨PowerSeries.mk (fun n => x.coeff n), HahnSeries.ext (funext fun k => ?_)⟩
    rw [LaurentSeries.coe_algebraMap, ← show ((↑) : PowerSeries R → LaurentSeries R) =
      HahnSeries.ofPowerSeries ℤ R from rfl, PowerSeries.coeff_coe]
    split_ifs with hk
    · exact (h k hk).symm
    · rw [PowerSeries.coeff_mk, ← Int.eq_natAbs_of_nonneg (le_of_not_gt hk)]

/-- Integrality after a shift is divisibility by a power of the parameter. -/
theorem shifted_powerSeries_iff_dvd (a : ℤ) (p : PowerSeries R) :
    (∃ v : PowerSeries R, ι₀ v = HahnSeries.single (-a) 1 * ι₀ p) ↔
      PowerSeries.X ^ a.toNat ∣ p := by
  rw [exists_powerSeries_iff, PowerSeries.X_pow_dvd_iff]
  simp only [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
  constructor
  · intro h n hn
    have hn' : (n : ℤ) < a := by omega
    specialize h ((n : ℤ) - a) (by omega)
    rw [sub_add_cancel] at h
    exact (LaurentSeries.coeff_coe_powerSeries p n).symm.trans h
  · intro h k hk
    by_cases hka : k + a < 0
    · exact (PowerSeries.coeff_coe p _).trans (ite_eq_left hka)
    · exact (PowerSeries.coeff_coe p _).trans ((ite_eq_right hka).trans (h _ (by omega)))

/-- The lower coefficient bounds characterize a diagonal lattice. -/
theorem seriesLattice_diagonal_coeff (a : Fin r → ℤ) (x : Fin r → LaurentSeries R) :
    x ∈ seriesLattice (monomialDiagonal a) ↔ ∀ i k, k < a i → (x i).coeff k = 0 := by
  rw [seriesLattice_diagonal_mem]
  constructor
  · rintro h i k hk
    obtain ⟨v, hv⟩ := h i
    rw [← hv, HahnSeries.coeff_single_mul, one_mul]
    exact (PowerSeries.coeff_coe v _).trans (ite_eq_left (by omega))
  · intro h i
    have he (k : ℤ) (hk : k < 0) :
        (HahnSeries.single (-a i) 1 * x i).coeff k = 0 := by
      rw [HahnSeries.coeff_single_mul, one_mul]
      exact h i _ (by omega)
    obtain ⟨v, hv⟩ := (exists_powerSeries_iff _).2 he
    refine ⟨v, ?_⟩
    rw [hv, ← mul_assoc, monomial_add, add_neg_cancel, HahnSeries.single_zero_one, one_mul]

/-- A lattice shift multiplies the columns by a scalar monomial. -/
theorem shiftLattice_seriesLattice (d : ℤ) (C : Mat (LaurentSeries R) r) :
    shiftLattice d (seriesLattice C) =
      seriesLattice (monomialDiagonal (fun _ => d) * C) := by
  let f := (monomialDiagonal (R := R) (fun _ : Fin r => d)).mulVecLin.restrictScalars
    (PowerSeries R)
  have he : (fun x : Fin r → LaurentSeries R => (HahnSeries.single d 1 : LaurentSeries R) • x)
      = f := by
    funext x i
    exact (Matrix.mulVec_diagonal (fun _ => (HahnSeries.single d 1 : LaurentSeries R)) x i).symm
  rw [shiftLattice, he, ← Submodule.map_span, Submodule.span_eq, seriesLattice_mul_left]

/-- A scalar monomial commutes with every matrix. -/
theorem monomialDiagonal_const_commute (d : ℤ) (C : Mat (LaurentSeries R) r) :
    monomialDiagonal (fun _ => d) * C = C * monomialDiagonal (fun _ => d) := by
  ext i j
  simp only [monomialDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

/-- Restriction of scalars from power series to coefficients. -/
theorem strataLaurentScalarTower : IsScalarTower R (PowerSeries R) (LaurentSeries R) := by
  constructor
  intro a p x
  change ((a • p : PowerSeries R) : LaurentSeries R) * x =
    a • ((p : LaurentSeries R) * x)
  simp only [PowerSeries.coe_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]

attribute [local instance] strataLaurentScalarTower

/-- The finite coefficient intervals compute a diagonal image modulo another. -/
def latticeImage_diagonal_equiv (a b : Fin r → ℤ) :
    latticeImage (R := R) (seriesLattice (monomialDiagonal a)) (seriesLattice (monomialDiagonal b))
      ≃ₗ[R] ((i : Fin r) → Fin ((b i - a i).toNat) → R) := by
  let U := Submodule.span R (seriesLattice (R := R) (monomialDiagonal a) : Set (Fin r → LaurentSeries R))
  let V := Submodule.span R (seriesLattice (R := R) (monomialDiagonal b) : Set (Fin r → LaurentSeries R))
  have hcoeff (c : Fin r → ℤ) (x : Fin r → LaurentSeries R) :
      x ∈ Submodule.span R (seriesLattice (R := R) (monomialDiagonal c) : Set (Fin r → LaurentSeries R)) ↔
        ∀ i k, k < c i → (x i).coeff k = 0 := by
    rw [Submodule.span_coe_eq_restrictScalars]
    exact seriesLattice_diagonal_coeff c x
  let truncation : (Fin r → LaurentSeries R) →ₗ[R] ((i : Fin r) → Fin ((b i - a i).toNat) → R) :=
    LinearMap.pi fun i => LinearMap.pi fun k =>
      (HahnSeries.coeff.linearMap (a i + (k.val : ℤ))).comp (LinearMap.proj i)
  have hV : V ≤ LinearMap.ker truncation := by
    intro x hx
    refine LinearMap.mem_ker.2 (funext fun i => funext fun k => ?_)
    exact (hcoeff b x).1 hx i _ (by have := k.isLt; omega)
  let q := V.liftQ truncation hV
  refine LinearEquiv.ofBijective (q.comp (U.map V.mkQ).subtype) ⟨?_, ?_⟩
  · apply (LinearMap.ker_eq_bot).1
    rw [Submodule.eq_bot_iff]
    rintro ⟨y, hy⟩ hy0
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    apply Subtype.ext
    refine (Submodule.Quotient.mk_eq_zero V).2 ((hcoeff b x).2 ?_)
    intro i k hk
    by_cases hka : k < a i
    · exact (hcoeff a x).1 hx i k hka
    · let j : Fin ((b i - a i).toNat) := ⟨(k - a i).toNat, by omega⟩
      have hj : a i + (j.val : ℤ) = k := by dsimp [j]; omega
      have hz : (x i).coeff (a i + (j.val : ℤ)) = 0 :=
        congrFun (congrFun (LinearMap.mem_ker.1 hy0) i) j
      exact hj ▸ hz
  · intro y
    let x (i : Fin r) : LaurentSeries R :=
      ∑ k : Fin ((b i - a i).toNat), HahnSeries.single (a i + (k.val : ℤ)) (y i k)
    have hx : x ∈ U := (hcoeff a x).2 fun i k hk => by
      dsimp only [x]
      rw [HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero fun j _ => HahnSeries.coeff_single_of_ne (by omega)
    refine ⟨⟨V.mkQ x, Submodule.mem_map.2 ⟨x, hx, rfl⟩⟩, funext fun i => funext fun k => ?_⟩
    change (x i).coeff (a i + (k.val : ℤ)) = y i k
    dsimp only [x]
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single k, HahnSeries.coeff_single_same]
    · intro j _ hj
      exact HahnSeries.coeff_single_of_ne fun h => hj (Fin.ext (by omega))
    · exact fun h => (h (Finset.mem_univ k)).elim

/-- A simultaneous change of coordinates identifies the two quotient images. -/
def latticeImage_equiv_map
    (e : (Fin r → LaurentSeries R) ≃ₗ[PowerSeries R] (Fin r → LaurentSeries R))
    (U V : Lat R r) :
    latticeImage U V ≃ₗ[R] latticeImage (U.map e.toLinearMap) (V.map e.toLinearMap) := by
  let e₀ := e.restrictScalars R
  let U₀ := Submodule.span R (U : Set (Fin r → LaurentSeries R))
  let V₀ := Submodule.span R (V : Set (Fin r → LaurentSeries R))
  let W := Submodule.span R (V.map e.toLinearMap : Set (Fin r → LaurentSeries R))
  have hmap (P : Lat R r) : (Submodule.span R (P : Set (Fin r → LaurentSeries R))).map e₀.toLinearMap =
      Submodule.span R (P.map e.toLinearMap : Set (Fin r → LaurentSeries R)) := by
    rw [Submodule.map_span]
    rfl
  have hV : V₀.map e₀.toLinearMap = W := hmap V
  let q := Submodule.Quotient.equiv V₀ W e₀ hV
  refine (q.submoduleMap (U₀.map V₀.mkQ)).trans (LinearEquiv.ofEq _ _ ?_)
  have hq : q.toLinearMap.comp V₀.mkQ = W.mkQ.comp e₀.toLinearMap :=
    Submodule.mapQ_mkQ _ _ _ (h := Submodule.map_le_iff_le_comap.mp hV.le)
  change (U₀.map V₀.mkQ).map q.toLinearMap =
    (Submodule.span R ((U.map e.toLinearMap : Lat R r) : Set (Fin r → LaurentSeries R))).map W.mkQ
  rw [← Submodule.map_comp, hq, Submodule.map_comp, hmap]

end ColumnLattices
/-- Shifting the standard lattice gives the constant-exponent diagonal lattice. -/
theorem shiftLattice_standard (d : ℤ) :
    shiftLattice d (seriesLattice (R := R) (1 : Mat (LaurentSeries R) r)) =
      seriesLattice (monomialDiagonal (fun _ => d)) := by
  rw [shiftLattice_seriesLattice, mul_one]

/-- Positive loops fix every translate of the standard lattice. -/
theorem seriesLattice_diagonal_standard_map (A : GL (Fin r) (PowerSeries R)) (d : ℤ) :
    let M := A.val.map (algebraMap _ (LaurentSeries R))
    (seriesLattice (monomialDiagonal (fun _ => d))).map
      (M.mulVecLin.restrictScalars (PowerSeries R)) = seriesLattice (monomialDiagonal (fun _ => d)) := by
  dsimp only
  rw [← seriesLattice_mul_left, ← monomialDiagonal_const_commute]
  exact seriesLattice_mul_right _ A

/-- A nonnegative shift sends each lattice into itself. -/
theorem shiftLattice_nat_le (b : ℕ) (U : Lat R r) : shiftLattice b U ≤ U := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  have he : (HahnSeries.single (b : ℤ) 1 : LaurentSeries R) =
      algebraMap (PowerSeries R) (LaurentSeries R) (PowerSeries.X ^ b) := by
    rw [map_pow, LaurentSeries.coe_algebraMap, ← show ((↑) : PowerSeries R → LaurentSeries R) =
      HahnSeries.ofPowerSeries ℤ R from rfl, PowerSeries.coe_X, RatFunc.single_one_eq_pow]
  exact he.symm ▸ (U.smul_mem (PowerSeries.X ^ b) hx)

section FrameJets

/-- Truncate the entries of an invertible integral matrix modulo z^m. -/
def frameJet (m : ℕ) :=
  Matrix.GeneralLinearGroup.map (n := Fin r)
    (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}))

/-- The same jet means entrywise congruence. -/
theorem frameJet_eq_iff (m : ℕ) (A B : GL (Fin r) (PowerSeries R)) :
    frameJet m A = frameJet m B ↔
      ∀ i j, PowerSeries.X ^ m ∣ A.val i j - B.val i j := by
  rw [← Units.val_inj]
  constructor
  · intro e i j
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrArg (fun M => M i j) e))
  · intro e
    exact Matrix.ext fun i j => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (e i j))

/-- Equal jets have exactly the same coefficients through order m−1. -/
theorem frameJet_coeff_iff (m : ℕ) (A B : GL (Fin r) (PowerSeries R)) :
    frameJet m A = frameJet m B ↔
      ∀ i j k, k < m → PowerSeries.coeff k (A.val i j) = PowerSeries.coeff k (B.val i j) := by
  simp only [frameJet_eq_iff, PowerSeries.X_pow_dvd_iff, map_sub, sub_eq_zero]

end FrameJets

end Lattices

end SmithAux

end Masullo.PartIV.Shtukas
