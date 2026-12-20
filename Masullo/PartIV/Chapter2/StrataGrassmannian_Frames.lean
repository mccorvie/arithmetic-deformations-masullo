module

public import Masullo.PartIV.Chapter2.StrataGrassmannian_Lattices
public import Masullo.PartIV.Chapter2.StrataGrassmannian_Columns
public import Mathlib.RingTheory.MvPolynomial.Basic
import Masullo.PartIV.Chapter2.StrataGrassmannian_Frames_Imports

/-! Complete IV.2.4.1, pp. 418–419. Finite projectivity, generating columns and the determinant test. -/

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

section TruncatedRank

attribute [local instance] strataLaurentScalarTower

-- Split the short exact sequence associated with a chain of three lattices.
private theorem latticeImage_split (H T V : Lat R r) (hT : T ≤ H) (hV : V ≤ T)
    [Module.Projective R (latticeImage H T)] :
    Nonempty (latticeImage H V ≃ₗ[R] (latticeImage T V × latticeImage H T)) := by
  let VH := Submodule.span R (H : Set (Fin r → LaurentSeries R))
  let VT := Submodule.span R (T : Set (Fin r → LaurentSeries R))
  let VV := Submodule.span R (V : Set (Fin r → LaurentSeries R))
  let W := latticeImage H V
  let I := latticeImage T V
  let J := latticeImage H T
  have hi : I ≤ W := Submodule.map_mono (Submodule.span_mono hT)
  have hv : VV ≤ VT := Submodule.span_mono hV
  let q := Submodule.factor hv
  have hmap : W.map q = J := by
    change (VH.map VV.mkQ).map q = VH.map VT.mkQ
    rw [← Submodule.map_comp, Submodule.factor_comp_mk]
  let p : W →ₗ[R] J := (q.comp W.subtype).codRestrict J fun x => hmap ▸
    Submodule.mem_map_of_mem x.property
  have hp : Function.Surjective p := by
    intro y
    have hy : y.val ∈ W.map q := by rw [hmap]; exact y.property
    obtain ⟨x, hx, he⟩ := Submodule.mem_map.1 hy
    exact ⟨⟨x,hx⟩, Subtype.ext he⟩
  let f := Submodule.inclusion hi
  have hex : Function.Exact f p := by
    rw [LinearMap.exact_iff]
    ext ⟨x,hx⟩
    obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.1 hx
    constructor
    · intro h
      have hq : VT.mkQ a = 0 := by
        have he := congrArg Subtype.val (LinearMap.mem_ker.1 h)
        exact (Submodule.factor_mk hv a).symm.trans he
      have haT : a ∈ VT := (Submodule.Quotient.mk_eq_zero _).1 hq
      exact ⟨⟨VV.mkQ a, Submodule.mem_map_of_mem haT⟩, Subtype.ext rfl⟩
    · rintro ⟨⟨y,hy⟩, he⟩
      obtain ⟨b,hb,rfl⟩ := Submodule.mem_map.1 hy
      have hba : VV.mkQ b = VV.mkQ a := congrArg Subtype.val he
      have hdiff : b - a ∈ VV := (Submodule.Quotient.eq VV).1 hba
      have haT : a ∈ VT := sub_sub_cancel b a ▸ Submodule.sub_mem VT hb (hv hdiff)
      apply LinearMap.mem_ker.2
      apply Subtype.ext
      exact (Submodule.factor_mk hv a).trans ((Submodule.Quotient.mk_eq_zero _).2 haT)
  obtain ⟨e, _, _⟩ := hex.exists_linearEquiv_prod_of_projective (Submodule.inclusion_injective hi) hp
  exact ⟨e⟩

private def shift_equiv (m : ℕ) :
    (Fin r → LaurentSeries R) ≃ₗ[PowerSeries R] (Fin r → LaurentSeries R) where
  toFun x := (HahnSeries.single (m : ℤ) 1 : LaurentSeries R) • x
  invFun x := (HahnSeries.single (-(m : ℤ)) 1 : LaurentSeries R) • x
  left_inv x := by dsimp only; rw [smul_smul, monomial_add, neg_add_cancel, HahnSeries.single_zero_one, one_smul]
  right_inv x := by dsimp only; rw [smul_smul, monomial_add, add_neg_cancel, HahnSeries.single_zero_one, one_smul]
  map_add' x y := smul_add _ x y
  map_smul' a x := smul_comm _ a x

private theorem shift_equiv_map (m : ℕ) (U : Lat R r) :
    shiftLattice m U = U.map (shift_equiv m).toLinearMap := by
  have he : (fun x : Fin r → LaurentSeries R => (HahnSeries.single (m : ℤ) 1 : LaurentSeries R) • x) =
      ⇑(shift_equiv m).toLinearMap := by rfl
  rw [shiftLattice, he, ← Submodule.map_span, Submodule.span_eq]

private def upper_shift_quotient (N m : ℕ) :
    latticeImage (R := R) (r := r) (shiftLattice (-(N : ℤ)) (seriesLattice 1))
      (shiftLattice m (shiftLattice (-(N : ℤ)) (seriesLattice 1))) ≃ₗ[R]
      (Fin r → Fin m → R) := by
  rw [shiftLattice_standard, shiftLattice_seriesLattice, monomialDiagonal_mul]
  let a : Fin r → ℤ := fun _ => -(N : ℤ)
  let b : Fin r → ℤ := (fun _ => (m : ℤ)) + a
  have he (i : Fin r) : (b i - a i).toNat = m := by
    simp only [a,b,Pi.add_apply, add_sub_cancel_right, Int.toNat_natCast]
  exact (latticeImage_diagonal_equiv a b).trans
    (LinearEquiv.piCongrRight fun i => LinearEquiv.funCongrLeft R R (finCongr (he i)).symm)

/-- Each truncated quotient of a bounded lattice is projective of the expected rank. -/
private theorem truncated_smith_rank (N m : ℕ) (U : Lat R r)
    (hU : latticeBound N (seriesLattice 1) U) :
    let Q := latticeImage U (shiftLattice m U)
    Module.Finite R Q ∧ Module.Projective R Q ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) Q p = m*r := by
  let H := shiftLattice (-(N : ℤ)) (seriesLattice (R := R) (1 : Mat (LaurentSeries R) r))
  let D := latticeImage H U
  let B := latticeImage H (shiftLattice m H)
  let A := latticeImage (shiftLattice m H) (shiftLattice m U)
  let C := latticeImage H (shiftLattice m U)
  let Q := latticeImage U (shiftLattice m U)
  have hhu : U ≤ H := hU.2.1
  have hfin : Module.Finite R D := hU.2.2.2.2.1
  have hproj : Module.Projective R D := hU.2.2.2.2.2
  let a : D ≃ₗ[R] A := by
    change latticeImage H U ≃ₗ[R] latticeImage (shiftLattice m H) (shiftLattice m U)
    rw [show shiftLattice m H = H.map (shift_equiv m).toLinearMap from
      shift_equiv_map m H, shift_equiv_map m U]
    exact latticeImage_equiv_map (shift_equiv m) H U
  have : Module.Finite R A := Module.Finite.equiv a
  have : Module.Projective R A := Module.Projective.of_equiv' a
  let b : B ≃ₗ[R] (Fin r → Fin m → R) := upper_shift_quotient N m
  have : Module.Finite R B := Module.Finite.equiv b.symm
  have : Module.Projective R B := Module.Projective.of_equiv' b.symm
  have hshift : shiftLattice m U ≤ shiftLattice m H := by
    rw [shift_equiv_map, shift_equiv_map]
    exact Submodule.map_mono hhu
  obtain ⟨e⟩ := latticeImage_split H (shiftLattice m H) (shiftLattice m U)
    (shiftLattice_nat_le m H) hshift
  have : Module.Finite R C := Module.Finite.equiv e.symm
  have : Module.Projective R C := Module.Projective.of_equiv' e.symm
  obtain ⟨e'⟩ := latticeImage_split H U (shiftLattice m U) hhu
    (shiftLattice_nat_le m U)
  have : Module.Finite R (Q × D) := Module.Finite.equiv e'
  have : Module.Projective R (Q × D) := Module.Projective.of_equiv' e'
  have hQ : Module.Finite R Q := Module.Finite.of_surjective (LinearMap.fst R Q D)
    Prod.fst_surjective
  have hQ' : Module.Projective R Q := Module.Projective.of_split (LinearMap.inl R Q D)
    (LinearMap.fst R Q D) (LinearMap.fst_comp_inl ..)
  refine ⟨hQ, hQ', fun p => ?_⟩
  have h₁ := congrFun (Module.rankAtStalk_eq_of_equiv e) p
  have h₂ := congrFun (Module.rankAtStalk_eq_of_equiv e') p
  have h₃ := congrFun (Module.rankAtStalk_eq_of_equiv a) p
  have h₄ := congrFun (Module.rankAtStalk_eq_of_equiv b) p
  rw [Module.rankAtStalk_prod, Pi.add_apply] at h₁ h₂
  have : Nontrivial R := p.nontrivial
  have hbRank : Module.rankAtStalk (R := R) (Fin r → Fin m → R) p = m*r := by
    rw [Module.rankAtStalk_eq_finrank_of_free]
    change Module.finrank R (Fin r → Fin m → R) = m*r
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    exact Nat.mul_comm r m
  rw [hbRank] at h₄
  change Module.rankAtStalk C p = Module.rankAtStalk A p + Module.rankAtStalk B p at h₁
  change Module.rankAtStalk C p = Module.rankAtStalk Q p + Module.rankAtStalk D p at h₂
  change Module.rankAtStalk Q p = m*r
  omega

end TruncatedRank
end Lattices

section FrameQuotient

variable {R : Type u} [CommRing R] {r : ℕ}

local notation "Mat" T => Matrix (Fin r) (Fin r) T
local notation "ι₀" => algebraMap (PowerSeries R) (LaurentSeries R)

private theorem mem_shift_seriesLattice (m : ℕ) (C : Mat (LaurentSeries R))
    (x : Fin r → LaurentSeries R) :
    x ∈ shiftLattice (m : ℤ) (seriesLattice C) ↔
      ∃ v : Fin r → PowerSeries R, C *ᵥ (ι₀ ∘ fun i => PowerSeries.X ^ m * v i) = x := by
  let z : LaurentSeries R := HahnSeries.single (m : ℤ) 1
  let f : Module.End (PowerSeries R) (Fin r → LaurentSeries R) :=
    { toFun := (z • ·)
      map_add' := smul_add z
      map_smul' := fun a y => smul_comm z a y }
  have hz : z = ι₀ (PowerSeries.X ^ m) := by
    change HahnSeries.single (m : ℤ) 1 = ι₀ (PowerSeries.X ^ m)
    rw [map_pow, LaurentSeries.coe_algebraMap, ← show ((↑) : PowerSeries R → LaurentSeries R) =
      HahnSeries.ofPowerSeries ℤ R from rfl, PowerSeries.coe_X, RatFunc.single_one_eq_pow]
  have hf (y : Fin r → LaurentSeries R) : f y = z • y := rfl
  have hshift : shiftLattice (m : ℤ) (seriesLattice C) = (seriesLattice C).map f := by
    rw [shiftLattice, ← show ⇑f = _ from funext hf, ← Submodule.map_span, Submodule.span_eq]
  rw [hshift, Submodule.mem_map]
  simp only [mem_seriesLattice, hf]
  have h (v : Fin r → PowerSeries R) :
      z • (C *ᵥ (ι₀ ∘ v)) = C *ᵥ (ι₀ ∘ fun i => PowerSeries.X ^ m * v i) := by
    rw [← Matrix.mulVec_smul]
    congr 1
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hz, Function.comp_apply, Function.comp_apply, map_mul]
  constructor
  · rintro ⟨y, ⟨v, rfl⟩, hy⟩
    exact ⟨v, (h v).symm.trans hy⟩
  · rintro ⟨v, hv⟩
    exact ⟨_, ⟨v, rfl⟩, (h v).trans hv⟩

/-- A positive-order frame prescribes each column modulo the shifted lattice. -/
private theorem frameLifts_column_congr (m : ℕ) (C : Mat (LaurentSeries R))
    (D : Mat (LaurentSeries R)) :
    D ∈ frameLifts (m+1) C ↔
      ∀ j, (fun i => D i j - C i j) ∈ shiftLattice ((m+1 : ℕ) : ℤ) (seriesLattice C) := by
  constructor
  · rintro ⟨A, hA, rfl⟩ j
    rw [mem_shift_seriesLattice]
    choose q hq using fun i => hA i j
    refine ⟨q, ?_⟩
    have hcol : (fun i => ι₀ (PowerSeries.X ^ (m+1) * q i)) =
        fun i => (A.val.map ι₀ - (1 : Mat (LaurentSeries R))) i j := by
      funext i
      rw [← hq i, map_sub, Matrix.sub_apply, Matrix.map_apply]
      exact congrArg (ι₀ (A.val i j) - ·) (congrArg (fun M : Mat (LaurentSeries R) => M i j)
        ((RingHom.mapMatrix ι₀).map_one))
    change C *ᵥ (fun i => ι₀ (PowerSeries.X ^ (m+1) * q i)) = _
    rw [hcol]
    have hmul : C *ᵥ (fun i => (A.val.map ι₀ - (1 : Mat (LaurentSeries R))) i j) =
        fun i => (C * (A.val.map ι₀ - 1)) i j := rfl
    rw [hmul, mul_sub, mul_one]
    rfl
  · intro h
    choose q hq using fun j => (mem_shift_seriesLattice _ _ _).1 (h j)
    let P : Mat (PowerSeries R) := fun i j => PowerSeries.X ^ (m+1) * q j i
    let A : Mat (PowerSeries R) := 1 + P
    have hP : P.map PowerSeries.constantCoeff = 0 := by
      apply Matrix.ext
      intro i j
      change PowerSeries.constantCoeff (PowerSeries.X ^ (m+1) * q j i) = (0 : R)
      rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero m), zero_mul]
    have hA : IsUnit A.det := by
      apply PowerSeries.isUnit_iff_constantCoeff.2
      have hd : PowerSeries.constantCoeff A.det = (A.map PowerSeries.constantCoeff).det :=
        PowerSeries.constantCoeff.map_det A
      rw [hd, show A.map PowerSeries.constantCoeff =
          (1 : Mat R) by
        change (1 + P).map PowerSeries.constantCoeff = _
        rw [show (1 + P).map PowerSeries.constantCoeff =
          (1 : Mat (PowerSeries R)).map PowerSeries.constantCoeff + P.map PowerSeries.constantCoeff from
            (RingHom.mapMatrix PowerSeries.constantCoeff).map_add 1 P,
          show (1 : Mat (PowerSeries R)).map PowerSeries.constantCoeff = (1 : Mat R) from
            (RingHom.mapMatrix PowerSeries.constantCoeff).map_one, hP, add_zero],
        Matrix.det_one]
      exact isUnit_one
    refine ⟨Matrix.GeneralLinearGroup.mk'' A hA, ?_, ?_⟩
    · intro i j
      change PowerSeries.X ^ (m+1) ∣ A i j - (1 : Mat (PowerSeries R)) i j
      rw [show A i j - (1 : Mat (PowerSeries R)) i j = P i j by
        dsimp only [A, Matrix.add_apply]
        abel]
      exact ⟨q j i, rfl⟩
    · change D = C * A.map ι₀
      have hmap : A.map ι₀ = 1 + P.map ι₀ := by
        change (1 + P).map ι₀ = _
        rw [show (1 + P).map ι₀ = (1 : Mat (PowerSeries R)).map ι₀ + P.map ι₀ from
          (RingHom.mapMatrix ι₀).map_add 1 P,
          show (1 : Mat (PowerSeries R)).map ι₀ = (1 : Mat (LaurentSeries R)) from
            (RingHom.mapMatrix ι₀).map_one]
      rw [hmap, mul_add, mul_one]
      ext i j
      have hh : (C * P.map ι₀) i j = D i j - C i j := congrFun (hq j) i
      rw [Matrix.add_apply, hh]
      rw [add_comm, sub_add_cancel]

end FrameQuotient

section LiftFrame

variable {R : Type*} [CommRing R] {r : ℕ}

local notation "Lat" => Submodule (PowerSeries R) (Fin r → LaurentSeries R)
local notation "Mat" => Matrix (Fin r) (Fin r) (LaurentSeries R)
local notation "ι₀" => algebraMap (PowerSeries R) (LaurentSeries R)

private theorem matrix_unit_of_lattice_bound (N : ℕ) (C : Mat)
    (h : shiftLattice N (seriesLattice 1) ≤ seriesLattice C) : IsUnit C := by
  let z : LaurentSeries R := HahnSeries.single (N : ℤ) 1
  let z' : LaurentSeries R := HahnSeries.single (-(N : ℤ)) 1
  have hcol (j : Fin r) : z • (fun i => (1 : Mat) i j) ∈ seriesLattice C := by
    apply h
    exact Submodule.subset_span ⟨_, Submodule.subset_span (Set.mem_range_self j), rfl⟩
  choose v hv using fun j => (mem_seriesLattice C _).1 (hcol j)
  let B : Mat := fun i j => ι₀ (v j i)
  have hCB : C * B = Matrix.diagonal (fun _ => z) := by
    have h' : C * B = z • (1 : Mat) :=
      Matrix.ext fun i j => congrFun (hv j) i
    rw [h', ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    exact congrArg Matrix.diagonal (funext fun _ : Fin r => mul_one z)
  have hz : z * z' = 1 := by
    dsimp only [z, z']
    rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul, HahnSeries.single_zero_one]
  apply isUnit_iff_exists_inv.mpr
  refine ⟨B * Matrix.diagonal (fun _ => z'), ?_⟩
  rw [← mul_assoc, hCB, Matrix.diagonal_mul_diagonal]
  simp only [hz, Matrix.diagonal_one]

private theorem finite_smith_lattice (N : ℕ) (U : Lat)
    (h : latticeBound N (seriesLattice 1) U) : Module.Finite (PowerSeries R) U := by
  let L := shiftLattice (N : ℤ) (seriesLattice (1 : Mat))
  let W := Submodule.span R (L : Set (Fin r → LaurentSeries R))
  let K := L.submoduleOf U
  have : IsScalarTower R (PowerSeries R) (LaurentSeries R) := strataLaurentScalarTower
  have hL : L.FG := by
    let z : LaurentSeries R := HahnSeries.single (N : ℤ) 1
    let f : Module.End (PowerSeries R) (Fin r → LaurentSeries R) :=
      { toFun := (z • ·)
        map_add' := smul_add z
        map_smul' := fun a x => smul_comm z a x }
    have hmap : (fun x : Fin r → LaurentSeries R =>
        (HahnSeries.single (N : ℤ) 1 : LaurentSeries R) • x) = ⇑f := by rfl
    have he : L = (seriesLattice (1 : Mat)).map f := by
      rw [show L = shiftLattice (N : ℤ) (seriesLattice 1) by rfl, shiftLattice, hmap,
        ← Submodule.map_span, Submodule.span_eq]
    rw [he, seriesLattice]
    exact (Submodule.fg_span (Set.finite_range _)).map _
  have : Module.Finite (PowerSeries R) L := Module.Finite.iff_fg.mpr hL
  have : Module.Finite (PowerSeries R) K :=
    Module.Finite.equiv (Submodule.submoduleOfEquivOfLe h.1).symm
  let q := W.mkQ.comp (U.subtype.restrictScalars R)
  have hk : q.ker = K.restrictScalars R := by
    ext b
    simp only [q, W, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Submodule.subtype_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.span_coe_eq_restrictScalars]
    rfl
  have hr : q.range = latticeImage U L := by
    simp only [q, latticeImage, LinearMap.range_comp, LinearMap.range_restrictScalars,
      Submodule.range_subtype, Submodule.span_coe_eq_restrictScalars]
    rfl
  let e : (U ⧸ K) ≃ₗ[R] latticeImage U L :=
    (LinearEquiv.refl R _ : (U ⧸ K) ≃ₗ[R] (U ⧸ K.restrictScalars R)).trans
      ((Submodule.quotEquivOfEq _ _ hk.symm).trans
        (q.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr)))
  have := h.2.2.1
  have : Module.Finite R (U ⧸ K) := Module.Finite.equiv e.symm
  have : Module.Finite (PowerSeries R) (U ⧸ K) :=
    Module.Finite.of_restrictScalars_finite R _ _
  exact Module.Finite.of_submodule_quotient K

/-- A tuple generating modulo the shift lifts to a Laurent basis of the lattice. -/
private theorem lift_smith_frame (μ : Fin r → ℤ) (N m : ℕ)
    (hm : 0 < m) (U : Lat)
    (hU : smithStratum μ N (seriesLattice 1) U) (C : Mat)
    (hcols : seriesLattice C ≤ U)
    (hgenerate : let I := Ideal.span ({(PowerSeries.X : PowerSeries R) ^ m})
      U.map (I • U).mkQ ≤ (seriesLattice C).map (I • U).mkQ) :
    seriesLattice C = U ∧ smithFrame μ N m (frameLifts m C) := by
  have hX : (PowerSeries.X : PowerSeries R) ∈ Ring.jacobson (PowerSeries R) :=
    Ring.mem_jacobson_iff.2 fun y => PowerSeries.isUnit_iff_constantCoeff.2
      (by simp only [map_add, map_one, map_mul, PowerSeries.constantCoeff_X,
        zero_mul, zero_add, isUnit_one])
  have hI : Ideal.span {(PowerSeries.X : PowerSeries R) ^ m} ≤ Ring.jacobson (PowerSeries R) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.pow_mem_of_mem _ hX m hm))
  have := finite_smith_lattice N U hU.1
  have hfg : U.FG := Module.Finite.iff_fg.mp inferInstance
  have hCU : seriesLattice C = U :=
    hcols.antisymm (Submodule.le_of_map_mkQ_le_map_mkQ_of_le_jacobson hfg hI hgenerate)
  obtain ⟨A, hA⟩ := matrix_unit_of_lattice_bound N C (hCU.symm ▸ hU.1.1)
  have hAU := (congrArg seriesLattice hA).trans hCU
  exact ⟨hCU, A, hAU.symm ▸ hU, congrArg (frameLifts m) hA.symm⟩

end LiftFrame

section FrameQuotientModel

variable {R : Type u} [CommRing R] {r : ℕ}

local notation "Lat" => Submodule (PowerSeries R) (Fin r → LaurentSeries R)
local notation "Mat" => Matrix (Fin r) (Fin r) (LaurentSeries R)
local notation "ι₀" => algebraMap (PowerSeries R) (LaurentSeries R)

open scoped Pointwise

/-- Identify the positive shift with multiplication by the corresponding ideal. -/
private theorem shift_ideal_smul (k : ℕ) (U : Lat) :
    shiftLattice (k : ℤ) U = (Ideal.span {(PowerSeries.X : PowerSeries R) ^ k}) • U := by
  have hz : (HahnSeries.single (k : ℤ) 1 : LaurentSeries R) =
      ι₀ (PowerSeries.X ^ k) := by
    rw [map_pow, LaurentSeries.coe_algebraMap, ← show ((↑) : PowerSeries R → LaurentSeries R) =
      HahnSeries.ofPowerSeries ℤ R from rfl, PowerSeries.coe_X, RatFunc.single_one_eq_pow]
  rw [shiftLattice, Submodule.ideal_span_singleton_smul, hz]
  have he : (fun x : Fin r → LaurentSeries R => ι₀ (PowerSeries.X ^ k) • x) =
      fun x : Fin r → LaurentSeries R => (PowerSeries.X ^ k : PowerSeries R) • x := by
    funext x i
    exact (Algebra.smul_def _ _).symm
  rw [he, Set.image_smul, ← Submodule.coe_pointwise_smul, Submodule.span_eq]

end FrameQuotientModel

section FrameDeterminant

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module (PowerSeries R) M] [IsScalarTower R (PowerSeries R) M]

private theorem truncate_smul_of_annihilated (m : ℕ)
    (hz : ∀ x : M, (PowerSeries.X ^ m : PowerSeries R) • x = 0)
    (a : PowerSeries R) (x : M) :
    a • x = ∑ i : Fin m, PowerSeries.coeff i.val a •
      ((PowerSeries.X ^ i.val : PowerSeries R) • x) := by
  let t : PowerSeries R := ∑ i : Fin m, PowerSeries.C (PowerSeries.coeff i.val a) *
    PowerSeries.X ^ i.val
  have hd : (PowerSeries.X ^ m : PowerSeries R) ∣ a - t := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    simp only [map_sub, t, PowerSeries.coeff_sum_C_mul_X_pow, dite_eq_left hn, sub_self]
  have he : (a - t) • x = 0 := by
    obtain ⟨b, hb⟩ := hd
    rw [hb, mul_smul, hz]
  rw [sub_smul, sub_eq_zero] at he
  rw [he]
  simp only [t, Finset.sum_smul, mul_smul, PowerSeries.C_eq_algebraMap, algebraMap_smul]

-- The frame-generation test over R[[z]] is exactly generation by the finite
-- array of z-shifts as an R-module.
private theorem frame_span_iff (m r : ℕ)
    (hz : ∀ x : M, (PowerSeries.X ^ m : PowerSeries R) • x = 0)
    (q : Fin r → M) :
    Submodule.span (PowerSeries R) (Set.range q) = ⊤ ↔
      Submodule.span R (Set.range (fun p : Fin m × Fin r =>
        (PowerSeries.X ^ p.1.val : PowerSeries R) • q p.2)) = ⊤ := by
  let V := Submodule.span R (Set.range (fun p : Fin m × Fin r =>
    (PowerSeries.X ^ p.1.val : PowerSeries R) • q p.2))
  constructor
  · intro h
    apply top_unique
    intro x _
    have hx : x ∈ Submodule.span (PowerSeries R) (Set.range q) := h.symm ▸ Submodule.mem_top
    rw [← Fintype.range_linearCombination] at hx
    obtain ⟨a,rfl⟩ := hx
    rw [Fintype.linearCombination_apply]
    apply Submodule.sum_mem
    intro j _
    rw [truncate_smul_of_annihilated m hz]
    exact Submodule.sum_mem V fun i _ => V.smul_mem _
      (Submodule.subset_span (Set.mem_range_self (i,j)))
  · intro h
    let W := Submodule.span (PowerSeries R) (Set.range q)
    have hle : V ≤ W.restrictScalars R := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨i,j⟩,rfl⟩
      exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
    apply top_unique
    intro x _
    apply hle
    dsimp only [V]
    rw [h]
    exact Submodule.mem_top

-- For the finite projective quotient of rank mr, generation is equivalent to
-- invertibility of the coefficient linear map. No freeness assumption on M.
private theorem frame_bijective_iff [Module.Finite R M] [Module.Projective R M]
    (m r : ℕ) (hz : ∀ x : M, (PowerSeries.X ^ m : PowerSeries R) • x = 0)
    (hrank : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = m*r)
    (q : Fin r → M) :
    Submodule.span (PowerSeries R) (Set.range q) = ⊤ ↔
      Function.Bijective (Fintype.linearCombination R (fun p : Fin m × Fin r =>
        (PowerSeries.X ^ p.1.val : PowerSeries R) • q p.2)) := by
  rw [frame_span_iff m r hz,
    span_range_eq_top_iff_surjective_fintypeLinearCombination]
  refine ⟨fun h => Module.bijective_of_surjective_of_rankAtStalk_eq h (fun p hp => ?_),
    Function.Bijective.surjective⟩
  rw [hrank, Module.rankAtStalk_eq_finrank_of_free]
  have : Nontrivial R := (show PrimeSpectrum R from ⟨p, inferInstance⟩).nontrivial
  change Module.finrank R (Fin m × Fin r → R) = m*r
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end FrameDeterminant

section ActualFrameQuotient

variable {R : Type*} [CommRing R] {r : ℕ}

local notation "Lat" => Submodule (PowerSeries R) (Fin r → LaurentSeries R)
local notation "ι₀" => algebraMap (PowerSeries R) (LaurentSeries R)

open scoped Pointwise

attribute [local instance] strataLaurentScalarTower

/-- Identify the two coefficient module structures on the truncated lattice. -/
private def frame_quotient_equiv (m : ℕ) (U : Lat) :
    let L := (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) • U
    latticeImage U (shiftLattice m U) ≃ₗ[R] U.map L.mkQ := by
  dsimp only
  rw [shift_ideal_smul]
  let L := (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) • U
  let V := Submodule.span R (L : Set (Fin r → LaurentSeries R))
  let e : ((Fin r → LaurentSeries R) ⧸ V) ≃ₗ[R] (Fin r → LaurentSeries R) ⧸ L :=
    (Submodule.quotEquivOfEq V (L.restrictScalars R)
      (Submodule.span_coe_eq_restrictScalars L)).trans (Submodule.Quotient.restrictScalarsEquiv R L)
  have hc : e.toLinearMap.comp V.mkQ = L.mkQ.restrictScalars R := by
    apply LinearMap.ext
    intro x
    rfl
  have he : (latticeImage U L).map e.toLinearMap = (U.map L.mkQ).restrictScalars R := by
    rw [latticeImage, ← Submodule.map_comp, hc, Submodule.span_coe_eq_restrictScalars,
      Submodule.restrictScalars_map]
  exact e.ofSubmodules _ _ he

private theorem frame_quotient_annihilated (m : ℕ) (U : Lat) :
    let L := (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) • U
    ∀ x : U.map L.mkQ, (PowerSeries.X ^ m : PowerSeries R) • x = 0 := by
  dsimp only
  let L := (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) • U
  intro x
  obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp x.property
  apply Subtype.ext
  change (PowerSeries.X ^ m : PowerSeries R) • x.val = 0
  rw [← he, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) hy

/-- The shifted columns form a coefficient basis exactly when the columns generate. -/
private theorem actual_frame_bijective_iff (m : ℕ) (U : Lat)
    (hdata : Module.Finite R (latticeImage U (shiftLattice m U)) ∧
      Module.Projective R (latticeImage U (shiftLattice m U)) ∧
      ∀ p : PrimeSpectrum R,
        Module.rankAtStalk (R := R) (latticeImage U (shiftLattice m U)) p = m*r) :
    let L := (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) • U
    let Q := U.map L.mkQ
    ∀ q : Fin r → Q,
      Submodule.span (PowerSeries R) (Set.range (fun j => (q j).val)) = Q ↔
        Function.Bijective (Fintype.linearCombination R (fun p : Fin m × Fin r =>
          (PowerSeries.X ^ p.1.val : PowerSeries R) • q p.2)) := by
  dsimp only
  let L := (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) • U
  let Q := U.map L.mkQ
  let e := frame_quotient_equiv m U
  have hfin := hdata.1
  have hproj := hdata.2.1
  have : Module.Finite R Q := Module.Finite.equiv e
  have : Module.Projective R Q := Module.Projective.of_equiv' e
  have hr (p : PrimeSpectrum R) : Module.rankAtStalk (R := R) Q p = m*r :=
    (congrFun (Module.rankAtStalk_eq_of_equiv e) p).symm.trans (hdata.2.2 p)
  intro q
  have hspan : Submodule.span (PowerSeries R) (Set.range (fun j => (q j).val)) = Q ↔
      Submodule.span (PowerSeries R) (Set.range q) = ⊤ := by
    have he : (fun j => (q j).val) = Q.subtype ∘ q := rfl
    rw [he, Set.range_comp, ← Submodule.map_span]
    have htop : Submodule.map Q.subtype ⊤ = Q :=
      (Submodule.map_top Q.subtype).trans (Submodule.range_subtype Q)
    constructor
    · intro h
      exact Submodule.map_injective_of_injective Q.subtype_injective (h.trans htop.symm)
    · intro h
      rw [h, htop]
  rw [hspan, frame_bijective_iff m r (frame_quotient_annihilated m U) hr]

end ActualFrameQuotient

section FrameCoordinates

variable {R S : Type u} [CommRing R] [CommRing S] {r : ℕ}
attribute [local instance] strataLaurentScalarTower
open scoped Pointwise

/-- The module of columns in U modulo z^m U, inside the quotient of the Laurent space. -/
@[expose] def columns (m : ℕ) (U : Lat R r) :=
  U.map ((Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) • U).mkQ

/-- The rank computation in the actual quotient used for column representatives. -/
theorem columns_rank (N m : ℕ) (U : Lat R r) (h : latticeBound N (seriesLattice 1) U) :
    Module.Finite R (columns m U) ∧ Module.Projective R (columns m U) ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (columns m U) p = m*r := by
  obtain ⟨hf,hp,hr⟩ := truncated_smith_rank N m U h
  let e := frame_quotient_equiv m U
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv' e,
    fun p => (congrFun (Module.rankAtStalk_eq_of_equiv e) p).symm.trans (hr p)⟩

/-- The open condition on r columns of the truncated bundle. -/
@[expose] def frameTuples (m : ℕ) (U : Lat R r) :=
  {q : Fin r → columns m U //
    Function.Bijective (Fintype.linearCombination R (fun p : Fin m × Fin r =>
      (PowerSeries.X ^ p.1.val : PowerSeries R) • q p.2))}

/-- All Laurent representatives of the indicated tuple of residue classes. -/
@[expose] def representatives (m : ℕ) (U : Lat R r) (q : frameTuples m U) :
    Set (Mat (LaurentSeries R) r) :=
  {C | ∀ j, ((Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) • U).mkQ
    (fun i => C i j) = (q.val j).val}

private theorem representatives_nonempty (m : ℕ) (U : Lat R r) (q : frameTuples m U) :
    (representatives m U q).Nonempty := by
  choose v _ hv using fun j => Submodule.mem_map.mp (q.val j).property
  exact ⟨fun i j => v j i, hv⟩

private theorem basis_of_representative (μ : Fin r → ℤ) (N m : ℕ) (U : Lat R r)
    (hU : smithStratum μ N (seriesLattice 1) U) (q : frameTuples (m+1) U)
    (C : Mat (LaurentSeries R) r) (hC : C ∈ representatives (m+1) U q) :
    seriesLattice C = U ∧ smithFrame μ N (m+1) (frameLifts (m+1) C) := by
  let L := (Ideal.span {(PowerSeries.X : PowerSeries R) ^ (m+1)}) • U
  have hc : seriesLattice C ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp (q.val j).property
    have hdiff := (Submodule.Quotient.eq L).mp ((hC j).trans he.symm)
    have hle : L ≤ U := by
      rw [show L = shiftLattice (m+1 : ℕ) U from (shift_ideal_smul _ _).symm]
      exact shiftLattice_nat_le _ _
    change (fun i => C i j) ∈ U
    simpa only [sub_add_cancel] using U.add_mem (hle hdiff) hx
  refine lift_smith_frame μ N (m+1) (Nat.succ_pos m) U hU C hc ?_
  have hg := (actual_frame_bijective_iff (m+1) U
    (truncated_smith_rank N (m+1) U hU.1) q.val).mpr q.property
  change U.map L.mkQ ≤ (seriesLattice C).map L.mkQ
  rw [seriesLattice, Submodule.map_span, ← Set.range_comp']
  have he : (fun j => L.mkQ (fun i => C i j)) = fun j => (q.val j).val := funext hC
  rw [he]
  exact hg.ge

private theorem representatives_eq (m : ℕ) (U : Lat R r) (q : frameTuples (m+1) U)
    (C : Mat (LaurentSeries R) r) (hC : C ∈ representatives (m+1) U q)
    (hU : seriesLattice C = U) :
    representatives (m+1) U q = frameLifts (m+1) C := by
  ext D
  rw [frameLifts_column_congr, hU, shift_ideal_smul]
  refine forall_congr' fun j => ?_
  rw [← hC j, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  rfl

/-- Reducing a column basis gives a point of the determinant open. -/
theorem tuple_of_basis (N m : ℕ) (U : Lat R r) (hU : latticeBound N (seriesLattice 1) U)
    (C : Mat (LaurentSeries R) r) (hc : seriesLattice C = U) :
    ∃ q : frameTuples (m+1) U, representatives (m+1) U q = frameLifts (m+1) C := by
  let L := (Ideal.span {(PowerSeries.X : PowerSeries R) ^ (m+1)}) • U
  have hcol (j : Fin r) : (fun i => C i j) ∈ U :=
    hc ▸ (Submodule.subset_span (Set.mem_range_self j) : (fun i => C i j) ∈ seriesLattice C)
  let q : Fin r → columns (m+1) U :=
    fun j => ⟨_, Submodule.mem_map_of_mem (f := L.mkQ) (hcol j)⟩
  have hg : Submodule.span (PowerSeries R) (Set.range (fun j => (q j).val)) = columns (m+1) U := by
    change Submodule.span _ (Set.range (L.mkQ ∘ fun j i => C i j)) = U.map L.mkQ
    rw [Set.range_comp, ← Submodule.map_span]
    exact congrArg (Submodule.map L.mkQ) hc
  let t : frameTuples (m+1) U := ⟨q, (actual_frame_bijective_iff (m+1) U
    (truncated_smith_rank N (m+1) U hU) q).mp hg⟩
  exact ⟨t, representatives_eq m U t C (fun _ => rfl) hc⟩

/-- The determinant open over the lattice point functor parametrizes exactly the lift sets. -/
def tupleEquiv (μ : Fin r → ℤ) (N m : ℕ) :
    (Σ x : {U : Lat R r // smithStratum μ N (seriesLattice 1) U}, frameTuples (m+1) x.val) ≃
    {s : Set (Mat (LaurentSeries R) r) // smithFrame μ N (m+1) s} := by
  refine Equiv.ofBijective (fun x => ⟨representatives (m+1) x.1.val x.2, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨C,hC⟩ := representatives_nonempty _ _ x.2
    obtain ⟨he,hf⟩ := basis_of_representative μ N m _ x.1.property x.2 C hC
    rwa [representatives_eq m _ x.2 C hC he]
  · rintro ⟨x,q⟩ ⟨y,t⟩ h
    have he : representatives (m+1) x.val q = representatives (m+1) y.val t :=
      congrArg Subtype.val h
    obtain ⟨C,hC⟩ := representatives_nonempty _ _ q
    have hD := he ▸ hC
    have hxy : x = y := Subtype.ext
      ((basis_of_representative μ N m _ x.property q C hC).1.symm.trans
        (basis_of_representative μ N m _ y.property t C hD).1)
    subst y
    have hqt : q = t := Subtype.ext (funext fun j =>
      Subtype.ext ((hC j).symm.trans (hD j)))
    rw [hqt]
  · rintro ⟨s,C,hC,rfl⟩
    obtain ⟨q,hq⟩ := tuple_of_basis N m _ hC.1 C.val rfl
    exact ⟨⟨⟨_,hC⟩,q⟩, Subtype.ext hq⟩

/-- The equivalence sends a tuple to its full set of representatives. -/
theorem tupleEquiv_val (μ : Fin r → ℤ) (N m : ℕ)
    (x : Σ x : {U : Lat R r // smithStratum μ N (seriesLattice 1) U}, frameTuples (m+1) x.val) :
    (tupleEquiv μ N m x).val = representatives (m+1) x.1.val x.2 := by rfl

end FrameCoordinates

section CoefficientChange

variable {R S : Type u} [CommRing R] [CommRing S] {r : ℕ}

/-- Extension applies the coefficient map to the chosen columns. -/
private theorem extend_columns (f : R →+* S) (C : Mat (LaurentSeries R) r) :
    extendLattice f (seriesLattice C) = seriesLattice (C.map (fun a => a.map f)) := by
  let g := HahnSeries.mapRingHom (Γ := ℤ) f
  have eg : (fun a : LaurentSeries R => a.map f) = ⇑g :=
    funext fun a => (HahnSeries.mapRingHom_apply f a).symm
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,rfl⟩ := (mem_seriesLattice C v).mp hv
    rw [eg]
    refine (mem_seriesLattice _ _).mpr ⟨PowerSeries.map f ∘ w, ?_⟩
    have he : algebraMap (PowerSeries S) (LaurentSeries S) ∘ (PowerSeries.map f ∘ w) =
        g ∘ (algebraMap (PowerSeries R) (LaurentSeries R) ∘ w) :=
      funext fun i => ((HahnSeries.mapRingHom_apply f _).trans
        (HahnSeries.map_ofPowerSeries (Γ := ℤ) f (w i))).symm
    rw [he]
    funext i
    exact (RingHom.map_mulVec g C _ i).symm.trans (HahnSeries.mapRingHom_apply f _)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨_, Submodule.subset_span (Set.mem_range_self j), rfl⟩

/-- Base change of a diagonal translate is the translate by the mapped positive loop. -/
theorem extend_translate (f : R →+* S) (μ : Fin r → ℤ) (A : GL (Fin r) (PowerSeries R)) :
    extendLattice f (seriesLattice
      (A.val.map (algebraMap _ (LaurentSeries R)) * monomialDiagonal μ)) =
    seriesLattice ((Matrix.GeneralLinearGroup.map (PowerSeries.map f) A).val.map
      (algebraMap _ (LaurentSeries S)) * monomialDiagonal μ) := by
  rw [extend_columns]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, monomialDiagonal, Matrix.mul_diagonal]
  have he : (HahnSeries.single (μ j) (1 : R)).map f =
      HahnSeries.single (μ j) (1 : S) :=
    (HahnSeries.map_single f.toZeroHom).trans (congrArg _ f.map_one)
  rw [← HahnSeries.mapRingHom_apply, map_mul, HahnSeries.mapRingHom_apply, HahnSeries.mapRingHom_apply, he]
  exact congrArg (· * HahnSeries.single (μ j) 1) (HahnSeries.map_ofPowerSeries (Γ := ℤ) f (A.val i j))

end CoefficientChange

section ColumnMaps

variable {R S : Type u} [CommRing R] [CommRing S] {r : ℕ}
attribute [local instance] strataLaurentScalarTower
open scoped Pointwise

private def coeffVec (f : R →+* S) :
    (Fin r → LaurentSeries R) →ₛₗ[PowerSeries.map f] (Fin r → LaurentSeries S) where
  toFun x i := (x i).map f
  map_add' x y := funext fun i => HahnSeries.map_add f.toAddMonoidHom
  map_smul' a x := by
    funext i
    change (a • x i).map f = PowerSeries.map f a • (x i).map f
    rw [Algebra.smul_def, Algebra.smul_def, ← HahnSeries.mapRingHom_apply, map_mul,
      HahnSeries.mapRingHom_apply, HahnSeries.mapRingHom_apply]
    exact congrArg (· * (x i).map f) (HahnSeries.map_ofPowerSeries (Γ := ℤ) f a)

private theorem coeffVec_shift (m : ℕ) (f : R →+* S) (U : Lat R r) (V : Lat S r)
    (h : V = extendLattice f U) :
    (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) • U ≤
      ((Ideal.span {(PowerSeries.X : PowerSeries S) ^ m}) • V).comap (coeffVec f) := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.ideal_span_singleton_smul]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hx
  change coeffVec f ((PowerSeries.X : PowerSeries R) ^ m • y) ∈
    (PowerSeries.X : PowerSeries S) ^ m • V
  rw [LinearMap.map_smulₛₗ, map_pow, PowerSeries.map_X]
  exact ⟨_, h.symm ▸ (Submodule.subset_span ⟨y,hy,rfl⟩ : coeffVec f y ∈ extendLattice f U), rfl⟩

/-- Coefficient extension on the truncated column space, semilinear over the series map. -/
def mapColumns (m : ℕ) (f : R →+* S) {U : Lat R r} {V : Lat S r} (h : V = extendLattice f U) :
    columns m U →ₛₗ[PowerSeries.map f] columns m V :=
  let L := (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) • U
  let L' := (Ideal.span {(PowerSeries.X : PowerSeries S) ^ m}) • V
  (L.mapQ L' (coeffVec f) (coeffVec_shift m f U V h)).restrict (by
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.mem_map_of_mem (f := L'.mkQ)
      (h.symm ▸ (Submodule.subset_span ⟨x,hx,rfl⟩ : coeffVec f x ∈ extendLattice f U)))

/-- The quotient map acts on a column representative by mapping each coefficient. -/
theorem mapColumns_mk (m : ℕ) (f : R →+* S) {U : Lat R r} {V : Lat S r}
    (h : V = extendLattice f U) (q : columns m U) (v : Fin r → LaurentSeries R)
    (hv : ((Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) • U).mkQ v = q.val) :
    ((Ideal.span {(PowerSeries.X : PowerSeries S) ^ m}) • V).mkQ
      (fun i => (v i).map f) = (mapColumns m f h q).val := by
  obtain ⟨q,hq⟩ := q
  dsimp only at hv
  subst q
  rfl

private theorem series_span_mapColumns (m : ℕ) (f : R →+* S) {U : Lat R r} {V : Lat S r}
    (h : V = extendLattice f U) :
    Submodule.span (PowerSeries S) (Set.range (mapColumns m f h)) = ⊤ := by
  let L := (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) • U
  let L' := (Ideal.span {(PowerSeries.X : PowerSeries S) ^ m}) • V
  let Q := columns m V
  apply top_unique
  intro q _
  suffices hq : q.val ∈ (Submodule.span (PowerSeries S)
      (Set.range (mapColumns m f h))).map Q.subtype by
    obtain ⟨x,hx,he⟩ := hq
    exact (show x = q from Subtype.ext he) ▸ hx
  rw [Submodule.map_span]
  apply (show Q ≤ _ from ?_) q.property
  change V.map L'.mkQ ≤ _
  rw [congrArg (Submodule.map L'.mkQ) h, extendLattice, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  let x : columns m U := ⟨_, Submodule.mem_map_of_mem (f := L.mkQ) hv⟩
  exact ⟨_, Set.mem_range_self x, (mapColumns_mk m f h x v rfl).symm⟩

/-- Arbitrary coefficient extension generates the target even over the coefficient
ring alone. This uses the nilpotence of z on the quotient. -/
private theorem span_mapColumns (m : ℕ) (f : R →+* S) {U : Lat R r} {V : Lat S r}
    (h : V = extendLattice f U) :
    Submodule.span S (Set.range (mapColumns m f h)) = ⊤ := by
  let W := Submodule.span S (Set.range (mapColumns m f h))
  apply top_unique
  intro q htop
  clear htop
  have hq : q ∈ Submodule.span (PowerSeries S) (Set.range (mapColumns m f h)) := by
    rw [series_span_mapColumns]; exact Submodule.mem_top
  suffices he : ∀ a : PowerSeries S, a • q ∈ W by simpa only [one_smul] using he 1
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨x,rfl⟩ := hq
    intro a
    have he := truncate_smul_of_annihilated (M := columns m V) m
      (frame_quotient_annihilated m V) a (mapColumns m f h x)
    rw [he]
    apply Submodule.sum_mem
    intro i _
    apply W.smul_mem
    have e := (mapColumns m f h).map_smulₛₗ ((PowerSeries.X : PowerSeries R)^i.val) x
    rw [map_pow, PowerSeries.map_X] at e
    exact Submodule.subset_span ⟨_,e⟩
  | zero => intro a; rw [smul_zero]; exact W.zero_mem
  | add x y _ _ hx hy => intro a; rw [smul_add]; exact W.add_mem (hx a) (hy a)
  | smul a x _ hx => intro b; rw [← mul_smul]; exact hx _

/-- Mapping all representatives amounts to mapping the lattice and its residue classes. -/
theorem representatives_natural (μ : Fin r → ℤ) (N m : ℕ) (f : R →+* S)
    {U : Lat R r} {V : Lat S r}
    (hU : smithStratum μ N (seriesLattice 1) U) (hV : smithStratum μ N (seriesLattice 1) V)
    (q : frameTuples (m+1) U) (t : frameTuples (m+1) V) :
    (∀ C ∈ representatives (m+1) U q,
      C.map (fun a => a.map f) ∈ representatives (m+1) V t) ↔
      ∃ h : V = extendLattice f U, ∀ j, mapColumns (m+1) f h (q.val j) = t.val j := by
  constructor
  · intro hs
    obtain ⟨C,hC⟩ := representatives_nonempty _ _ q
    have hD := hs C hC
    have ha := (basis_of_representative μ N m _ hU q C hC).1
    have hb := (basis_of_representative μ N m _ hV t _ hD).1
    have h : V = extendLattice f U := by rw [← ha, extend_columns, hb]
    exact ⟨h,fun j => Subtype.ext ((mapColumns_mk _ f h _ _ (hC j)).symm.trans (hD j))⟩
  · rintro ⟨h,he⟩ C hC j
    exact (mapColumns_mk _ f h _ _ (hC j)).trans (congrArg Subtype.val (he j))

end ColumnMaps

section ColumnBaseChange

attribute [local instance] strataLaurentScalarTower

private theorem tensor_equiv_of_span {R S M V : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module S V]
    [Module.Finite R M] [Module.Projective R M] [Module.Finite S V] [Module.Projective S V]
    (d : ℕ) (hm : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d)
    (hv : ∀ p : PrimeSpectrum S, Module.rankAtStalk (R := S) V p = d)
    (g : M →ₛₗ[algebraMap R S] V) (h : Submodule.span S (Set.range g) = ⊤) :
    ∃ e : (S ⊗[R] M) ≃ₗ[S] V, ∀ x, e (1 ⊗ₜ[R] x) = g x := by
  let _ := Module.compHom V (algebraMap R S)
  let _ := IsScalarTower.of_compHom R S V
  let l : M →ₗ[R] V := ⟨g.toAddHom, fun a x => g.map_smulₛₗ a x⟩
  have hs : Function.Surjective (l.liftBaseChange S) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, LinearMap.coe_range]
    exact h
  have hb : Function.Bijective (l.liftBaseChange S) := by
    apply Module.bijective_of_surjective_of_rankAtStalk_eq hs
    intro p hp
    rw [Module.rankAtStalk_baseChange, hm, hv]
  exact ⟨LinearEquiv.ofBijective _ hb, fun x => LinearMap.liftBaseChange_one_tmul S l x⟩

/-- Scalar extension of the truncated column bundle, with its action on pure
tensors. In particular these identifications respect multiplication by z. -/
theorem columns_baseChange {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {r : ℕ}
    (N m : ℕ) (U : Lat R r) (V : Lat S r) (h : V = extendLattice (algebraMap R S) U)
    (hu : latticeBound N (seriesLattice 1) U) (hv : latticeBound N (seriesLattice 1) V) :
    ∃ e : (S ⊗[R] columns m U) ≃ₗ[S] columns m V,
      ∀ x, e (1 ⊗ₜ[R] x) = mapColumns m (algebraMap R S) h x := by
  obtain ⟨_,_,hu'⟩ := columns_rank N m U hu
  obtain ⟨_,_,hv'⟩ := columns_rank N m V hv
  let g := mapColumns m (algebraMap R S) h
  let l : columns m U →ₛₗ[algebraMap R S] columns m V :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun a x => by
        change g (a • x) = algebraMap R S a • g x
        rw [← IsScalarTower.algebraMap_smul (PowerSeries R) a x, g.map_smulₛₗ,
          PowerSeries.algebraMap_eq, PowerSeries.map_C, PowerSeries.C_eq_algebraMap,
          IsScalarTower.algebraMap_smul (PowerSeries S) _ (g x)] }
  exact tensor_equiv_of_span (m*r) hu' hv' l (span_mapColumns _ _ h)

end ColumnBaseChange

section FrameCharts

open Module MvPolynomial

variable {R S M V : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup V] [Module S V] {m r : ℕ}

local notation "Index" m:max r:max => Fin m × Fin r

private theorem basis_det_test {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R M) (v : ι → M) :
    Function.Bijective (Fintype.linearCombination R v) ↔
      IsUnit (Matrix.of fun i j => b.repr (v j) i).det := by
  let A := Matrix.of fun i j => b.repr (v j) i
  have e : b.equivFun ∘ Fintype.linearCombination R v = A.mulVec := by
    funext x i
    simp only [Function.comp_apply, Fintype.linearCombination_apply, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Basis.equivFun_apply,
      Matrix.mulVec, dotProduct, A, Matrix.of_apply, mul_comm]
  rw [← Function.Bijective.of_comp_iff' b.equivFun.bijective, e, ← Matrix.isUnit_iff_isUnit_det]
  exact ⟨fun h => Matrix.mulVec_surjective_iff_isUnit.mp h.2, fun h =>
    ⟨Matrix.mulVec_injective_of_isUnit h, Matrix.mulVec_surjective_iff_isUnit.mpr h⟩⟩

variable [Module (PowerSeries R) M] [IsScalarTower R (PowerSeries R) M]
  [Module (PowerSeries S) V] [IsScalarTower S (PowerSeries S) V]

private def chartMatrix (b : Basis (Index m r) R M) :
    Matrix (Index m r) (Index m r) (MvPolynomial (Fin r × Index m r) R) :=
  Matrix.of fun i j => ∑ l, X (j.2,l) *
    C (b.repr ((PowerSeries.X ^ j.1.val : PowerSeries R) • b l) i)

private theorem shift_in_basis {ι : Type} [Fintype ι] (b : Basis ι R M)
    (z : PowerSeries R) (x : M) (i : ι) :
    (b.repr (z • x)) i = ∑ l, b.repr x l * b.repr (z • b l) i := by
  have he : z • x = ∑ l, b.repr x l • z • b l := by
    conv => lhs; rw [← b.sum_repr x, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [← IsScalarTower.algebraMap_smul (PowerSeries R), smul_comm,
      IsScalarTower.algebraMap_smul]
  rw [he, ← Basis.coord_apply, map_sum]
  simp only [map_smul, smul_eq_mul, Basis.coord_apply]

private theorem chart_det_test (b : Basis (Index m r) R M)
    (g : M →ₛₗ[PowerSeries.map (algebraMap R S)] V)
    (e : (S ⊗[R] M) ≃ₗ[S] V) (he : ∀ x, e (1 ⊗ₜ[R] x) = g x)
    (q : Fin r → V) :
    let c := (b.baseChange S).map e
    Function.Bijective (Fintype.linearCombination S (fun j : Index m r =>
      (PowerSeries.X ^ j.1.val : PowerSeries S) • q j.2)) ↔
      IsUnit (aeval (fun a : Fin r × Index m r => c.repr (q a.1) a.2) (chartMatrix b).det) := by
  let c := (b.baseChange S).map e
  let x := fun a : Fin r × Index m r => c.repr (q a.1) a.2
  have hc (n : ℕ) (l i : Index m r) :
      c.repr ((PowerSeries.X ^ n : PowerSeries S) • c l) i =
        algebraMap R S (b.repr ((PowerSeries.X ^ n : PowerSeries R) • b l) i) := by
    have hz : (PowerSeries.X ^ n : PowerSeries S) • c l =
        e (1 ⊗ₜ[R] ((PowerSeries.X ^ n : PowerSeries R) • b l)) := by
      simp only [c, Basis.map_apply, Basis.baseChange_apply, he, g.map_smulₛₗ, map_pow,
        PowerSeries.map_X]
    rw [hz, show c = (b.baseChange S).map e from rfl, Basis.map_repr, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  have hm : (aeval x).mapMatrix (chartMatrix b) =
      Matrix.of fun i j : Index m r => c.repr ((PowerSeries.X ^ j.1.val : PowerSeries S) • q j.2) i := by
    apply Matrix.ext
    intro i j
    change aeval x (chartMatrix b i j) = c.repr _ _
    rw [shift_in_basis]
    simp only [chartMatrix, Matrix.of_apply, map_sum, map_mul, aeval_X, aeval_C, hc, x]
  dsimp only
  rw [basis_det_test c, AlgHom.map_det, hm]

attribute [local instance] strataLaurentScalarTower

/-- Principal open charts for frames. After choosing a basis of the column
module, one polynomial in the tuple coordinates works for all algebras over
that chart, using the coefficient extension of that same basis. -/
@[expose] def HasFrameCharts (r m : ℕ) (P : ∀ R : Type u, [CommRing R] → Lat R r → Prop) : Prop :=
  ∀ (R : Type u) [CommRing R] (U : Lat R r), P R U → ∀ b : Basis (Index m r) R (columns m U),
    ∃ D : MvPolynomial (Fin r × Index m r) R,
      ∀ (S : Type u) [CommRing S] [Algebra R S] (V : Lat S r)
        (h : V = extendLattice (algebraMap R S) U), P S V →
        ∃ c : Basis (Index m r) S (columns m V),
          (∀ i, c i = mapColumns m (algebraMap R S) h (b i)) ∧
          ∀ q : Fin r → columns m V,
            Function.Bijective (Fintype.linearCombination S (fun j : Index m r =>
              (PowerSeries.X ^ j.1.val : PowerSeries S) • q j.2)) ↔
              IsUnit (aeval (fun a : Fin r × Index m r => c.repr (q a.1) a.2) D)

/-- The determinant of the shifted universal columns gives the frame chart. -/
theorem smith_frame_charts (μ : Fin r → ℤ) (N m : ℕ) :
    HasFrameCharts.{u} r m (fun _ _ => smithStratum μ N (seriesLattice 1)) := by
  intro R _ U hU b
  refine ⟨(chartMatrix b).det, ?_⟩
  intro S _ _ V h hV
  obtain ⟨e,he⟩ := columns_baseChange N m U V h hU.1 hV.1
  refine ⟨(b.baseChange S).map e, fun i => ?_, chart_det_test b _ e he⟩
  rw [Basis.map_apply, Basis.baseChange_apply, he]

end FrameCharts

section ColumnCoherence

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {r : ℕ}

open scoped Pointwise

/-- The coefficient extension maps compose, as can be checked before passing to the quotient. -/
theorem mapColumns_comp (m : ℕ) (f : R →+* S) (g : S →+* T)
    {U : Lat R r} {V : Lat S r} {W : Lat T r}
    (h : V = extendLattice f U) (k : W = extendLattice g V) (l : W = extendLattice (g.comp f) U)
    (q : columns m U) :
    mapColumns m g k (mapColumns m f h q) = mapColumns m (g.comp f) l q := by
  obtain ⟨v,_,hv⟩ := Submodule.mem_map.mp q.property
  apply Subtype.ext
  rw [← mapColumns_mk m g k _ _ (mapColumns_mk m f h q v hv),
    ← mapColumns_mk m (g.comp f) l q v hv]
  congr 1

/-- Extending along the identity fixes every column. -/
theorem mapColumns_id (m : ℕ) {U : Lat R r} (h : U = extendLattice (RingHom.id R) U)
    (q : columns m U) : mapColumns m _ h q = q := by
  obtain ⟨v,_,hv⟩ := Submodule.mem_map.mp q.property
  apply Subtype.ext
  rw [← mapColumns_mk m (RingHom.id R) h q v hv, ← hv]
  congr 1

end ColumnCoherence

section Lattices
variable {R S : Type u} [CommRing R] [CommRing S] {r : ℕ}

section FrameCongruence

local notation "ι₀" => algebraMap (PowerSeries R) (LaurentSeries R)

/-- A matrix represents its own jet. -/
theorem mem_frameLifts_self (m : ℕ) (C : Mat (LaurentSeries R) r) :
    C ∈ frameLifts m C := by
  refine ⟨1, fun i j => ?_, ?_⟩
  · rw [Units.val_one, sub_self]
    exact dvd_zero _
  · exact (mul_one C).symm.trans
      (congrArg (C * ·) ((RingHom.mapMatrix ι₀).map_one).symm)

/-- Rebasing a lift set changes its reference jet. -/
theorem frameLifts_rebase (m : ℕ) (C : Mat (LaurentSeries R) r)
    (A : GL (Fin r) (PowerSeries R)) :
    frameLifts m (C * A.val.map ι₀) =
      {D | ∃ B : GL (Fin r) (PowerSeries R), frameJet m B = frameJet m A ∧
        D = C * B.val.map ι₀} := by
  ext D
  change (∃ U : GL (Fin r) (PowerSeries R),
    (∀ i j, PowerSeries.X ^ m ∣ U.val i j - (1 : Mat (PowerSeries R) r) i j) ∧
    D = (C * A.val.map ι₀) * U.val.map ι₀) ↔ _
  rw [show (1 : Mat (PowerSeries R) r) = (1 : GL (Fin r) (PowerSeries R)).val from rfl]
  simp only [← frameJet_eq_iff, map_one, Set.mem_ofPred_eq]
  have hmul (B U : GL (Fin r) (PowerSeries R)) :
      (B * U).val.map ι₀ = B.val.map ι₀ * U.val.map ι₀ :=
    (RingHom.mapMatrix ι₀).map_mul B.val U.val
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact ⟨A * U, by rw [map_mul, hU, mul_one], by rw [hmul, mul_assoc]⟩
  · rintro ⟨B, hB, rfl⟩
    refine ⟨A⁻¹ * B, by rw [map_mul, map_inv, hB, inv_mul_cancel], ?_⟩
    rw [mul_assoc, ← hmul, mul_inv_cancel_left]

/-- The change of basis can be recovered from the rebased Laurent matrix. -/
theorem frame_rebase_injective (C : GL (Fin r) (LaurentSeries R)) :
    Function.Injective (fun A : GL (Fin r) (PowerSeries R) => C.val * A.val.map ι₀) := by
  intro A B e
  have he := congrArg (C.inv * ·) e
  simp only [← mul_assoc, C.inv_val, one_mul] at he
  apply Units.ext
  exact Matrix.ext fun i j => HahnSeries.ofPowerSeries_injective (congrArg (fun M => M i j) he)

section FrameFibre

local notation "G" => GL (Fin r) (PowerSeries R)
local notation "F" => GL (Fin r) (LaurentSeries R)

private theorem lift_eq_iff (m : ℕ) (C : F) (A B : G) :
    frameLifts m (C.val * A.val.map ι₀) = frameLifts m (C.val * B.val.map ι₀) ↔
      frameJet m A = frameJet m B := by
  constructor
  · intro h
    have hm : C.val * A.val.map ι₀ ∈ frameLifts m (C.val * B.val.map ι₀) :=
      h ▸ mem_frameLifts_self _ _
    rw [frameLifts_rebase] at hm
    obtain ⟨P, hP, he⟩ := hm
    exact (frame_rebase_injective C he) ▸ hP
  · intro h
    rw [frameLifts_rebase, frameLifts_rebase, h]

private theorem ambient_refinement (μ : Fin r → ℤ) (N m : ℕ) (C : F)
    (hC : smithStratum μ N (seriesLattice 1) (seriesLattice C.val))
    (A : G) (hA : frameJet m A = frameJet m 1) :
    smithFrame μ N (m+1) (frameLifts (m+1) (C.val * A.val.map ι₀)) ∧
    frameLifts (m+1) (C.val * A.val.map ι₀) ⊆ frameLifts m C.val := by
  constructor
  · let D : F := C * Matrix.GeneralLinearGroup.map ι₀ A
    have hD : D.val = C.val * A.val.map ι₀ := rfl
    refine ⟨D, ?_, hD ▸ rfl⟩
    rw [hD, seriesLattice_mul_right]
    exact hC
  · rw [frameLifts_rebase]
    rintro P ⟨B, hB, rfl⟩
    have h := (frameJet_coeff_iff _ _ _).1 hB
    have he : frameJet m B = frameJet m A :=
      (frameJet_coeff_iff _ _ _).2 (fun i j k hk => h i j k (by omega))
    refine ⟨B, (frameJet_eq_iff _ _ _).1 (he.trans hA), rfl⟩

private def liftMatrix (m : ℕ) (hm : 0 < m) (P : Mat R r) : G :=
  let Q : Mat (PowerSeries R) r := fun i j => PowerSeries.X ^ m * PowerSeries.C (P i j)
  Matrix.GeneralLinearGroup.mk'' (1 + Q) (by
      apply PowerSeries.isUnit_iff_constantCoeff.2
      have hQ : Q.map PowerSeries.constantCoeff = 0 := by
        apply Matrix.ext
        intro i j
        change PowerSeries.constantCoeff
          ((PowerSeries.X : PowerSeries R)^m * PowerSeries.C (P i j)) = 0
        simp only [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hm.ne', zero_mul]
      let c : Mat (PowerSeries R) r →+* Mat R r :=
        RingHom.mapMatrix PowerSeries.constantCoeff
      have h : (1 + Q).map PowerSeries.constantCoeff = 1 := by
        calc
          c (1 + Q) = c 1 + c Q := c.map_add _ _
          _ = 1 := by rw [c.map_one, show c Q = 0 from hQ, add_zero]
      have hd : PowerSeries.constantCoeff ((1 + Q).det) =
          ((1 + Q).map PowerSeries.constantCoeff).det :=
        PowerSeries.constantCoeff.map_det (1 + Q)
      rw [hd, h, Matrix.det_one]
      exact isUnit_one)

private theorem liftMatrix_truncate (m : ℕ) (hm : 0 < m) (P : Mat R r) :
    frameJet m (liftMatrix m hm P) = frameJet m 1 := by
  apply (frameJet_eq_iff _ _ _).2
  intro i j
  change PowerSeries.X ^ m ∣
    ((1 : Mat (PowerSeries R) r) i j + PowerSeries.X ^ m * PowerSeries.C (P i j)) -
      (1 : Mat (PowerSeries R) r) i j
  rw [add_sub_cancel_left]
  exact dvd_mul_right _ _

private theorem liftMatrix_coeff (m : ℕ) (hm : 0 < m) (P : Mat R r) (i j : Fin r) :
    PowerSeries.coeff m ((liftMatrix m hm P).val i j) = P i j := by
  change PowerSeries.coeff m
    ((1 : Mat (PowerSeries R) r) i j + PowerSeries.X ^ m * PowerSeries.C (P i j)) = P i j
  have hc : PowerSeries.coeff m ((1 : Mat (PowerSeries R) r) i j) = 0 := by
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq, PowerSeries.coeff_one, ite_eq_right hm.ne']
    · rw [Matrix.one_apply_ne hij, map_zero]
  rw [map_add, hc, zero_add]
  simpa only [zero_add, PowerSeries.coeff_zero_C] using
    PowerSeries.coeff_X_pow_mul (PowerSeries.C (P i j)) m 0

/-- One further order in a fixed basis amounts to a free coefficient matrix. -/
theorem frame_fibre (μ : Fin r → ℤ) (N m : ℕ) (hm : 0 < m)
    (x : {s : Set (Mat (LaurentSeries R) r) // smithFrame μ N m s}) :
    Nonempty ({y : {s : Set (Mat (LaurentSeries R) r) // smithFrame μ N (m+1) s} //
      y.val ⊆ x.val} ≃ Mat R r) := by
  obtain ⟨C, hC, hx⟩ := x.property
  let f (P : Mat R r) := frameLifts (m+1) (C.val * (liftMatrix m hm P).val.map ι₀)
  have hP (P : Mat R r) := ambient_refinement μ N m C hC (liftMatrix m hm P)
    (liftMatrix_truncate m hm P)
  let g (P : Mat R r) : {y : {s : Set (Mat (LaurentSeries R) r) // smithFrame μ N (m+1) s} //
      y.val ⊆ x.val} :=
    ⟨⟨f P, (hP P).1⟩, hx.symm ▸ (hP P).2⟩
  refine ⟨(Equiv.ofBijective g ⟨?_, ?_⟩).symm⟩
  · intro P Q he
    have h := (lift_eq_iff _ C _ _).1 (congrArg (fun z => z.val.val) he)
    exact Matrix.ext fun i j => (liftMatrix_coeff m hm P i j).symm.trans
      (((frameJet_coeff_iff _ _ _).1 h i j m (Nat.lt_succ_self m)).trans
        (liftMatrix_coeff m hm Q i j))
  · intro y
    obtain ⟨D, _, hy⟩ := y.val.property
    have hD : D.val ∈ x.val := y.property (hy.symm ▸ mem_frameLifts_self _ _)
    rw [hx] at hD
    obtain ⟨A, hA, eA⟩ := hD
    let P : Mat R r := fun i j => PowerSeries.coeff m (A.val i j)
    refine ⟨P, Subtype.ext (Subtype.ext ?_)⟩
    change f P = y.val.val
    rw [hy, eA]
    apply (lift_eq_iff _ C _ _).2
    apply (frameJet_coeff_iff _ _ _).2
    intro i j k hk
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with he | hk
    · rw [he]
      exact liftMatrix_coeff m hm P i j
    · exact ((frameJet_coeff_iff _ _ _).1 (liftMatrix_truncate m hm P) i j k hk).trans
        (((frameJet_coeff_iff _ _ _).1 ((frameJet_eq_iff _ _ _).2 hA) i j k hk).symm)

/-- Every representative of a frame recovers its whole lift set. -/
theorem frame_eq_of_mem (μ : Fin r → ℤ) (N m : ℕ)
    (x : {s : Set (Mat (LaurentSeries R) r) // smithFrame μ N m s})
    {C : Mat (LaurentSeries R) r} (hx : C ∈ x.val) : x.val = frameLifts m C := by
  obtain ⟨D,_,hd⟩ := x.property
  rw [hd] at hx ⊢
  obtain ⟨A,hA,rfl⟩ := hx
  let ι := algebraMap (PowerSeries R) (LaurentSeries R)
  have he : D.val * (1 : GL (Fin r) (PowerSeries R)).val.map ι = D.val :=
    (congrArg (D.val * ·) ((RingHom.mapMatrix ι).map_one)).trans (mul_one _)
  exact (congrArg (frameLifts m) he.symm).trans
    ((lift_eq_iff m D A 1).mpr ((frameJet_eq_iff m A 1).mpr hA)).symm

/-- Each positive-order lift set has a unique truncation. -/
theorem frame_parent (μ : Fin r → ℤ) (N m : ℕ)
    (y : {s : Set (Mat (LaurentSeries R) r) // smithFrame μ N (m+1) s}) :
    ∃! x : {s : Set (Mat (LaurentSeries R) r) // smithFrame μ N m s}, y.val ⊆ x.val := by
  obtain ⟨D, hD, hy⟩ := y.property
  refine ⟨⟨frameLifts m D.val, D, hD, rfl⟩, ?_, ?_⟩
  · rw [hy]
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨A, fun i j => (pow_dvd_pow _ (Nat.le_succ m)).trans (hA i j), rfl⟩
  · intro x hx
    exact Subtype.ext (frame_eq_of_mem μ N m x (hx (hy.symm ▸ mem_frameLifts_self _ _)))

end FrameFibre

end FrameCongruence

end Lattices

end SmithAux

end Masullo.PartIV.Shtukas
