module

public import Masullo.PartIV.Chapter2.StrataGrassmannian_Lattices
public import Masullo.PartIV.Chapter2.StrataGrassmannian_Columns
import Masullo.PartIV.Chapter2.StrataGrassmannian_Windows_Imports

/-! Complete IV.2.4.1, pp. 418–419. Finite shift, rank tests, coefficient extension and local jet lifting. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open scoped Matrix TensorProduct

universe u

local notation "Lat" R:max r:max => Submodule (PowerSeries R) (Fin r → LaurentSeries R)
local notation "Mat" R:max r:max => Matrix (Fin r) (Fin r) R

namespace SmithAux

section SplitWindowBaseChange

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem baseChange_range (W : Submodule R (ι → R)) :
    (W.baseChange S).map (TensorProduct.piScalarRight R S S ι).toLinearMap =
      Submodule.span S ((fun x i => algebraMap R S (x i)) '' (W : Set (ι → R))) := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe, Set.image_image]
  have he (x : ι → R) : (TensorProduct.piScalarRight R S S ι).toLinearMap
      (TensorProduct.mk R S (ι → R) 1 x) = fun i => algebraMap R S (x i) := by
    change TensorProduct.piScalarRight R S S ι (1 ⊗ₜ[R] x) = _
    simp only [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      Algebra.smul_def, mul_one]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (he x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, he x⟩

private theorem split_baseChange_rank (W : Submodule R (ι → R))
    (hW : ∃ J, IsCompl W J) (p : PrimeSpectrum S) :
    Module.rankAtStalk (R := S)
      (Submodule.span S ((fun x i => algebraMap R S (x i)) '' (W : Set (ι → R)))) p =
    Module.rankAtStalk (R := R) W (p.comap (algebraMap R S)) := by
  obtain ⟨J, hJ⟩ := hW
  let g := W.subtype.baseChange S
  let h := (W.projectionOnto J hJ).baseChange S
  have hh : h.comp g = LinearMap.id := by
    dsimp only [h, g]
    rw [← LinearMap.baseChange_comp, Submodule.projectionOnto_comp_subtype,
      LinearMap.baseChange_id]
  have hinj : Function.Injective g := by
    intro a b e
    have eq := congrArg h e
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hh, LinearMap.id_apply,
      LinearMap.id_apply] at eq
  have : Module.Projective R W := Module.Projective.of_split W.subtype
    (W.projectionOnto J hJ) (Submodule.projectionOnto_comp_subtype hJ)
  have : Module.Finite R W := Module.Finite.of_surjective (W.projectionOnto J hJ)
    (W.projectionOnto_surjective hJ)
  let e : S ⊗[R] W ≃ₗ[S] W.baseChange S := LinearEquiv.ofInjective g hinj
  let e' := (TensorProduct.piScalarRight R S S ι).ofSubmodules _ _
    (baseChange_range W)
  rw [← Module.rankAtStalk_eq_of_equiv (e.trans e'), Module.rankAtStalk_baseChange]

private theorem split_baseChange (W : Submodule R (ι → R))
    (hW : ∃ J, IsCompl W J) :
    ∃ J, IsCompl
      (Submodule.span S ((fun x i => algebraMap R S (x i)) '' (W : Set (ι → R)))) J := by
  obtain ⟨J, hJ⟩ := hW
  let g := W.subtype.baseChange S
  let h := (W.projectionOnto J hJ).baseChange S
  let k := J.subtype.baseChange S
  have hg : h.comp g = LinearMap.id := by
    dsimp only [h, g]
    rw [← LinearMap.baseChange_comp, Submodule.projectionOnto_comp_subtype,
      LinearMap.baseChange_id]
  have hk : h.comp k = 0 := by
    dsimp only [h, k]
    rw [← LinearMap.baseChange_comp, Submodule.projectionOnto_comp_subtype_eq_zero,
      LinearMap.baseChange_zero]
  have hc : IsCompl (W.baseChange S) (J.baseChange S) := by
    constructor
    · rw [disjoint_iff_inf_le]
      rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have hax : h x = a := by rw [← ha, ← LinearMap.comp_apply, hg, LinearMap.id_apply]
      have hbx : h x = 0 := by rw [← hb, ← LinearMap.comp_apply, hk, LinearMap.zero_apply]
      have ha0 : a = 0 := hax.symm.trans hbx
      rw [← ha, show a = 0 from ha0, map_zero]
      exact Submodule.zero_mem _
    · rw [codisjoint_iff, ← Submodule.baseChange_sup, hJ.sup_eq_top,
        Submodule.baseChange_top]
  refine ⟨(J.baseChange S).map (TensorProduct.piScalarRight R S S ι).toLinearMap, ?_⟩
  rw [← baseChange_range W]
  constructor
  · rw [disjoint_iff_inf_le, ← Submodule.map_inf _ (TensorProduct.piScalarRight R S S ι).injective,
      hc.inf_eq_bot, Submodule.map_bot]
  · rw [codisjoint_iff, ← Submodule.map_sup, hc.sup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr (TensorProduct.piScalarRight R S S ι).surjective]

end SplitWindowBaseChange

section Lattices
variable {R S : Type u} [CommRing R] [CommRing S] {r : ℕ}

section SmithWindow

attribute [local instance] strataLaurentScalarTower

private def truncate (N : ℕ) :
    (Fin r → LaurentSeries R) →ₗ[R] (Fin (2*N) × Fin r → R) :=
  LinearMap.pi fun p =>
    (HahnSeries.coeff.linearMap ((p.1.val : ℤ) - N)).comp (LinearMap.proj p.2)

private theorem window_eq_map (N : ℕ) (U : Lat R r) :
    smithWindow N U = (U.restrictScalars R).map (truncate N) := by
  rw [smithWindow, ← Submodule.span_coe_eq_restrictScalars U, Submodule.map_span]
  rfl

private theorem upper_truncate_surjective (N : ℕ) :
    Function.Surjective ((truncate (R := R) (r := r) N).comp
      ((shiftLattice (-(N : ℤ)) (seriesLattice 1)).restrictScalars R).subtype) := by
  intro y
  let x (i : Fin r) : LaurentSeries R :=
    ∑ j : Fin (2*N), HahnSeries.single ((j.val : ℤ) - N) (y (j,i))
  have hx : x ∈ shiftLattice (-(N : ℤ)) (seriesLattice 1) := by
    rw [shiftLattice_standard]
    refine (seriesLattice_diagonal_coeff _ _).2 fun i k hk => ?_
    dsimp only [x]
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun j _ => HahnSeries.coeff_single_of_ne (by omega)
  refine ⟨⟨x, hx⟩, funext fun ⟨j, i⟩ => ?_⟩
  change (x i).coeff ((j.val : ℤ) - N) = y (j,i)
  dsimp only [x]
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single j, HahnSeries.coeff_single_same]
  · intro k _ hk
    exact HahnSeries.coeff_single_of_ne fun h => hk (Fin.ext (by omega))
  · exact fun h => (h (Finset.mem_univ j)).elim

private theorem lower_eq_ker (N : ℕ) (x : Fin r → LaurentSeries R)
    (hx : x ∈ shiftLattice (-(N : ℤ)) (seriesLattice 1)) :
    truncate N x = 0 ↔ x ∈ shiftLattice (N : ℤ) (seriesLattice 1) := by
  rw [shiftLattice_standard] at hx ⊢
  rw [seriesLattice_diagonal_coeff] at hx ⊢
  constructor
  · intro he i k hk
    by_cases hlo : k < -(N : ℤ)
    · exact hx i k hlo
    · let j : Fin (2*N) := ⟨(k + N).toNat, by omega⟩
      have hj : (j.val : ℤ) - N = k := by dsimp [j]; omega
      have hz : (x i).coeff ((j.val : ℤ) - N) = 0 := congrFun he (j,i)
      exact hj ▸ hz
  · intro h
    funext ⟨j,i⟩
    exact h i _ (by have := j.isLt; omega)

private theorem window_mem_iff (N : ℕ) (U : Lat R r)
    (hl : shiftLattice (N : ℤ) (seriesLattice 1) ≤ U)
    (hu : U ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1))
    (x : Fin r → LaurentSeries R) (hx : x ∈ shiftLattice (-(N : ℤ)) (seriesLattice 1)) :
    truncate N x ∈ smithWindow N U ↔ x ∈ U := by
  rw [window_eq_map]
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp h
    have hyU : y ∈ U := hy
    have hz : truncate N (x - y) = 0 := by rw [map_sub, he, sub_self]
    have hxy : x - y ∈ shiftLattice (-(N : ℤ)) (seriesLattice 1) :=
      Submodule.sub_mem _ hx (hu hyU)
    have : x - y ∈ U := hl ((lower_eq_ker N _ hxy).mp hz)
    rw [← sub_add_cancel x y]
    exact U.add_mem this hyU
  · exact fun h => Submodule.mem_map_of_mem h

end SmithWindow

section SmithCoefficientShift

attribute [local instance] strataLaurentScalarTower

/-- Multiplication by z^b on the first d coefficients. -/
@[expose] def coeffShift (d b : ℕ) : Module.End R (Fin d × Fin r → R) :=
  LinearMap.pi fun p =>
    if b ≤ p.1.val then
      LinearMap.proj (⟨p.1.val - b, (Nat.sub_le _ _).trans_lt p.1.isLt⟩, p.2)
    else 0

/-- Multiplication by z^b on the interval of coefficients from −N through N−1. -/
@[expose] def windowShift (N b : ℕ) : Module.End R (Fin (2*N) × Fin r → R) :=
  coeffShift (2*N) b

private theorem truncate_shift (N b : ℕ) (x : Fin r → LaurentSeries R)
    (hx : x ∈ shiftLattice (-(N : ℤ)) (seriesLattice 1)) :
    truncate N ((HahnSeries.single (b : ℤ) 1 : LaurentSeries R) • x) =
      windowShift N b (truncate N x) := by
  rw [shiftLattice_standard, seriesLattice_diagonal_coeff] at hx
  funext ⟨k, i⟩
  change (((HahnSeries.single (b : ℤ) 1 : LaurentSeries R) • x) i).coeff
    ((k.val : ℤ) - N) = _
  rw [Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_single_mul, one_mul]
  by_cases h : b ≤ k.val
  · have he : ((k.val - b : ℕ) : ℤ) - N = (k.val : ℤ) - N - b := by omega
    simp only [windowShift, coeffShift, LinearMap.pi_apply, ite_eq_left h, LinearMap.proj_apply]
    exact congrArg (x i).coeff he.symm
  · rw [hx i _ (by omega)]
    simp only [windowShift, coeffShift, LinearMap.pi_apply, ite_eq_right h, LinearMap.zero_apply]

private theorem smithWindow_shift (N b : ℕ) (U : Lat R r)
    (hU : U ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1)) :
    smithWindow N (shiftLattice (b : ℤ) U) =
      (smithWindow N U).map (windowShift N b) := by
  let z : LaurentSeries R := HahnSeries.single (b : ℤ) 1
  let f : Module.End (PowerSeries R) (Fin r → LaurentSeries R) :=
    { toFun := (z • ·)
      map_add' := smul_add z
      map_smul' := fun a x => smul_comm z a x }
  have he (x : Fin r → LaurentSeries R) :
      f x = (HahnSeries.single (b : ℤ) 1 : LaurentSeries R) • x := by rfl
  have hshift : shiftLattice (b : ℤ) U = U.map f := by
    rw [shiftLattice, ← show ⇑f = _ from funext he,
      ← Submodule.map_span, Submodule.span_eq]
  rw [window_eq_map, window_eq_map, hshift,
    Submodule.restrictScalars_map, ← Submodule.map_comp, ← Submodule.map_comp]
  ext y
  simp only [Submodule.mem_map, LinearMap.comp_apply, LinearMap.restrictScalars_apply, he]
  exact exists_congr fun x => and_congr_right fun hx => by
    rw [truncate_shift N b x (hU hx)]

end SmithCoefficientShift

section SmithWindowBaseChange

attribute [local instance] strataLaurentScalarTower

private theorem truncate_smul (N : ℕ) (a : PowerSeries R)
    (x : Fin r → LaurentSeries R)
    (hx : x ∈ shiftLattice (-(N : ℤ)) (seriesLattice 1)) :
    truncate N (a • x) =
      ∑ b ∈ Finset.range (2*N), PowerSeries.coeff b a •
        windowShift N b (truncate N x) := by
  rw [shiftLattice_standard, seriesLattice_diagonal_mem] at hx
  funext ⟨k, i⟩
  obtain ⟨v, hv⟩ := hx i
  let ι := algebraMap (PowerSeries R) (LaurentSeries R)
  have hcoeff (b : ℕ) : (x i).coeff ((b : ℤ) - N) = PowerSeries.coeff b v := by
    rw [← hv, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, sub_add_cancel]
    exact LaurentSeries.coeff_coe_powerSeries v b
  have he : (a • x) i = HahnSeries.single (-(N : ℤ)) 1 * ι (a * v) := by
    rw [Pi.smul_apply, Algebra.smul_def, ← hv, map_mul, mul_left_comm]
  change ((a • x) i).coeff ((k.val : ℤ) - N) = _
  rw [he, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, sub_add_cancel]
  change (ι (a * v)).coeff (k.val : ℤ) = _
  rw [show (ι (a * v)).coeff (k.val : ℤ) = PowerSeries.coeff k.val (a * v) from
    LaurentSeries.coeff_coe_powerSeries _ _, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_apply, Pi.smul_apply, windowShift, coeffShift, LinearMap.pi_apply]
  symm
  refine (Finset.sum_subset (Finset.range_mono k.isLt) ?_).symm.trans ?_
  · intro b hb hnb
    have hb' : ¬ b ≤ k.val := by
      simpa only [Finset.mem_range, Nat.lt_succ_iff] using hnb
    simp only [ite_eq_right hb', LinearMap.zero_apply, smul_zero]
  · apply Finset.sum_congr rfl
    intro b hb
    have hb' : b ≤ k.val := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    simp only [ite_eq_left hb', LinearMap.proj_apply, truncate, LinearMap.comp_apply,
      LinearMap.pi_apply, HahnSeries.coeff.linearMap_apply, smul_eq_mul]
    exact congrArg (PowerSeries.coeff b a * ·) (hcoeff (k.val - b))

private theorem window_map_extend (N : ℕ) (f : R →+* S) (U : Lat R r)
    (hU : U ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1)) :
    smithWindow N (extendLattice f U) =
      Submodule.span S ((fun z i => f (z i)) ''
        (smithWindow N U : Set (Fin (2*N) × Fin r → R))) := by
  let W := Submodule.span S ((fun z i => f (z i)) ''
    (smithWindow N U : Set (Fin (2*N) × Fin r → R)))
  let τR := truncate (R := R) (r := r) N
  let τS := truncate (R := S) (r := r) N
  let c : (Fin r → LaurentSeries R) → (Fin r → LaurentSeries S) :=
    fun x i => (x i).map f
  have hτ (x : Fin r → LaurentSeries R) : τS (c x) = fun i => f (τR x i) := rfl
  have hstable (b : ℕ) : W ≤ W.comap (windowShift N b) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have hcomm : windowShift N b (fun i => f (z i)) =
        fun i => f (windowShift N b z i) := by
      funext ⟨k,i⟩
      by_cases h : b ≤ k.val
      · simp only [windowShift, coeffShift, LinearMap.pi_apply, ite_eq_left h, LinearMap.proj_apply]
      · simp only [windowShift, coeffShift, LinearMap.pi_apply, ite_eq_right h, LinearMap.zero_apply, map_zero]
    refine Submodule.mem_comap.2 (hcomm.symm ▸ Submodule.subset_span ?_)
    refine ⟨_, ?_, rfl⟩
    have h := Submodule.mem_map_of_mem (f := windowShift N b) hz
    rw [← smithWindow_shift _ _ _ hU] at h
    exact (by
      rw [window_eq_map, window_eq_map]
      exact Submodule.map_mono (Submodule.restrictScalars_mono R (shiftLattice_nat_le b U)) :
      smithWindow N (shiftLattice b U) ≤ smithWindow N U) h
  have hmap : ∀ x ∈ U, c x ∈ shiftLattice (-(N : ℤ)) (seriesLattice 1) := by
    intro x hx
    have hb := hU hx
    rw [shiftLattice_standard, seriesLattice_diagonal_coeff] at hb ⊢
    intro i k hk
    change f ((x i).coeff k) = 0
    rw [hb i k hk, map_zero]
  have hgen (x : Fin r → LaurentSeries S) (hx : x ∈ extendLattice f U) :
      x ∈ shiftLattice (-(N : ℤ)) (seriesLattice 1) ∧ τS x ∈ W := by
    rw [extendLattice] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨hmap y hy, ?_⟩
      rw [hτ]
      exact Submodule.subset_span ⟨τR y, by
        rw [window_eq_map]
        exact Submodule.mem_map_of_mem hy, rfl⟩
    | zero => exact ⟨Submodule.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _⟩
    | add x y hx hy ihx ihy =>
      exact ⟨Submodule.add_mem _ ihx.1 ihy.1, by rw [map_add]; exact Submodule.add_mem _ ihx.2 ihy.2⟩
    | smul a x hx ih =>
      refine ⟨Submodule.smul_mem _ _ ih.1, ?_⟩
      rw [truncate_smul N a x ih.1]
      exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hstable b ih.2)
  apply le_antisymm
  · rw [window_eq_map]
    rintro _ ⟨x, hx, rfl⟩
    exact (hgen x hx).2
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [window_eq_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    change (fun i => f (τR x i)) ∈ smithWindow N (extendLattice f U)
    rw [← hτ, window_eq_map]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, hx, rfl⟩)

end SmithWindowBaseChange

section SmithWindowPreimage

attribute [local instance] strataLaurentScalarTower

private theorem stable_window_preimage (N : ℕ)
    (W : Submodule R (Fin (2*N) × Fin r → R))
    (hW : ∀ b : ℕ, W ≤ W.comap (windowShift N b)) :
    ∃! U : Lat R r, shiftLattice (N : ℤ) (seriesLattice 1) ≤ U ∧
      U ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1) ∧ smithWindow N U = W := by
  let τ := truncate (R := R) (r := r) N
  let H := shiftLattice (-(N : ℤ)) (seriesLattice (R := R) (1 : Mat (LaurentSeries R) r))
  let L := shiftLattice (N : ℤ) (seriesLattice (R := R) (1 : Mat (LaurentSeries R) r))
  let U : Lat R r :=
    { carrier := {x | x ∈ H ∧ τ x ∈ W}
      zero_mem' := ⟨H.zero_mem, by rw [map_zero]; exact W.zero_mem⟩
      add_mem' := fun hx hy => ⟨H.add_mem hx.1 hy.1, by rw [map_add]; exact W.add_mem hx.2 hy.2⟩
      smul_mem' := fun a x hx => ⟨H.smul_mem a hx.1, by
        change τ (a • x) ∈ W
        rw [truncate_smul N a x hx.1]
        exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hW b hx.2)⟩ }
  have hLH : L ≤ H := by
    intro x hx
    change x ∈ shiftLattice (N : ℤ) (seriesLattice 1) at hx
    change x ∈ shiftLattice (-(N : ℤ)) (seriesLattice 1)
    rw [shiftLattice_standard, seriesLattice_diagonal_coeff] at hx ⊢
    exact fun i k hk => hx i k (by omega)
  have hl : L ≤ U := by
    intro x hx
    have hh := hLH hx
    have hz := (lower_eq_ker N x hh).2 hx
    exact ⟨hh, hz.symm ▸ W.zero_mem⟩
  have hu : U ≤ H := fun _ hx => hx.1
  have hw : smithWindow N U = W := by
    rw [window_eq_map]
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro y hy
      obtain ⟨x, hx⟩ := upper_truncate_surjective (R := R) (r := r) N y
      refine ⟨x.val, ⟨x.property, ?_⟩, hx⟩
      exact hx.symm ▸ hy
  refine ⟨U, ⟨hl, hu, hw⟩, ?_⟩
  intro V hV
  ext x
  constructor
  · intro hx
    exact ⟨hV.2.1 hx, hV.2.2 ▸ (window_mem_iff N V hV.1 hV.2.1 x (hV.2.1 hx)).2 hx⟩
  · intro hx
    exact (window_mem_iff N V hV.1 hV.2.1 x hx.1).1 (hV.2.2.symm ▸ hx.2)

end SmithWindowPreimage

section WindowRanks

attribute [local instance] strataLaurentScalarTower

private def windowQuot (N : ℕ) :
    ((Fin r → LaurentSeries R) ⧸ Submodule.span R
      ((shiftLattice N (seriesLattice 1) : Lat R r) : Set (Fin r → LaurentSeries R))) →ₗ[R]
      (Fin (2*N) × Fin r → R) :=
  Submodule.liftQ _ (truncate N) (by
    rw [Submodule.span_coe_eq_restrictScalars]
    rw [shiftLattice_standard]
    intro x hx
    apply LinearMap.mem_ker.2
    funext ⟨k, i⟩
    exact (seriesLattice_diagonal_coeff _ _).1 hx i _ (by have := k.isLt; omega))

private theorem window_image (N : ℕ) (U : Lat R r) :
    (latticeImage U (shiftLattice N (seriesLattice 1))).map (windowQuot N) =
      smithWindow N U := by
  rw [latticeImage, smithWindow, ← Submodule.map_comp]
  have he : (windowQuot (R := R) (r := r) N).comp (Submodule.mkQ _) =
      truncate N := Submodule.liftQ_mkQ _ _ _
  rw [he, Submodule.map_span]
  rfl

private def windowEquiv (N : ℕ) :
    latticeImage (R := R) (r := r) (shiftLattice (-(N : ℤ)) (seriesLattice 1))
        (shiftLattice N (seriesLattice 1)) ≃ₗ[R] (Fin (2*N) × Fin r → R) := by
  let L := shiftLattice N (seriesLattice (1 : Mat (LaurentSeries R) r))
  let H := shiftLattice (-(N : ℤ)) (seriesLattice (1 : Mat (LaurentSeries R) r))
  let q := (windowQuot (R := R) (r := r) N).comp (latticeImage H L).subtype
  refine LinearEquiv.ofBijective q ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨_, hx⟩ hq
    obtain ⟨x, hxspan, rfl⟩ := Submodule.mem_map.1 hx
    have hH : x ∈ H := by
      rwa [Submodule.span_coe_eq_restrictScalars] at hxspan
    have hL : x ∈ L := (lower_eq_ker N x hH).1 (LinearMap.mem_ker.1 hq)
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2
      (Submodule.subset_span hL))
  · intro y
    let x (i : Fin r) : LaurentSeries R :=
      ∑ k : Fin (2*N), HahnSeries.single ((k.val : ℤ) - N) (y (k, i))
    have hx : x ∈ H := by
      rw [show H = shiftLattice (-(N : ℤ)) (seriesLattice 1) by rfl,
        shiftLattice_standard, seriesLattice_diagonal_coeff]
      intro i j hj
      rw [HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero fun k _ => HahnSeries.coeff_single_of_ne (by omega)
    refine ⟨⟨(Submodule.mkQ _) x, Submodule.mem_map.2 ⟨x, Submodule.subset_span hx, rfl⟩⟩, ?_⟩
    funext ⟨j, i⟩
    change (x i).coeff ((j.val : ℤ) - N) = y (j, i)
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single j, HahnSeries.coeff_single_same]
    · exact fun k _ h => HahnSeries.coeff_single_of_ne fun e => h (Fin.ext (by omega))
    · exact fun h => (h (Finset.mem_univ j)).elim

private theorem window_split_rank (N : ℕ) (T : Lat R r)
    (hT : T ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1)) (d : ℕ) :
    let I := latticeImage T (shiftLattice N (seriesLattice 1))
    let W := latticeImage (shiftLattice (-(N : ℤ)) (seriesLattice 1)) (shiftLattice N (seriesLattice 1))
    ((∃ J, I ⊓ J = ⊥ ∧ I ⊔ J = W) ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) I p = d) ↔
    ((∃ J, IsCompl (smithWindow N T) J) ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (smithWindow N T) p = d) := by
  let L := shiftLattice N (seriesLattice (R := R) (1 : Mat (LaurentSeries R) r))
  let H := shiftLattice (-(N : ℤ)) (seriesLattice (R := R) (1 : Mat (LaurentSeries R) r))
  let W := latticeImage H L
  let I := latticeImage T L
  have hI : I ≤ W := Submodule.map_mono (Submodule.span_mono hT)
  let P := I.comap W.subtype
  have hp : P.map W.subtype = I := by rw [Submodule.map_comap_subtype, inf_eq_right.mpr hI]
  let e := windowEquiv (R := R) (r := r) N
  have he : e.toLinearMap = (windowQuot N).comp W.subtype := rfl
  have hw : P.map e.toLinearMap = smithWindow N T := by
    rw [he, Submodule.map_comp, hp, window_image]
  let eI := (Submodule.comapSubtypeEquivOfLe hI).symm.trans (e.ofSubmodules P _ hw)
  have hr := Module.rankAtStalk_eq_of_equiv eI
  change _ ↔ _
  rw [hr]
  apply and_congr_left'
  constructor
  · rintro ⟨J, hinf, hsup⟩
    have hJ : J ≤ W := le_sup_right.trans hsup.le
    let Q := J.comap W.subtype
    have hq : Q.map W.subtype = J := by rw [Submodule.map_comap_subtype, inf_eq_right.mpr hJ]
    have hc : IsCompl P Q := by
      refine isCompl_iff.mpr ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
      · apply le_of_eq
        apply (Submodule.map_injective_of_injective (f := W.subtype) W.subtype_injective)
        rw [Submodule.map_inf _ W.subtype_injective, hp, hq, hinf, Submodule.map_bot]
      · apply le_of_eq
        symm
        apply (Submodule.map_injective_of_injective (f := W.subtype) W.subtype_injective)
        rw [Submodule.map_sup, hp, hq, hsup, Submodule.map_top, Submodule.range_subtype]
    exact ⟨Q.map e.toLinearMap, hw ▸ Submodule.isCompl_map e hc⟩
  · rintro ⟨J, hJ⟩
    have hc := Submodule.isCompl_map e.symm (hw.symm ▸ hJ)
    have hcomp : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact e.symm_apply_apply x
    rw [← Submodule.map_comp, hcomp, Submodule.map_id] at hc
    let Q := J.map e.symm.toLinearMap
    refine ⟨Q.map W.subtype, ?_, ?_⟩
    · change I ⊓ Q.map W.subtype = ⊥
      rw [← hp, ← Submodule.map_inf _ W.subtype_injective, hc.inf_eq_bot, Submodule.map_bot]
    · change I ⊔ Q.map W.subtype = W
      rw [← hp, ← Submodule.map_sup, hc.sup_eq_top, Submodule.map_top, Submodule.range_subtype]

/-- The shift of order zero is the identity on every window. -/
theorem windowShift_zero (N : ℕ) :
    windowShift (R := R) (r := r) N 0 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext ⟨k,i⟩
  simp only [windowShift, coeffShift, LinearMap.pi_apply, Nat.zero_le, ite_true, Nat.sub_zero,
    LinearMap.proj_apply, LinearMap.id_apply]

private theorem windowShift_add (N b c : ℕ) :
    windowShift (R := R) (r := r) N (b+c) =
      (windowShift N b).comp (windowShift N c) := by
  apply LinearMap.ext
  intro x
  funext ⟨k,i⟩
  simp only [windowShift, coeffShift, LinearMap.pi_apply, LinearMap.comp_apply]
  by_cases hb : b ≤ k.val
  · simp only [hb, ite_true, LinearMap.proj_apply]
    by_cases hc : c ≤ k.val - b
    · have hbc : b+c ≤ k.val := by omega
      simp only [hbc, ite_true, LinearMap.proj_apply, LinearMap.pi_apply, hc]
      have hk : k.val - (b+c) = k.val - b - c := by omega
      exact congrArg x (Prod.ext (Fin.ext hk) rfl)
    · have hbc : ¬ b+c ≤ k.val := by omega
      simp only [hbc, ite_false, LinearMap.zero_apply, LinearMap.pi_apply, hc]
  · have hbc : ¬ b+c ≤ k.val := by omega
    simp only [hb, hbc, ite_false, LinearMap.zero_apply]

private theorem window_stable_all (N : ℕ)
    (W : Submodule R (Fin (2*N) × Fin r → R))
    (hW : W ≤ W.comap (windowShift N 1)) :
    ∀ b : ℕ, W ≤ W.comap (windowShift N b) := by
  intro b
  induction b with
  | zero => rw [windowShift_zero, Submodule.comap_id]
  | succ b ih =>
    intro x hx
    rw [windowShift_add]
    exact ih (hW hx)

private def upper_quotient_equiv (N : ℕ) (U : Lat R r)
    (hl : shiftLattice N (seriesLattice 1) ≤ U)
    (hu : U ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1)) :
    ((Fin (2*N) × Fin r → R) ⧸ smithWindow N U) ≃ₗ[R]
      latticeImage (shiftLattice (-(N : ℤ)) (seriesLattice 1)) U := by
  let L := shiftLattice N (seriesLattice (R := R) (1 : Mat (LaurentSeries R) r))
  let H := shiftLattice (-(N : ℤ)) (seriesLattice (R := R) (1 : Mat (LaurentSeries R) r))
  let VL := Submodule.span R (L : Set (Fin r → LaurentSeries R))
  let VU := Submodule.span R (U : Set (Fin r → LaurentSeries R))
  let VH := Submodule.span R (H : Set (Fin r → LaurentSeries R))
  let W := latticeImage H L
  let I := latticeImage U L
  have hI : I ≤ W := Submodule.map_mono (Submodule.span_mono hu)
  let P := I.comap W.subtype
  let e := windowEquiv (R := R) (r := r) N
  have he : e.toLinearMap = (windowQuot N).comp W.subtype := rfl
  have hw : P.map e.toLinearMap = smithWindow N U := by
    rw [he, Submodule.map_comp, Submodule.map_comap_subtype, inf_eq_right.mpr hI,
      window_image]
  have hle : VL ≤ VU := Submodule.span_mono hl
  let q := (Submodule.factor hle).comp W.subtype
  have hq : q.range = latticeImage H U := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    change (VH.map VL.mkQ).map _ = VH.map VU.mkQ
    rw [← Submodule.map_comp, Submodule.factor_comp_mk]
  have hk : q.ker = P := by
    ext ⟨x,hx⟩
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hx
    change Submodule.factor hle (VL.mkQ a) = 0 ↔ VL.mkQ a ∈ I
    rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro ha
      exact Submodule.mem_map_of_mem ha
    · rintro ⟨b, hb, he⟩
      have hab : b - a ∈ VL := (Submodule.Quotient.eq VL).mp he
      exact sub_sub_cancel b a ▸ Submodule.sub_mem VU hb (Submodule.span_mono hl hab)
  exact (Submodule.Quotient.equiv P _ e hw).symm.trans
    ((Submodule.quotEquivOfEq P q.ker hk.symm).trans
      (q.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hq)))

private def window_restrict_equiv (N : ℕ) (U : Lat R r)
    (hu : U ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1)) :
    latticeImage U (shiftLattice N (seriesLattice 1)) ≃ₗ[R] smithWindow N U := by
  let W := latticeImage (shiftLattice (-(N : ℤ)) (seriesLattice (R := R) (1 : Mat (LaurentSeries R) r)))
    (shiftLattice N (seriesLattice 1))
  let I := latticeImage U (shiftLattice N (seriesLattice 1))
  have hI : I ≤ W := Submodule.map_mono (Submodule.span_mono hu)
  let P := I.comap W.subtype
  let e := windowEquiv (R := R) (r := r) N
  have he : e.toLinearMap = (windowQuot N).comp W.subtype := rfl
  have hw : P.map e.toLinearMap = smithWindow N U := by
    rw [he, Submodule.map_comp, Submodule.map_comap_subtype, inf_eq_right.mpr hI,
      window_image]
  exact (Submodule.comapSubtypeEquivOfLe hI).symm.trans (e.ofSubmodules P _ hw)

private theorem window_rank_iff (μ : Fin r → ℤ) (N : ℕ) (U : Lat R r)
    (hl : shiftLattice N (seriesLattice 1) ≤ U)
    (hu : U ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1)) :
    smithStratum μ N (seriesLattice 1) U ↔
      ∀ b ≤ 2*N, let V := (smithWindow N U).map (windowShift N b)
        (∃ J, IsCompl V J) ∧
        ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) V p = smithRank μ N b := by
  have he (b : ℕ) : smithWindow N (shiftLattice b U) =
      (smithWindow N U).map (windowShift N b) :=
    smithWindow_shift N b U hu
  have hrel (b : ℕ) := window_split_rank N (shiftLattice b U)
    ((shiftLattice_nat_le b U).trans hu) (smithRank μ N b)
  constructor
  · intro h b hb
    rw [← he]
    exact (hrel b).mp (h.2 b hb)
  · intro h
    have hz := (h 0 (Nat.zero_le _)).1
    rw [windowShift_zero, Submodule.map_id] at hz
    obtain ⟨J, hc⟩ := hz
    let P := smithWindow N U
    let pr := P.projectionOnto J hc
    have hpr : pr.comp P.subtype = LinearMap.id := Submodule.projectionOnto_comp_subtype hc
    have : Module.Finite R P :=
      Module.Finite.of_surjective pr (P.projectionOnto_surjective hc)
    have : Module.Projective R P := Module.Projective.of_split P.subtype pr hpr
    let q := Submodule.quotientEquivOfIsCompl P J hc
    let prJ := J.projectionOnto P hc.symm
    have : Module.Projective R J :=
      Module.Projective.of_split J.subtype prJ (Submodule.projectionOnto_comp_subtype hc.symm)
    have : Module.Projective R ((Fin (2*N) × Fin r → R) ⧸ P) :=
      Module.Projective.of_equiv' q.symm
    let e := window_restrict_equiv N U hu
    let e' := upper_quotient_equiv N U hl hu
    refine ⟨⟨hl, hu, Module.Finite.equiv e.symm, Module.Projective.of_equiv' e.symm,
      Module.Finite.equiv e', Module.Projective.of_equiv' e'⟩, ?_⟩
    intro b hb
    apply (hrel b).mpr
    rw [he]
    exact h b hb

/-- Taking the window identifies the two rank tests, with inverse given by preimage. -/
def window_points_equiv (μ : Fin r → ℤ) (N : ℕ) :
    {U : Lat R r // smithStratum μ N (seriesLattice 1) U} ≃
      {W : Submodule R (Fin (2*N) × Fin r → R) //
        W ≤ W.comap (windowShift N 1) ∧
        ∀ b ≤ 2*N, let V := W.map (windowShift N b)
          (∃ J, IsCompl V J) ∧
          ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) V p = smithRank μ N b} := by
  refine Equiv.ofBijective (fun U => ⟨smithWindow N U.val, ?_, ?_⟩) ⟨?_, ?_⟩
  · rw [← Submodule.map_le_iff_le_comap, ← smithWindow_shift N 1 U.val U.prop.1.2.1,
      window_eq_map, window_eq_map]
    exact Submodule.map_mono (Submodule.restrictScalars_mono R (shiftLattice_nat_le 1 U.val))
  · exact (window_rank_iff μ N U.val U.prop.1.1 U.prop.1.2.1).mp U.prop
  · intro U V hUV
    apply Subtype.ext
    have h := congrArg Subtype.val hUV
    obtain ⟨A, hA, hu⟩ := stable_window_preimage N (smithWindow N U.val)
      (fun b => by
        rw [← Submodule.map_le_iff_le_comap, ← smithWindow_shift N b U.val U.prop.1.2.1,
          window_eq_map, window_eq_map]
        exact Submodule.map_mono (Submodule.restrictScalars_mono R (shiftLattice_nat_le b U.val)))
    exact (hu U.val ⟨U.prop.1.1, U.prop.1.2.1, rfl⟩).trans
      (hu V.val ⟨V.prop.1.1, V.prop.1.2.1, h.symm⟩).symm
  · intro W
    obtain ⟨U, ⟨hl, hu, hw⟩, _⟩ :=
      stable_window_preimage N W.val (window_stable_all N W.val W.prop.1)
    refine ⟨⟨U, (window_rank_iff μ N U hl hu).mpr ?_⟩, ?_⟩
    · rw [hw]
      exact W.prop.2
    · exact Subtype.ext hw

/-- The point correspondence reads off the coefficients of the lattice. -/
theorem window_points_val (μ : Fin r → ℤ) (N : ℕ)
    (x : {U : Lat R r // smithStratum μ N (seriesLattice 1) U}) :
    (window_points_equiv μ N x).val = smithWindow N x.val := by rfl

/-- The window detects equality after arbitrary extension of coefficients. -/
theorem window_extend_iff (N : ℕ) (f : R →+* S) (U : Lat R r) (V : Lat S r)
    (hlU : shiftLattice N (seriesLattice 1) ≤ U)
    (huU : U ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1))
    (hlV : shiftLattice N (seriesLattice 1) ≤ V)
    (huV : V ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1)) :
    smithWindow N V = Submodule.span S ((fun x i => f (x i)) '' (smithWindow N U : Set (Fin (2*N) × Fin r → R))) ↔
      V = extendLattice f U := by
  rw [← window_map_extend N f U huU]
  have hu : extendLattice f U ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1) := by
    rw [extendLattice]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have hh := huU hx
    change (fun i => (x i).map f) ∈ shiftLattice (-(N : ℤ)) (seriesLattice 1)
    rw [shiftLattice_standard, seriesLattice_diagonal_coeff] at hh ⊢
    intro i k hk
    change f ((x i).coeff k) = 0
    rw [hh i k hk, map_zero]
  have hl : shiftLattice N (seriesLattice 1) ≤ extendLattice f U := by
    rw [shiftLattice_standard, seriesLattice]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j,rfl⟩
    let x : Fin r → LaurentSeries R := fun i => monomialDiagonal (fun _ => (N : ℤ)) i j
    have hx : x ∈ U := hlU (by rw [shiftLattice_standard]; exact Submodule.subset_span (Set.mem_range_self j))
    refine Submodule.subset_span ⟨x, hx, ?_⟩
    funext i
    by_cases h : i = j
    · subst i
      simp only [x, monomialDiagonal, Matrix.diagonal_apply_eq]
      exact (HahnSeries.map_single f.toZeroHom).trans (congrArg (HahnSeries.single (N : ℤ)) f.map_one)
    · simp only [x, monomialDiagonal, Matrix.diagonal_apply_ne _ h]
      exact HahnSeries.map_zero f.toZeroHom
  constructor
  · intro h
    apply le_antisymm
    · intro x hx
      have hx' := huV hx
      exact (window_mem_iff N _ hl hu x hx').1
        (h ▸ (window_mem_iff N V hlV huV x hx').2 hx)
    · intro x hx
      have hx' := hu hx
      exact (window_mem_iff N V hlV huV x hx').1
        (h.symm ▸ (window_mem_iff N _ hl hu x hx').2 hx)
  · exact congrArg (smithWindow N)

end WindowRanks

section BaseChangedWindow

attribute [local instance] strataLaurentScalarTower

variable [Algebra R S]

private theorem windowShift_extension (N b : ℕ)
    (W : Submodule R (Fin (2*N) × Fin r → R)) :
    (Submodule.span S ((fun x p => algebraMap R S (x p)) '' (W : Set (Fin (2*N) × Fin r → R)))).map
      (windowShift N b) =
    Submodule.span S ((fun x p => algebraMap R S (x p)) ''
      ((W.map (windowShift N b)) : Set (Fin (2*N) × Fin r → R))) := by
  rw [Submodule.map_span, Set.image_image, Submodule.map_coe, Set.image_image]
  congr 1
  apply congrArg (fun g => g '' (W : Set (Fin (2*N) × Fin r → R)))
  funext x p
  obtain ⟨k,i⟩ := p
  by_cases h : b ≤ k.val <;>
    simp only [windowShift, coeffShift, LinearMap.pi_apply, h,
      ite_true, ite_false, LinearMap.proj_apply, LinearMap.zero_apply, map_zero]

/-- Split images and their stalk ranks persist under arbitrary change of coefficients. -/
theorem stratum_extend (μ : Fin r → ℤ) (N : ℕ) (U : Lat R r)
    (hU : smithStratum μ N (seriesLattice 1) U) :
    smithStratum μ N (seriesLattice 1) (extendLattice (algebraMap R S) U) := by
  let W := smithWindow N U
  let V := Submodule.span S ((fun x p => algebraMap R S (x p)) '' (W : Set (Fin (2*N) × Fin r → R)))
  have hs := (window_rank_iff μ N U hU.1.1 hU.1.2.1).mp hU
  have hstable : V ≤ V.comap (windowShift N 1) := by
    rw [← Submodule.map_le_iff_le_comap, windowShift_extension]
    apply Submodule.span_mono
    apply Set.image_mono
    change (smithWindow N U).map (windowShift N 1) ≤ smithWindow N U
    rw [← smithWindow_shift N 1 U hU.1.2.1,
      window_eq_map, window_eq_map]
    exact Submodule.map_mono (Submodule.restrictScalars_mono R (shiftLattice_nat_le 1 U))
  have hrs (b : ℕ) (hb : b ≤ 2*N) : let P := V.map (windowShift N b)
      (∃ J, IsCompl P J) ∧
      ∀ p : PrimeSpectrum S, Module.rankAtStalk (R := S) P p = smithRank μ N b := by
    dsimp only [V]
    rw [windowShift_extension]
    exact ⟨split_baseChange _ (hs b hb).1,
      fun p => (split_baseChange_rank _ (hs b hb).1 p).trans ((hs b hb).2 _)⟩
  let v := (window_points_equiv (R := S) μ N).symm ⟨V, hstable, hrs⟩
  have hv : smithWindow N v.val = V := congrArg Subtype.val
    ((window_points_equiv (R := S) μ N).apply_symm_apply ⟨V, hstable, hrs⟩)
  have he := (window_extend_iff N (algebraMap R S) U v.val hU.1.1 hU.1.2.1
    v.prop.1.1 v.prop.1.2.1).mp hv
  rw [← he]
  exact v.prop

end BaseChangedWindow

section JetWindowSpan

attribute [local instance] strataLaurentScalarTower

private theorem jet_column (μ : Fin r → ℤ) (N : ℕ)
    (h : ∀ i, (μ i).natAbs ≤ N) (A : GL (Fin r) (PowerSeries R)) (j : Fin r) :
    let C := A.val.map (algebraMap _ (LaurentSeries R)) * monomialDiagonal μ
    let a : Fin (2*N) × Fin r → R := fun p => PowerSeries.coeff p.1.val (A.val p.2 j)
    truncate N (fun i => C i j) = windowShift N ((N : ℤ) + μ j).toNat a := by
  dsimp only
  funext ⟨k, i⟩
  have hh := h j
  let d := ((N : ℤ) + μ j).toNat
  have hd : (d : ℤ) = N + μ j := Int.toNat_of_nonneg (by omega)
  change (((A.val.map (algebraMap _ (LaurentSeries R)) * monomialDiagonal μ : Mat (LaurentSeries R) r)) i j).coeff
    ((k.val : ℤ) - N) = windowShift N d (fun p => PowerSeries.coeff p.1.val (A.val p.2 j)) (k,i)
  rw [monomialDiagonal, Matrix.mul_diagonal, Matrix.map_apply, mul_comm,
    HahnSeries.coeff_single_mul, one_mul, LaurentSeries.coe_algebraMap, PowerSeries.coeff_coe]
  have he : (k.val : ℤ) - N - μ j = (k.val : ℤ) - d := by omega
  rw [he]
  by_cases hk : d ≤ k.val
  · have hz : ¬ (k.val : ℤ) - d < 0 := by omega
    have he' : ((k.val : ℤ) - d).natAbs = k.val - d := by omega
    simp only [windowShift, coeffShift, LinearMap.pi_apply, hk, ite_true, LinearMap.proj_apply,
      hz, ite_false, he']
  · have hz : (k.val : ℤ) - d < 0 := by omega
    simp only [windowShift, coeffShift, LinearMap.pi_apply, hk, ite_false, LinearMap.zero_apply,
      hz, ite_true]

private theorem window_column_span (N : ℕ) (C : Mat (LaurentSeries R) r)
    (hu : seriesLattice C ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1)) :
    smithWindow N (seriesLattice C) = Submodule.span R (Set.range
      (fun p : Fin (2*N) × Fin r => windowShift N p.1.val
        (truncate N (fun i => C i p.2)))) := by
  let P := Submodule.span R (Set.range
    (fun p : Fin (2*N) × Fin r => windowShift N p.1.val
      (truncate N (fun i => C i p.2))))
  have hcol (j : Fin r) : (fun i => C i j) ∈ seriesLattice C :=
    Submodule.subset_span (Set.mem_range_self j)
  apply le_antisymm
  · rw [window_eq_map]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv⟩ := (mem_seriesLattice C x).mp hx
    have he : x = ∑ j, v j • (fun i => C i j) := by
      rw [← hv]
      funext i
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Finset.sum_apply,
        Algebra.smul_def, Pi.mul_apply, Pi.algebraMap_apply, mul_comm]
    rw [he, map_sum]
    refine P.sum_mem fun j _ => ?_
    rw [truncate_smul N (v j) _ (hu (hcol j))]
    exact P.sum_mem fun b hb => P.smul_mem _ (Submodule.subset_span
      (Set.mem_range_self ((⟨b, Finset.mem_range.mp hb⟩ : Fin (2*N)), j)))
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨b,j⟩, rfl⟩
    dsimp only
    rw [← truncate_shift N b.val _ (hu (hcol j)), window_eq_map]
    exact Submodule.mem_map_of_mem (shiftLattice_nat_le b.val (seriesLattice C)
      (Submodule.subset_span ⟨_, hcol j, rfl⟩))

private theorem jet_window (μ : Fin r → ℤ) (N : ℕ) (h : ∀ i, (μ i).natAbs ≤ N)
    (A : GL (Fin r) (PowerSeries R)) :
    let C := A.val.map (algebraMap _ (LaurentSeries R)) * monomialDiagonal μ
    let a (j : Fin r) (p : Fin (2*N) × Fin r) := PowerSeries.coeff p.1.val (A.val p.2 j)
    seriesLattice C ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1) →
    smithWindow N (seriesLattice C) = Submodule.span R (Set.range
      (fun p : Fin (2*N) × Fin r => windowShift N p.1.val
        (windowShift N ((N : ℤ) + μ p.2).toNat (a p.2)))) := by
  dsimp only
  intro hu
  rw [window_column_span N _ hu]
  congr 2
  funext ⟨b,j⟩
  rw [jet_column μ N h A j]

end JetWindowSpan
end Lattices

section FamilyJet

variable {R S : Type*} [CommRing R] [CommRing S] {ι : Type*} [Fintype ι]

-- Linear maps on a finite free module preserve coefficientwise congruences.
private theorem linearMap_congr (f : R →+* S) (g : Module.End R (ι → R))
    (x y : ι → R) (h : ∀ i, f (x i) = f (y i)) :
    ∀ i, f (g x i) = f (g y i) := by
  classical
  let b := Pi.basisFun R ι
  have he (z : ι → R) : g z = ∑ j, z j • g (b j) := by
    conv_lhs => rw [← b.sum_repr z]
    simp only [map_sum, map_smul, b, Pi.basisFun_repr]
  intro i
  rw [he x, he y]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, h]

-- For a surjective coefficient map the scalar-extended submodule consists of actual lifts.
private theorem span_image_lift (f : R →+* S) (hf : Function.Surjective f)
    (W : Submodule R (ι → R)) (v : ι → S)
    (hv : v ∈ Submodule.span S ((fun x i => f (x i)) '' (W : Set (ι → R)))) :
    ∃ w ∈ W, ∀ i, f (w i) = v i := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨w, hw, fun _ => rfl⟩
  | zero => exact ⟨0, W.zero_mem, fun _ => f.map_zero⟩
  | add v v' _ _ hv hv' =>
    obtain ⟨w, hw, he⟩ := hv
    obtain ⟨w', hw', he'⟩ := hv'
    exact ⟨w + w', W.add_mem hw hw', fun i => by
      simp only [Pi.add_apply, map_add, he, he']⟩
  | smul a v _ hv =>
    obtain ⟨w, hw, he⟩ := hv
    obtain ⟨b, rfl⟩ := hf a
    exact ⟨b • w, W.smul_mem b hw, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, he]⟩

-- Split image permits correcting a lift to an actual kernel vector.
private theorem kernel_lift (f : R →+* S) (hf : Function.Surjective f)
    (T : Module.End R (ι → R)) (W : Submodule R (ι → R))
    (hc : ∃ J, IsCompl (W.map T) J) (v : ι → S)
    (hv : v ∈ Submodule.span S ((fun x i => f (x i)) '' (W : Set (ι → R))))
    (hzero : ∀ w : ι → R, (∀ i, f (w i) = v i) → ∀ i, f (T w i) = 0) :
    ∃ w ∈ W, T w = 0 ∧ ∀ i, f (w i) = v i := by
  obtain ⟨w, hw, hwr⟩ := span_image_lift f hf W v hv
  obtain ⟨J, hJ⟩ := hc
  let P := W.map T
  let proj := P.projectionOnto J hJ
  have : Module.Projective R P := Module.Projective.of_split P.subtype proj
    (Submodule.projectionOnto_comp_subtype hJ)
  let F : W →ₗ[R] P := (T.comp W.subtype).codRestrict P fun x =>
    Submodule.mem_map_of_mem x.property
  have hF : Function.Surjective F := by
    intro x
    obtain ⟨a, ha, he⟩ := Submodule.mem_map.mp x.property
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  obtain ⟨s, hs⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF)
  let G := W.subtype.comp (s.comp proj)
  have hG (x : ι → R) : G x ∈ W := (s (proj x)).property
  have hTw : T w ∈ P := Submodule.mem_map_of_mem hw
  have hfix : T (G (T w)) = T w := by
    have e := LinearMap.congr_fun hs ⟨T w, hTw⟩
    rw [LinearMap.comp_apply, LinearMap.id_apply] at e
    have hp : proj (T w) = ⟨T w, hTw⟩ := Submodule.projectionOnto_apply_of_mem_left hJ hTw
    have he : F (s (proj (T w))) = ⟨T w, hTw⟩ := hp.symm ▸ e
    exact congrArg Subtype.val he
  have hz : ∀ i, f (G (T w) i) = 0 := by
    intro i
    have h := linearMap_congr f G (T w) 0
      (fun j => (hzero w hwr j).trans f.map_zero.symm) i
    simpa only [map_zero, Pi.zero_apply] using h
  refine ⟨w - G (T w), W.sub_mem hw (hG _), ?_, fun i => ?_⟩
  · rw [map_sub, hfix, sub_self]
  · simp only [Pi.sub_apply, map_sub, hz, sub_zero, hwr]

-- Generation of a summand can be checked on its residue-field image.
private theorem span_generation [IsLocalRing R]
    (W V : Submodule R (ι → R)) (hWV : V ≤ W) (hc : ∃ J, IsCompl W J)
    (hgen : Submodule.span (IsLocalRing.ResidueField R)
        ((fun x i => IsLocalRing.residue R (x i)) '' (W : Set (ι → R))) ≤
      Submodule.span (IsLocalRing.ResidueField R)
        ((fun x i => IsLocalRing.residue R (x i)) '' (V : Set (ι → R)))) : W = V := by
  classical
  obtain ⟨J, hJ⟩ := hc
  let pr := W.projection J hJ
  have hf : Module.Finite R W := Module.Finite.of_surjective
    (W.projectionOnto J hJ) (W.projectionOnto_surjective hJ)
  refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson
    (Module.Finite.iff_fg.mp hf) (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]) ?_) hWV
  intro w hw
  obtain ⟨v, hv, he⟩ := span_image_lift (IsLocalRing.residue R)
    IsLocalRing.residue_surjective V (fun i => IsLocalRing.residue R (w i))
    (hgen (Submodule.subset_span ⟨w, hw, rfl⟩))
  have hdiff : w - v ∈ W := W.sub_mem hw (hWV hv)
  let b := Pi.basisFun R ι
  have hexp : w - v = ∑ i, (w - v) i • pr (b i) := by
    calc
      w - v = pr (w - v) := (W.projection_apply_of_mem_left hJ hdiff).symm
      _ = _ := by
        conv_lhs => rw [← b.sum_repr (w-v)]
        simp only [map_sum, map_smul, b, Pi.basisFun_repr]
  have hI (i : ι) : (w - v) i ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp only [Pi.sub_apply, map_sub, he, sub_self]
  have hd : w - v ∈ IsLocalRing.maximalIdeal R • W := by
    rw [hexp]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hI i)
      (W.projection_apply_mem hJ (b i))
  exact Submodule.mem_sup.mpr ⟨v, hv, w - v, hd, by rw [add_comm, sub_add_cancel]⟩

end FamilyJet

section WindowJet

variable {R S : Type*} [CommRing R] [CommRing S] {r : ℕ}

private theorem coeffShift_map (f : R →+* S) (d b : ℕ)
    (x : Fin d × Fin r → R) :
    (fun p => f (coeffShift d b x p)) =
      coeffShift d b (fun p => f (x p)) := by
  funext ⟨k,i⟩
  by_cases h : b ≤ k.val <;>
    simp only [coeffShift, LinearMap.pi_apply, h, ite_true, ite_false,
      LinearMap.proj_apply, LinearMap.zero_apply, map_zero]

private theorem coeffShift_complement (d k : ℕ) (hk : k ≤ d)
    (x : Fin d × Fin r → R) :
    coeffShift d (d-k) (coeffShift d k x) = 0 := by
  funext ⟨b,i⟩
  simp only [coeffShift, LinearMap.pi_apply]
  by_cases hb : d-k ≤ b.val
  · have hn : ¬ k ≤ b.val - (d-k) := by have := b.isLt; omega
    simp only [hb, ite_true, LinearMap.proj_apply, LinearMap.pi_apply, hn, ite_false,
      LinearMap.zero_apply, Pi.zero_apply]
  · simp only [hb, ite_false, LinearMap.zero_apply, Pi.zero_apply]

-- Lift a single column of a residue-field jet, retaining the required integral
-- divisibility and lattice membership. Works over every surjective ring map.
private theorem lift_jet_column (f : R →+* S) (hf : Function.Surjective f)
    (d k : ℕ) (hk : k ≤ d) (W : Submodule R (Fin d × Fin r → R))
    (hc : ∃ J, IsCompl (W.map (coeffShift d (d-k))) J)
    (a : Fin d × Fin r → S)
    (ha : coeffShift d k a ∈ Submodule.span S
      ((fun x p => f (x p)) '' (W : Set (Fin d × Fin r → R)))) :
    ∃ a' : Fin d × Fin r → R,
      (∀ p, f (a' p) = a p) ∧ coeffShift d k a' ∈ W := by
  obtain ⟨w, hw, hz, he⟩ := kernel_lift f hf
    (coeffShift d (d-k)) W hc (coeffShift d k a) ha (fun x hx => by
      intro i
      have e := congrFun (coeffShift_map f d (d-k) x) i
      rw [show (fun p => f (x p)) = coeffShift d k a from funext hx,
        coeffShift_complement d k hk] at e
      exact e)
  choose v hv using fun p => hf (a p)
  let a' (p : Fin d × Fin r) : R :=
    if h : p.1.val + k < d then w (⟨p.1.val + k, h⟩, p.2) else v p
  refine ⟨a', ?_, ?_⟩
  · rintro ⟨b,i⟩
    by_cases h : b.val + k < d
    · simp only [a', dite_eq_left h, he, coeffShift, LinearMap.pi_apply,
        show k ≤ b.val + k by omega, ite_true, LinearMap.proj_apply]
      exact congrArg a (Prod.ext (Fin.ext (Nat.add_sub_cancel _ _)) rfl)
    · simp only [a', dite_eq_right h, hv]
  · suffices e : coeffShift d k a' = w by rw [e]; exact hw
    funext ⟨b,i⟩
    by_cases h : k ≤ b.val
    · have hh : b.val - k + k < d := by have := b.isLt; omega
      simp only [coeffShift, LinearMap.pi_apply, h, ite_true, LinearMap.proj_apply,
        a', dite_eq_left hh]
      exact congrArg w (Prod.ext (Fin.ext (Nat.sub_add_cancel h)) rfl)
    · have hh : b.val + (d-k) < d := by omega
      have e := congrFun hz (⟨b.val + (d-k), hh⟩, i)
      simp only [coeffShift, LinearMap.pi_apply, show d-k ≤ b.val + (d-k) by omega,
        ite_true, LinearMap.proj_apply, Pi.zero_apply] at e
      have ee : w (⟨b.val + (d-k) - (d-k), by omega⟩, i) = w (b,i) :=
        congrArg w (Prod.ext (Fin.ext (Nat.add_sub_cancel _ _)) rfl)
      rw [ee] at e
      simp only [coeffShift, LinearMap.pi_apply, h, ite_false, LinearMap.zero_apply, e]

-- The local orbit lift for a finite coefficient window, assuming the residue
-- field diagonal generators and their translates under shift are given.
private theorem lift_local_jet [IsLocalRing R]
    (d : ℕ) (hd : 0 < d) (k : Fin r → ℕ) (hk : ∀ j, k j ≤ d)
    (W : Submodule R (Fin d × Fin r → R))
    (hW : ∃ J, IsCompl W J)
    (hstable : ∀ b, W ≤ W.comap (coeffShift d b))
    (hc : ∀ j, ∃ J, IsCompl (W.map (coeffShift d (d-k j))) J)
    (a : Fin r → Fin d × Fin r → IsLocalRing.ResidueField R)
    (ha : ∀ j, coeffShift d (k j) (a j) ∈ Submodule.span (IsLocalRing.ResidueField R)
      ((fun x p => IsLocalRing.residue R (x p)) '' (W : Set (Fin d × Fin r → R))))
    (hgen : Submodule.span (IsLocalRing.ResidueField R) (Set.range (fun p : Fin d × Fin r =>
      coeffShift d p.1.val (coeffShift d (k p.2) (a p.2)))) =
      Submodule.span (IsLocalRing.ResidueField R) ((fun x p => IsLocalRing.residue R (x p)) ''
        (W : Set (Fin d × Fin r → R))))
    (hunit : (Matrix.of fun i j : Fin r => a j (⟨0, hd⟩, i)).det ≠ 0) :
    ∃ a' : Fin r → Fin d × Fin r → R,
      (∀ j p, IsLocalRing.residue R (a' j p) = a j p) ∧
      IsUnit (Matrix.of fun i j : Fin r => a' j (⟨0, hd⟩, i)).det ∧
      W = Submodule.span R (Set.range (fun p : Fin d × Fin r =>
        coeffShift d p.1.val (coeffShift d (k p.2) (a' p.2)))) := by
  choose a' ha' hw using fun j => lift_jet_column (IsLocalRing.residue R)
    IsLocalRing.residue_surjective d (k j) (hk j) W (hc j) (a j) (ha j)
  refine ⟨a', ha', ?_, ?_⟩
  · apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [RingHom.map_det]
    have e : (IsLocalRing.residue R).mapMatrix
        (Matrix.of fun i j : Fin r => a' j (⟨0, hd⟩, i)) = Matrix.of fun i j : Fin r => a j (⟨0, hd⟩, i) :=
      Matrix.ext fun i j => ha' j _
    rwa [e]
  · let V := Submodule.span R (Set.range (fun p : Fin d × Fin r =>
      coeffShift d p.1.val (coeffShift d (k p.2) (a' p.2))))
    have hVW : V ≤ W := Submodule.span_le.mpr (by
      rintro _ ⟨p, rfl⟩
      exact hstable _ (hw p.2))
    apply span_generation W V hVW hW
    rw [← hgen]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    apply Submodule.subset_span
    refine ⟨coeffShift d p.1.val (coeffShift d (k p.2) (a' p.2)),
      Submodule.subset_span (Set.mem_range_self p), ?_⟩
    dsimp only
    rw [coeffShift_map, coeffShift_map, show (fun i =>
      IsLocalRing.residue R (a' p.2 i)) = a p.2 from funext (ha' p.2)]

-- Realize every such lifted array by an invertible matrix over R[[z]].
private theorem realize_jet (d : ℕ) (hd : 0 < d)
    (a : Fin r → Fin d × Fin r → R)
    (hu : IsUnit (Matrix.of fun i j : Fin r => a j (⟨0, hd⟩, i)).det) :
    ∃ A : GL (Fin r) (PowerSeries R), ∀ j (p : Fin d × Fin r),
      PowerSeries.coeff p.1.val (A.val p.2 j) = a j p := by
  let P : Matrix (Fin r) (Fin r) (PowerSeries R) := fun i j =>
    PowerSeries.mk fun n => if h : n < d then a j (⟨n,h⟩, i) else 0
  have hP : IsUnit P.det := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [PowerSeries.constantCoeff.map_det P]
    have he : P.map PowerSeries.constantCoeff =
        Matrix.of fun i j : Fin r => a j (⟨0, hd⟩, i) := by
      ext i j
      change PowerSeries.constantCoeff (P i j) = a j (⟨0,hd⟩,i)
      simp only [P, PowerSeries.constantCoeff_mk, hd, dite_eq_left]
    change IsUnit (P.map PowerSeries.constantCoeff).det
    rw [he]
    exact hu
  let A := Matrix.GeneralLinearGroup.mk'' P hP
  refine ⟨A, fun j p => ?_⟩
  change PowerSeries.coeff p.1.val (P p.2 j) = a j p
  simp only [P, PowerSeries.coeff_mk, p.1.isLt, dite_eq_left]

end WindowJet

section LocalSmithOrbit

attribute [local instance] strataLaurentScalarTower

variable {R : Type u} [CommRing R] [IsLocalRing R] {r : ℕ}

/-- The translated diagonal lies within the bounds over every coefficient ring. -/
private theorem family_translate_bounds (μ : Fin r → ℤ) (N : ℕ)
    (h : ∀ i, (μ i).natAbs ≤ N) (A : GL (Fin r) (PowerSeries R)) :
    let C := A.val.map (algebraMap _ (LaurentSeries R)) * monomialDiagonal μ
    shiftLattice N (seriesLattice 1) ≤ seriesLattice C ∧
      seriesLattice C ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1) := by
  dsimp only
  rw [seriesLattice_mul_left, shiftLattice_standard, shiftLattice_standard]
  constructor
  · rw [← seriesLattice_diagonal_standard_map A (N : ℤ)]
    apply Submodule.map_mono
    intro x hx
    exact (seriesLattice_diagonal_coeff _ _).2 fun i k hk =>
      (seriesLattice_diagonal_coeff _ _).1 hx i k (by have := h i; omega)
  · rw [← seriesLattice_diagonal_standard_map A (-(N : ℤ))]
    apply Submodule.map_mono
    intro x hx
    exact (seriesLattice_diagonal_coeff _ _).2 fun i k hk =>
      (seriesLattice_diagonal_coeff _ _).1 hx i k (by have := h i; omega)

/-- Lift the diagonal orbit presentation from fields to all local coefficient rings. -/
theorem local_smith_orbit (μ : Fin r → ℤ) (N : ℕ)
    (field_orbit : ∀ {K : Type u} [Field K] (V : Lat K r),
      smithStratum μ N (seriesLattice 1) V →
      ∃ A : GL (Fin r) (PowerSeries K),
        seriesLattice (A.val.map (algebraMap _ (LaurentSeries K)) * monomialDiagonal μ) = V)
    (h : ∀ i, (μ i).natAbs ≤ N) (U : Lat R r)
    (hU : smithStratum μ N (seriesLattice 1) U) :
    ∃ A : GL (Fin r) (PowerSeries R),
      seriesLattice (A.val.map (algebraMap _ (LaurentSeries R)) * monomialDiagonal μ) = U := by
  by_cases hN : N = 0
  · subst N
    have hμ0 : μ = 0 := funext fun i => by
      rw [Pi.zero_apply]
      have := h i
      omega
    rw [hμ0]
    refine ⟨1, ?_⟩
    rw [monomialDiagonal_zero, mul_one, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
    have hl := hU.1.1
    have hu := hU.1.2.1
    rw [shiftLattice_standard, Nat.cast_zero] at hl
    rw [shiftLattice_standard, Nat.cast_zero, neg_zero] at hu
    rw [show (fun _ : Fin r => (0 : ℤ)) = 0 from rfl, monomialDiagonal_zero] at hl hu
    exact le_antisymm hl hu
  let K := IsLocalRing.ResidueField R
  let f := IsLocalRing.residue R
  let : Algebra R K := f.toAlgebra
  let V := extendLattice f U
  have hV : smithStratum μ N (seriesLattice 1) V := stratum_extend μ N U hU
  obtain ⟨A, hVe⟩ := field_orbit V hV
  let d := 2*N
  have hd : 0 < d := by omega
  let k (j : Fin r) := ((N : ℤ) + μ j).toNat
  have hk (j : Fin r) : k j ≤ d := by dsimp [k, d]; have := h j; omega
  let W := smithWindow N U
  let a (j : Fin r) (p : Fin d × Fin r) := PowerSeries.coeff p.1.val (A.val p.2 j)
  have hr : smithWindow N V = Submodule.span K ((fun x p => f (x p)) ''
      (W : Set (Fin d × Fin r → R))) := window_map_extend N f U hU.1.2.1
  have hs := (window_rank_iff μ N U hU.1.1 hU.1.2.1).mp hU
  have hW := (hs 0 (Nat.zero_le _)).1
  rw [windowShift_zero, Submodule.map_id] at hW
  have hstable (b : ℕ) : W ≤ W.comap (coeffShift d b) := by
    change W ≤ W.comap (windowShift N b)
    rw [← Submodule.map_le_iff_le_comap, ← smithWindow_shift N b U hU.1.2.1,
      window_eq_map, show W = smithWindow N U from rfl, window_eq_map]
    exact Submodule.map_mono (Submodule.restrictScalars_mono R (shiftLattice_nat_le b U))
  have hc (j : Fin r) : ∃ J, IsCompl (W.map (coeffShift d (d-k j))) J :=
    (hs (d-k j) (Nat.sub_le _ _)).1
  have hspan : smithWindow N V = Submodule.span K (Set.range (fun p : Fin d × Fin r =>
      coeffShift d p.1.val (coeffShift d (k p.2) (a p.2)))) := by
    rw [← hVe]
    exact jet_window μ N h A (hVe.symm ▸ hV.1.2.1)
  have hgen := hspan.symm.trans hr
  have ha (j : Fin r) : coeffShift d (k j) (a j) ∈ Submodule.span K
      ((fun x p => f (x p)) '' (W : Set (Fin d × Fin r → R))) := by
    rw [← hgen]
    have he : coeffShift d 0 = (LinearMap.id : Module.End K (Fin d × Fin r → K)) :=
      windowShift_zero N
    have hm := Submodule.subset_span (R := K) (Set.mem_range_self ((⟨0, hd⟩ : Fin d), j) : _ ∈ Set.range
      (fun p : Fin d × Fin r => coeffShift d p.1.val (coeffShift d (k p.2) (a p.2))))
    rwa [he, LinearMap.id_apply] at hm
  have hunit : (Matrix.of fun i j : Fin r => a j (⟨0,hd⟩,i)).det ≠ 0 := by
    have e : (Matrix.of fun i j : Fin r => a j (⟨0,hd⟩,i)) = A.val.map PowerSeries.constantCoeff := by
      ext i j
      exact PowerSeries.coeff_zero_eq_constantCoeff_apply _
    have e' := (PowerSeries.constantCoeff (R := K)).map_det A.val
    change PowerSeries.constantCoeff A.val.det = (A.val.map PowerSeries.constantCoeff).det at e'
    rw [e, ← e']
    exact (PowerSeries.isUnit_iff_constantCoeff.mp (Matrix.isUnits_det_units A)).ne_zero
  obtain ⟨a', _, hu, hspan'⟩ := lift_local_jet d hd k hk W hW hstable hc a ha hgen hunit
  obtain ⟨B, hB⟩ := realize_jet d hd a' hu
  refine ⟨B, ?_⟩
  let L := seriesLattice (B.val.map (algebraMap _ (LaurentSeries R)) * monomialDiagonal μ)
  have hL := family_translate_bounds μ N h B
  have hwin : smithWindow N L = W := by
    rw [jet_window μ N h B hL.2, hspan']
    congr 2
    funext ⟨b,j⟩
    congr 2
    exact funext (hB j)
  change smithWindow N L = smithWindow N U at hwin
  apply le_antisymm
  · intro x hx
    exact (window_mem_iff N U hU.1.1 hU.1.2.1 x (hL.2 hx)).1
      (hwin ▸ (window_mem_iff N L hL.1 hL.2 x (hL.2 hx)).2 hx)
  · intro x hx
    exact (window_mem_iff N L hL.1 hL.2 x (hU.1.2.1 hx)).1
      (hwin.symm ▸ (window_mem_iff N U hU.1.1 hU.1.2.1 x (hU.1.2.1 hx)).2 hx)

end LocalSmithOrbit

section Transport

variable {R : Type u} [CommRing R] {r : ℕ}
attribute [local instance] strataLaurentScalarTower

private theorem transport_complement
    (e : (Fin r → LaurentSeries R) ≃ₗ[PowerSeries R] (Fin r → LaurentSeries R))
    (T H L : Lat R r)
    (h : ∃ J, latticeImage T L ⊓ J = ⊥ ∧ latticeImage T L ⊔ J = latticeImage H L) :
    let I := latticeImage (T.map e.toLinearMap) (L.map e.toLinearMap)
    ∃ J, I ⊓ J = ⊥ ∧ I ⊔ J = latticeImage (H.map e.toLinearMap) (L.map e.toLinearMap) := by
  let e₀ := e.restrictScalars R
  let V := Submodule.span R (L : Set (Fin r → LaurentSeries R))
  let W := Submodule.span R (L.map e.toLinearMap : Set (Fin r → LaurentSeries R))
  have hmap (P : Lat R r) : (Submodule.span R (P : Set (Fin r → LaurentSeries R))).map e₀.toLinearMap =
      Submodule.span R (P.map e.toLinearMap : Set (Fin r → LaurentSeries R)) := by
    rw [Submodule.map_span]
    rfl
  have hV : V.map e₀.toLinearMap = W := hmap L
  let q := Submodule.Quotient.equiv V W e₀ hV
  have hq : q.toLinearMap.comp V.mkQ = W.mkQ.comp e₀.toLinearMap :=
    Submodule.mapQ_mkQ _ _ _ (h := Submodule.map_le_iff_le_comap.mp hV.le)
  have he (P : Lat R r) : (latticeImage P L).map q.toLinearMap =
      latticeImage (P.map e.toLinearMap) (L.map e.toLinearMap) := by
    change ((Submodule.span R (P : Set (Fin r → LaurentSeries R))).map V.mkQ).map _ =
      (Submodule.span R (P.map e.toLinearMap : Set (Fin r → LaurentSeries R))).map W.mkQ
    rw [← Submodule.map_comp, hq, Submodule.map_comp, hmap]
  obtain ⟨J,hJ,hJ'⟩ := h
  dsimp only
  refine ⟨J.map q.toLinearMap, ?_, ?_⟩
  · rw [← he, ← Submodule.map_inf _ q.injective, hJ, Submodule.map_bot]
  · rw [← he, ← Submodule.map_sup, hJ', he]

private theorem transport_stratum (μ : Fin r → ℤ) (N : ℕ)
    (e : (Fin r → LaurentSeries R) ≃ₗ[PowerSeries R] (Fin r → LaurentSeries R))
    (hfix : ∀ d, (shiftLattice d (seriesLattice 1)).map e.toLinearMap =
      shiftLattice d (seriesLattice 1))
    (U : Lat R r)
    (hshift : ∀ b : ℕ, shiftLattice b (U.map e.toLinearMap) = (shiftLattice b U).map e.toLinearMap)
    (h : smithStratum μ N (seriesLattice 1) U) :
    smithStratum μ N (seriesLattice 1) (U.map e.toLinearMap) := by
  let L := shiftLattice N (seriesLattice (R := R) (1 : Mat (LaurentSeries R) r))
  let H := shiftLattice (-(N : ℤ)) (seriesLattice (R := R) (1 : Mat (LaurentSeries R) r))
  have hl : L.map e.toLinearMap = L := hfix _
  have hh : H.map e.toLinearMap = H := hfix _
  have h₁ : latticeImage U L ≃ₗ[R] latticeImage (U.map e.toLinearMap) L := by
    have a := latticeImage_equiv_map e U L
    rwa [hl] at a
  have h₂ : latticeImage H U ≃ₗ[R] latticeImage H (U.map e.toLinearMap) := by
    have a := latticeImage_equiv_map e H U
    rwa [hh] at a
  obtain ⟨⟨hL, hH, hf, hp, hf', hp'⟩, hr⟩ := h
  refine ⟨⟨hl.ge.trans (Submodule.map_mono hL),
    (Submodule.map_mono hH).trans hh.le, Module.Finite.equiv h₁,
    Module.Projective.of_equiv' h₁, Module.Finite.equiv h₂, Module.Projective.of_equiv' h₂⟩, ?_⟩
  intro b hb
  have hc := transport_complement e (shiftLattice b U) H L (hr b hb).1
  have a := latticeImage_equiv_map e (shiftLattice b U) L
  rw [hl, hh, ← hshift] at hc
  rw [hl, ← hshift] at a
  exact ⟨hc, fun p => (congrFun (Module.rankAtStalk_eq_of_equiv a) p).symm.trans ((hr b hb).2 p)⟩

/-- Positive loops carry the diagonal point to points of the same split rank locus
even over nonreduced coefficient rings. -/
theorem translate_stratum (μ : Fin r → ℤ) (N : ℕ) (A : GL (Fin r) (PowerSeries R))
    (hd : smithStratum μ N (seriesLattice 1) (seriesLattice (R := R) (monomialDiagonal μ))) :
    smithStratum μ N (seriesLattice 1)
      (seriesLattice (A.val.map (algebraMap _ (LaurentSeries R)) * monomialDiagonal μ)) := by
  let ι := algebraMap (PowerSeries R) (LaurentSeries R)
  let e := ((Matrix.GeneralLinearGroup.map ι A).toLin.toLinearEquiv).restrictScalars (PowerSeries R)
  have he : e.toLinearMap = (A.val.map ι).mulVecLin.restrictScalars (PowerSeries R) := rfl
  rw [seriesLattice_mul_left, ← he]
  refine transport_stratum μ N e (fun d => ?_) _ (fun b => ?_) hd
  · rw [shiftLattice_standard, he]
    exact seriesLattice_diagonal_standard_map A d
  · rw [he, ← seriesLattice_mul_left, shiftLattice_seriesLattice, shiftLattice_seriesLattice,
      ← seriesLattice_mul_left, ← mul_assoc, monomialDiagonal_const_commute, mul_assoc]

end Transport

section JetCoordinates

variable {R S : Type u} [CommRing R] [CommRing S] {r m : ℕ}

local notation "Loop" R:max r:max => GL (Fin r) (PowerSeries R)

/-- The order m+1 jet group as the principal open where the constant matrix
is invertible. The other m coefficient matrices are unrestricted. -/
@[expose] def jetOpen (R : Type u) [CommRing R] (r m : ℕ) :=
  {x : Fin r × Fin r × Fin (m+1) → R //
    IsUnit (Matrix.of fun i j : Fin r => x (i, j, 0)).det}

/-- Change of coefficients on the principal open. -/
def jetMap (f : R →+* S) (x : jetOpen R r m) : jetOpen S r m :=
  ⟨fun a => f (x.val a), by
    have h := x.property.map f
    rw [RingHom.map_det] at h
    exact h⟩

/-- The map of the principal open acts coordinatewise. -/
theorem jetMap_val (f : R →+* S) (x : jetOpen R r m) (i : Fin r × Fin r × Fin (m+1)) :
    (jetMap f x).val i = f (x.val i) := by rfl

/-- Coefficients of an invertible power series matrix through degree m. -/
def jetPoint (m : ℕ) (A : Loop R r) : jetOpen R r m :=
  ⟨fun a => PowerSeries.coeff a.2.2.val (A.val a.1 a.2.1), by
    have h := PowerSeries.isUnit_iff_constantCoeff.mp (Matrix.isUnits_det_units A)
    rw [RingHom.map_det] at h
    simp only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff]
    exact h⟩

/-- Taking the coefficient array commutes with any map of rings. -/
theorem jetPoint_map (m : ℕ) (f : R →+* S) (A : Loop R r) :
    jetMap f (jetPoint m A) = jetPoint m (Matrix.GeneralLinearGroup.map (PowerSeries.map f) A) := by
  apply Subtype.ext
  funext a
  exact (PowerSeries.coeff_map f a.2.2.val (A.val a.1 a.2.1)).symm

/-- Every point of this open is the truncation of an invertible matrix. -/
theorem jetPoint_surjective (m : ℕ) : Function.Surjective (jetPoint (R := R) (r := r) m) := by
  intro x
  obtain ⟨A,hA⟩ := realize_jet (m+1) (Nat.succ_pos _)
    (fun j p => x.val (p.2,j,p.1)) x.property
  exact ⟨A, Subtype.ext (funext fun a => hA _ (a.2.2,a.1))⟩

private theorem jetPoint_eq (m : ℕ) (A B : Loop R r) :
    jetPoint m A = jetPoint m B ↔ frameJet (m+1) A = frameJet (m+1) B := by
  rw [frameJet_coeff_iff]
  exact ⟨fun h i j k hk => congrFun (congrArg Subtype.val h) (i,j,⟨k,hk⟩),
    fun h => Subtype.ext (funext fun a => h _ _ _ a.2.2.isLt)⟩

/-- A choice of lift used only for computations independent of the lift. -/
def jetLift (x : jetOpen R r m) : Loop R r := (jetPoint_surjective m x).choose

/-- Truncating the chosen lift recovers the jet. -/
theorem jetLift_eq (x : jetOpen R r m) : jetPoint m (jetLift x) = x :=
  (jetPoint_surjective m x).choose_spec

/-- Left translation by the inverse of a jet. -/
def jetDiff (x y : jetOpen R r m) := jetPoint m ((jetLift x)⁻¹ * jetLift y)

/-- Translation is independent of the chosen lifts of the jets. -/
theorem jetDiff_point (m : ℕ) (A B : Loop R r) :
    jetDiff (jetPoint m A) (jetPoint m B) = jetPoint m (A⁻¹ * B) := by
  have h (C : Loop R r) := (jetPoint_eq m _ C).mp (jetLift_eq (jetPoint m C))
  rw [jetDiff, jetPoint_eq, map_mul, map_inv, h, h, map_mul, map_inv]

/-- Translation is a permutation over every coefficient algebra. -/
theorem jetDiff_bijective (x : jetOpen R r m) : Function.Bijective (jetDiff x) := by
  obtain ⟨A,rfl⟩ := jetPoint_surjective m x
  constructor
  · intro y z
    obtain ⟨B,rfl⟩ := jetPoint_surjective m y
    obtain ⟨C,rfl⟩ := jetPoint_surjective m z
    rw [jetDiff_point, jetDiff_point, jetPoint_eq, jetPoint_eq, map_mul, map_mul]
    exact mul_left_cancel
  · intro y
    obtain ⟨B,rfl⟩ := jetPoint_surjective m y
    exact ⟨jetPoint m (A * B), by rw [jetDiff_point, inv_mul_cancel_left]⟩

/-- Translation commutes with base change in both variables. -/
theorem jetDiff_map (f : R →+* S) (x y : jetOpen R r m) :
    jetMap f (jetDiff x y) = jetDiff (jetMap f x) (jetMap f y) := by
  obtain ⟨A,rfl⟩ := jetPoint_surjective m x
  obtain ⟨B,rfl⟩ := jetPoint_surjective m y
  rw [jetDiff_point, jetPoint_map, jetPoint_map, jetPoint_map, jetDiff_point, map_mul, map_inv]

/-- The linear equations defining the jet stabilizer. -/
def jetCut (m : ℕ) (d : Fin r → Fin r → ℕ) : Finset (Fin r × Fin r × Fin (m+1)) :=
  Finset.univ.filter fun a => a.2.2.val < d a.1 a.2.1

/-- Entrywise divisibility means that precisely the prescribed coefficients must vanish. -/
theorem jetCut_iff (m : ℕ) (d : Fin r → Fin r → ℕ) (hd : ∀ i j, d i j < m+1) (A : Loop R r) :
    (∀ i j, PowerSeries.X ^ d i j ∣ A.val i j) ↔
      ∀ a ∈ jetCut m d, (jetPoint m A).val a = 0 := by
  simp only [PowerSeries.X_pow_dvd_iff, jetCut, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h a ha => h _ _ _ ha, fun h i j k hk => h (i,j,⟨k,hk.trans (hd i j)⟩) hk⟩

/-- Count the independent coordinates set to zero. -/
theorem jetCut_card (m : ℕ) (d : Fin r → Fin r → ℕ) (hd : ∀ i j, d i j < m+1) :
    (jetCut m d).card = ∑ i, ∑ j, d i j := by
  rw [jetCut, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  have e : (Finset.univ.filter fun b : Fin (m+1) => b.val < d i j) =
      Finset.Iio (⟨d i j,hd i j⟩ : Fin (m+1)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    rfl
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, e, Fin.card_Iio]

end JetCoordinates

end SmithAux

end Masullo.PartIV.Shtukas
