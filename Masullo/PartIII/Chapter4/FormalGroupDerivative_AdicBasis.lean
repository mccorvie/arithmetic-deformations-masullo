module

public import Masullo.PartIII.Chapter4.FormalGroupDerivative_PrincipalQuotient
import Masullo.PartIII.Chapter4.FormalGroupDerivative_AdicBasis_Imports

/-! Adic bases and scalar extraction for Complete, (III.4.1.3.1–2), p. 308. -/

public section

noncomputable section

namespace Masullo.ADIII.FormalGroupDerivativeAux

open Finsupp Submodule
open scoped Pointwise

section CoefficientExtraction

variable {B T : Type*} [CommRing B] [CommRing T] {I : Ideal T} [IsHausdorff I T]

/-- A dense family with its normalized coordinate functionals in a principal-adic module. -/
structure AdicBasis (ι : Type*) {T : Type*} [CommRing T] (I : Ideal T)
    (L : Type*) [AddCommGroup L] [Module T L] where
  b : ι → L
  coord : ι → L →ₗ[T] T
  dense : Function.Surjective ((I • ⊤ : Submodule T L).mkQ ∘ₗ linearCombination T b)
  coord_b_self : ∀ i, coord i (b i) = 1
  coord_b_ne : ∀ {i j}, i ≠ j → coord i (b j) = 0

-- Lift any residue basis by using bijectivity on adic completions.
private theorem adicBasis_of_residue
    {ι L : Type*} [AddCommGroup L] [Module T L] (h : T)
    [IsAdicComplete (Ideal.span {h}) T] [IsAdicComplete (Ideal.span {h}) L]
    (hreg : IsSMulRegular L h) (b : ι → L)
    (hb : Function.Bijective ((linearCombination T b).reduceModIdeal (Ideal.span {h}))) :
    ∃ B' : AdicBasis ι (Ideal.span {h}) L, B'.b = b := by
  classical
  let J : Ideal T := Ideal.span {h}
  let l := linearCombination T b
  have hdense : Function.Surjective ((J • ⊤ : Submodule T L).mkQ ∘ₗ l) := by
    intro y
    obtain ⟨x, hx⟩ := hb.surjective y
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
    exact ⟨z, hx⟩
  have hinj (n : ℕ) (x : ι →₀ T) (hx : ∃ y : L, l x = h ^ n • y) :
      ∃ z : ι →₀ T, x = h ^ n • z := by
    induction n generalizing x with
    | zero => exact ⟨x, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := hx
      obtain ⟨z, hz⟩ := ih x ⟨h • y, by rw [hy, pow_succ, mul_smul]⟩
      have hlz : l z = h • y := by
        apply hreg.pow n
        change h ^ n • l z = h ^ n • (h • y)
        rw [← map_smul, ← hz, hy, pow_succ, mul_smul]
      have hm : l z ∈ (J • ⊤ : Submodule T L) := by
        rw [← pow_one J, mem_principal_pow]
        exact ⟨y, by rw [pow_one, hlz]⟩
      have hz₀ : (l.reduceModIdeal J) (Submodule.Quotient.mk z) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hm
      have hz' : (Submodule.Quotient.mk z : (ι →₀ T) ⧸ (J • ⊤ : Submodule T (ι →₀ T))) = 0 :=
        hb.injective (hz₀.trans (map_zero _).symm)
      have hzmem := (Submodule.Quotient.mk_eq_zero _).mp hz'
      rw [← pow_one J, mem_principal_pow] at hzmem
      obtain ⟨w, hw⟩ := hzmem
      exact ⟨w, by rw [hz, hw, pow_one, ← mul_smul, ← pow_succ]⟩
  have hlevel (n : ℕ) : Function.Injective (l.reduceModIdeal (J ^ n)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
    change l.reduceModIdeal (J ^ n) (Submodule.Quotient.mk z) = 0 at hx
    rw [LinearMap.reduceModIdeal_apply, Submodule.Quotient.mk_eq_zero, mem_principal_pow] at hx
    change (Submodule.Quotient.mk z : (ι →₀ T) ⧸ (J ^ n • ⊤ : Submodule T (ι →₀ T))) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((mem_principal_pow h n z).mpr (hinj n z hx))
  have hmap : Function.Injective (AdicCompletion.map J l) := by
    intro x y hxy
    apply AdicCompletion.ext
    intro n
    exact hlevel n (congrArg (fun z : AdicCompletion J L ↦ z.val n) hxy)
  let e := LinearEquiv.ofBijective ((AdicCompletion.map J l).restrictScalars T)
    ⟨hmap, AdicCompletion.map_surjective_of_mkQ_comp_surjective hdense⟩
  let coord (i : ι) : L →ₗ[T] T :=
    (AdicCompletion.ofLinearEquiv J T).symm.toLinearMap ∘ₗ
      (AdicCompletion.map J (Finsupp.lapply i)).restrictScalars T ∘ₗ e.symm.toLinearMap ∘ₗ
        AdicCompletion.of J L
  have he (i : ι) : e (AdicCompletion.of J (ι →₀ T) (Finsupp.single i 1)) =
      AdicCompletion.of J L (b i) := by
    change AdicCompletion.map J l (AdicCompletion.of J (ι →₀ T) (Finsupp.single i 1)) = _
    rw [AdicCompletion.map_of, Finsupp.linearCombination_single, one_smul]
  have hc (i j : ι) : coord i (b j) = Finsupp.single j (1 : T) i := by
    simp only [coord, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← he j,
      LinearEquiv.symm_apply_apply, LinearMap.restrictScalars_apply, AdicCompletion.map_of, Finsupp.lapply_apply,
      AdicCompletion.ofLinearEquiv_symm_of]
  refine ⟨{ b := b, coord := coord, dense := ?_, coord_b_self := ?_, coord_b_ne := ?_ }, rfl⟩
  · exact hdense
  · intro i
    rw [hc, Finsupp.single_eq_same]
  · intro i j hij
    rw [hc, Finsupp.single_eq_of_ne hij]

private theorem adicBasis_hom_ext
    {ι L N : Type*} [AddCommGroup L] [Module T L] [AddCommGroup N] [Module T N] [IsHausdorff I N]
    (b : AdicBasis ι I L) {f g : L →ₗ[T] N} (h : ∀ i, f (b.b i) = g (b.b i)) : f = g := by
  let l := linearCombination T b.b
  have hfg : f.comp l = g.comp l := by
    apply Finsupp.lhom_ext
    intro i t
    simp only [l, LinearMap.comp_apply, linearCombination_single, map_smul, h]
  have hl : Function.Surjective (AdicCompletion.map I l) :=
    AdicCompletion.map_surjective_of_mkQ_comp_surjective b.dense
  apply LinearMap.ext
  intro y
  apply AdicCompletion.of_injective I N
  obtain ⟨q, hq⟩ := hl (AdicCompletion.of I L y)
  have he : AdicCompletion.map I f (AdicCompletion.map I l q) =
      AdicCompletion.map I g (AdicCompletion.map I l q) :=
    (AdicCompletion.map_comp_apply (I := I) l f q).trans
      ((congrArg (fun j ↦ AdicCompletion.map I j q) hfg).trans
        (AdicCompletion.map_comp_apply (I := I) l g q).symm)
  rw [hq, AdicCompletion.map_of, AdicCompletion.map_of] at he
  exact he

-- The coefficient argument after constructing the two adic bases.
/-- The line and plane coefficient identities force a unital ring homomorphism on scalars. -/
theorem extract_from_coefficients
    {L P : Type*} [AddCommGroup L] [Module T L] [AddCommGroup P] [Module T P]
    (line : AdicBasis ℕ I L) (plane : AdicBasis (ℕ × ℕ) I P)
    (scaled : B → L →ₗ[T] L) (powered : ℕ → L →ₗ[T] L)
    (horizontal vertical diagonal : P →ₗ[T] L) (sumValue : B → B → P)
    (hzero : scaled 0 (line.b 1) = 0)
    (hone : scaled 1 (line.b 1) = line.b 1)
    (hcomp : ∀ a b : B, scaled (a * b) (line.b 1) = scaled a (scaled b (line.b 1)))
    (hpower : ∀ n m, powered n (line.b m) = line.b (n * m))
    (hscale : ∀ (a : B) n, scaled a (line.b n) = powered n (scaled (a ^ n) (line.b 1)))
    (hh : ∀ i j, horizontal (plane.b (i, j)) = if j = 0 then line.b i else 0)
    (hv : ∀ i j, vertical (plane.b (i, j)) = if i = 0 then line.b j else 0)
    (hd : ∀ i j, diagonal (plane.b (i, j)) = line.b (i + j))
    (hsh : ∀ a b, horizontal (sumValue a b) = scaled a (line.b 1))
    (hsv : ∀ a b, vertical (sumValue a b) = scaled b (line.b 1))
    (hsd : ∀ a b, diagonal (sumValue a b) = scaled (a + b) (line.b 1)) :
    ∃ lam : B →+* T, ∀ a, lam a = line.coord 1 (scaled a (line.b 1)) := by
  let coefficient (a : B) := line.coord 1 (scaled a (line.b 1))
  have hp (n : ℕ) (hn : n ≠ 1) : (line.coord 1).comp (powered n) = 0 := by
    apply adicBasis_hom_ext line
    intro m
    rw [LinearMap.comp_apply, hpower, line.coord_b_ne, LinearMap.zero_apply]
    exact fun h ↦ hn (Nat.eq_one_of_dvd_one ⟨m, h⟩)
  have hs (a : B) : (line.coord 1).comp (scaled a) = coefficient a • line.coord 1 := by
    apply adicBasis_hom_ext line
    intro n
    by_cases hn : n = 1
    · subst n
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, line.coord_b_self, smul_eq_mul,
        mul_one, coefficient]
    · rw [LinearMap.comp_apply, hscale, ← LinearMap.comp_apply, hp n hn, LinearMap.zero_apply,
        LinearMap.smul_apply, line.coord_b_ne (Ne.symm hn), smul_zero]
  have hsum : (line.coord 1).comp diagonal =
      (line.coord 1).comp horizontal + (line.coord 1).comp vertical := by
    apply adicBasis_hom_ext plane
    rintro ⟨i, j⟩
    simp only [LinearMap.comp_apply, LinearMap.add_apply, hh, hv, hd]
    rcases i with _ | i
    · cases j with
      | zero => simp only [ite_eq_left, line.coord_b_ne one_ne_zero, add_zero]
      | succ j => simp only [Nat.succ_ne_zero, ite_false, ite_true, map_zero, zero_add]
    · cases j with
      | zero => simp only [Nat.succ_ne_zero, ite_false, ite_true, map_zero, add_zero]
      | succ j =>
        simp only [Nat.succ_ne_zero, ite_false, map_zero, add_zero]
        exact line.coord_b_ne (by omega)
  refine ⟨{ toFun := coefficient
            map_zero' := by simp only [coefficient, hzero, map_zero]
            map_one' := by simp only [coefficient, hone, line.coord_b_self]
            map_mul' := fun a b ↦ ?_
            map_add' := fun a b ↦ ?_ }, fun _ ↦ rfl⟩
  · exact (congrArg (line.coord 1) (hcomp a b)).trans
      (LinearMap.congr_fun (hs a) (scaled b (line.b 1)))
  · simpa only [coefficient, LinearMap.comp_apply, LinearMap.add_apply, hsd, hsh, hsv] using
      LinearMap.congr_fun hsum (sumValue a b)

variable {A : Type*} [CommRing A] [Algebra T A]
variable {ι L : Type*} [AddCommGroup L] [Module T L]

private theorem reduce_combination (b : ι → L) (ρ : L →ₗ[T] (ι →₀ A))
    (hb : ∀ i, ρ (b i) = single i 1) (x : ι →₀ T) :
    ρ (linearCombination T b x) = mapRange (algebraMap T A) (map_zero _) x := by
  have he : ρ.comp (linearCombination T b) =
      mapRange.linearMap (Algebra.linearMap T A) := by
    apply Finsupp.lhom_ext
    intro i t
    rw [LinearMap.comp_apply, linearCombination_single, map_smul, hb,
      Finsupp.smul_single, mapRange.linearMap_apply, mapRange_single]
    rw [Algebra.smul_def, mul_one]
    rfl
  exact LinearMap.congr_fun he x

/-- A basis of the residue module lifts to a dense family with normalized adic coordinate functionals. -/
theorem basis_of_fibre (h : T) [IsAdicComplete (Ideal.span {h}) T]
    [IsAdicComplete (Ideal.span {h}) L] (hreg : IsSMulRegular L h)
    (hs : Function.Surjective (algebraMap T A))
    (hk : RingHom.ker (algebraMap T A) = Ideal.span {h})
    (ρ : L →ₗ[T] (ι →₀ A))
    (ker : ∀ x, ρ x = 0 ↔ x ∈ (Ideal.span {h} • ⊤ : Submodule T L))
    (b : ι → L) (hb : ∀ i, ρ (b i) = single i 1) :
    ∃ B' : AdicBasis ι (Ideal.span {h}) L, B'.b = b := by
  let J := Ideal.span {h}
  apply adicBasis_of_residue h hreg b
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
    have hz : ρ (linearCombination T b z) = 0 :=
      (ker _).mpr ((Submodule.Quotient.mk_eq_zero _).mp hx)
    rw [reduce_combination b ρ hb] at hz
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [← z.sum_single]
    apply Submodule.sum_mem
    intro i _
    have hzi : z i ∈ J := by
      rw [show J = RingHom.ker (algebraMap T A) from hk.symm, RingHom.mem_ker]
      exact DFunLike.congr_fun hz i
    have hmem := Submodule.smul_mem_smul hzi
      (Submodule.mem_top : Finsupp.single i (1 : T) ∈ (⊤ : Submodule T (ι →₀ T)))
    rw [Finsupp.smul_single, smul_eq_mul, mul_one] at hmem
    exact hmem
  · intro x
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨z, hz⟩ := Finsupp.mapRange_surjective (algebraMap T A) (map_zero _) hs (ρ y)
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    rw [LinearMap.reduceModIdeal_apply]
    apply (Submodule.Quotient.eq _).mpr
    apply (ker _).mp
    rw [map_sub, reduce_combination b ρ hb, hz, sub_self]

/-- Reduction of an adic coordinate agrees with its specified residue coordinate. -/
theorem coord_residue (hk : RingHom.ker (algebraMap T A) = I)
    (ρ : L →ₗ[T] (ι →₀ A)) (ker : ∀ x, ρ x = 0 ↔ x ∈ (I • ⊤ : Submodule T L))
    (b : AdicBasis ι I L) (hb : ∀ i, ρ (b.b i) = single i 1)
    (x : L) (i : ι) : algebraMap T A (b.coord i x) = ρ x i := by
  obtain ⟨z, hz⟩ := b.dense ((I • ⊤ : Submodule T L).mkQ x)
  have hxy : linearCombination T b.b z - x ∈ (I • ⊤ : Submodule T L) :=
    (Submodule.Quotient.eq _).mp hz
  have he := (ker _).mpr hxy
  rw [map_sub, sub_eq_zero, reduce_combination b.b ρ hb] at he
  have hc : (b.coord i).comp (linearCombination T b.b) = Finsupp.lapply i := by
    apply Finsupp.lhom_ext
    intro j r
    rw [LinearMap.comp_apply, linearCombination_single, map_smul, Finsupp.lapply_apply]
    by_cases hij : i = j
    · subst j
      rw [b.coord_b_self, smul_eq_mul, mul_one, single_eq_same]
    · rw [b.coord_b_ne hij, smul_zero, single_eq_of_ne hij]
  have hf (y : L) (hy : y ∈ (I • ⊤ : Submodule T L)) : b.coord i y ∈ I := by
    induction hy using Submodule.smul_induction_on' with
    | smul r hr y _ => rw [map_smul, smul_eq_mul]; exact I.mul_mem_right _ hr
    | add y _ w _ hy hw => rw [map_add]; exact I.add_mem hy hw
  have hm := RingHom.mem_ker.mp (hk.symm.le (hf _ hxy))
  have hi : b.coord i (linearCombination T b.b z) = z i := LinearMap.congr_fun hc z
  rw [map_sub, hi, map_sub, sub_eq_zero] at hm
  exact hm.symm.trans (DFunLike.congr_fun he i)

end CoefficientExtraction

end Masullo.ADIII.FormalGroupDerivativeAux
