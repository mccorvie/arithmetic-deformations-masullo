module

public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalence
import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalenceClosure_Jets_Imports

/-! # Uniqueness of Taylor solutions on the special fibre

The coefficient module is finite projective over the smooth ring and h acts
by zero. We test tensors against the finite dual over that ring and lift each
resulting scalar to the completed diagonal, uniquely modulo h. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Masullo.ADII Masullo.ADII.Site.Lifting
open Masullo.ADII.Site (Frame)
open Masullo.ADII.Site.Frame Masullo.ADII.Site.Frame.TaylorEquivalence
open scoped Simplicial TensorProduct NewtonTensor
open ModuleCat PowerSeries TensorProduct
namespace ClassicalSite

variable {F : Frame}

local notation "R(" F ")" => (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "A(" F ")" => PowerSeries R(F)
local notation "B(" F "," n ")" => (Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
local notation "I(" F ")" => Fin (Frame.dim F) → ℕ
local notation "cc(" F ")" => constantCoeff (R := ↑R(F))
local notation "V(" F "," M ")" => (Functor.obj (restrictScalars cc(F)) M : ModuleCat A(F))
local notation "T(" F "," n "," M ")" => B(F,n) ⊗[A(F)] V(F,M)

section Separation
variable {n m : ℕ} {M : ModuleCat.{0} R(F)}

private def jet (F : Frame) {n : ℕ} (ν : Fin n → I(F)) : B(F,n) →ₗ[A(F)] A(F) where
  toFun x := F.taylorCoeff n x ν
  map_add' x y := by
    apply congrFun ((F.completedExpansion ⦋n⦌ _).unique (sums_taylorCoeff n (x+y))
      (show CompletedSums (x+y) (fun μ => F.taylorCoeff n x μ + F.taylorCoeff n y μ) from ?_))
    intro s r
    obtain ⟨L,hL⟩ := sums_taylorCoeff n x s r
    obtain ⟨K,hK⟩ := sums_taylorCoeff n y s r
    refine ⟨L ∪ K, fun U hU => ?_⟩
    obtain ⟨h₁,h₂⟩ := Finset.union_subset_iff.mp hU
    simp only [map_add, add_mul, Finset.sum_add_distrib, hL U h₁, hK U h₂]
  map_smul' a x := congrFun ((F.completedExpansion ⦋n⦌ _).unique (sums_taylorCoeff n _)
    ((sums_taylorCoeff n x).anchor_mul a)) _

private theorem vanishing {b : B(F,n)} (h : ∀ ν, cc(F) (jet F ν b) = 0) :
    ∃ c : B(F,n), b = (PowerSeries.X : A(F)) • c := by
  have ht : (fun ν => F.truncSeries 1 (F.taylorCoeff n b ν)) = 0 := by
    funext ν
    rw [Pi.zero_apply, ← map_zero (F.truncSeries 1), F.truncSeries_eq_iff]
    intro i hi
    have hi' : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    rw [hi', coeff_zero_eq_constantCoeff, map_zero]
    exact h ν
  have hs := sums_taylorCoeff n b 1
  rw [ht] at hs
  have he : F.toQx ⦋n⦌ 1 b = 0 := by
    apply F.sums_unique ⦋n⦌ 1 _ hs
    intro r
    refine ⟨∅, fun K _ => ?_⟩
    simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]
  rw [toQx_apply] at he
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp he
  rw [PNat.one_coe, pow_one, Ideal.mem_span_singleton, ← powerAnchor_X] at hm
  exact hm

private def probe (l : B(F,n) →ₗ[A(F)] A(F)) :
    T(F,n,M) →ₗ[A(F)] V(F,M) :=
  (TensorProduct.lid A(F) V(F,M)).toLinearMap.comp (l.rTensor V(F,M))

private theorem probe_tmul (l : B(F,n) →ₗ[A(F)] A(F)) (x : B(F,n)) (v : V(F,M)) :
    probe l (x ⊗ₜ[A(F)] v) = (cc(F) (l x)) • (v : M) := by
  rw [probe, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, lid_tmul]
  rfl

private theorem probe_comp (l : B(F,n) →ₗ[A(F)] B(F,m)) (k : B(F,m) →ₗ[A(F)] A(F))
    (x : T(F,n,M)) :
    probe (k.comp l) x = probe k (l.rTensor V(F,M) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => rw [LinearMap.rTensor_tmul, probe_tmul, probe_tmul, LinearMap.comp_apply]
  | add _ _ ha hb => rw [map_add, ha, hb, map_add, map_add]

/-- A finite dual family over the original ring. -/
theorem pdDual (M : ModuleCat.{0} R(F)) [Module.Finite R(F) M] [Module.Projective R(F) M] :
    ∃ (d : ℕ) (v : Fin d → M) (φ : Fin d → M →ₗ[R(F)] R(F)), ∀ x, ∑ i, φ i x • v i = x := by
  obtain ⟨d, p, hp⟩ := Module.Finite.exists_fin' R(F) M
  obtain ⟨j, hj⟩ := Module.projective_lifting_property p LinearMap.id hp
  let b := Pi.basisFun R(F) (Fin d)
  refine ⟨d, fun i => p (b i), fun i => (b.coord i).comp j, fun x => ?_⟩
  have e := congrArg p (b.sum_repr (j x))
  rw [map_sum] at e
  simp only [map_smul] at e
  exact e.trans (LinearMap.congr_fun hj x)

-- A scalar lift represents evaluation against φ if every A-linear
-- functional has the right constant coefficient. This formulation lets
-- us compose the test with a derivative or a face map.
private def Detect (φ : M →ₗ[R(F)] R(F)) (z : T(F,n,M)) (b : B(F,n)) : Prop :=
  ∀ l : B(F,n) →ₗ[A(F)] A(F), cc(F) (l b) = φ (probe l z)

private theorem detect_tmul (φ : M →ₗ[R(F)] R(F)) (x : B(F,n)) (v : V(F,M)) :
    Detect φ (x ⊗ₜ[A(F)] v) (C (φ v) • x) := by
  intro l
  erw [map_smul, smul_eq_mul, map_mul, constantCoeff_C, probe_tmul, map_smul, smul_eq_mul, mul_comm]

private theorem detect_add (φ : M →ₗ[R(F)] R(F)) {x y : T(F,n,M)} {a b : B(F,n)}
    (ha : Detect φ x a) (hb : Detect φ y b) : Detect φ (x+y) (a+b) := by
  intro l
  erw [map_add, map_add, ha, hb, map_add, map_add]

private theorem detect_exists (φ : M →ₗ[R(F)] R(F)) (x : T(F,n,M)) :
    ∃ a, Detect φ x a := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => exact ⟨_, detect_tmul φ b v⟩
  | add _ _ ha hb => exact ⟨_, detect_add φ ha.choose_spec hb.choose_spec⟩

private theorem detect_zero {b : B(F,n)} (h : ∀ l : B(F,n) →ₗ[A(F)] A(F), cc(F) (l b) = 0) :
    ∃ c : B(F,n), b = (PowerSeries.X : A(F)) • c := vanishing (fun ν => h (jet F ν))

private def inV (x : M) : V(F,M) := x

private theorem decompose {d : ℕ} (v : Fin d → M) (φ : Fin d → M →ₗ[R(F)] R(F))
    (hv : ∀ x, ∑ i, φ i x • v i = x) (z : T(F,n,M)) :
    ∃ a : Fin d → B(F,n), (∀ i, Detect (φ i) z (a i)) ∧
      ∑ i, a i ⊗ₜ[A(F)] (inV (F := F) (M := M) (v i)) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    refine ⟨_, fun i => detect_tmul (φ i) b x, ?_⟩
    have e (i) : C (φ i x) • (inV (F := F) (M := M) (v i)) = φ i x • v i := by
      change cc(F) (C (φ i x)) • v i = _
      rw [constantCoeff_C]
    have hx : ∑ i, C (φ i x) • inV (F := F) (M := M) (v i) = x := by
      erw [Finset.sum_congr rfl (fun i _ => e i), hv]
    simp only [smul_tmul, ← tmul_sum, hx]
  | add _ _ ha hb =>
    obtain ⟨a,ha,ea⟩ := ha
    obtain ⟨b,hb,eb⟩ := hb
    refine ⟨_, fun i => detect_add _ (ha i) (hb i), ?_⟩
    simp only [add_tmul, Finset.sum_add_distrib, ea, eb]

private theorem tensor_zero [Module.Finite R(F) M] [Module.Projective R(F) M]
    {z : T(F,n,M)} (h : ∀ ν, probe (jet F ν) z = 0) : z = 0 := by
  obtain ⟨d,v,φ,hv⟩ := pdDual (F := F) M
  obtain ⟨a,ha,ea⟩ := decompose v φ hv z
  rw [← ea]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c,hc⟩ := vanishing (b := a i) fun ν => by erw [ha i, h, map_zero]
  have hx : (PowerSeries.X : A(F)) • (inV (F := F) (M := M) (v i)) = 0 := by
    rw [restrictScalars.smul_def, constantCoeff_X, zero_smul]; rfl
  rw [hc, smul_tmul, hx, tmul_zero]

/-- Taylor coefficients separate tensors with a finite projective special fibre. -/
theorem pdCoeff_ext [Module.Finite R(F) M] [Module.Projective R(F) M]
    {x y : T(F,1,M)} (h : ∀ ν, coeff₀ x ν = coeff₀ y ν) : x = y := by
  apply sub_eq_zero.mp
  apply tensor_zero
  intro ν
  rw [map_sub, sub_eq_zero]
  have he : ν = fun _ => ν 0 := funext fun j => congrArg ν (Subsingleton.elim j 0)
  rw [he]
  have e (z : T(F,1,M)) : probe (jet F (fun _ : Fin 1 => ν 0)) z = coeff₀ z (ν 0) := by
    induction z using TensorProduct.inductionOn with
    | tmul b v => rw [probe_tmul, coeff_tmul]; rfl
    | add _ _ ha hb => rw [map_add, coeff_add, ha, hb]
  rw [e, e, h]

end Separation

-- The collapse computation of FramedTaylorJets is private there. Here
-- only its reduction at the first precision is needed.
section Collapse
open PowerSeries
local notation "S" => Polynomial ℤ
local notation "Z(" e ")" => MvPolynomial (Fin e) ℤ

private theorem endpoint_point (n : ℕ) (j : Fin (n+1)) (k : Fin F.dim) :
    F.powerEndpoint ⦋n⦌ j (F.x k) = F.completedPolynomial ⦋n⦌ (polyPoint F.dim ⦋n⦌ j k) := by
  rw [x_def, powerEndpoint_C, completedEndpoint_coordinate]

-- As for the last-position derivative, clear denominators *before* projecting.
private theorem series_regular {R : Type} [CommRing R] (f : PowerSeries R)
    (hf : IsLeftRegular (constantCoeff f)) : IsLeftRegular f := by
  have hpow (n : ℕ) (g : PowerSeries R) (hg : f * g = 0) : PowerSeries.X^n ∣ g := by
    induction n generalizing g with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      have hz : constantCoeff g = 0 := hf (by
        dsimp only
        rw [← map_mul, hg, map_zero, mul_zero])
      obtain ⟨g,rfl⟩ := X_dvd_iff.mpr hz
      rw [mul_left_comm] at hg
      rw [pow_succ']
      exact mul_dvd_mul (dvd_refl _) (ih g (X_mul_cancel (hg.trans (mul_zero PowerSeries.X).symm)))
  intro x y hxy
  apply sub_eq_zero.mp
  ext n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (hpow (n+1) _ (by rw [mul_sub, show f*x = f*y from hxy, sub_self]))
    n (Nat.lt_succ_self _)

private theorem nat_regular (n : ℕ) (hn : 0 < n) : IsLeftRegular (n : F.R.obj) := by
  have hc := F.etale
  algebraize [F.coord]
  have hreg : IsSMulRegular Z(F.dim) (n : Z(F.dim)) :=
    fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h
  have hr : IsSMulRegular F.R.obj (algebraMap Z(F.dim) F.R.obj n) := hreg.of_flat
  rw [map_natCast] at hr
  exact hr

private def qEval (F : Frame) : S →+* A(F) :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (1 + PowerSeries.X)

private theorem qEval_X : qEval F Polynomial.X = 1 + PowerSeries.X := Polynomial.eval₂_X _ _

private theorem qEval_trunc (s : ℕ+) (x : S) :
    F.truncSeries s (qEval F x) = F.evalQ s x := by
  suffices e : (F.truncSeries s).comp (qEval F) = F.evalQ s from RingHom.congr_fun e x
  refine Polynomial.ringHom_ext (fun n => by rw [← @Int.cast_id n]; simp only [map_intCast]) ?_
  rw [RingHom.comp_apply, qEval_X, evalQ_X, map_add, map_one, ← Polynomial.coe_X,
    truncSeries_coe, hₛ]

private theorem d_regular (n : ℕ) : IsLeftRegular (qEval F (d n)) := by
  apply series_regular
  rw [d_eq_prod, map_prod, map_prod]
  apply IsLeftRegular.prod
  intro i _
  simp only [qInt_eq_sum, map_sum, map_pow, qEval_X, map_add, map_one, constantCoeff_X,
    add_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact nat_regular _ (Nat.succ_pos _)

private def weightFactor (F : Frame) (n : ℕ) (ν : Fin n → I(F)) : A(F) :=
  qEval F (∏ j, ∏ i, d (ν j i))

/-- Clearing the q-factorials is valid before projecting to finite precision. -/
private theorem gamma_clear {n : ℕ} (ν : Fin n → I(F)) :
    F.powerAnchor ⦋n⦌ (weightFactor F n ν) * F.Gamma ⦋n⦌ ν =
      ∏ j, ∏ i, ∏ k ∈ Finset.range (ν j i),
        (F.powerEndpoint ⦋n⦌ j.succ (F.x i) -
          (1 + F.completedDiagonalParameter ⦋n⦌) ^ k * F.powerAnchor ⦋n⦌ (F.x i)) := by
  apply F.completed_ext
  intro s r
  have hq : F.completedProj ⦋n⦌ s r (1 + F.completedDiagonalParameter ⦋n⦌) =
      F.levelScalar ⦋n⦌ s r Polynomial.X := by
    rw [← p₀_evalQ, evalQ_X, ← powerAnchor_X, map_add, map_add, map_one, map_one,
      powerAnchor_proj, ← Polynomial.coe_X, truncSeries_coe, hₛ]
  rw [map_mul, gamma_proj, powerAnchor_proj, weightFactor, qEval_trunc, p₀_evalQ,
    gammaLevel_factorial]
  simp only [map_prod, map_sub, map_mul, map_pow, hq, ← powerEndpoint_zero, endpoint_point,
    completedPolynomial_proj]

private def fold₀ : Fin 3 → Fin 2 := ![0,1,0]

private theorem fold_anchor (f : A(F)) :
    F.reindexBlocks fold₀ (F.powerAnchor ⦋2⦌ f) = F.powerAnchor ⦋1⦌ f := by
  rw [← powerEndpoint_zero, reindexBlocks_endpoint, show fold₀ 0 = 0 from rfl,
    powerEndpoint_zero]

private theorem fold_gamma (ν : Fin 2 → I(F)) :
    F.reindexBlocks fold₀ (F.Gamma ⦋2⦌ ν) =
      if ν 1 = 0 then F.Gamma ⦋1⦌ (fun _ => ν 0) else 0 := by
  have reg : IsLeftRegular (F.powerAnchor ⦋1⦌ (weightFactor F 2 ν)) := by
    apply powerAnchor_regular
    simp only [weightFactor, map_prod]
    exact IsLeftRegular.prod fun _ _ => IsLeftRegular.prod fun _ _ => d_regular _
  have ht := congrArg (F.reindexBlocks fold₀) (gamma_clear ν)
  rw [map_mul, fold_anchor] at ht
  apply reg
  dsimp only
  rw [ht]
  split
  next h =>
    have hw : weightFactor F 2 ν = weightFactor F 1 (fun _ => ν 0) := by
      simp only [weightFactor, Fin.prod_univ_two, Fin.prod_univ_one, h, Pi.zero_apply,
        d_zero, Finset.prod_const_one, mul_one]
    rw [hw, gamma_clear, Fin.prod_univ_two, Fin.prod_univ_one, h]
    have hh : F.reindexBlocks fold₀ (F.completedDiagonalParameter ⦋2⦌) =
        F.completedDiagonalParameter ⦋1⦌ := by rw [← powerAnchor_X, fold_anchor, powerAnchor_X]
    simp only [Pi.zero_apply, Finset.range_zero, Finset.prod_empty, Finset.prod_const_one,
      mul_one, map_prod, map_sub, map_mul, map_pow, map_add, map_one, hh, fold_anchor,
      reindexBlocks_endpoint, show fold₀ (0 : Fin 2).succ = (0 : Fin 1).succ from rfl]
  next h =>
    obtain ⟨i,hi⟩ : ∃ i, ν 1 i ≠ 0 := by
      by_contra! e
      exact h (funext e)
    rw [mul_zero, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hi)) ?_
    rw [pow_zero, one_mul, map_sub, fold_anchor, reindexBlocks_endpoint,
      show fold₀ (1 : Fin 2).succ = 0 from rfl, powerEndpoint_zero, sub_self]

private theorem fold_coeff (x : B(F,2)) (ν : Fin 2 → I(F)) (hz : ν 1 = 0) (s r : ℕ+) :
    F.newtonLevel ⦋1⦌ s r (F.completedProj ⦋1⦌ s r (F.reindexBlocks fold₀ x)) (fun _ => ν 0) =
      Ideal.Quotient.mk _ (F.truncSeries s (F.taylorCoeff 2 x ν)) := by
  classical
  obtain ⟨L,hL⟩ := (sums_taylorCoeff 2 x).proj s r
  rw [← F.reindexBlocks_congr _ s r (hL (insert ν L) (Finset.subset_insert _ _)),
    map_sum, map_sum, map_sum, DFinsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem ν (Finset.mem_insert_self ..)]
  · rw [map_mul, fold_anchor, fold_gamma, ite_eq_left hz, map_mul, powerAnchor_proj,
      gamma_proj, newtonLevel_term, DFinsupp.single_eq_same]
  · intro μ _ hn
    rw [map_mul, fold_anchor, fold_gamma]
    split
    next h =>
      rw [map_mul, powerAnchor_proj, gamma_proj, newtonLevel_term]
      apply DFinsupp.single_eq_of_ne
      intro e
      apply hn
      funext j
      exact Fin.cases (congrFun e 0).symm (fun k => by
        rw [Subsingleton.elim k 0]; exact h.trans hz.symm) j
    next => rw [mul_zero, map_zero, map_zero]; rfl

private theorem constant_jet {x : B(F,2)}
    (h : ∃ b : B(F,1), F.reindexBlocks fold₀ x = (PowerSeries.X : A(F)) • b)
    (ν : Fin 2 → I(F)) (hz : ν 1 = 0) : cc(F) (jet F ν x) = 0 := by
  let r : ℕ+ := ⟨wt (fun _ : Fin 1 => ν 0) + 1, Nat.succ_pos _⟩
  have he := fold_coeff x ν hz 1 r
  obtain ⟨b,hb⟩ := h
  rw [hb, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, powerAnchor_proj,
    show F.truncSeries 1 PowerSeries.X = 0 by
      rw [← map_zero (F.truncSeries 1), truncSeries_eq_iff]
      intro i hi
      rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi), coeff_zero_eq_constantCoeff,
        constantCoeff_X, map_zero],
    map_zero, zero_mul, map_zero, DFinsupp.zero_apply] at he
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp he.symm
  rw [coeffIdeal_eq_bot _ _ _ _ _ (le_refl _), Ideal.mem_bot, ← map_zero (F.truncSeries 1),
    truncSeries_eq_iff] at hm
  have he := hm 0 (Nat.zero_lt_one)
  rw [coeff_zero_eq_constantCoeff, map_zero] at he
  exact he

end Collapse

section Triple
variable {W : Type}

private theorem blocks_X {n m : ℕ} (θ : Fin (n+1) → Fin (m+1)) (x : B(F,n)) :
    F.reindexBlocks θ ((PowerSeries.X : A(F)) • x) =
      (PowerSeries.X : A(F)) • F.reindexBlocks θ x := by
  rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul,
    ← powerEndpoint_zero, reindexBlocks_endpoint, powerEndpoint_X,
    RingHom.algebraMap_toAlgebra, powerAnchor_X]

private theorem scalar_zero (D : Fin F.dim → W → W) (x : W → B(F,2))
    (hd : ∀ i v, ∃ b : B(F,2), lastD 1 i (x v) - x (D i v) = (PowerSeries.X : A(F)) • b)
    (h : ∀ v, ∃ b : B(F,1), F.reindexBlocks fold₀ (x v) = (PowerSeries.X : A(F)) • b)
    (v : W) : ∃ b : B(F,2), x v = (PowerSeries.X : A(F)) • b := by
  apply vanishing
  intro ν
  induction ν using row_induction generalizing v with
  | zero ν hν => exact constant_jet (h v) ν hν
  | step i ν ih =>
    obtain ⟨b,hb⟩ := hd i v
    have e : jet F (lastSucc i ν) (x v) = jet F ν (lastD 1 i (x v)) :=
      (taylorCoeff_lastD i (x v) ν).symm
    rw [e, sub_eq_iff_eq_add.mp hb, map_add, map_smul, smul_eq_mul, map_add,
      map_mul, constantCoeff_X, zero_mul, zero_add, ih]

private theorem repeated_zero (D : Fin F.dim → W → W) (x : W → B(F,2))
    (hd : ∀ i v, ∃ b : B(F,2), lastD 1 i (x v) - x (D i v) = (PowerSeries.X : A(F)) • b)
    (h : ∀ v, ∃ b : B(F,1), F.reindexBlocks repeatLast (x v) = (PowerSeries.X : A(F)) • b)
    (v : W) : ∃ b : B(F,2), x v = (PowerSeries.X : A(F)) • b := by
  let τ : Fin 3 → Fin 3 := ![1,0,2]
  let σ : Fin 2 → Fin 2 := ![1,0]
  have ht : ∀ j, τ j = Fin.last (1+1) ↔ j = Fin.last (1+1) := by decide
  have he : ∃ b : B(F,2), F.reindexBlocks τ (x v) = (PowerSeries.X : A(F)) • b := by
    apply scalar_zero D (fun w => F.reindexBlocks τ (x w)) _ _ v
    · intro i w
      obtain ⟨b,hb⟩ := hd i w
      exact ⟨_, by rw [diff_blocks i τ ht, ← map_sub, hb, blocks_X]⟩
    · intro w
      obtain ⟨b,hb⟩ := h w
      refine ⟨F.reindexBlocks σ b, ?_⟩
      rw [blocks_comp τ fold₀ (σ ∘ repeatLast) (by decide),
        ← blocks_comp repeatLast σ (σ ∘ repeatLast) (fun _ => rfl), hb, blocks_X]
  obtain ⟨b,hb⟩ := he
  exact ⟨F.reindexBlocks τ b, by rw [← blocks_X, ← hb, blocks_comp τ τ id (by decide), blocks_id]⟩

variable {M : ModuleCat.{0} R(F)}

/-- Uniqueness of solutions of the last-position equations modulo h. -/
private theorem triple_zero [Module.Finite R(F) M] [Module.Projective R(F) M]
    (D : Fin F.dim → W → W) (x : W → T(F,2,M))
    (hd : ∀ i v, (lastDLinear 1 i).rTensor V(F,M) (x v) = x (D i v))
    (h : ∀ v, (base repeatLast (by decide)).rTensor V(F,M) (x v) = 0)
    (v : W) : x v = 0 := by
  apply tensor_zero
  intro ν
  obtain ⟨d,u,φ,hu⟩ := pdDual (F := F) M
  suffices ∀ i, φ i (probe (jet F ν) (x v)) = 0 by
    exact (hu _).symm.trans (Finset.sum_eq_zero fun i _ => by rw [this, zero_smul])
  intro j
  choose y hy using fun w => detect_exists (φ j) (x w)
  have he : ∃ b : B(F,2), y v = (PowerSeries.X : A(F)) • b := by
    refine repeated_zero D y (fun i w => detect_zero ?_) (fun w => detect_zero ?_) v
    · intro l
      have e := hy w (l.comp (lastDLinear 1 i))
      rw [LinearMap.comp_apply, lastDLinear_apply, probe_comp, hd] at e
      rw [map_sub, map_sub, e, hy, sub_self]
    · intro l
      have e := hy w (l.comp (base repeatLast (by decide)))
      erw [probe_comp, h, map_zero] at e
      have h₀ := base_tmul repeatLast (by decide) (y w) (1 : A(F))
      rw [LinearMap.rTensor_tmul] at h₀
      have h₁ := congrArg (TensorProduct.rid A(F) B(F,1)) h₀
      rw [rid_tmul, rid_tmul, one_smul, one_smul] at h₁
      rw [← h₁]
      exact e
  obtain ⟨b,hb⟩ := he
  rw [← hy, hb, map_smul, smul_eq_mul, map_mul, constantCoeff_X, zero_mul]

end Triple

section Cocycle
variable {M : Type} [AddCommGroup M] [Module A(F) M]
local notation "U(" F "," M ")" => B(F,2) ⊗[A(F)] M
local notation "E(" F "," M ")" => B(F,1) ⊗[A(F)] M
open Edge
variable (L : Edge F M)

private theorem repeat_direct (x : E(F,M)) :
    (base repeatLast (by decide)).rTensor M ((base (face 1) (by decide)).rTensor M x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [base_tmul (face 1) (by decide), base_tmul repeatLast (by decide), blocks_comp _ _ id (by decide), blocks_id]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

private theorem repeat_first (v : M) :
    (base repeatLast (by decide)).rTensor M (L.first v) = L.val v := by
  rw [first_apply]
  generalize L.val v = x
  induction x using TensorProduct.inductionOn with
  | tmul b v => rw [base_tmul (face 2) (by decide), base_tmul repeatLast (by decide), blocks_comp _ _ id (by decide), blocks_id]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

private theorem repeat_via (x : E(F,M)) :
    (base repeatLast (by decide)).rTensor M (L.via x) = L.val (coeff₀ x 0) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => rw [via_tmul, base_smul repeatLast (by decide), repeat_first L, repeat_scalar, eval_tmul, scalar]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, coeff_add, map_add]

private theorem diff_direct (i : Fin F.dim) (x : E(F,M)) :
    (lastDLinear 1 i).rTensor M ((base (face 1) (by decide)).rTensor M x) =
      (base (face 1) (by decide)).rTensor M (diff i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [base_tmul (face 1) (by decide), LinearMap.rTensor_tmul, lastDLinear_apply,
      diff_blocks i (face 1) (by decide), diff_tmul, base_tmul (face 1) (by decide)]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

private theorem diff_first_mul (i : Fin F.dim) (b : B(F,2)) (x : E(F,M)) :
    (lastDLinear 1 i).rTensor M (b • (base (face 2) (by decide)).rTensor M x) =
      lastD 1 i b • (base (face 2) (by decide)).rTensor M x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    rw [base_tmul (face 2) (by decide), smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, lastDLinear_apply,
      lastD_leibniz, lastD_previous_blocks 1 i (face 2) (by decide), mul_zero, add_zero,
      smul_tmul', smul_eq_mul]
  | add _ _ hx hy => rw [map_add, smul_add, map_add, hx, hy, smul_add]

private theorem diff_via (i : Fin F.dim) (x : E(F,M)) :
    (lastDLinear 1 i).rTensor M (L.via x) = L.via (diff i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [via_tmul, first_apply, diff_first_mul, diff_blocks i (face 0) (by decide),
      diff_tmul, via_tmul, first_apply]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end Cocycle

/-- Paper: Complete Lemma I.3.4.2.3, pp. 94–95. On the special fibre the
Taylor equation and its value at equal positions give the triangle identity. -/
theorem pdTriangle {M : ModuleCat.{0} R(F)} [Module.Finite R(F) M] [Module.Projective R(F) M]
    (L : Edge F V(F,M)) (h : L.Normal) (D : Fin F.dim → V(F,M) →+ V(F,M))
    (hd : ∀ i v, diff i (L.val v) = L.val (D i v)) : L.Triangle := by
  intro v
  apply sub_eq_zero.mp
  refine triple_zero (fun i => D i) (fun w => L.via (L.val w) -
    (base (face 1) (by decide)).rTensor V(F,M) (L.val w)) ?_ ?_ v
  · intro i w
    rw [map_sub, diff_via, diff_direct, hd]
  · intro w
    rw [map_sub, repeat_via, repeat_direct, h w, sub_self]

end ClassicalSite
end Masullo.Complete.Crystals
