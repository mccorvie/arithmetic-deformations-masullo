module

public import Masullo.PartIV.Chapter2.ModuliGroupoid
public import Masullo.PartIV.Chapter2.LocalShtukaSpaces
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Flat.Rank
import TauCeti.RingTheory.TensorProduct.Maps

/-! Algebraic constructions used for the finite projective cyclic specialization
in Complete IV.2.8.3, pp. 437–438. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas.AdicFamilyAlgebra

open CategoryTheory
open scoped TensorProduct
open Algebra.TensorProduct (mapRingHom mapRingHom_tmul)

section ProductRank

variable {A P M I : Type*} [CommRing A] [CommRing P] [AddCommGroup M]
    [Module P M] [Fintype I] [DecidableEq I]

private def prodBaseChange : ((I → P) ⊗[P] M) ≃ₗ[I → P] (I → M) := by
  let e := (TensorProduct.comm P (I → P) M).trans (TensorProduct.piScalarRight P P M I)
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro s x
  change e (s • x) = s • e x
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change e ((s * a) ⊗ₜ[P] x) = s • e (a ⊗ₜ[P] x)
    simp only [e, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    funext i
    exact mul_smul (s i) (a i) x
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- The product of a constant-rank projective module over the factors has the expected rank over the base, using the finite free product algebra. -/
theorem productRankData {l : ℕ} [Algebra A (I → P)]
    (basis : Module.Basis (Fin l) A (I → P))
    [Module.Finite P M] [Module.Projective P M] {r : ℕ}
    (hr : ∀ q : PrimeSpectrum P, Module.rankAtStalk M q = r)
    [Module A (I → M)]
    (hs : ∀ (a : A) (x : I → M) i, (a • x) i = (algebraMap A (I → P) a) i • x i) :
    Module.Finite A (I → M) ∧ Module.Projective A (I → M) ∧
      ∀ q : PrimeSpectrum A, Module.rankAtStalk (R := A) (I → M) q = r * l := by
  let := Module.Free.of_basis basis
  let := Module.Finite.of_basis basis
  let : IsScalarTower A (I → P) (I → M) :=
    IsScalarTower.of_algebraMap_smul fun a x => funext fun i => (hs a x i).symm
  let e := prodBaseChange (P := P) (M := M) (I := I)
  let : Module.Finite (I → P) (I → M) := Module.Finite.of_surjective e.toLinearMap e.surjective
  let : Module.Projective (I → P) (I → M) := Module.Projective.of_equiv e
  have h (q : PrimeSpectrum (I → P)) : Module.rankAtStalk (R := I → P) (I → M) q = r := by
    rw [← Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_baseChange, hr]
  refine ⟨Module.Finite.trans (I → P) _, Module.Projective.trans A (I → P) _, fun q => ?_⟩
  let : Nontrivial A := q.nontrivial
  rw [TauCeti.Module.rankAtStalk_eq_mul_of_rankAtStalk_eq (A := I → P) h,
    Module.rankAtStalk_eq_finrank_of_free, Module.finrank_eq_card_basis basis, Fintype.card_fin,
    Pi.natCast_apply]
  rfl

end ProductRank

section RamifiedComparison

variable {D P S M Q : Type*} [CommRing D] [CommRing P] [CommRing S] [CommRing Q] [Algebra D Q]
    [AddCommGroup M] [Module S M]
variable (i : S →+* D) (u : D →+* P) (σ : D →+* D) (τ : P ≃+* P)
    (t : D) (z : P)

local notation "locP" => algebraMap P (Localization.Away z)
local notation "ρ" => algebraMap D Q
local notation "N" => PullbackModule (u.comp i) M

/-- Extend a comparison on the two legs to a localization of the target, expressing the transported Frobenius on pure tensors. -/
theorem ramifiedComparison [IsLocalization.Away t Q] (h : u.comp σ = τ.toRingHom.comp u) (hd : u t ∣ z)
    (α : PullbackModule ((ρ).comp (σ.comp i)) M ≃ₗ[Q]
        PullbackModule ((ρ).comp i) M) :
    ∃ (ext : Q →+* Localization.Away z),
      ext.comp ρ = (locP).comp u ∧
      ∃ (target : PullbackModule ((ρ).comp i) M →ₛₗ[ext] PullbackModule locP N),
        (∀ m : M, target (PullbackModule.tmul ((ρ).comp i) 1 m) =
          PullbackModule.tmul locP 1 (PullbackModule.tmul (u.comp i) 1 m)) ∧
        ∃ F : PullbackModule ((locP).comp τ.toRingHom) N ≃ₗ[Localization.Away z] PullbackModule locP N,
          ∀ (s : P) (m : M),
            F (PullbackModule.tmul ((locP).comp τ.toRingHom) 1
              (PullbackModule.tmul (u.comp i) s m)) =
              locP (τ s) • target (α (PullbackModule.tmul ((ρ).comp (σ.comp i)) 1 m)) := by
  have hu : IsUnit (((locP).comp u) t) :=
    isUnit_of_dvd_unit (map_dvd locP hd) (IsLocalization.Away.algebraMap_isUnit z)
  let ext : Q →+* Localization.Away z := IsLocalization.Away.lift t hu
  have he : ext.comp ρ = (locP).comp u := IsLocalization.Away.lift_comp t hu
  have h0 : (locP).comp (u.comp i) = ext.comp ((ρ).comp i) := by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, he]
  have h1 : ((locP).comp τ.toRingHom).comp (u.comp i) = ext.comp ((ρ).comp (σ.comp i)) := by
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply]
    exact (congrArg (locP) (RingHom.congr_fun h (i x)).symm).trans
      (RingHom.congr_fun he (σ (i x))).symm
  let E0 := (PullbackModule.compEquiv (u.comp i) locP M).trans
    ((PullbackModule.congr h0 M).trans (PullbackModule.compEquiv ((ρ).comp i) ext M).symm)
  let E1 := (PullbackModule.compEquiv (u.comp i) ((locP).comp τ.toRingHom) M).trans
    ((PullbackModule.congr h1 M).trans (PullbackModule.compEquiv ((ρ).comp (σ.comp i)) ext M).symm)
  let target := E0.symm.toLinearMap.comp (PullbackModule.toBase ext _)
  let F := E1.trans ((PullbackModule.mapEquiv ext α).trans E0.symm)
  refine ⟨ext, he, target, ?_, F, ?_⟩
  · intro m
    simp only [target, LinearMap.comp_apply, PullbackModule.toBase_apply, LinearEquiv.coe_toLinearMap,
      E0, LinearEquiv.symm_trans_apply, PullbackModule.compEquiv_tmul,
      PullbackModule.compEquiv_symm_tmul, PullbackModule.congr_symm, PullbackModule.congr_tmul, LinearEquiv.symm_symm,
      map_one, mul_one]
  · intro s m
    simp only [F, LinearEquiv.trans_apply, E1, PullbackModule.compEquiv_tmul,
      PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, one_mul,
      RingHom.comp_apply, PullbackModule.mapEquiv_tmul, target, LinearMap.comp_apply,
      PullbackModule.toBase_apply, LinearEquiv.coe_toLinearMap]
    rw [← map_smul, PullbackModule.smul_tmul, mul_one]
    rfl

end RamifiedComparison

section PoleBounds

local notation "loc[" A "," z "]" => algebraMap A (Localization.Away z)

open Filter

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {z : A}
  {f g : A →+* Localization.Away z}

private theorem eventually_clear_tensor (hf : ∀ a : A, ∃ b, f b = loc[A,z] a)
    (x : PullbackModule f M) :
    ∀ᶠ k : ℕ in atTop, ∃ y : M, loc[A,z] z ^ k • x = PullbackModule.tmul f 1 y := by
  induction x using PullbackModule.inductionOn with
  | tmul s m =>
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj z s
    refine (eventually_ge_atTop n).mono fun k hk => ?_
    obtain ⟨b, hb⟩ := hf (a * z ^ (k - n))
    refine ⟨b • m, ?_⟩
    rw [PullbackModule.smul_tmul, PullbackModule.tmul_smul, one_mul, hb, map_mul,
      map_pow, ← ha, mul_assoc, ← pow_add, Nat.add_sub_of_le hk, mul_comm]
  | add x y hx hy =>
    refine (hx.and hy).mono fun k ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ?_
    exact ⟨a + b, by rw [smul_add, ha, hb, PullbackModule.tmul_add]⟩

/-- For a finite module, a common power of the localization parameter clears the denominators of a semilinear map. -/
theorem eventually_clear_finite (hM : Module.Finite A M)
    (hf : ∀ a : A, ∃ b, f b = loc[A,z] a) (hg : ∀ a : A, ∃ b, f b = g a)
    (T : M →ₛₗ[g] PullbackModule f M) :
    ∀ᶠ k : ℕ in atTop, ∀ x : M, ∃ y : M, loc[A,z] z ^ k • T x = PullbackModule.tmul f 1 y := by
  obtain ⟨s, hs⟩ := hM.fg_top
  have he : ∀ᶠ k : ℕ in atTop, ∀ x ∈ s, ∃ y : M,
      loc[A,z] z ^ k • T x = PullbackModule.tmul f 1 y :=
    (eventually_all_finset s).mpr fun x _ => eventually_clear_tensor hf (T x)
  refine he.mono fun k hk x => ?_
  have hx : x ∈ Submodule.span A (s : Set M) := hs.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x h => exact hk x h
  | zero => exact ⟨0, by rw [map_zero, smul_zero, ← PullbackModule.toBase_apply, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, smul_add, ha, hb, PullbackModule.tmul_add]⟩
  | smul a x _ hx =>
    obtain ⟨y, hy⟩ := hx
    obtain ⟨b, hb⟩ := hg a
    exact ⟨b • y, by rw [T.map_smulₛₗ, smul_comm, hy, PullbackModule.smul_tmul,
      PullbackModule.tmul_smul, hb, one_mul, mul_one]⟩

end PoleBounds

section ClearedComparison

open Filter

variable {P M : Type*} [CommRing P] [AddCommGroup M] [Module P M]
    [Module.Finite P M] [Module.Projective P M] {z : P} {τ : P ≃+* P}

local notation "locP" => algebraMap P (Localization.Away z)

/-- A finite projective module embeds in its localization at a regular element. -/
theorem integralLocalization_injective (hz : IsRegular z) :
    Function.Injective (PullbackModule.toBase locP M) := by
  have hl : Function.Injective (locP) := IsLocalization.injective _
    (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp hz))
  let i : P →ₗ[P] ScalarTarget locP := Algebra.linearMap P (ScalarTarget locP)
  have hi : Function.Injective i := hl
  intro x y h
  apply (TensorProduct.lid P M).symm.injective
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := M) i hi
  rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul, show i 1 = 1 from map_one (locP)]
  change PullbackModule.tmul (locP) 1 x = PullbackModule.tmul (locP) 1 y
  simpa only [PullbackModule.toBase_apply] using h

private theorem clearComparison (hz : IsRegular z)
    (F : PullbackModule ((locP).comp τ.toRingHom) M ≃ₗ[Localization.Away z] PullbackModule locP M) :
    ∃ (n : ℕ) (T : M →ₛₗ[τ.toRingHom] M),
      (∀ x, locP z ^ n • F (PullbackModule.tmul ((locP).comp τ.toRingHom) 1 x) =
        PullbackModule.tmul locP 1 (T x)) ∧
      ∀ x, ∃ y, T y = z ^ (n + n) • x := by
  let j := PullbackModule.toBase locP M
  let i := PullbackModule.toBase ((locP).comp τ.toRingHom) M
  have hj : Function.Injective j := integralLocalization_injective hz
  have h0 (a : P) : ∃ b, locP b = locP a := ⟨a, rfl⟩
  have h1 (a : P) : ∃ b, ((locP).comp τ.toRingHom) b = locP a :=
    ⟨τ.symm a, congrArg (locP) (τ.apply_symm_apply a)⟩
  have hF := eventually_clear_finite (f := locP) (g := (locP).comp τ.toRingHom)
    inferInstance h0 (fun a => ⟨τ a, rfl⟩) (F.toLinearMap.comp i)
  have hG := eventually_clear_finite (f := (locP).comp τ.toRingHom) (g := locP)
    inferInstance h1 h1 (F.symm.toLinearMap.comp j)
  obtain ⟨n, hF, hG⟩ := (hF.and hG).exists
  have h (x : M) : ∃ y : M, locP z ^ n • F (i x) = j y := by
    simpa only [j, PullbackModule.toBase_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using hF x
  choose t ht using h
  let T : M →ₛₗ[τ.toRingHom] M :=
    { toFun := t
      map_add' := fun x y => hj (by rw [map_add, ← ht, ← ht, ← ht, map_add, map_add, smul_add])
      map_smul' := fun a x => hj (by
        rw [j.map_smulₛₗ, ← ht, ← ht, i.map_smulₛₗ, map_smul, RingHom.comp_apply, smul_comm]) }
  refine ⟨n, T, fun x => ?_, fun x => ?_⟩
  · change locP z ^ n • F (PullbackModule.tmul ((locP).comp τ.toRingHom) 1 x) =
      PullbackModule.tmul locP 1 (t x)
    simpa only [i, j, PullbackModule.toBase_apply] using ht x
  obtain ⟨y, hy⟩ := hG x
  have hy' : locP z ^ n • F.symm (j x) = i y := by
    simpa only [i, PullbackModule.toBase_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using hy
  refine ⟨y, hj ((ht y).symm.trans ?_)⟩
  rw [← hy', map_smul, LinearEquiv.apply_symm_apply, j.map_smulₛₗ, map_pow, pow_add, mul_smul]

end ClearedComparison

section IntegralShift

variable {A P M : Type*} [CommRing A] [CommRing P] [AddCommGroup M] [Module P M]
  {n f : ℕ}
private def assembleShift {k : ℕ} (σ : A →+* A) (ξ : A) (τ : P →+* P)
    (β : Fin (k + 1) → A →+* P) [Module A (Fin (k + 1) → M)]
    (hs : ∀ (a : A) (x : Fin (k + 1) → M) i, (a • x) i = β i a • x i)
    (hn : ∀ i j : Fin (k + 1), i.val + 1 = j.val → ∀ a, β j (σ a) = β i a)
    (hw : ∀ i : Fin (k + 1), i.val + 1 = k + 1 → ∀ a, β 0 (σ a) = τ (β i a))
    (T : M →ₛₗ[τ] M) (t : (Fin (k + 1) → M) → Fin (k + 1) → M)
    (h0 : ∀ x, t x 0 = T (x (Fin.last k)))
    (h1 : ∀ x (i : Fin k), t x i.succ = β i.succ ξ ^ n • x i.castSucc) :
    (Fin (k + 1) → M) →ₛₗ[σ] (Fin (k + 1) → M) :=
  { toFun := t
    map_add' := by
      intro x y
      funext i
      cases i using Fin.cases with
      | zero => rw [h0, Pi.add_apply, map_add, Pi.add_apply, h0, h0]
      | succ j => rw [h1, Pi.add_apply, smul_add, Pi.add_apply, h1, h1]
    map_smul' := by
      intro a x
      funext i
      cases i using Fin.cases with
      | zero =>
        rw [h0, hs, T.map_smulₛₗ, hs, h0]
        exact congrArg (· • T (x (Fin.last k))) (hw (Fin.last k) rfl a).symm
      | succ j => rw [h1, hs, hs, h1, hn j.castSucc j.succ rfl, smul_comm] }

-- The same coordinate description also covers a single factor, where the shift wraps at once.
private theorem shiftSingles {k : ℕ} (ξ : A) {τ : P →+* P}
    (β : Fin (k + 1) → A →+* P) [Module A (Fin (k + 1) → M)]
    (hs : ∀ (a : A) (x : Fin (k + 1) → M) i, (a • x) i = β i a • x i)
    (T : M →ₛₗ[τ] M) (t : (Fin (k + 1) → M) → Fin (k + 1) → M)
    (h0 : ∀ x, t x 0 = T (x (Fin.last k)))
    (h1 : ∀ x (i : Fin k), t x i.succ = β i.succ ξ ^ n • x i.castSucc) :
    (∀ i j : Fin (k + 1), i.val + 1 = j.val → ∀ x : M,
      t (Pi.single i x) = ξ ^ n • Pi.single j x) ∧
    (∀ i : Fin (k + 1), i.val + 1 = k + 1 → ∀ x : M, t (Pi.single i x) = Pi.single 0 (T x)) := by
  constructor
  · intro i j hij x
    funext l
    cases l using Fin.cases with
    | zero =>
      rw [h0, hs, Pi.single_eq_of_ne (show Fin.last k ≠ i by
        intro e; subst i; simp only [Fin.val_last] at hij; omega),
        Pi.single_eq_of_ne (show (0 : Fin (k + 1)) ≠ j by
        intro e; subst j; simp only [Fin.val_zero] at hij; omega), map_zero, smul_zero]
    | succ l =>
      rw [h1, hs, map_pow, Pi.single_apply, Pi.single_apply]
      simp only [show l.castSucc = i ↔ l.succ = j by
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega]
  · intro i hi x
    have ei : i = Fin.last k := Fin.ext (Nat.succ.inj hi)
    subst i
    funext l
    cases l using Fin.cases with
    | zero => rw [h0, Pi.single_eq_same, Pi.single_eq_same]
    | succ l => rw [h1, Pi.single_eq_of_ne l.castSucc_ne_last,
        Pi.single_eq_of_ne l.succ_ne_zero, smul_zero]

private theorem integralShift (hf : 0 < f) (σ : A →+* A) (ξ : A) (τ : P →+* P)
    (β : Fin f → A →+* P) [Module A (Fin f → M)]
    (hs : ∀ (a : A) (x : Fin f → M) i, (a • x) i = β i a • x i)
    (hn : ∀ i j : Fin f, i.val + 1 = j.val → ∀ a, β j (σ a) = β i a)
    (hw : ∀ i : Fin f, i.val + 1 = f → ∀ a, β ⟨0, hf⟩ (σ a) = τ (β i a))
    (T : M →ₛₗ[τ] M) (ht : ∀ x, ∃ y, T y = β ⟨0, hf⟩ ξ ^ (n + n) • x) :
    ∃ L : (Fin f → M) →ₛₗ[σ] (Fin f → M),
      (∀ i j : Fin f, i.val + 1 = j.val → ∀ x : M,
        L (Pi.single i x) = ξ ^ n • Pi.single j x) ∧
      (∀ i : Fin f, i.val + 1 = f → ∀ x : M, L (Pi.single i x) = Pi.single ⟨0, hf⟩ (T x)) ∧
      (∀ x, ∃ y, L y = ξ ^ (n + n) • x) := by
  cases f with
  | zero => exact False.elim (Nat.lt_irrefl _ hf)
  | succ k =>
    let t (x : Fin (k + 1) → M) : Fin (k + 1) → M :=
      Fin.cases (motive := fun _ => M) (T (x (Fin.last k)))
        (fun i => β i.succ ξ ^ n • x i.castSucc)
    have h0 (x) : t x 0 = T (x (Fin.last k)) := Fin.cases_zero
    have h1 (x) (i : Fin k) : t x i.succ = β i.succ ξ ^ n • x i.castSucc := Fin.cases_succ i
    let L := assembleShift (n := n) σ ξ τ β hs hn hw T t h0 h1
    obtain ⟨hnxt, hlast⟩ := shiftSingles (n := n) ξ β hs T t h0 h1
    refine ⟨L, hnxt, hlast, ?_⟩
    · intro x
      obtain ⟨y, hy⟩ := ht (x 0)
      let z : Fin (k + 1) → M := Fin.lastCases (motive := fun _ => M) y
        (fun i => β i.succ ξ ^ n • x i.succ)
      refine ⟨z, ?_⟩
      funext l
      change t z l = _
      rw [hs, map_pow]
      cases l using Fin.cases with
      | zero => rw [h0, show z (Fin.last k) = y from Fin.lastCases_last]; exact hy
      | succ l =>
        rw [h1, show z l.castSucc = _ from Fin.lastCases_castSucc l, pow_add, mul_smul]

private theorem localizeFamilyShift {N : Type*} [AddCommGroup N] [Module A N]
    [Module.Finite A N] [Module.Projective A N] (σ : A →+* A) (ξ : A)
    {r : ℕ} (rank : ∀ q : PrimeSpectrum A, Module.rankAtStalk N q = r) (L : N →ₛₗ[σ] N)
    (hL : ∀ x, ∃ y, L y = ξ ^ (n + n) • x) :
    ∃ E : PullbackModule ((algebraMap A (Localization.Away ξ)).comp σ) N
        ≃ₗ[Localization.Away ξ] PullbackModule (algebraMap A (Localization.Away ξ)) N,
      ∀ x, algebraMap A (Localization.Away ξ) ξ ^ n •
        E (PullbackModule.tmul ((algebraMap A (Localization.Away ξ)).comp σ) 1 x) =
          PullbackModule.tmul (algebraMap A (Localization.Away ξ)) 1 (L x) := by
  let l := algebraMap A (Localization.Away ξ)
  let j := PullbackModule.toBase l N
  let u := ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ξ) ξ).pow n).unit
  let : RingHomCompTriple σ l (l.comp σ) := ⟨rfl⟩
  let T : N →ₛₗ[l.comp σ] PullbackModule l N := (↑u⁻¹ : Localization.Away ξ) • j.comp L
  let E : PullbackModule (l.comp σ) N →ₗ[Localization.Away ξ] PullbackModule l N :=
    PullbackModule.liftSemi (l.comp σ) (RingHom.id _) T
  have he (x : N) : l ξ ^ n • E (PullbackModule.tmul (l.comp σ) 1 x) = j (L x) := by
    rw [show l ξ ^ n = u.val from rfl]
    have hT : E (PullbackModule.tmul (l.comp σ) 1 x) = T x := by
      simp only [E, PullbackModule.liftSemi_tmul, map_one, one_smul]
    rw [hT]
    change u.val • ((↑u⁻¹ : Localization.Away ξ) • j (L x)) = _
    rw [smul_smul, Units.mul_inv, one_smul]
  have hsur : Function.Surjective E := by
    intro x
    induction x using PullbackModule.inductionOn with
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
    | tmul s x =>
      obtain ⟨y, hy⟩ := hL x
      have h := he y
      rw [hy, j.map_smulₛₗ, map_pow, pow_add, mul_smul] at h
      have h' := (u.isUnit.smul_left_cancel).mp h
      refine ⟨s • (↑u⁻¹ : Localization.Away ξ) • PullbackModule.tmul (l.comp σ) 1 y, ?_⟩
      rw [map_smul, map_smul, h', show l ξ ^ n = u.val from rfl, smul_smul (↑u⁻¹ : Localization.Away ξ),
        Units.inv_mul, one_smul, PullbackModule.toBase_apply, PullbackModule.smul_tmul, mul_one]
  let V : Vect A r := ⟨N, rank⟩
  let V0 := (Vect.pullback l r).obj V
  let V1 := (Vect.pullback (l.comp σ) r).obj V
  let : Module.Finite (Localization.Away ξ) (PullbackModule l N) := V0.finite
  let : Module.Projective (Localization.Away ξ) (PullbackModule l N) := V0.projective
  let : Module.Finite (Localization.Away ξ) (PullbackModule (l.comp σ) N) := V1.finite
  let : Module.Projective (Localization.Away ξ) (PullbackModule (l.comp σ) N) := V1.projective
  have hb := Module.bijective_of_surjective_of_rankAtStalk_eq hsur (fun q _ =>
    (V1.rank_eq ⟨q, inferInstance⟩).trans (V0.rank_eq ⟨q, inferInstance⟩).symm)
  exact ⟨LinearEquiv.ofBijective E hb, fun x => (he x).trans (PullbackModule.toBase_apply l _)⟩

/-- Assemble the transported cyclic shift, with a localized comparison on the wrap and a common clearing power. -/
theorem cyclicShift (hf : 0 < f) (σ : A →+* A) (ξ : A) (τ : P ≃+* P)
    (β : Fin f → A →+* P) [Module A (Fin f → M)]
    (hs : ∀ (a : A) (x : Fin f → M) i, (a • x) i = β i a • x i)
    (hn : ∀ i j : Fin f, i.val + 1 = j.val → ∀ a, β j (σ a) = β i a)
    (hw : ∀ i : Fin f, i.val + 1 = f → ∀ a, β ⟨0, hf⟩ (σ a) = τ (β i a))
    [Module.Finite P M] [Module.Projective P M]
    [Module.Finite A (Fin f → M)] [Module.Projective A (Fin f → M)]
    {r : ℕ} (hr : ∀ q : PrimeSpectrum A, Module.rankAtStalk (R := A) (Fin f → M) q = r)
    (z : P) (heq : β ⟨0, hf⟩ ξ = z) (hz : IsRegular z)
    (F : PullbackModule ((algebraMap P (Localization.Away z)).comp τ.toRingHom) M
      ≃ₗ[Localization.Away z]
      PullbackModule (algebraMap P (Localization.Away z)) M) :
    ∃ E : PullbackModule ((algebraMap A (Localization.Away ξ)).comp σ) (Fin f → M)
      ≃ₗ[Localization.Away ξ] PullbackModule (algebraMap A (Localization.Away ξ)) (Fin f → M),
      (∀ i j : Fin f, i.val + 1 = j.val → ∀ x : M,
        E (PullbackModule.tmul ((algebraMap A (Localization.Away ξ)).comp σ) 1 (Pi.single i x)) =
          PullbackModule.tmul (algebraMap A (Localization.Away ξ)) 1 (Pi.single j x)) ∧
      (∀ i : Fin f, i.val + 1 = f → ∀ x : M,
        ∃ (k : ℕ) (y : M),
          algebraMap P (Localization.Away z) z ^ k •
            F (PullbackModule.tmul ((algebraMap P (Localization.Away z)).comp τ.toRingHom) 1 x) =
              PullbackModule.tmul (algebraMap P (Localization.Away z)) 1 y ∧
          algebraMap A (Localization.Away ξ) ξ ^ k •
            E (PullbackModule.tmul ((algebraMap A (Localization.Away ξ)).comp σ) 1 (Pi.single i x)) =
              PullbackModule.tmul (algebraMap A (Localization.Away ξ)) 1 (Pi.single ⟨0,hf⟩ y)) := by
  obtain ⟨k, T, hT, hsur⟩ := clearComparison hz F
  obtain ⟨shift, hnext, hlast, hshift⟩ := integralShift (n := k) hf σ ξ τ.toRingHom
    β hs hn hw T (by rw [heq]; exact hsur)
  obtain ⟨E, hE⟩ := localizeFamilyShift (n := k) σ ξ hr shift hshift
  refine ⟨E, ?_, ?_⟩
  · intro i j h x
    apply ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ξ) ξ).pow k).smul_left_cancel.mp
    rw [hE, hnext i j h, PullbackModule.tmul_smul, one_mul, map_pow,
      PullbackModule.smul_tmul, mul_one]
  · intro i h x
    exact ⟨k, T x, hT x, (hE _).trans (congrArg (PullbackModule.tmul (algebraMap A (Localization.Away ξ)) 1) (hlast i h x))⟩

end IntegralShift

section BaseChangeSplit

variable {k A A' P O : Type*}
    [CommRing k] [CommRing A] [CommRing A'] [CommRing P] [CommRing O]
    [Algebra k A] [Algebra k A'] [Algebra k O] [Algebra A A'] [Algebra A P]
    [IsScalarTower k A A']

/-- Tensor products along compatible ring isomorphisms are ring isomorphic on pure tensors. -/
theorem tensorMapEquiv {R S T R' S' T' : Type*}
    [CommRing R] [CommRing S] [CommRing T] [CommRing R'] [CommRing S'] [CommRing T']
    [Algebra R S] [Algebra R T] [Algebra R' S'] [Algebra R' T']
    (eR : R ≃+* R') (eS : S ≃+* S') (eT : T ≃+* T')
    (hs : eS.toRingHom.comp (algebraMap R S) = (algebraMap R' S').comp eR.toRingHom)
    (ht : eT.toRingHom.comp (algebraMap R T) = (algebraMap R' T').comp eR.toRingHom) :
    ∃ e : S ⊗[R] T ≃+* S' ⊗[R'] T', ∀ s t, e (s ⊗ₜ[R] t) = eS s ⊗ₜ[R'] eT t := by
  have hs' : eS.symm.toRingHom.comp (algebraMap R' S') =
      (algebraMap R S).comp eR.symm.toRingHom := by
    apply RingHom.ext
    intro x
    apply eS.injective
    change eS (eS.symm (algebraMap R' S' x)) = eS (algebraMap R S (eR.symm x))
    rw [eS.apply_symm_apply]
    have h := RingHom.congr_fun hs (eR.symm x)
    change eS (algebraMap R S (eR.symm x)) = algebraMap R' S' (eR (eR.symm x)) at h
    rw [eR.apply_symm_apply] at h
    exact h.symm
  have ht' : eT.symm.toRingHom.comp (algebraMap R' T') =
      (algebraMap R T).comp eR.symm.toRingHom := by
    apply RingHom.ext
    intro x
    apply eT.injective
    change eT (eT.symm (algebraMap R' T' x)) = eT (algebraMap R T (eR.symm x))
    rw [eT.apply_symm_apply]
    have h := RingHom.congr_fun ht (eR.symm x)
    change eT (algebraMap R T (eR.symm x)) = algebraMap R' T' (eR (eR.symm x)) at h
    rw [eR.apply_symm_apply] at h
    exact h.symm
  let f := mapRingHom eR.toRingHom eS.toRingHom eT.toRingHom hs ht
  let g := mapRingHom eR.symm.toRingHom eS.symm.toRingHom eT.symm.toRingHom hs' ht'
  have hleft : Function.LeftInverse g f := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul s t =>
      simp only [f, g, mapRingHom_tmul, RingEquiv.symm_toRingHom_apply_toRingHom_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hright : Function.RightInverse g f := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul s t =>
      simp only [f, g, mapRingHom_tmul, RingEquiv.toRingHom_apply_symm_toRingHom_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  refine ⟨RingEquiv.ofBijective f ⟨hleft.injective, hright.surjective⟩, fun s t => ?_⟩
  change f (s ⊗ₜ[R] t) = _
  exact mapRingHom_tmul _ _ _ _ _ _ _

/-- Base change a product decomposition whose embeddings differ by Frobenius twists. -/
theorem baseChangeSplit {f : ℕ} (σ : A ≃+* A) (σ' : A' ≃+* A')
    (hσ : ∀ a, algebraMap A A' (σ a) = σ' (algebraMap A A' a))
    (ιO : O →+* P)
    (split : A ⊗[k] O ≃+* (Fin f → P))
    (hs : ∀ x o i, split (x ⊗ₜ[k] o) i =
      algebraMap A P ((σ.symm ^ i.val) x) * ιO o) :
    ∃ e : A' ⊗[k] O ≃+* (Fin f → A' ⊗[A] P),
      ∀ x o i, e (x ⊗ₜ[k] o) i = ((σ'.symm ^ i.val) x) ⊗ₜ[A] ιO o := by
  let β (i : Fin f) := (algebraMap A P).comp (σ.symm ^ i.val).toRingHom
  let Q := fun i : Fin f => ScalarTarget (β i)
  let s : A ⊗[k] O ≃ₐ[A] (∀ i, Q i) :=
    { split with
      map_smul' := by
        intro a x
        funext i
        change split (a • x) i = β i a * split x i
        rw [Algebra.smul_def, map_mul, Pi.mul_apply, Algebra.TensorProduct.algebraMap_apply,
          Algebra.algebraMap_self_apply, hs, map_one, mul_one]
        rfl }
  let base := Algebra.TensorProduct.cancelBaseChange k A A' A' O
  let e := base.symm.trans ((Algebra.TensorProduct.congr (.refl : A' ≃ₐ[A'] A') s).trans
    (Algebra.TensorProduct.piRight A A' A' Q))
  have hinv (a : A) : algebraMap A A' (σ.symm a) = σ'.symm (algebraMap A A' a) := by
    apply σ'.injective
    rw [← hσ, σ.apply_symm_apply, σ'.apply_symm_apply]
  have hpow (n : ℕ) (a : A) : algebraMap A A' ((σ.symm ^ n) a) =
      (σ'.symm ^ n) (algebraMap A A' a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      exact (hinv _).trans (congrArg σ'.symm ih)
  have H (i : Fin f) : ∃ e : A' ⊗[A] Q i ≃+* A' ⊗[A] P,
      ∀ x y, e (x ⊗ₜ[A] y) = ((σ'.symm ^ i.val) x) ⊗ₜ[A] (ScalarTarget.ringEquiv (β i)) y := by
    apply tensorMapEquiv (σ.symm ^ i.val) (σ'.symm ^ i.val) (ScalarTarget.ringEquiv (β i))
    · apply RingHom.ext
      intro a
      exact (hpow i.val a).symm
    · rfl
  choose E hE using H
  let F : (∀ i, A' ⊗[A] Q i) ≃+* (Fin f → A' ⊗[A] P) :=
    RingEquiv.piCongrRight E
  refine ⟨e.toRingEquiv.trans F, fun x o i => ?_⟩
  have hs1 : s (1 ⊗ₜ[k] o) i = ιO o := by
    change split (1 ⊗ₜ[k] o) i = _
    rw [hs, map_one, map_one, one_mul]
  simp only [e, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.congr_apply, F, RingEquiv.piCongrRight_apply]
  rw [show base.symm (x ⊗ₜ[k] o) = x ⊗ₜ[A] ((1 : A) ⊗ₜ[k] o) from
      Algebra.TensorProduct.cancelBaseChange_symm_tmul k A A' A' O x o,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.piRight_tmul, hE]
  change (σ'.symm ^ i.val) x ⊗ₜ[A] (ScalarTarget.ringEquiv (β i)) (s (1 ⊗ₜ[k] o) i) = _
  rw [hs1]
  rfl

end BaseChangeSplit


section QuotientBaseChange

variable {A A' P Q T : Type*} [CommRing A] [CommRing A'] [CommRing P] [CommRing Q] [CommRing T]
    [Algebra A A'] [Algebra A P]

local notation "inL" => (Algebra.TensorProduct.includeLeftRingHom : A' →+* A' ⊗[A] P)
local notation "inR" => AlgHom.toRingHom (Algebra.TensorProduct.includeRight : P →ₐ[A] A' ⊗[A] P)

/-- Extend a surjective quotient through base change when the kernel on the scalar ring extends to the new scalar quotient. -/
theorem quotientBaseChange (f : P →+* Q) (g : A' →+* T) (h : Q →+* T)
    (hf : Function.Surjective (f.comp (algebraMap A P)))
    (hg : Function.Surjective g)
    (he : g.comp (algebraMap A A') = (h.comp f).comp (algebraMap A P))
    (hk : RingHom.ker g = (RingHom.ker (f.comp (algebraMap A P))).map (algebraMap A A')) :
    ∃ G : A' ⊗[A] P →+* T, Function.Surjective G ∧
      G.comp (inL) = g ∧ G.comp (inR) = h.comp f ∧
      RingHom.ker G = (RingHom.ker f).map (inR) := by
  let G := Algebra.TensorProduct.liftRingHom g (h.comp f) he
  have hL : G.comp (inL) = g := Algebra.TensorProduct.liftRingHom_comp_includeLeftRingHom g (h.comp f) he
  have hR : G.comp (inR) = h.comp f := Algebra.TensorProduct.liftRingHom_comp_includeRight g (h.comp f) he
  have hsur : Function.Surjective G := fun t => by
    obtain ⟨a, ha⟩ := hg t
    exact ⟨inL a, (RingHom.congr_fun hL a).trans ha⟩
  let I := (RingHom.ker f).map (inR)
  have hi : I ≤ RingHom.ker G := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change G (inR x) = 0
    rw [← RingHom.comp_apply, hR, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  have hrep (x : A' ⊗[A] P) : ∃ a : A', x - inL a ∈ I := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a+b, ?_⟩
      rw [map_add, add_sub_add_comm]
      exact I.add_mem ha hb
    | tmul a y =>
      obtain ⟨s, hs⟩ := hf (f y)
      have hzero : y - algebraMap A P s ∈ RingHom.ker f := by
        rw [RingHom.mem_ker, map_sub, ← RingHom.comp_apply, hs, sub_self]
      refine ⟨a * algebraMap A A' s, ?_⟩
      have ha : a ⊗ₜ[A] y - inL (a * algebraMap A A' s) =
          inL a * inR (y - algebraMap A P s) := by
        rw [map_sub, mul_sub]
        congr 1
        · change a ⊗ₜ[A] y = (a ⊗ₜ[A] (1 : P)) * ((1 : A') ⊗ₜ[A] y)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        · change (a * algebraMap A A' s) ⊗ₜ[A] (1 : P) =
            (a ⊗ₜ[A] (1 : P)) * ((1 : A') ⊗ₜ[A] algebraMap A P s)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [Algebra.algebraMap_eq_smul_one (R := A) (A := P), TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
            mul_comm a]
      rw [ha]
      exact I.mul_mem_left _ (Ideal.mem_map_of_mem _ hzero)
  refine ⟨G, hsur, hL, hR, le_antisymm (fun x hx => ?_) hi⟩
  obtain ⟨a, ha⟩ := hrep x
  have hz := RingHom.mem_ker.mp (hi ha)
  have hg0 : a ∈ RingHom.ker g := by
    rw [RingHom.mem_ker, ← RingHom.congr_fun hL a]
    rw [map_sub, RingHom.mem_ker.mp hx, zero_sub, neg_eq_zero] at hz
    exact hz
  have haI : inL a ∈ I := by
    rw [hk] at hg0
    have hle : (RingHom.ker (f.comp (algebraMap A P))).map (algebraMap A A') ≤ I.comap (inL) := by
      rw [Ideal.map_le_iff_le_comap]
      intro s hs
      change inL (algebraMap A A' s) ∈ I
      have h : inL (algebraMap A A' s) = inR (algebraMap A P s) :=
        by
          change algebraMap A A' s ⊗ₜ[A] (1 : P) = (1 : A') ⊗ₜ[A] algebraMap A P s
          rw [Algebra.algebraMap_eq_smul_one (R := A) (A := P), TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      rw [h]
      exact Ideal.mem_map_of_mem _ hs
    exact hle hg0
  exact sub_add_cancel x (inL a) ▸ I.add_mem ha haI

end QuotientBaseChange


section CompleteFactor

variable {k A O B : Type*} [CommRing k] [CommRing A] [CommRing O] [CommRing B]
    [Algebra k A] [Algebra k O] [Module.Finite k O] [Module.Projective k O]

/-- A factor of a finite projective algebra over a complete ring is complete for the same integer parameter, which remains regular. -/
theorem completeFactor {f : ℕ} (hf : 0 < f) (split : A ⊗[k] O ≃+* (Fin f → B))
    (p : ℕ) (hp : IsRegular (p : A)) (hc : IsAdicComplete (Ideal.span {(p : A)}) A) :
    IsRegular (p : B) ∧ IsAdicComplete (Ideal.span {(p : B)}) B := by
  let := hc
  have hcomp := IsAdicComplete.tensorProduct_of_finite_projective (A := k) (Ideal.span {(p : A)}) O
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at hcomp
  let i : Fin f := ⟨0,hf⟩
  have hreg : IsRegular (p : A ⊗[k] O) := by
    have h := Module.Flat.algebraMap_mem_nonZeroDivisors (A := A ⊗[k] O)
      (isRegular_iff_mem_nonZeroDivisors.mp hp)
    rw [map_natCast] at h
    exact isRegular_iff_mem_nonZeroDivisors.mpr h
  constructor
  · apply isRegular_iff_mem_nonZeroDivisors.mpr
    apply mem_nonZeroDivisors_iff_left.mpr
    intro x hx
    let y : Fin f → B := fun _ => x
    have hy : (p : A ⊗[k] O) * split.symm y = 0 := by
      apply split.injective
      rw [map_mul, map_natCast, split.apply_symm_apply, map_zero]
      funext j
      rw [Pi.mul_apply, Pi.natCast_apply, Pi.zero_apply]
      exact hx
    have hz := (mem_nonZeroDivisors_iff_left.mp (isRegular_iff_mem_nonZeroDivisors.mp hreg)) _ hy
    have heq : y = 0 := by
      rw [← split.apply_symm_apply y, hz, map_zero]
    exact congrFun heq i
  · have h := (IsAdicComplete.congr_ringEquiv (Ideal.span {(p : A ⊗[k] O)}) split).mpr hcomp
    rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
    let : IsAdicComplete (Ideal.span {fun _ : Fin f => (p : B)}) (Fin f → B) := h
    exact IsAdicComplete.of_pi_span_singleton (fun _ : Fin f => (p : B)) i

/-- Transfer regularity and completeness from an integer parameter to a parameter with an associated positive power. -/
theorem regularComplete_of_associated_pow {B : Type*} [CommRing B] {p t : B} {n : ℕ}
    (hp : IsRegular p) (hc : IsAdicComplete (Ideal.span {p}) B) (hn : n ≠ 0)
    (he : Associated p (t ^ n)) :
    IsRegular t ∧ IsAdicComplete (Ideal.span {t}) B := by
  let := hc
  have hspan : Ideal.span {t ^ n} = Ideal.span {p} :=
    le_antisymm (Ideal.span_singleton_le_span_singleton.mpr he.dvd)
      (Ideal.span_singleton_le_span_singleton.mpr he.symm.dvd)
  refine ⟨?_, IsAdicComplete.of_span_singleton_pow_eq hn hspan⟩
  obtain ⟨u, hu⟩ := he.symm
  have h : IsRegular (t ^ n) := IsRegular.of_mul_left (hu.symm ▸ hp)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ'] at h
  exact h.of_mul_left

end CompleteFactor

section ExtThree

variable {A B C D M N V : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [CommRing V] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module V N]
    {a : A →+* B} {b : B →+* C} {c : C →+* D} {d : D →+* V}

private theorem pullback_ext_two {N' : Type*} [AddCommGroup N'] [Module D N']
    {F G : PullbackModule b (PullbackModule a M) →ₛₗ[c] N'}
    (h : ∀ m, F (PullbackModule.tmul b 1 (PullbackModule.tmul a 1 m)) =
      G (PullbackModule.tmul b 1 (PullbackModule.tmul a 1 m))) : F = G := by
  apply PullbackModule.semilinear_ext
  let : RingHomCompTriple b c (c.comp b) := ⟨rfl⟩
  have h' : F.comp (PullbackModule.toBase b _) = G.comp (PullbackModule.toBase b _) :=
    PullbackModule.semilinear_ext (by simpa only [LinearMap.comp_apply, PullbackModule.toBase_apply] using h)
  simpa only [LinearMap.comp_apply, PullbackModule.toBase_apply] using DFunLike.congr_fun h'

private theorem pullback_ext_three {F G : PullbackModule c (PullbackModule b (PullbackModule a M)) →ₛₗ[d] N}
    (h : ∀ m, F (PullbackModule.tmul c 1 (PullbackModule.tmul b 1 (PullbackModule.tmul a 1 m))) =
      G (PullbackModule.tmul c 1 (PullbackModule.tmul b 1 (PullbackModule.tmul a 1 m)))) : F = G := by
  apply PullbackModule.semilinear_ext
  let : RingHomCompTriple c d (d.comp c) := ⟨rfl⟩
  have h' : F.comp (PullbackModule.toBase c _) = G.comp (PullbackModule.toBase c _) :=
    pullback_ext_two (by simpa only [LinearMap.comp_apply, PullbackModule.toBase_apply] using h)
  simpa only [LinearMap.comp_apply, PullbackModule.toBase_apply] using DFunLike.congr_fun h'

end ExtThree
/-- A common clearing power gives an integral identity for the two transported wrap comparisons. -/
theorem clearedWrap_eq {P M N : Type*} [CommRing P] [AddCommGroup M] [Module P M]
    [Module.Finite P M] [Module.Projective P M] [AddCommGroup N] [Module P N]
    {z : P} (hz : IsRegular z) (e : N ≃ₗ[P] M)
    {x : PullbackModule (algebraMap P (Localization.Away z)) M}
    {x' : PullbackModule (algebraMap P (Localization.Away z)) N}
    (hx : PullbackModule.mapEquiv (algebraMap P (Localization.Away z)) e x' = x)
    {k l : ℕ} {y : M} {y' : N}
    (hy : algebraMap P (Localization.Away z) z ^ k • x =
      PullbackModule.tmul (algebraMap P (Localization.Away z)) 1 y)
    (hy' : algebraMap P (Localization.Away z) z ^ l • x' =
      PullbackModule.tmul (algebraMap P (Localization.Away z)) 1 y') :
    z ^ k • e y' = z ^ l • y := by
  let lp := algebraMap P (Localization.Away z)
  have h' := congrArg (PullbackModule.mapEquiv lp e) hy'
  rw [map_smul, hx, PullbackModule.mapEquiv_tmul] at h'
  apply integralLocalization_injective (M := M) hz
  simp only [PullbackModule.toBase_apply, PullbackModule.tmul_smul, one_mul, map_pow]
  rw [← mul_one (lp z ^ k), ← PullbackModule.smul_tmul, ← h',
    ← mul_one (lp z ^ l), ← PullbackModule.smul_tmul, ← hy, smul_comm, mul_one]

/-- Scalar extension takes the identity module isomorphism to the identity. -/
theorem mapEquiv_refl_aux {A P M : Type*} [CommRing A] [CommRing P] [AddCommGroup M]
    [Module A M] (f : A →+* P) :
    PullbackModule.mapEquiv f (LinearEquiv.refl A M) =
      LinearEquiv.refl P (PullbackModule f M) := by
  apply LinearEquiv.toLinearMap_injective
  rw [PullbackModule.mapEquiv_toLinearMap, LinearEquiv.refl_toLinearMap,
    LinearEquiv.refl_toLinearMap, PullbackModule.map_id]


section AdicRestriction
open NumberField IsDedekindDomain Masullo.ADIII
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {R S : Type} [CommRing R] [Algebra (𝓞 F) R] [CommRing S] [Algebra (𝓞 F) S]
variable {r : ℕ} {X : Shtuka.{0,0,0,0} G R r}
local notation "D₀[" R "]" => LocalDisc F H w R
local notation "Dₜ[" R "]" => AdicLocalRing G v w R
local notation "t₀[" R "]" => familyDivisionFactor G v w R 1
private theorem adicToPuncturedDisc_change (hw : w.asIdeal.LiesOver v.asIdeal) (t : R →ₐ[𝓞 F] S) (j : ℕ) :
    (adicToPuncturedDisc G S hw j).comp (AdicLocalRing.baseChange G v w t) =
      (PuncturedDivisionDisc.baseChange G v w (j + 1) t).comp (adicToPuncturedDisc G R hw j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers t₀[R])
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, AdicLocalRing.baseChange_algebraMap]
  rw [← RingHom.comp_apply (adicToPuncturedDisc G S hw j), adicToPuncturedDisc_comp_algebraMap,
    ← RingHom.comp_apply (adicToPuncturedDisc G R hw j), adicToPuncturedDisc_comp_algebraMap]
  simp only [toPuncturedDisc, RingHom.comp_apply, PuncturedDivisionDisc.baseChange_algebraMap]
  exact congrArg (algebraMap (DivisionDisc G v w S (j + 1)) (PuncturedDivisionDisc G v w S (j + 1)))
    (RingHom.congr_fun (DivisionDisc.baseChange_comp_toDivisionDisc G v w (j + 1) t) x).symm

private theorem restrict_change (hw : w.asIdeal.LiesOver v.asIdeal) (t : R →ₐ[𝓞 F] S) (a : AdicExtensionAt X v w hw) (j : ℕ) :
    restrictAdicComparison G S (canonicalLocalGround g hw) (PullbackModule (GlobalDisc.baseChange F H t) X.carrier)
      (AdicShtuka.pullbackComp G t hw a.adicComp) j =
    Shtuka.pullbackEdge G t hw j (restrictAdicComparison G R (canonicalLocalGround g hw) X.carrier a.adicComp j) := by
  apply LinearEquiv.toLinearMap_injective
  apply pullback_ext_three
  intro m
  simp only [LinearEquiv.coe_toLinearMap, restrictAdicComparison_tmul, AdicShtuka.pullbackComp,
    Shtuka.pullbackEdge, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul,
    map_one, mul_one]
  generalize a.adicComp (PullbackModule.tmul (legMap G (canonicalLocalGround g hw) R (algebraMap D₀[R] Dₜ[R]) 1) 1 m) = x
  induction x using PullbackModule.inductionOn with
  | tmul s m =>
    simp only [PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul,
      PullbackModule.compEquiv_symm_tmul, one_mul]
    have h := RingHom.congr_fun (adicToPuncturedDisc_change hw t j) s
    simp only [RingHom.comp_apply] at h
    rw [h]
  | add x y hx hy => simp only [PullbackModule.tmul_add, map_add, hx, hy]

/-- Restrict an extended adic comparison after parameter change. The resulting
edge is the parameter change of the original restricted comparison. -/
theorem adicExtension_change (hw : w.asIdeal.LiesOver v.asIdeal) (t : R →ₐ[𝓞 F] S) (a : AdicExtensionAt X v w hw) :
    ∃ a' : AdicExtensionAt ((Shtuka.pullback G t r).obj X) v w hw,
      a'.adicComp = AdicShtuka.pullbackComp G t hw a.adicComp := by
  refine ⟨⟨AdicShtuka.pullbackComp G t hw a.adicComp, fun j => ?_⟩, rfl⟩
  change restrictAdicComparison G S (canonicalLocalGround g hw) (PullbackModule (GlobalDisc.baseChange F H t) X.carrier)
    (AdicShtuka.pullbackComp G t hw a.adicComp) j =
    Shtuka.pullbackEdge G t hw j (X.edge v w hw j)
  rw [restrict_change hw t a j, a.restrict_eq]


end AdicRestriction

section BaseChangeFrames

open scoped Matrix
open Matrix (GeneralLinearGroup)
open Matrix.GeneralLinearGroup (map)

/-- Extend a semilinear map across a commuting square of coefficient maps. -/
def scalarTransfer {A A' Q Q' V V' : Type*} [CommRing A] [CommRing A'] [CommRing Q] [CommRing Q']
    [AddCommGroup V] [Module A V] [AddCommGroup V'] [Module A' V']
    {a : A →+* Q} {a' : A' →+* Q'} {d : A →+* A'} {d' : Q →+* Q'}
    (h : a'.comp d = d'.comp a) (T : V →ₛₗ[d] V') :
    PullbackModule a V →ₛₗ[d'] PullbackModule a' V' :=
  PullbackModule.liftSemi a d'
    { toFun := fun x => PullbackModule.tmul a' 1 (T x)
      map_add' := fun x y => by rw [map_add, PullbackModule.tmul_add]
      map_smul' := fun r x => by
        rw [T.map_smulₛₗ, PullbackModule.tmul_smul, one_mul, PullbackModule.smul_tmul,
          mul_one, ← RingHom.comp_apply, h] }

/-- The extended semilinear map on a pure tensor. -/
theorem scalarTransfer_tmul {A A' Q Q' V V' : Type*} [CommRing A] [CommRing A'] [CommRing Q] [CommRing Q']
    [AddCommGroup V] [Module A V] [AddCommGroup V'] [Module A' V']
    {a : A →+* Q} {a' : A' →+* Q'} {d : A →+* A'} {d' : Q →+* Q'}
    (h : a'.comp d = d'.comp a) (T : V →ₛₗ[d] V') (s : Q) (x : V) :
    scalarTransfer h T (PullbackModule.tmul a s x) = PullbackModule.tmul a' (d' s) (T x) := by
  rw [scalarTransfer, PullbackModule.liftSemi_tmul]
  change d' s • PullbackModule.tmul a' 1 (T x) = _
  rw [PullbackModule.smul_tmul, mul_one]

/-- A semilinear base-change equivalence remains an equivalence after further scalar extension. -/
theorem scalarTransferEquiv {A A' Q Q' V V' : Type*} [CommRing A] [CommRing A'] [CommRing Q] [CommRing Q']
    [AddCommGroup V] [Module A V] [AddCommGroup V'] [Module A' V']
    {a : A →+* Q} {a' : A' →+* Q'} {d : A →+* A'} {d' : Q →+* Q'}
    (h : a'.comp d = d'.comp a) (T : V →ₛₗ[d] V')
    (e : PullbackModule d V ≃ₗ[A'] V') (he : ∀ x, e (PullbackModule.tmul d 1 x) = T x) :
    ∃ E : PullbackModule d' (PullbackModule a V) ≃ₗ[Q'] PullbackModule a' V',
      ∀ x, E (PullbackModule.tmul d' 1 x) = scalarTransfer h T x := by
  let E := ((PullbackModule.compEquiv a d' V).trans (PullbackModule.congr h.symm V)).trans
    ((PullbackModule.compEquiv d a' V).symm.trans (PullbackModule.mapEquiv a' e))
  refine ⟨E, ?_⟩
  intro x
  induction x using PullbackModule.inductionOn with
  | add x y hx hy => rw [PullbackModule.tmul_add, map_add, map_add, hx, hy]
  | tmul s x =>
    simp only [E, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul, one_mul, PullbackModule.congr_tmul,
      PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul, he, scalarTransfer_tmul]


section EndFrameTransport
variable {p n : ℕ} [Fact p.Prime]
variable {A A' N N' : Type} [CommRing A] [CommRing A'] [AddCommGroup N] [Module A N]
    [AddCommGroup N'] [Module A' N'] {σ : A ≃+* A} {σ' : A' ≃+* A'} {ξ : A} {ξ' : A'}
local notation "locA" => algebraMap A (Localization.Away ξ)
local notation "locA'" => algebraMap A' (Localization.Away ξ')
local notation "frobLocA" => RingHom.comp locA σ.toRingHom
local notation "frobLocA'" => RingHom.comp locA' σ'.toRingHom

/-- Base change of an end frame along compatible maps of Frobenius modules and end rings. -/
theorem transportEndFrame
    {E : FrobeniusEnd (p := p) σ ξ} {E' : FrobeniusEnd (p := p) σ' ξ'}
    {D : ShtukaDatum p n}
    {F₀ : PullbackModule frobLocA N ≃ₗ[Localization.Away ξ] PullbackModule locA N}
    {F₁ : PullbackModule frobLocA' N' ≃ₗ[Localization.Away ξ'] PullbackModule locA' N'}
    {δ : A →+* A'} {locMap : Localization.Away ξ →+* Localization.Away ξ'} {d : E.G →+* E'.G}
    (hL : (locA').comp δ = locMap.comp locA)
    (hFar : E'.ι.comp locMap = d.comp E.ι)
    (hφ : d.comp E.φ.toRingHom = E'.φ.toRingHom.comp d)
    (hcoeff : d.comp E.coeff = E'.coeff)
    (T : N →ₛₗ[δ] N') (e : PullbackModule δ N ≃ₗ[A'] N')
    (he : ∀ x, e (PullbackModule.tmul δ 1 x) = T x)
    (hlin : ∀ x, scalarTransfer hL T (F₀ (PullbackModule.tmul frobLocA 1 x)) =
      F₁ (PullbackModule.tmul frobLocA' 1 (T x)))
    (ρ : EndFrame E D F₀) :
    ∃ ρ' : EndFrame E' D F₁, ∀ x j,
      ρ'.frame (PullbackModule.tmul E'.ι 1 (PullbackModule.tmul locA' 1 (T x))) j =
        d (ρ.frame (PullbackModule.tmul E.ι 1 (PullbackModule.tmul locA 1 x)) j) := by
  let S := scalarTransfer hL T
  obtain ⟨e₀, he₀⟩ := scalarTransferEquiv hL T e he
  obtain ⟨e₁, he₁⟩ := scalarTransferEquiv hFar S e₀ he₀
  let τ := E'.φ
  let h₀ := E.ι
  let h₁ := E'.ι
  let frame := e₁.symm.trans ((PullbackModule.mapEquiv d ρ.frame).trans (PullbackModule.piEquiv d _))
  have hframe (x : PullbackModule locA N) (j : Fin n) :
      frame (PullbackModule.tmul h₁ 1 (S x)) j = d (ρ.frame (PullbackModule.tmul h₀ 1 x) j) := by
    have h : e₁ (PullbackModule.tmul d 1 (PullbackModule.tmul h₀ 1 x)) =
        PullbackModule.tmul h₁ 1 (S x) := by
      rw [he₁, scalarTransfer_tmul, map_one]
    have h' := e₁.symm_apply_eq.mpr h.symm
    simp only [frame, LinearEquiv.trans_apply, h', PullbackModule.mapEquiv_tmul,
      PullbackModule.piEquiv_tmul, one_mul]
  let act := (GeneralLinearGroup.toLin (map E'.coeff D.b)).toLinearEquiv
  have hT (x : N) :
      frame (PullbackModule.tmul h₁ 1 (F₁ (PullbackModule.tmul frobLocA' 1 (T x)))) =
        act (fun j => τ (frame (PullbackModule.tmul h₁ 1 (PullbackModule.tmul locA' 1 (T x))) j)) := by
    rw [← hlin x]
    have hx : S (PullbackModule.tmul locA 1 x) = PullbackModule.tmul locA' 1 (T x) := by
      rw [scalarTransfer_tmul, map_one]
    rw [← hx]
    have hL : frame (PullbackModule.tmul h₁ 1 (S (F₀ (PullbackModule.tmul frobLocA 1 x)))) =
        fun j => d (ρ.frame (PullbackModule.tmul h₀ 1 (F₀ (PullbackModule.tmul frobLocA 1 x))) j) :=
      funext fun j => hframe _ j
    have hR : (fun j => τ (frame (PullbackModule.tmul h₁ 1 (S (PullbackModule.tmul locA 1 x))) j)) =
        fun j => d (E.φ (ρ.frame (PullbackModule.tmul h₀ 1 (PullbackModule.tmul locA 1 x)) j)) := by
      funext j
      rw [hframe]
      exact (RingHom.congr_fun hφ _).symm
    rw [hL, hR, ρ.equivariant x]
    funext j
    have heq := d.map_mulVec ((map E.coeff D.b : GL (Fin n) E.G) : Matrix _ _ _)
      (fun j => E.φ (ρ.frame (PullbackModule.tmul h₀ 1 (PullbackModule.tmul locA 1 x)) j)) j
    have hc : map d (map E.coeff D.b) = map E'.coeff D.b := by
      rw [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp]
      exact congrArg (fun e => map e D.b) hcoeff
    change _ = (GeneralLinearGroup.toLin (map E'.coeff D.b)).toLinearEquiv _ j
    rw [← hc]
    exact heq
  have hAll (x : N') :
      frame (PullbackModule.tmul h₁ 1 (F₁ (PullbackModule.tmul frobLocA' 1 x))) =
        act (fun j => τ (frame (PullbackModule.tmul h₁ 1 (PullbackModule.tmul locA' 1 x)) j)) := by
    obtain ⟨x, rfl⟩ := e.surjective x
    induction x using PullbackModule.inductionOn with
    | add x y hx hy =>
      simp only [map_add, PullbackModule.tmul_add, Pi.add_apply] at hx hy ⊢
      change _ = act ((fun j => τ (frame (PullbackModule.tmul h₁ 1
        (PullbackModule.tmul locA' 1 (e x))) j)) + (fun j => τ (frame (PullbackModule.tmul h₁ 1
        (PullbackModule.tmul locA' 1 (e y))) j)))
      rw [map_add, hx, hy]
    | tmul s x =>
      have h : e (PullbackModule.tmul δ s x) = s • T x := by
        calc
          e (PullbackModule.tmul δ s x) = e (s • PullbackModule.tmul δ 1 x) := by
            rw [PullbackModule.smul_tmul, mul_one]
          _ = s • T x := by rw [map_smul, he]
      rw [h, PullbackModule.tmul_smul, one_mul, ← mul_one (frobLocA' s), ← PullbackModule.smul_tmul,
        map_smul, PullbackModule.tmul_smul, one_mul, ← mul_one (h₁ (frobLocA' s)), ← PullbackModule.smul_tmul,
        map_smul, hT]
      have hr : (fun j => τ (frame (PullbackModule.tmul h₁ 1 (PullbackModule.tmul locA' 1 (s • T x))) j)) =
          (h₁ (frobLocA' s)) • (fun j => τ (frame (PullbackModule.tmul h₁ 1 (PullbackModule.tmul locA' 1 (T x))) j)) := by
        rw [PullbackModule.tmul_smul, one_mul, ← mul_one (locA' s), ← PullbackModule.smul_tmul,
          PullbackModule.tmul_smul, one_mul, ← mul_one (h₁ (locA' s)), ← PullbackModule.smul_tmul,
          map_smul]
        funext j
        rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul]
        exact congrArg (· * τ (frame (PullbackModule.tmul h₁ 1 (PullbackModule.tmul locA' 1 (T x))) j))
          (E'.frob s)
      rw [hr, map_smul]
  refine ⟨⟨frame, hAll⟩, ?_⟩
  intro x j
  have hx : S (PullbackModule.tmul locA 1 x) = PullbackModule.tmul locA' 1 (T x) := by
    rw [scalarTransfer_tmul, map_one]
  dsimp only
  rw [← hx, hframe]

end EndFrameTransport

end BaseChangeFrames

section FrameColumns

/-- Two semilinear maps out of the iterated scalar extension of a product of tensors
agree if they agree on the individual pure tensor columns. -/
theorem frameColumns_ext {A B C E Q M I : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing E] [CommRing Q]
    [AddCommGroup M] [Module A M] [Fintype I] [DecidableEq I]
    {a : A →+* B} [Module C (I → PullbackModule a M)] {c : C →+* E} {e : E →+* Q}
    {Q' : Type*} [CommRing Q'] {d : Q →+* Q'}
    {V' : Type*} [AddCommGroup V'] [Module Q' V']
    {F G : PullbackModule e (PullbackModule c (I → PullbackModule a M)) →ₛₗ[d] V'}
    (h : ∀ i s m, F (PullbackModule.tmul e 1 (PullbackModule.tmul c 1 (Pi.single i
      (PullbackModule.tmul a s m)))) = G (PullbackModule.tmul e 1 (PullbackModule.tmul c 1
      (Pi.single i (PullbackModule.tmul a s m))))) : F = G := by
  let : RingHomCompTriple e d (d.comp e) := ⟨rfl⟩
  let : RingHomCompTriple c (d.comp e) ((d.comp e).comp c) := ⟨rfl⟩
  let Fc := F.comp (PullbackModule.toBase e _)
  let Gc := G.comp (PullbackModule.toBase e _)
  let Fa := Fc.comp (PullbackModule.toBase c _)
  let Ga := Gc.comp (PullbackModule.toBase c _)
  have hs (i : I) (x : PullbackModule a M) : Fa (Pi.single i x) = Ga (Pi.single i x) := by
    induction x using PullbackModule.inductionOn with
    | tmul s m =>
      simpa only [Fa, Ga, Fc, Gc, LinearMap.comp_apply, PullbackModule.toBase_apply] using h i s m
    | add x y hx hy => rw [Pi.single_add, map_add, map_add, hx, hy]
  have ha : Fa = Ga := by
    apply LinearMap.ext
    intro x
    calc
      Fa x = Fa (∑ i, Pi.single i (x i)) := congrArg Fa (Finset.univ_sum_single x).symm
      _ = Ga (∑ i, Pi.single i (x i)) := by simp only [map_sum, hs]
      _ = Ga x := congrArg Ga (Finset.univ_sum_single x)
  have hc : Fc = Gc := by
    apply PullbackModule.semilinear_ext
    intro x
    simpa only [Fa, Ga, LinearMap.comp_apply, PullbackModule.toBase_apply] using DFunLike.congr_fun ha x
  apply PullbackModule.semilinear_ext
  intro x
  simpa only [Fc, Gc, LinearMap.comp_apply, PullbackModule.toBase_apply] using DFunLike.congr_fun hc x

end FrameColumns

end Masullo.PartIV.Shtukas.AdicFamilyAlgebra
