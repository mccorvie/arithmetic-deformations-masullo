module

public import Masullo.AppendixA.SmallEtale.AugmentedRoofs
import Masullo.AppendixA.SmallEtale.TranspositionHomotopy_Imports

/-! Complete, Appendix A.

ADI v1, §3.6.1. Prolongation of the transposition homotopy on the small site. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite
open CategoryTheory AlgebraicGeometry
open Masullo.ADII (h jacksonComplex)
open scoped Classical
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "𝔲" i => (MvPolynomial.C h * MvPolynomial.X i)

section EtaleLift
variable {A Bm C : Type*} [CommRing A] [CommRing Bm] [CommRing C]

private theorem etale_ringHom_ext {l : A →+* Bm} (hl : l.Etale) {J : Ideal C} (hJ : IsNilpotent J)
    {g₁ g₂ : Bm →+* C} (h₀ : g₁.comp l = g₂.comp l)
    (h₁ : ∀ x, Ideal.Quotient.mk J (g₁ x) = Ideal.Quotient.mk J (g₂ x)) : g₁ = g₂ := by
  let := l.toAlgebra
  let := (g₁.comp l).toAlgebra
  have : Algebra.Etale A Bm := hl
  let f₁ : Bm →ₐ[A] C := { g₁ with commutes' := fun _ ↦ rfl }
  let f₂ : Bm →ₐ[A] C := { g₂ with commutes' := fun a ↦ (RingHom.congr_fun h₀ a).symm }
  have := Algebra.FormallyUnramified.ext J hJ (g₁ := f₁) (g₂ := f₂) h₁
  exact RingHom.ext fun x ↦ AlgHom.congr_fun this x

private theorem etale_ringHom_lift {l : A →+* Bm} (hl : l.Etale) {J : Ideal C} (hJ : IsNilpotent J)
    (φ : A →+* C) (g : Bm →+* C ⧸ J) (hg : g.comp l = (Ideal.Quotient.mk J).comp φ) :
    ∃ g' : Bm →+* C, (Ideal.Quotient.mk J).comp g' = g ∧ g'.comp l = φ := by
  let := l.toAlgebra
  let := φ.toAlgebra
  have : Algebra.Etale A Bm := hl
  let f : Bm →ₐ[A] C ⧸ J := { g with commutes' := fun a ↦ RingHom.congr_fun hg a }
  refine ⟨Algebra.FormallySmooth.lift J hJ f, ?_, ?_⟩
  · exact RingHom.ext fun x ↦ Algebra.FormallySmooth.mk_lift J hJ f x
  · exact RingHom.ext fun a ↦ (Algebra.FormallySmooth.lift J hJ f).commutes a

private theorem flat_relation [Algebra A Bm] [Module.Flat A Bm] {u : A} {x : Bm}
    (hx : algebraMap A Bm u * x = 0) :
    ∃ (r : ℕ) (a : Fin r → A) (y : Fin r → Bm), x = ∑ j, a j • y j ∧ ∀ j, u * a j = 0 := by
  have hrel : ∑ _j : Fin 1, u • x = 0 := by
    rw [Fin.sum_univ_one, Algebra.smul_def]; exact hx
  obtain ⟨r, a, y, hxy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Fin 1 ↦ u) (x := fun _ : Fin 1 ↦ x) hrel
  exact ⟨r, a 0, y, hxy 0, fun j ↦ by simpa only [Fin.sum_univ_one] using ha j⟩

end EtaleLift

namespace AmbientLift
variable {X : AffineChart} {T : PolynomialPresentation X.ring} {V : (fibre X).Etale} (L : AmbientLift T V)

section OrdinaryHelpers


private theorem ujk_mem (i : Fin T.vars) : (𝔲 i) ∈ T.ordinaryIdeal := by
  refine Ideal.mem_sup_left ?_
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

private theorem ujk_ne_zero (i : Fin T.vars) : (𝔲 i) ≠ 0 :=
  mul_ne_zero (MvPolynomial.C_ne_zero.mpr (Polynomial.X_sub_C_ne_zero 1)) (MvPolynomial.X_ne_zero i)

/-- Artin–Rees for `u = h xᵢ` in the Noetherian ambient ring. -/
private theorem exists_colon (i : Fin T.vars) :
    ∃ c, ∀ n y, (𝔲 i) * y ∈ T.ordinaryIdeal ^ (n + c) → y ∈ T.ordinaryIdeal ^ n := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul T.ordinaryIdeal
    (M := MvPolynomial (Fin T.vars) S) (Ideal.span {(𝔲 i)})
  refine ⟨k, fun n y hy ↦ ?_⟩
  have hmem : (𝔲 i) * y ∈ T.ordinaryIdeal ^ (n + k) • (⊤ : Ideal _) ⊓ Ideal.span {(𝔲 i)} := by
    refine ⟨?_, Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)⟩
    rw [smul_eq_mul, Ideal.mul_top]; exact hy
  rw [hk (n + k) (Nat.le_add_left k n), Nat.add_sub_cancel] at hmem
  have hle : T.ordinaryIdeal ^ n • (T.ordinaryIdeal ^ k • (⊤ : Ideal _) ⊓ Ideal.span {(𝔲 i)}) ≤
      Ideal.span {(𝔲 i)} * T.ordinaryIdeal ^ n := by
    rw [smul_eq_mul, mul_comm]; exact Ideal.mul_mono_left inf_le_right
  obtain ⟨z, hz, hzu⟩ := (Ideal.mem_span_singleton_mul).mp (hle hmem)
  have : y = z := mul_left_cancel₀ (ujk_ne_zero i) hzu.symm
  exact this ▸ hz

local notation "𝔍" => (T.ordinaryIdeal.map L.polynomial)

private theorem eq_zero_of_forall_mem_pow {x : L.B} (hx : ∀ n, x ∈ 𝔍 ^ n) : x = 0 := by
  refine L.complete.toIsHausdorff.haus x fun n ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]; exact hx n

private theorem mem_pow_of_mul_mem (i : Fin T.vars) :
    ∃ c, ∀ n (x : L.B), L.polynomial (𝔲 i) * x ∈ 𝔍 ^ (n + c) → x ∈ 𝔍 ^ n := by
  obtain ⟨k, hk⟩ := exists_colon (T := T) i
  refine ⟨k + 1, fun n x hx ↦ ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = n + k := ⟨_, rfl⟩
  rw [← Nat.add_assoc, ← hm] at hx
  let _ := (L.level m).toAlgebra
  have : Algebra.Etale _ _ := L.etale m
  have hrel : algebraMap _ _ (Ideal.Quotient.mk (T.ordinaryIdeal ^ (m + 1)) (𝔲 i)) *
      (Ideal.Quotient.mk (𝔍 ^ (m + 1)) x) = 0 := by
    rw [RingHom.algebraMap_toAlgebra, L.spec, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  have : Module.Flat (MvPolynomial (Fin T.vars) S ⧸ T.ordinaryIdeal ^ (m + 1)) (L.B ⧸ 𝔍 ^ (m + 1)) :=
    Algebra.Smooth.flat _ _
  obtain ⟨r, a, y, hxy, ha⟩ := flat_relation hrel
  choose p hp using fun j ↦ Ideal.Quotient.mk_surjective (a j)
  choose z hz using fun j ↦ Ideal.Quotient.mk_surjective (y j)
  have hpI : ∀ j, p j ∈ T.ordinaryIdeal ^ n := fun j ↦ hk n _ (by
    have h := ha j
    rw [← hp j, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
    exact Ideal.pow_le_pow_right (by omega) h)
  have hdiff : x - ∑ j, L.polynomial (p j) * z j ∈ 𝔍 ^ (m + 1) := by
    rw [← Ideal.Quotient.eq, hxy, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, ← hp j, ← hz j, L.spec, map_mul]
  have hsum : ∑ j, L.polynomial (p j) * z j ∈ 𝔍 ^ n := by
    refine Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ ?_
    rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ (hpI j)
  have := Ideal.add_mem _ (Ideal.pow_le_pow_right (by omega : n ≤ m + 1) hdiff) hsum
  rwa [sub_add_cancel] at this

private theorem mul_cancel (i : Fin T.vars) {x : L.B} (hx : L.polynomial (𝔲 i) * x = 0) : x = 0 := by
  obtain ⟨c, hc⟩ := L.mem_pow_of_mul_mem i
  exact L.eq_zero_of_forall_mem_pow fun n ↦ hc n x (hx ▸ Ideal.zero_mem _)

private theorem exists_eq_mul (i : Fin T.vars) {y : L.B}
    (hy : ∀ n, ∃ z, y - L.polynomial (𝔲 i) * z ∈ 𝔍 ^ n) : ∃ z, y = L.polynomial (𝔲 i) * z := by
  obtain ⟨c, hc⟩ := L.mem_pow_of_mul_mem i
  choose z hz using fun n ↦ hy (n + c)
  have hcau : ∀ {m n}, m ≤ n → z m ≡ z n [SMOD (𝔍 ^ m • ⊤ : Submodule L.B L.B)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    apply hc
    have e : L.polynomial (𝔲 i) * (z m - z n) =
        (y - L.polynomial (𝔲 i) * z n) - (y - L.polynomial (𝔲 i) * z m) := by ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (by omega) (hz n)) (hz m)
  obtain ⟨w, hw⟩ := L.complete.toIsPrecomplete.prec hcau
  refine ⟨w, sub_eq_zero.mp (L.eq_zero_of_forall_mem_pow fun n ↦ ?_)⟩
  have h1 := hw n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
  have e : y - L.polynomial (𝔲 i) * w =
      (y - L.polynomial (𝔲 i) * z n) + L.polynomial (𝔲 i) * (z n - w) := by ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.pow_le_pow_right (by omega) (hz n)) (Ideal.mul_mem_left _ _ h1)

/-- The ambient scaling `xᵢ ↦ q xᵢ` lifted by `α` in Proposition 3.6.2. -/
private def sigmaAmb (i : Fin T.vars) : MvPolynomial (Fin T.vars) S →ₐ[S] MvPolynomial (Fin T.vars) S :=
  MvPolynomial.aeval fun j ↦
    if j = i then MvPolynomial.C Polynomial.X * MvPolynomial.X j else MvPolynomial.X j

private theorem sigmaAmb_X (i j : Fin T.vars) : sigmaAmb i (MvPolynomial.X j) =
    if j = i then MvPolynomial.C Polynomial.X * MvPolynomial.X j else MvPolynomial.X j :=
  MvPolynomial.aeval_X _ _

private theorem sigmaAmb_sub (i : Fin T.vars) (p : MvPolynomial (Fin T.vars) S) :
    sigmaAmb i p - p ∈ Ideal.span {𝔲 i} := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show sigmaAmb i (MvPolynomial.C a) = MvPolynomial.C a from MvPolynomial.aeval_C _ _, sub_self]
    exact Ideal.zero_mem _
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]; exact Ideal.add_mem _ hp hq
  | mul_X p j hp =>
    have e : sigmaAmb i (p * MvPolynomial.X j) - p * MvPolynomial.X j =
        (sigmaAmb i p - p) * sigmaAmb i (MvPolynomial.X j) +
          p * (sigmaAmb i (MvPolynomial.X j) - MvPolynomial.X j) := by rw [map_mul]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    rw [sigmaAmb_X]
    split_ifs with hj
    · subst hj
      have e' : MvPolynomial.C Polynomial.X * MvPolynomial.X j - MvPolynomial.X j =
          (𝔲 j : MvPolynomial (Fin T.vars) S) := by
        rw [show h = Polynomial.X - 1 from rfl, map_sub, map_one]; ring
      rw [e']; exact Ideal.mem_span_singleton_self _
    · rw [sub_self]; exact Ideal.zero_mem _

private theorem sigmaAmb_sub_mem (i : Fin T.vars) (p : MvPolynomial (Fin T.vars) S) :
    sigmaAmb i p - p ∈ T.ordinaryIdeal :=
  (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (ujk_mem i))) (sigmaAmb_sub i p)

private theorem sigmaAmb_mem (i : Fin T.vars) {p : MvPolynomial (Fin T.vars) S} (hp : p ∈ T.ordinaryIdeal) :
    sigmaAmb i p ∈ T.ordinaryIdeal := by
  have := Ideal.add_mem _ (sigmaAmb_sub_mem i p) hp
  rwa [sub_add_cancel] at this

private theorem sigmaAmb_pow_le (i : Fin T.vars) (m : ℕ) :
    T.ordinaryIdeal ^ m ≤ (T.ordinaryIdeal ^ m).comap (sigmaAmb i) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun _ hp ↦ Ideal.mem_comap.mpr (sigmaAmb_mem i hp)) m

private theorem nilp_level (m : ℕ) : (Ideal.map (Ideal.Quotient.mk (𝔍 ^ (m + 1))) 𝔍) ^ (m + 1) = ⊥ := by
  rw [← Ideal.map_pow (Ideal.Quotient.mk (𝔍 ^ (m + 1))), Ideal.map_quotient_self]

private theorem vanish_of {C : Type*} [CommRing C] {K : Ideal C} (m : ℕ) (hK : K ^ (m + 1) = ⊥)
    (g : L.B →+* C) (hg : ∀ p ∈ T.ordinaryIdeal, g (L.polynomial p) ∈ K) :
    ∀ b ∈ 𝔍 ^ (m + 1), g b = 0 := by
  intro b hb
  have h0 : 𝔍 ≤ K.comap g := Ideal.map_le_iff_le_comap.mpr fun p hp ↦ hg p hp
  have h1 : Ideal.map g 𝔍 ≤ K := Ideal.map_le_iff_le_comap.mpr h0
  have h2 : g b ∈ Ideal.map g (𝔍 ^ (m + 1)) := Ideal.mem_map_of_mem g hb
  rw [Ideal.map_pow] at h2
  have h3 := Ideal.pow_right_mono h1 (m + 1) h2
  rw [hK] at h3
  exact (Ideal.mem_bot.mp h3)

private theorem levelUnique {C : Type*} [CommRing C] {J : Ideal C} (hJ : IsNilpotent J) (m : ℕ)
    {g₁ g₂ : L.B →+* C} (hv₁ : ∀ b ∈ 𝔍 ^ (m + 1), g₁ b = 0) (hv₂ : ∀ b ∈ 𝔍 ^ (m + 1), g₂ b = 0)
    (hp : ∀ p, g₁ (L.polynomial p) = g₂ (L.polynomial p))
    (hJ' : ∀ b, Ideal.Quotient.mk J (g₁ b) = Ideal.Quotient.mk J (g₂ b)) : g₁ = g₂ := by
  have e := etale_ringHom_ext (L.etale m) hJ (g₁ := Ideal.Quotient.lift _ g₁ hv₁)
    (g₂ := Ideal.Quotient.lift _ g₂ hv₂) ?_ ?_
  · exact RingHom.ext fun b ↦ by
      have := RingHom.congr_fun e (Ideal.Quotient.mk _ b)
      rwa [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk] at this
  · refine Ideal.Quotient.ringHom_ext (RingHom.ext fun p ↦ ?_)
    simp only [RingHom.comp_apply, L.spec, Ideal.Quotient.lift_mk]
    exact hp p
  · intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
    exact hJ' b

private theorem exists_level (i : Fin T.vars) (m : ℕ) :
    ∃ g : L.B →+* L.B ⧸ 𝔍 ^ (m + 1), (∀ b ∈ 𝔍 ^ (m + 1), g b = 0) ∧
      (∀ p, g (L.polynomial p) = Ideal.Quotient.mk _ (L.polynomial (sigmaAmb i p))) ∧
      ∀ b, g b - Ideal.Quotient.mk _ b ∈ Ideal.map (Ideal.Quotient.mk (𝔍 ^ (m + 1))) 𝔍 := by
  let σb := Ideal.quotientMap (T.ordinaryIdeal ^ (m + 1)) (sigmaAmb i).toRingHom
    (sigmaAmb_pow_le i (m + 1))
  have hσ : ∀ p, σb (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (sigmaAmb i p) :=
    fun p ↦ Ideal.quotientMap_mk
  obtain ⟨g', h1, h2⟩ := etale_ringHom_lift (L.etale m) ⟨m + 1, nilp_level L m⟩
    ((L.level m).comp σb) (Ideal.Quotient.mk _) (Ideal.Quotient.ringHom_ext (RingHom.ext fun p ↦ by
      simp only [RingHom.comp_apply]
      have hI : p - sigmaAmb i p ∈ T.ordinaryIdeal := by
        rw [← neg_sub]; exact neg_mem (sigmaAmb_sub_mem i p)
      rw [hσ, L.spec, L.spec, Ideal.Quotient.eq, ← map_sub, ← map_sub]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hI)))
  refine ⟨g'.comp (Ideal.Quotient.mk _), fun b hb ↦ ?_, fun p ↦ ?_, fun b ↦ ?_⟩
  · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
  · have := RingHom.congr_fun h2 (Ideal.Quotient.mk _ p)
    simp only [RingHom.comp_apply] at this
    rw [L.spec, hσ, L.spec] at this
    rw [RingHom.comp_apply, this]
  · exact Ideal.Quotient.eq.mp (RingHom.congr_fun h1 (Ideal.Quotient.mk _ b))

private theorem mem_level_iff (m : ℕ) (b : L.B) :
    Ideal.Quotient.mk (𝔍 ^ (m + 1)) b ∈ Ideal.map (Ideal.Quotient.mk (𝔍 ^ (m + 1))) 𝔍 ↔ b ∈ 𝔍 :=
  Ideal.mem_quotient_iff_mem (Ideal.pow_le_self (Nat.succ_ne_zero m))

private theorem eq_of_forall_mk_eq {x y : L.B}
    (hxy : ∀ m, Ideal.Quotient.mk (𝔍 ^ (m + 1)) x = Ideal.Quotient.mk (𝔍 ^ (m + 1)) y) : x = y := by
  refine sub_eq_zero.mp (L.eq_zero_of_forall_mem_pow fun n ↦ ?_)
  cases n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ m => exact Ideal.Quotient.eq.mp (hxy m)

private theorem alpha_unique {φ ψ : L.B →+* L.B} (hp : ∀ p, φ (L.polynomial p) = ψ (L.polynomial p))
    (h₁ : ∀ b, φ b - b ∈ 𝔍) (h₂ : ∀ b, ψ b - b ∈ 𝔍) : φ = ψ := by
  refine RingHom.ext fun b ↦ L.eq_of_forall_mk_eq fun m ↦ ?_
  have key : ∀ χ : L.B →+* L.B, (∀ b, χ b - b ∈ 𝔍) →
      ∀ b ∈ 𝔍 ^ (m + 1), ((Ideal.Quotient.mk (𝔍 ^ (m + 1))).comp χ) b = 0 :=
    fun χ hχ ↦ L.vanish_of m (nilp_level L m) _ fun p hp ↦ by
      rw [RingHom.comp_apply]
      refine Ideal.mem_map_of_mem _ ?_
      have := Ideal.add_mem _ (hχ (L.polynomial p)) (Ideal.mem_map_of_mem L.polynomial hp)
      rwa [sub_add_cancel] at this
  have e := L.levelUnique ⟨m + 1, nilp_level L m⟩ m (key φ h₁) (key ψ h₂)
    (fun p ↦ by simp only [RingHom.comp_apply, hp]) (fun b ↦ by
      simp only [RingHom.comp_apply]
      rw [Ideal.Quotient.eq, ← map_sub]
      refine Ideal.mem_map_of_mem _ ?_
      have := Ideal.sub_mem _ (h₁ b) (h₂ b)
      rwa [sub_sub_sub_cancel_right] at this)
  exact RingHom.congr_fun e b

private theorem exists_alpha (i : Fin T.vars) :
    ∃ α : L.B →+* L.B, (∀ p, α (L.polynomial p) = L.polynomial (sigmaAmb i p)) ∧
      ∀ b m, ∃ z, (α b - b) - L.polynomial (𝔲 i) * z ∈ 𝔍 ^ (m + 1) := by
  choose f hv hp hJ using L.exists_level i
  have : IsAdicComplete 𝔍 L.B := L.complete
  have ha : StrictMono fun n : ℕ ↦ n + 1 := fun _ _ h ↦ Nat.succ_lt_succ h
  have hf : ∀ {m : ℕ}, (Ideal.Quotient.factorPow 𝔍 (ha.monotone m.le_succ)).comp (f (m + 1)) =
      f m := by
    intro m
    refine L.levelUnique ⟨m + 1, nilp_level L m⟩ m
      (L.vanish_of m (nilp_level L m) _ fun p hp' ↦ ?_) (hv m) (fun p ↦ ?_) (fun b ↦ ?_)
    · rw [RingHom.comp_apply, hp, Ideal.Quotient.factor_mk]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (sigmaAmb_mem i hp'))
    · rw [RingHom.comp_apply, hp, Ideal.Quotient.factor_mk, hp]
    · obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (f (m + 1) b)
      obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (f m b)
      have h1 := hJ (m + 1) b
      have h2 := hJ m b
      rw [← hc, ← map_sub, L.mem_level_iff] at h1
      rw [← hd, ← map_sub, L.mem_level_iff] at h2
      rw [RingHom.comp_apply, ← hc, ← hd, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub,
        L.mem_level_iff]
      have := Ideal.sub_mem _ h1 h2
      rwa [sub_sub_sub_cancel_right] at this
  let α := IsAdicComplete.StrictMono.liftRingHom 𝔍 ha f hf
  have hα : ∀ m b, Ideal.Quotient.mk (𝔍 ^ (m + 1)) (α b) = f m b := fun m b ↦
    IsAdicComplete.StrictMono.mk_liftRingHom 𝔍 ha f hf b
  refine ⟨α, fun p ↦ L.eq_of_forall_mk_eq fun m ↦ by rw [hα, hp], fun b m ↦ ?_⟩
  let K : Ideal (L.B ⧸ 𝔍 ^ (m + 1)) := Ideal.span {Ideal.Quotient.mk _ (L.polynomial (𝔲 i))}
  have e := L.levelUnique (C := (L.B ⧸ 𝔍 ^ (m + 1)) ⧸ K)
    (J := Ideal.map (Ideal.Quotient.mk K) (Ideal.map (Ideal.Quotient.mk (𝔍 ^ (m + 1))) 𝔍))
    ⟨m + 1, by rw [← Ideal.map_pow (Ideal.Quotient.mk K), nilp_level, Ideal.map_bot]; rfl⟩ m
    (g₁ := (Ideal.Quotient.mk K).comp (f m)) (g₂ := (Ideal.Quotient.mk K).comp (Ideal.Quotient.mk _))
    (fun b hb ↦ by rw [RingHom.comp_apply, hv m b hb, map_zero])
    (fun b hb ↦ by rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero])
    (fun p ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, hp, Ideal.Quotient.eq, ← map_sub, ← map_sub]
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (sigmaAmb_sub i p)
      rw [← hw, map_mul, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    (fun b ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, ← map_sub]
      exact Ideal.mem_map_of_mem _ (hJ m b))
  have h := RingHom.congr_fun e b
  rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨a, ha'⟩ := h
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨z, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub, map_sub, map_mul, hα, ← ha']
  ring

private theorem polynomial_C (s : S) : L.polynomial (MvPolynomial.C s) = algebraMap S L.B s :=
  L.polynomial.commutes s

private theorem polynomial_u (i : Fin T.vars) :
    L.polynomial (𝔲 i) = algebraMap S L.B h * L.polynomial (MvPolynomial.X i) := by
  rw [map_mul, L.polynomial_C]

private theorem u_mem (i : Fin T.vars) (z : L.B) : L.polynomial (𝔲 i) * z ∈ 𝔍 :=
  Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (ujk_mem i))

private theorem poly_of_isDifference {i : Fin T.vars} {β : L.B →ₐ[S] L.B} {E : L.B →ₗ[S] L.B}
    (hE : L.IsDifference i β E) (p : MvPolynomial (Fin T.vars) S) :
    β (L.polynomial p) = L.polynomial (sigmaAmb i p) := by
  have e : (β.comp L.polynomial) = L.polynomial.comp (sigmaAmb i) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hE.2.1 j, sigmaAmb_X]
    split_ifs
    · rw [map_mul, L.polynomial_C]
    · rfl
  exact AlgHom.congr_fun e p

private theorem isDifference_unique (i : Fin T.vars) {α α' : L.B →ₐ[S] L.B} {D D' : L.B →ₗ[S] L.B}
    (hD : L.IsDifference i α D) (hD' : L.IsDifference i α' D') : α = α' ∧ D = D' := by
  have hmem : ∀ {β : L.B →ₐ[S] L.B} {E}, L.IsDifference i β E → ∀ b, β b - b ∈ 𝔍 :=
    fun hE b ↦ Ideal.Quotient.eq.mp (hE.1 b)
  have hαα : (α : L.B →+* L.B) = α' :=
    L.alpha_unique (fun p ↦ by simp only [RingHom.coe_coe, L.poly_of_isDifference hD, L.poly_of_isDifference hD']) (hmem hD) (hmem hD')
  have hα : α = α' := AlgHom.toRingHom_injective hαα
  refine ⟨hα, LinearMap.ext fun b ↦ sub_eq_zero.mp (L.mul_cancel i ?_)⟩
  rw [mul_sub, L.polynomial_u, hD.2.2 b, hD'.2.2 b, hα, sub_self]

private theorem exists_isDifference (i : Fin T.vars) : ∃ α D, L.IsDifference i α D := by
  obtain ⟨α, hαp, hdiv⟩ := L.exists_alpha i
  have hd : ∀ b, ∃ z, α b - b = L.polynomial (𝔲 i) * z := fun b ↦ L.exists_eq_mul i fun n ↦ by
    cases n with
    | zero => exact ⟨0, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
    | succ m => exact hdiv b m
  choose Dfun hD using hd
  have hαS : ∀ s, α (algebraMap S L.B s) = algebraMap S L.B s := fun s ↦ by
    rw [← L.polynomial_C, hαp, show sigmaAmb i (MvPolynomial.C s) = MvPolynomial.C s from
      MvPolynomial.aeval_C _ _]
  let αA : L.B →ₐ[S] L.B := { α with commutes' := hαS }
  let D : L.B →ₗ[S] L.B :=
    { toFun := Dfun
      map_add' := fun a b ↦ sub_eq_zero.mp (L.mul_cancel i (by
        rw [mul_sub, mul_add, ← hD, ← hD, ← hD, map_add]; ring))
      map_smul' := fun s b ↦ sub_eq_zero.mp (L.mul_cancel i (by
        rw [RingHom.id_apply, mul_sub, Algebra.smul_def, Algebra.smul_def, ← hD,
          mul_left_comm, ← hD, map_mul, hαS]; ring)) }
  refine ⟨αA, D, fun b ↦ ?_, fun j ↦ ?_, fun b ↦ ?_⟩
  · rw [Ideal.Quotient.eq]
    change α b - b ∈ 𝔍
    rw [hD b]; exact L.u_mem i _
  · change α _ = _
    rw [hαp, sigmaAmb_X]
    split_ifs
    · rw [map_mul, L.polynomial_C]
    · rfl
  · change _ = α b - b
    rw [hD b, L.polynomial_u]; rfl

private theorem sigmaAmb_C (i : Fin T.vars) (s : S) : sigmaAmb i (MvPolynomial.C s) = MvPolynomial.C s :=
  MvPolynomial.aeval_C _ _

private theorem sigmaAmb_comm {i j : Fin T.vars} (hij : i ≠ j) :
    (sigmaAmb i).comp (sigmaAmb j) = (sigmaAmb j).comp (sigmaAmb i) := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, sigmaAmb_X j k, sigmaAmb_X i k]
  by_cases hki : k = i
  · subst hki
    rw [ite_eq_right hij, ite_eq_left rfl, map_mul, sigmaAmb_X, sigmaAmb_X, ite_eq_left rfl, ite_eq_right hij, sigmaAmb_C]
  by_cases hkj : k = j
  · subst hkj
    rw [ite_eq_left rfl, ite_eq_right hki, map_mul, sigmaAmb_X, sigmaAmb_X, ite_eq_left rfl, ite_eq_right hki, sigmaAmb_C]
  · rw [ite_eq_right hkj, ite_eq_right hki, sigmaAmb_X, sigmaAmb_X, ite_eq_right hkj, ite_eq_right hki]

private theorem isDifference_commute {i j : Fin T.vars} {αi αj : L.B →ₐ[S] L.B} {Di Dj : L.B →ₗ[S] L.B}
    (hi : L.IsDifference i αi Di) (hj : L.IsDifference j αj Dj) : Function.Commute Di Dj := by
  by_cases hij : i = j
  · subst hij
    rw [(L.isDifference_unique i hi hj).2]
  have hmem : ∀ {k} {β : L.B →ₐ[S] L.B} {E}, L.IsDifference k β E → ∀ b, β b - b ∈ 𝔍 :=
    fun hE b ↦ Ideal.Quotient.eq.mp (hE.1 b)
  have c : (αi : L.B →+* L.B).comp (αj : L.B →+* L.B) = (αj : L.B →+* L.B).comp αi := by
    refine L.alpha_unique (fun p ↦ ?_) (fun b ↦ ?_) (fun b ↦ ?_)
    · simp only [RingHom.comp_apply, RingHom.coe_coe, L.poly_of_isDifference hi,
        L.poly_of_isDifference hj]
      rw [← AlgHom.comp_apply (sigmaAmb i), sigmaAmb_comm hij, AlgHom.comp_apply]
    · have := Ideal.add_mem _ (hmem hi (αj b)) (hmem hj b)
      rwa [sub_add_sub_cancel] at this
    · have := Ideal.add_mem _ (hmem hj (αi b)) (hmem hi b)
      rwa [sub_add_sub_cancel] at this
  have fi : αi (L.polynomial (𝔲 j)) = L.polynomial (𝔲 j) := by
    rw [L.poly_of_isDifference hi, map_mul, sigmaAmb_X, ite_eq_right (Ne.symm hij),
      sigmaAmb_C]
  have fj : αj (L.polynomial (𝔲 i)) = L.polynomial (𝔲 i) := by
    rw [L.poly_of_isDifference hj, map_mul, sigmaAmb_X, ite_eq_right hij,
      sigmaAmb_C]
  have e1 : ∀ y, L.polynomial (𝔲 i) * Di y = αi y - y := fun y ↦ by rw [L.polynomial_u, hi.2.2 y]
  have e2 : ∀ y, L.polynomial (𝔲 j) * Dj y = αj y - y := fun y ↦ by rw [L.polynomial_u, hj.2.2 y]
  intro b
  refine sub_eq_zero.mp (L.mul_cancel i (L.mul_cancel j ?_))
  have cb := RingHom.congr_fun c b
  simp only [RingHom.comp_apply, RingHom.coe_coe] at cb
  calc L.polynomial (𝔲 j) * (L.polynomial (𝔲 i) * (Di (Dj b) - Dj (Di b)))
      = L.polynomial (𝔲 j) * (L.polynomial (𝔲 i) * Di (Dj b)) -
          L.polynomial (𝔲 i) * (L.polynomial (𝔲 j) * Dj (Di b)) := by ring
    _ = L.polynomial (𝔲 j) * (αi (Dj b) - Dj b) - L.polynomial (𝔲 i) * (αj (Di b) - Di b) := by
        rw [e1, e2]
    _ = (αi (L.polynomial (𝔲 j) * Dj b) - L.polynomial (𝔲 j) * Dj b) -
          (αj (L.polynomial (𝔲 i) * Di b) - L.polynomial (𝔲 i) * Di b) := by
        rw [map_mul αi (L.polynomial (𝔲 j)), map_mul αj (L.polynomial (𝔲 i)), fi, fj]; ring
    _ = 0 := by rw [e1, e2, map_sub, map_sub, cb]; ring

end OrdinaryHelpers

/-- Paper: Complete Proposition A.3.6.2, p. 500. The ordinary complete lift has unique directional
Jackson operators obtained by lifting the parameter scalings and dividing by hxᵢ. -/
theorem exists_ordinaryPartial (i : Fin T.vars) : ∃! D, ∃ α, L.IsDifference i α D := by
  obtain ⟨α, D, hD⟩ := L.exists_isDifference i
  exact ⟨D, ⟨α, hD⟩, fun D' ⟨α', hD'⟩ ↦ (L.isDifference_unique i hD hD').2.symm⟩

/-- Paper: Complete Proposition A.3.6.2, p. 500. Jackson derivative before passage to the envelope. -/
def ordinaryPartial (i : Fin T.vars) := (L.exists_ordinaryPartial i).exists.choose

/-- Paper: Complete Lemma A.3.6.6, p. 502. Ordinary lifted Jackson directions commute. -/
theorem ordinary_commute (i j : Fin T.vars) : Function.Commute (L.ordinaryPartial i) (L.ordinaryPartial j) := by
  obtain ⟨αi, hi⟩ := (L.exists_ordinaryPartial i).exists.choose_spec
  obtain ⟨αj, hj⟩ := (L.exists_ordinaryPartial j).exists.choose_spec
  exact L.isDifference_commute hi hj

/-- Paper: Complete Lemma A.3.6.6, p. 502. Source of the prolongation on this affine object. -/
@[expose] def ordinaryComplex := jacksonComplex L.ordinaryPartial L.ordinary_commute

end AmbientLift

/-- Paper: Complete Lemma A.3.6.8, p. 503. With the prolongation of Lemma 3.6.6 (p. 37), the transposition of two same-image
parameters gives a homotopy of sheaf maps that reduces to zero under the ordinary
augmentation. It compares the specified maps on global sections, and there it is the homotopy `D` of
Proposition A.3.4.14 itself (`FramedPresentation.transpositionHomotopy`), whose coefficients have
finite ordinary order by Lemma A.3.6.4 (`homotopy_finite_order`). On every affine
neighborhood its source uses ordinary lifts and its target uses extended mixed powers. -/
theorem sheaf_homotopy {X : AffineChart} (T : FramedPresentation X.chart)
    (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
    (i j : Fin T.vars) (hne : i ≠ j) (hβ : ∀ k, l.vars k = Equiv.swap i j k) :
    let hat := ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)
    let global := eval (Scheme.Etale.mk (𝟙 (fibre X)))
    ∃ (Ω : OrdinaryForms (fibre X)) (J K : Over Ω.complex) (k : J ⟶ K) (β : J ⟶ J)
      (D : Homotopy (β ≫ k).left k.left),
      (∀ a b, D.hom a b ≫ K.hom.f b = 0) ∧ (localize Ω).map (β ≫ k) = (localize Ω).map k ∧
      (∃ (e : global.obj J.left ≅ hat.obj T.ordinaryComplex) (f : global.obj K.left ≅ hat.obj T.complex),
        global.map β.left ≫ e.hom = e.hom ≫ hat.map l.map ∧
        global.map k.left ≫ f.hom = e.hom ≫ hat.map T.k ∧
        ∀ a b, ((sheafSections (fibre X).smallEtaleTopology (ModuleCat.{0} (AdicCompletion Ih S))).obj
            (Opposite.op (Scheme.Etale.mk (𝟙 (fibre X))))).map (D.hom a b) ≫ f.hom.f b =
          e.hom.f a ≫ ADII.ToricPresentation.hCompletion.map
            ((T.transpositionHomotopy l i j hne hβ).hom a b)) ∧
      ∀ V : (fibre X).AffineEtale, ∀ L : AmbientLift T.toPolynomialPresentation ((Scheme.AffineEtale.Spec _).obj V),
        let G := eval ((Scheme.AffineEtale.Spec _).obj V)
        Nonempty (hat.obj L.ordinaryComplex ≅ G.obj J.left) ∧
        ∃ θ : hat.obj (L.complex T.regular) ≅ G.obj K.left,
          IsEnvelopeAugmentation T.toPolynomialPresentation T.regular K V L θ := by sorry

/-- Paper: Complete Lemma A.3.6.8, p. 503. A transposition preserving a nonconstant augmented
coordinate exists on the line. Ordinary lifted differentiation and the augmented
envelope comparison are nonzero on the identity neighborhood. -/
theorem homotopy_witness :
    let A := MvPolynomial (Fin 1) S
    let X : AffineChart := ⟨CommAlgCat.of S A,1,Graph.identityChart 1⟩
    ∃ hId : Etale (𝟙 (fibre X)),
    let V := @Scheme.AffineEtale.mk (fibre X) (CommRingCat.of (X.ring ⧸ hIdeal X.ring)) (𝟙 (fibre X)) hId
    ∃ (T : FramedPresentation X.chart) (L : AmbientLift T.toPolynomialPresentation ((Scheme.AffineEtale.Spec _).obj V))
      (i j : Fin T.vars) (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
      (Ω : OrdinaryForms (fibre X)) (K : Over Ω.complex) (θ : _ ≅ _),
      i ≠ j ∧ (∀ k, l.vars k = Equiv.swap i j k) ∧ T.data.ε (MvPolynomial.X i) = MvPolynomial.X 0 ∧
      L.ordinaryPartial i ≠ 0 ∧ L.ordinaryComplex.d 0 1 ≠ 0 ∧ K.hom ≠ 0 ∧
      IsEnvelopeAugmentation T.toPolynomialPresentation T.regular K V L θ := by sorry

end Masullo.ADI.EtaleSite
