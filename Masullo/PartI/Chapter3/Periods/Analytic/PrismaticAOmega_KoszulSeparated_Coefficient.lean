module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Order.Zorn
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Principal localizations over a ring with a coefficient field

Paper: this is used for Complete Theorem I.3.5.3.1, pp. 102–103, and BMS Lemma 9.13, pp. 76–77. Let `A`
be a ring in which a prime `p` is zero, every element is a unit or nilpotent, and every monic polynomial
is a product of linear factors. The example is `𝒪_C / p`.

* `exists_coefficientField`: a maximal reduced subring of `A` is a field of representatives for the
  residue field.
* `away_free`: for every ring `R` and every `f` in `A ⊗ R` the localization `(A ⊗ R)[1/f]` is free over
  `A`. Modulo nilpotent elements `f` has coefficients in the field, and the open `D(f)` only depends on
  this reduction.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open Polynomial
open scoped TensorProduct

section Coefficient

variable {A : Type} [CommRing A]

/-- Elements of `A` which become elements of `L` after multiplication by a power of `u`. -/
private def saturation (L : Subring A) (u : A) (hu : u ∈ L) : Subring A where
  carrier := {y | ∃ n : ℕ, u ^ n * y ∈ L}
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have e : u ^ (n + m) * (a * b) = (u ^ n * a) * (u ^ m * b) := by ring
    rw [e]
    exact L.mul_mem hn hm
  one_mem' := ⟨0, by rw [pow_zero, one_mul]; exact L.one_mem⟩
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have e : u ^ (n + m) * (a + b) = u ^ m * (u ^ n * a) + u ^ n * (u ^ m * b) := by ring
    rw [e]
    exact L.add_mem (L.mul_mem (L.pow_mem hu _) hn) (L.mul_mem (L.pow_mem hu _) hm)
  zero_mem' := ⟨0, by rw [mul_zero]; exact L.zero_mem⟩
  neg_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨n, by rw [mul_neg]; exact L.neg_mem hn⟩

private theorem maximal_reduced (p : ℕ) (hp : p.Prime) (h0 : (p : A) = 0) [Nontrivial A] :
    ∃ L : Subring A, Maximal (fun L : Subring A => ∀ x ∈ L, IsNilpotent x → x = 0) L := by
  have hbot : ∀ x ∈ (⊥ : Subring A), IsNilpotent x → x = 0 := by
    intro x hx hn
    obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hx
    by_cases h : (p : ℤ) ∣ n
    · obtain ⟨m, rfl⟩ := h
      rw [Int.cast_mul, Int.cast_natCast, h0, zero_mul]
    · exfalso
      obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr h
      have h1 : (b : A) * (n : A) = 1 := by
        have := congrArg (Int.cast : ℤ → A) hab
        rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, h0, mul_zero, zero_add,
          Int.cast_one] at this
        exact this
      have h2 : IsNilpotent (1 : A) := h1 ▸ (Commute.all _ _).isNilpotent_mul_left hn
      exact not_isNilpotent_one h2
  refine (zorn_le_nonempty₀ {L : Subring A | ∀ x ∈ L, IsNilpotent x → x = 0} ?_ ⊥ hbot).imp
    fun L h => h.2
  intro c hc hch y hy
  have hd : DirectedOn (· ≤ ·) c := hch.directedOn
  refine ⟨sSup c, ?_, fun L hL => le_sSup hL⟩
  intro x hx hn
  obtain ⟨L, hL, hxL⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ hd).mp hx
  exact hc hL x hxL hn

/-- Let `A` be a ring in which `p = 0`, every element is a unit or nilpotent, and every monic
polynomial is a product of linear factors. Then `A` contains a field of representatives for the
residue field. -/
theorem exists_coefficientField (p : ℕ) (hp : p.Prime) (h0 : (p : A) = 0) [Nontrivial A]
    (hu : ∀ a : A, IsUnit a ∨ IsNilpotent a)
    (hs : ∀ P : A[X], P.Monic → ∃ s : Multiset A, P = (s.map fun r => X - C r).prod) :
    ∃ L : Subring A, IsField L ∧ ∀ a : A, ∃ l : L, IsNilpotent (a - l) := by
  obtain ⟨L, hL, hmax⟩ := maximal_reduced (A := A) p hp h0
  have mem (L' : Subring A) (h : L ≤ L') (h' : ∀ x ∈ L', IsNilpotent x → x = 0) : L' ≤ L :=
    hmax h' h
  have inv (x : A) (hx : x ∈ L) (hx0 : x ≠ 0) : ∃ y ∈ L, x * y = 1 := by
    obtain ⟨y, hy⟩ := ((hu x).resolve_right fun h => hx0 (hL x hx h)).exists_right_inv
    refine ⟨y, mem (saturation L x hx) ?_ ?_ ⟨1, ?_⟩, hy⟩
    · exact fun z hz => ⟨0, by rwa [pow_zero, one_mul]⟩
    · rintro z ⟨n, hn⟩ hz
      have h := hL _ hn ((Commute.all _ _).isNilpotent_mul_left hz)
      have e : z = y ^ n * (x ^ n * z) := by
        rw [← mul_assoc, ← mul_pow, mul_comm y, hy, one_pow, one_mul]
      rw [e, h, mul_zero]
    · rw [pow_one, hy]; exact L.one_mem
  have hfield : IsField L :=
    { exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha => by
        obtain ⟨y, hy, h⟩ := inv a a.2 (fun h => ha (Subtype.ext h))
        exact ⟨⟨y, hy⟩, Subtype.ext h⟩ }
  have hnt : Nontrivial L := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
  refine ⟨L, hfield, fun a => ?_⟩
  -- adjoin an element whose nilpotent polynomial values are zero
  have adj (r : A) (h : ∀ P : L[X], IsNilpotent (aeval r P) → aeval r P = 0) : r ∈ L := by
    refine mem (aeval (R := L) r).range.toSubring ?_ ?_ ⟨X, aeval_X r⟩
    · exact fun z hz => ⟨C ⟨z, hz⟩, aeval_C r _⟩
    · rintro _ ⟨P, rfl⟩ hP
      exact h P hP
  by_cases h : ∀ P : L[X], IsNilpotent (aeval a P) → P = 0
  · exact ⟨⟨a, adj a fun P hP => by rw [h P hP, map_zero]⟩, by
      rw [sub_self]; exact IsNilpotent.zero⟩
  push Not at h
  classical
  obtain ⟨P₀, hP₀, hP₀'⟩ := h
  let T : Set ℕ := {n | ∃ P : L[X], P ≠ 0 ∧ IsNilpotent (aeval a P) ∧ P.natDegree = n}
  have hT : ∃ n, n ∈ T := ⟨_, P₀, hP₀', hP₀, rfl⟩
  obtain ⟨P₁, h₁, h₁', hd⟩ := Nat.find_spec hT
  have hmin (P : L[X]) (h : P ≠ 0) (h' : IsNilpotent (aeval a P)) :
      P₁.natDegree ≤ P.natDegree := by
    rw [hd]; exact Nat.find_min' hT ⟨P, h, h', rfl⟩
  obtain ⟨v, hv⟩ := hfield.mul_inv_cancel (leadingCoeff_ne_zero.mpr h₁)
  let P := P₁ * C v
  have hP : P.Monic := by
    have : P₁.leadingCoeff * (C v).leadingCoeff ≠ 0 := by rw [leadingCoeff_C, hv]; exact one_ne_zero
    rw [Monic, leadingCoeff_mul' this, leadingCoeff_C, hv]
  have hPd : P.natDegree ≤ P₁.natDegree := natDegree_mul_C_le _ _
  have hPa : IsNilpotent (aeval a P) := by
    rw [map_mul]; exact (Commute.all _ _).isNilpotent_mul_right h₁'
  have hdiv (Q' : L[X]) (h : IsNilpotent (aeval a Q')) : Q' %ₘ P = 0 := by
    by_contra hne
    have hn : IsNilpotent (aeval a (Q' %ₘ P)) := by
      rw [modByMonic_eq_sub_mul_div, map_sub, map_mul]
      exact (Commute.all _ _).isNilpotent_sub h ((Commute.all _ _).isNilpotent_mul_right hPa)
    have hP1 : P ≠ 1 := by
      intro e
      rw [e, map_one] at hPa
      exact not_isNilpotent_one hPa
    exact absurd (hmin _ hne hn) (not_le.mpr ((natDegree_modByMonic_lt Q' hP hP1).trans_le hPd))
  obtain ⟨s, hs⟩ := hs (P.map (algebraMap L A)) (hP.map _)
  have hev (x : A) : aeval x P = (s.map fun r => x - r).prod := by
    rw [aeval_def, ← eval_map, hs, eval_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => by simp)
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ s, IsNilpotent (a - r) := by
    by_contra! hne
    have hu' : IsUnit (aeval a P) := by
      rw [hev]
      refine Multiset.prod_induction IsUnit _ (fun _ _ => IsUnit.mul) isUnit_one ?_
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact (hu _).resolve_right (hne r hr)
    exact (hu'.not_isNilpotent) hPa
  have hPr : aeval r P = 0 := by
    rw [hev]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, sub_self r⟩)
  refine ⟨⟨r, adj r fun Q' hQ => ?_⟩, hr'⟩
  have hd : a - r ∣ aeval a Q' - aeval r Q' := by
    rw [aeval_def, aeval_def, ← eval_map, ← eval_map]; exact sub_dvd_eval_sub a r _
  obtain ⟨w, hw⟩ := hd
  have hQa : IsNilpotent (aeval a Q') := by
    rw [sub_eq_iff_eq_add.mp hw]
    exact (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_right hr') hQ
  rw [← modByMonic_add_div Q' P, hdiv Q' hQa, zero_add, map_mul, hPr, zero_mul]

end Coefficient

section Free

variable {A : Type} [CommRing A]

/-- Let `A` contain a field `L` of representatives modulo nilpotent elements. Then every principal
localization of `A ⊗ R` is free over `A`. The equation is an arbitrary element of `A ⊗ R`. -/
theorem away_free (L : Subring A) (hL : IsField L) (h : ∀ a : A, ∃ l : L, IsNilpotent (a - l))
    (R : Type) [CommRing R] (f : A ⊗[ℤ] R) : Module.Free A (Localization.Away f) := by
  let j : L ⊗[ℤ] R →ₐ[ℤ] A ⊗[ℤ] R :=
    Algebra.TensorProduct.map (Algebra.ofId L A |>.restrictScalars ℤ) (AlgHom.id ℤ R)
  have hj (l : L) (r : R) : j (l ⊗ₜ r) = (l : A) ⊗ₜ r := rfl
  have hf : ∃ f' : L ⊗[ℤ] R, IsNilpotent (f - j f') := by
    induction f with
    | tmul a r =>
      obtain ⟨l, hl⟩ := h a
      refine ⟨l ⊗ₜ r, ?_⟩
      rw [hj, ← TensorProduct.sub_tmul]
      obtain ⟨n, hn⟩ := hl
      exact ⟨n, by rw [Algebra.TensorProduct.tmul_pow, hn, TensorProduct.zero_tmul]⟩
    | add x y hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      refine ⟨x' + y', ?_⟩
      rw [map_add, add_sub_add_comm]
      exact (Commute.all _ _).isNilpotent_add hx hy
  obtain ⟨f', hf'⟩ := hf
  let := hL.toField
  let E := Localization.Away f'
  let S := A ⊗[L] E
  let e₁ : A ⊗[ℤ] R →ₐ[A] S := Algebra.TensorProduct.lift (Algebra.ofId A _)
    (((Algebra.TensorProduct.includeRight : E →ₐ[L] S).restrictScalars ℤ).comp
      (((Algebra.ofId (L ⊗[ℤ] R) E).restrictScalars ℤ).comp
        Algebra.TensorProduct.includeRight)) (fun _ _ => Commute.all _ _)
  have he (y : L ⊗[ℤ] R) : e₁ (j y) = (1 : A) ⊗ₜ[L] algebraMap (L ⊗[ℤ] R) E y := by
    induction y with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, TensorProduct.tmul_add]
    | tmul l r =>
      rw [hj, Algebra.TensorProduct.lift_tmul]
      change algebraMap A S l * (1 : A) ⊗ₜ[L] algebraMap (L ⊗[ℤ] R) E (1 ⊗ₜ r) = _
      have : (l ⊗ₜ[ℤ] r : L ⊗[ℤ] R) = l • (1 ⊗ₜ[ℤ] r) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have h₂ : algebraMap (L ⊗[ℤ] R) E (l • (1 ⊗ₜ[ℤ] r)) =
          l • algebraMap (L ⊗[ℤ] R) E (1 ⊗ₜ[ℤ] r) :=
        map_smul (IsScalarTower.toAlgHom L (L ⊗[ℤ] R) E) l _
      rw [this, h₂, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, Algebra.smul_def, mul_one]
      rfl
  have hu₁ : IsUnit (e₁ f) := by
    have h₁ : IsUnit (e₁ (j f')) := by
      rw [he]
      exact (IsLocalization.Away.algebraMap_isUnit (S := E) f').map
        (Algebra.TensorProduct.includeRight : E →ₐ[L] S)
    rw [← add_sub_cancel (j f') f, map_add]
    exact (hf'.map e₁).isUnit_add_left_of_commute h₁ (Commute.all _ _)
  let i := algebraMap (A ⊗[ℤ] R) (Localization.Away f)
  have hu₂ : IsUnit (i (j f')) := by
    have h₁ : IsUnit (i f) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f
    rw [← sub_sub_cancel f (j f'), map_sub, sub_eq_add_neg]
    exact (hf'.map i).neg.isUnit_add_left_of_commute h₁ (Commute.all _ _)
  let g₁ : Localization.Away f →ₐ[A] S := IsLocalization.liftAlgHom (M := .powers f) (f := e₁) (by
    rintro ⟨_, n, rfl⟩
    change IsUnit (e₁ (f ^ n))
    rw [map_pow]; exact hu₁.pow n)
  let j' : L ⊗[ℤ] R →ₐ[L] Localization.Away f :=
    { (i.comp j.toRingHom) with
      commutes' := fun l => by
        change i (j (l ⊗ₜ 1)) = _
        rw [hj]
        exact (IsScalarTower.algebraMap_apply A (A ⊗[ℤ] R) (Localization.Away f) (l : A)).symm }
  let g₂ : E →ₐ[L] Localization.Away f := IsLocalization.liftAlgHom (M := .powers f') (f := j') (by
    rintro ⟨_, n, rfl⟩
    change IsUnit (i (j (f' ^ n)))
    rw [map_pow, map_pow]; exact hu₂.pow n)
  let g₃ : S →ₐ[A] Localization.Away f :=
    Algebra.TensorProduct.lift (Algebra.ofId A _) g₂ (fun _ _ => Commute.all _ _)
  have h₁ (y : A ⊗[ℤ] R) : g₁ (i y) = e₁ y := IsLocalization.lift_eq _ y
  have h₂ (y : L ⊗[ℤ] R) : g₂ (algebraMap _ E y) = i (j y) := IsLocalization.lift_eq _ y
  have h₃ (y : E) : g₃ ((1 : A) ⊗ₜ y) = g₂ y := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  have h₄ : ∀ y, g₃ (e₁ y) = i y := by
    intro y
    induction y with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a r =>
      have ha : (a ⊗ₜ[ℤ] r : A ⊗[ℤ] R) = a • j (1 ⊗ₜ r) := by
        rw [hj, TensorProduct.smul_tmul', smul_eq_mul, Subring.coe_one, mul_one]
      have hi (x : A ⊗[ℤ] R) : i (a • x) = a • i x :=
        map_smul (IsScalarTower.toAlgHom A (A ⊗[ℤ] R) (Localization.Away f)) a x
      rw [ha, map_smul, map_smul, he, h₃, h₂, hi]
  have h₅ : ∀ y : E, g₁ (g₂ y) = (1 : A) ⊗ₜ y := by
    have := IsLocalization.ringHom_ext (M := .powers f') (S := E)
      (j := (g₁.toRingHom.comp g₂.toRingHom))
      (k := (Algebra.TensorProduct.includeRight : E →ₐ[L] S).toRingHom) (RingHom.ext fun y => by
        change g₁ (g₂ (algebraMap _ E y)) = (1 : A) ⊗ₜ algebraMap _ E y
        rw [h₂, h₁, he])
    exact DFunLike.congr_fun this
  have h₆ : g₃.comp g₁ = AlgHom.id A _ := by
    apply AlgHom.toRingHom_injective
    refine IsLocalization.ringHom_ext (.powers f) (RingHom.ext fun y => ?_)
    change g₃ (g₁ (i y)) = i y
    rw [h₁, h₄]
  have h₇ : g₁.comp g₃ = AlgHom.id A _ := by
    refine Algebra.TensorProduct.ext (by ext) (AlgHom.ext fun y => ?_)
    change g₁ (g₃ ((1 : A) ⊗ₜ y)) = (1 : A) ⊗ₜ y
    rw [h₃, h₅]
  exact Module.Free.of_equiv (AlgEquiv.ofAlgHom g₃ g₁ h₆ h₇).toLinearEquiv

end Free

end Masullo.Foundations.PrismaticSite.LocalizedWeights
