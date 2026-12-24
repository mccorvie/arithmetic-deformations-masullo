module

public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Algebra
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Coordinates
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.RingHom.Etale
import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Taylor_Imports

/-! Complete (III.4.5.2.4), pp. 345–346. Taylor expansion on a power-coordinate
subalgebra with étale reduction. -/

public section

noncomputable section

namespace Masullo.ADIII.IntegralTate

section Taylor

variable {V B R : Type} [CommRing V] [CommRing B] [Algebra V B] [CommRing R] [Algebra V R]
  {l : ℕ}

open MvPolynomial

/-- A derivation of the special fibre which kills both the scalars and
the marked coordinates vanishes, also for coefficients in a module. -/
theorem special_deriv_zero {k T N : Type} [CommRing k] [CommRing T] [AddCommGroup N]
    [Module T N] (ρ : MvPolynomial (Fin l) k →+* T) (he : ρ.Etale)
    (d : T →+ N) (hm : ∀ a b, d (a*b) = a • d b + b • d a)
    (hC : ∀ a, d (ρ (C a)) = 0) (hX : ∀ i, d (ρ (X i)) = 0) (b : T) : d b = 0 := by
  have hz (x : MvPolynomial (Fin l) k) : d (ρ x) = 0 := by
    induction x using MvPolynomial.induction_on with
    | C => exact hC _
    | add x y hx hy => rw [map_add, map_add, hx, hy, zero_add]
    | mul_X x i hx => rw [map_mul, hm, hX, hx, smul_zero, smul_zero, zero_add]
  let := ρ.toAlgebra
  have := he.toAlgebra
  let := Module.compHom N ρ
  have : IsScalarTower (MvPolynomial (Fin l) k) T N :=
    ⟨fun r x y => mul_smul (ρ r) x y⟩
  let g : T →ₗ[MvPolynomial (Fin l) k] N := {
    toAddHom := d
    map_smul' r x := by
      change d (ρ r * x) = ρ r • d x
      rw [hm, hz, smul_zero, add_zero] }
  let δ : Derivation (MvPolynomial (Fin l) k) T N := Derivation.mk' g hm
  have : Subsingleton (Derivation (MvPolynomial (Fin l) k) T N) :=
    (KaehlerDifferential.linearMapEquivDerivation _ _).surjective.subsingleton
  exact congrArg (fun f : Derivation (MvPolynomial (Fin l) k) T N => f b)
    (Subsingleton.elim δ 0)

private theorem div_iff (t : V) (x : B) :
    Ideal.Quotient.mk (Ideal.span {algebraMap V B t}) x = 0 ↔ ∃ y : B, x = t • y := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  simp only [Algebra.smul_def, dvd_def]

variable (t : V) (y : Fin l → B)

/-- The coordinates on the smaller algebra are étale modulo the parameter. -/
@[expose] def UnramifiedAt : Prop :=
  ∃ ρ : MvPolynomial (Fin l) (V ⧸ Ideal.span {t}) →+* B ⧸ Ideal.span {algebraMap V B t},
    ρ.Etale ∧ (∀ a : V, ρ (C (Ideal.Quotient.mk _ a)) =
      Ideal.Quotient.mk _ (algebraMap V B a)) ∧ ∀ i, ρ (X i) = Ideal.Quotient.mk _ (y i)

private theorem mod_deriv_zero (he : UnramifiedAt t y) (f : Module.End V B)
    (hm : ∀ a b, ∃ z, f (a*b) - (a*f b + b*f a) = t • z)
    (hx : ∀ i, ∃ z, f (y i) = t • z) (a : B) : ∃ z, f a = t • z := by
  obtain ⟨ρ, hρ, hC, hX⟩ := he
  let I := Ideal.span {algebraMap V B t}
  let q := Ideal.Quotient.mk I
  let g : B ⧸ I →+ B ⧸ I := QuotientAddGroup.lift I.toAddSubgroup
    (q.toAddMonoidHom.comp f.toAddMonoidHom) (by
      intro b hb
      change q (f b) = 0
      obtain ⟨z, rfl⟩ := (div_iff t b).mp (Ideal.Quotient.eq_zero_iff_mem.mpr hb)
      exact (div_iff t _).mpr ⟨_, map_smul f _ _⟩)
  have hg (b : B) : g (q b) = q (f b) := rfl
  have hmul (a b : B ⧸ I) : g (a*b) = a*g b + b*g a := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    change g (q a * q b) = q a * g (q b) + q b * g (q a)
    rw [← map_mul, hg, hg, hg, ← map_mul, ← map_mul, ← map_add, ← sub_eq_zero, ← map_sub]
    exact (div_iff t _).mpr (hm a b)
  have hone : g 1 = 0 := by
    have h := hmul 1 1
    rw [one_mul, one_mul, eq_comm, add_eq_left] at h
    exact h
  apply (div_iff t _).mp
  rw [show Ideal.Quotient.mk I (f a) = g (q a) from rfl]
  refine special_deriv_zero ρ hρ g hmul ?_ ?_ (q a)
  · intro r
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [hC, Algebra.algebraMap_eq_smul_one b, hg, map_smul, Algebra.smul_def, map_mul]
    have : q (f 1) = 0 := by rw [← hg, map_one, hone]
    rw [this, mul_zero]
  · intro i
    rw [hX, hg]
    exact (div_iff t _).mpr (hx i)

private theorem adic_zero {A : Type} [AddCommGroup A] [Module V A]
    [IsHausdorff (Ideal.span {t}) A] (a : A) (h : ∀ n : ℕ, ∃ y, a = t ^ n • y) : a = 0 := by
  apply IsHausdorff.haus' (I := Ideal.span {t}) a
  intro n
  obtain ⟨y,hy⟩ := h n
  rw [SModEq.sub_mem, sub_zero, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨y, Submodule.mem_top, hy.symm⟩

private theorem deriv_zero [IsHausdorff (Ideal.span {t}) B] (ht : IsSMulRegular B t)
    (he : UnramifiedAt t y) (f : Module.End V B) (hm : ∀ a b, f (a*b) = a*f b + b*f a)
    (hx : ∀ i, f (y i) = 0) (a : B) : f a = 0 := by
  apply adic_zero t
  intro n
  induction n generalizing a with
  | zero => exact ⟨_, by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    choose g hg using ih
    have hr := ht.pow n
    let G : Module.End V B := {
      toFun := g
      map_add' x z := hr (by dsimp only; rw [smul_add, ← hg, ← hg, ← hg, map_add])
      map_smul' c x := hr (by dsimp only; rw [RingHom.id_apply, smul_comm, ← hg, ← hg, map_smul]) }
    have hG (x : B) : f x = t ^ n • G x := hg x
    have hmul (x z : B) : G (x*z) = x*G z + z*G x := by
      apply hr
      dsimp only
      rw [smul_add, ← mul_smul_comm, ← mul_smul_comm, ← hG, ← hG, ← hG, hm]
    have hX (i) : G (y i) = 0 := hr (by dsimp only; rw [← hG, hx, smul_zero])
    obtain ⟨z,hz⟩ := mod_deriv_zero t y he G
      (fun x z => ⟨0, by rw [hmul, sub_self, smul_zero]⟩)
      (fun i => ⟨0, by rw [hX, smul_zero]⟩) a
    exact ⟨z, by rw [hG, hz, smul_smul, pow_succ]⟩

/-- Hasse coefficients in the distinguished direction. -/
structure TaylorAt (x : Fin l → R) (i : Fin l) (D : ℕ → Module.End V R) : Prop where
  zero : ∀ a, D 0 a = a
  mul : ∀ n a b, D n (a*b) = ∑ k ∈ Finset.range (n+1), D k a * D (n-k) b
  pow : ∀ n a, D n (x i ^ a) = (a.choose n : R) * x i ^ (a-n)
  other : ∀ n j a, n ≠ 0 → j ≠ i → D n (x j ^ a) = 0

open scoped Fin.NatCast Fin.IntCast
local notation "Digits[" q "]" => (Fin l → Fin q)
variable (q : ℕ) [NeZero q] (x : Fin l → R) (inc : B →ₐ[V] R)

private def atom (i : Fin l) (n : Fin q) (b : B) : R := inc b * x i ^ n.val

private def Slot (i : Fin l) (n : Fin q) : Submodule V R :=
  LinearMap.range ((LinearMap.mulRight V (x i ^ n.val)).comp inc.toLinearMap)

private theorem slot_iff (i : Fin l) (n : Fin q) (a : R) :
    a ∈ Slot q x inc i n ↔ ∃ b, a = atom q x inc i n b :=
  ⟨fun ⟨b,h⟩ => ⟨b,h.symm⟩, fun ⟨b,h⟩ => ⟨b,h.symm⟩⟩

private theorem slot_zero (i : Fin l) (b : B) : inc b ∈ Slot q x inc i 0 :=
  (slot_iff q x inc i 0 _).mpr ⟨b, by rw [atom, Fin.val_zero, pow_zero, mul_one]⟩

private theorem slot_pow (hy : ∀ i, inc (y i) = x i ^ q) (i : Fin l) (m : ℕ) (b : B) :
    inc b * x i ^ m ∈ Slot q x inc i (m : Fin q) := by
  rw [slot_iff]
  refine ⟨b * (y i) ^ (m / q), ?_⟩
  rw [atom, map_mul, map_pow, hy, ← pow_mul, mul_assoc, ← pow_add, Fin.val_natCast,
    Nat.div_add_mod m q]

private theorem slot_mul (hy : ∀ i, inc (y i) = x i ^ q) (i : Fin l)
    {m n : Fin q} {a b : R} (ha : a ∈ Slot q x inc i m) (hb : b ∈ Slot q x inc i n) :
    a * b ∈ Slot q x inc i (m+n) := by
  obtain ⟨a,rfl⟩ := (slot_iff q x inc i m _).mp ha
  obtain ⟨b,rfl⟩ := (slot_iff q x inc i n _).mp hb
  simpa only [Nat.cast_add, Fin.cast_val_eq_self, map_mul, pow_add, atom, mul_mul_mul_comm]
    using slot_pow y q x inc hy i (m.val + n.val) (a*b)

private structure Expansion where
  e : (Digits[q] → B) ≃ₗ[V] R
  expansion : ∀ z, e z = ∑ d, inc (z d) * ∏ i, x i ^ (d i).val

private def projection (u : Expansion q x inc) (d : Digits[q]) : R →ₗ[V] B :=
  (LinearMap.proj d).comp u.e.symm.toLinearMap

private theorem projection_mul (u : Expansion q x inc) (d : Digits[q]) (b : B) (r : R) :
    projection q x inc u d (inc b * r) = b * projection q x inc u d r := by
  obtain ⟨z,rfl⟩ := u.e.surjective r
  have h : inc b * u.e z = u.e (fun a => b * z a) := by
    rw [u.expansion, u.expansion, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, mul_assoc]
  change u.e.symm (inc b * u.e z) d = b * u.e.symm (u.e z) d
  rw [h, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

private def tag (i : Fin l) (n : Fin q) : Digits[q] := Pi.single i n

private theorem expand_atom (u : Expansion q x inc) (i : Fin l) (n : Fin q) (b : B) :
    u.e (Pi.single (tag q i n) b) = atom q x inc i n b := by
  rw [u.expansion, Finset.sum_eq_single (tag q i n)]
  · rw [Pi.single_eq_same, Finset.prod_eq_single i, tag, Pi.single_eq_same, atom]
    · intro j _ hj
      rw [tag, Pi.single_eq_of_ne hj, Fin.val_zero, pow_zero]
    · exact fun h => (h (Finset.mem_univ i)).elim
  · intro a _ ha
    rw [Pi.single_eq_of_ne ha, map_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem slot_projection (u : Expansion q x inc) (i : Fin l) (n : Fin q) (r : R) :
    r ∈ Slot q x inc i n ↔ ∀ d, d ≠ tag q i n → projection q x inc u d r = 0 := by
  rw [slot_iff]
  constructor
  · rintro ⟨b,rfl⟩ d hd
    change u.e.symm (atom q x inc i n b) d = _
    rw [← expand_atom q x inc u, LinearEquiv.symm_apply_apply, Pi.single_eq_of_ne hd]
  intro h
  refine ⟨u.e.symm r (tag q i n), ?_⟩
  rw [← expand_atom q x inc u]
  apply u.e.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext d
  by_cases hd : d = tag q i n
  · rw [hd, Pi.single_eq_same]
  rw [Pi.single_eq_of_ne hd]
  exact h d hd

private theorem taylor_endpoints (i : Fin l) (D : ℕ → Module.End V R)
    (hd : TaylorAt x i D) (n : ℕ) (hn : n ≠ 0) (a b : R) :
    D n (a*b) = a * D n b + b * D n a +
      ∑ k ∈ (Finset.range n).erase 0, D k a * D (n-k) b := by
  rw [hd.mul, Finset.sum_range_succ, ← Finset.add_sum_erase (Finset.range n) _
    (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)), Nat.sub_zero, Nat.sub_self,
    hd.zero, hd.zero, mul_comm (D n a), add_right_comm]

private theorem inner_index {n k : ℕ} (hk : k ∈ (Finset.range n).erase 0) :
    0 < k ∧ k < n ∧ 0 < n-k ∧ n-k < n := by
  rw [Finset.mem_erase, Finset.mem_range] at hk
  omega

private theorem nat_sub_fin {n m : ℕ} (h : n ≤ m) : ((m-n : ℕ) : Fin q) = (m : Fin q) - n := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, Nat.sub_add_cancel h]

private theorem slot_restrict (u : Expansion q x inc)
    [IsHausdorff (Ideal.span {t}) B] (ht : IsSMulRegular B t)
    (he : UnramifiedAt t y) (hy : ∀ i, inc (y i) = x i ^ q)
    (i : Fin l) (D : ℕ → Module.End V R) (hd : TaylorAt x i D) (n : ℕ) (b : B) :
    D n (inc b) ∈ Slot q x inc i (-(n : Fin q)) := by
  induction n using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn, hd.zero, Nat.cast_zero, neg_zero]
      exact slot_zero q x inc i b
    rw [slot_projection q x inc u]
    intro d hd'
    let P := projection q x inc u d
    let f := P.comp ((D n).comp inc.toLinearMap)
    refine deriv_zero t y ht he f (fun a b => ?_) (fun j => ?_) b
    · change P (D n (inc (a*b))) = a * P (D n (inc b)) + b * P (D n (inc a))
      rw [map_mul, taylor_endpoints x i D hd n hn, map_add, map_add, map_sum,
        projection_mul, projection_mul, Finset.sum_eq_zero, add_zero]
      intro k hk
      obtain ⟨_,hk₁,_,hk₂⟩ := inner_index hk
      have h := slot_mul y q x inc hy i (ih k hk₁ a) (ih (n-k) hk₂ b)
      rw [← neg_add, ← Nat.cast_add, Nat.add_sub_of_le hk₁.le] at h
      exact (slot_projection q x inc u i _ _).mp h d hd'
    · change P (D n (inc (y j))) = 0
      rw [hy j]
      by_cases hj : j = i
      swap
      · rw [hd.other n j q hn hj, map_zero]
      rw [hj, hd.pow]
      by_cases h : n ≤ q
      · have hh := slot_pow y q x inc hy i (q-n) (q.choose n : B)
        rw [map_natCast, nat_sub_fin q h, Fin.natCast_self, zero_sub] at hh
        exact (slot_projection q x inc u i _ _).mp hh d hd'
      rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Nat.cast_zero, zero_mul, map_zero]

private theorem div_sum {A : Type} [AddCommGroup A] [Module V A]
    (s : Finset ℕ) (f : ℕ → A) (hf : ∀ k ∈ s, ∃ z, f k = t • z) :
    ∃ z, ∑ k ∈ s, f k = t • z := by
  choose! z hz using hf
  exact ⟨∑ k ∈ s, z k, by rw [Finset.smul_sum]; exact Finset.sum_congr rfl hz⟩

private theorem div_expand (u : Expansion q x inc) (r : R)
    (h : ∀ d, ∃ b, projection q x inc u d r = t • b) : ∃ z, r = t • z := by
  choose b hb using h
  exact ⟨u.e b, u.e.symm.injective (by rw [map_smul, LinearEquiv.symm_apply_apply]; exact funext hb)⟩

private theorem div_restrict (u : Expansion q x inc)
    (he : UnramifiedAt t y) (hy : ∀ i, inc (y i) = x i ^ q)
    (hbin : ∀ n, 0 < n → n < q → t ∣ (q.choose n : V))
    (i : Fin l) (D : ℕ → Module.End V R) (hd : TaylorAt x i D)
    (n : ℕ) (hn : 0 < n) (hlt : n < q) (b : B) : ∃ z, D n (inc b) = t • z := by
  induction n using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    apply div_expand t q x inc u
    intro d
    let P := projection q x inc u d
    let f := P.comp ((D n).comp inc.toLinearMap)
    refine mod_deriv_zero t y he f (fun a b => ?_) (fun j => ?_) b
    · change ∃ z, P (D n (inc (a*b))) - (a * P (D n (inc b)) + b * P (D n (inc a))) = _
      rw [map_mul, taylor_endpoints x i D hd n hn.ne', map_add, map_add, map_sum,
        projection_mul, projection_mul, add_sub_cancel_left]
      refine div_sum t _ _ ?_
      intro k hk
      obtain ⟨hk₀,hk₁,_⟩ := inner_index hk
      obtain ⟨z,hz⟩ := ih k hk₁ hk₀ (hk₁.trans hlt) a
      rw [hz, smul_mul_assoc, map_smul]
      exact ⟨_,rfl⟩
    · change ∃ z, P (D n (inc (y j))) = _
      rw [hy j]
      by_cases hj : j = i
      swap
      · exact ⟨0, by rw [hd.other n j q hn.ne' hj, map_zero, smul_zero]⟩
      obtain ⟨a,ha⟩ := hbin n hn hlt
      rw [hj, hd.pow, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul V, ha, mul_smul, map_smul]
      exact ⟨_,rfl⟩

private theorem slot_monomial (u : Expansion q x inc)
    [IsHausdorff (Ideal.span {t}) B] (ht : IsSMulRegular B t)
    (he : UnramifiedAt t y) (hy : ∀ i, inc (y i) = x i ^ q)
    (i : Fin l) (D : ℕ → Module.End V R) (hd : TaylorAt x i D) (n m : ℕ) (b : B) :
    D n (inc b * x i ^ m) ∈ Slot q x inc i ((m : Fin q) - n) := by
  rw [hd.mul]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [hd.pow]
  by_cases h : n-k ≤ m
  · have hh := slot_pow y q x inc hy i (m-(n-k)) (m.choose (n-k) : B)
    rw [map_natCast] at hh
    have hz := slot_mul y q x inc hy i (slot_restrict t y q x inc u ht he hy i D hd k b) hh
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [nat_sub_fin q h, nat_sub_fin q hk', show -(k : Fin q) + (m - ((n : Fin q) - k)) =
      (m : Fin q) - n by abel] at hz
    exact hz
  rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Nat.cast_zero, zero_mul, mul_zero]
  exact Submodule.zero_mem _

private theorem div_monomial (u : Expansion q x inc)
    (he : UnramifiedAt t y) (hy : ∀ i, inc (y i) = x i ^ q)
    (hbin : ∀ n, 0 < n → n < q → t ∣ (q.choose n : V))
    (i : Fin l) (D : ℕ → Module.End V R) (hd : TaylorAt x i D)
    (n m : ℕ) (hlt : n < q) (b : B) :
    ∃ z, D n (inc b * x i ^ m) - (m.choose n : V) • (inc b * x i ^ (m-n)) = t • z := by
  rw [hd.mul, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos n)),
    hd.zero, Nat.sub_zero, hd.pow, ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul, mul_smul_comm,
    add_sub_cancel_left]
  refine div_sum t _ _ ?_
  intro k hk
  obtain ⟨hn,hk'⟩ := Finset.mem_erase.mp hk
  have hle : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk')
  obtain ⟨z,hz⟩ := div_restrict t y q x inc u he hy hbin i D hd k (Nat.pos_of_ne_zero hn)
    (hle.trans_lt hlt) b
  exact ⟨z * D (n-k) (x i ^ m), by rw [hz, smul_mul_assoc]⟩

private theorem fixed_product (i : Fin l) (D : ℕ → Module.End V R) (hd : TaylorAt x i D)
    (s : Finset (Fin l)) (hs : i ∉ s) (a : Fin l → ℕ) (n : ℕ) (z : R) :
    D n (z * ∏ j ∈ s, x j ^ a j) = D n z * ∏ j ∈ s, x j ^ a j := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp only [Finset.prod_empty, mul_one]
  | @insert j s hj ih =>
    rw [Finset.mem_insert, not_or] at hs
    rw [Finset.prod_insert hj, ← mul_assoc, ← mul_assoc, ih hs.2, hd.mul,
      Finset.sum_eq_single n, Nat.sub_self, hd.zero]
    · intro k hk hne
      have hk' := Finset.mem_range.mp hk
      rw [hd.other _ j _ (by omega) (Ne.symm hs.1), mul_zero]
    · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

section Digits

variable (p : ℕ) [NeZero p] (j k : ℕ)
local notation "Q" => (p ^ (j + (k+1)))
local notation "A" => (Digits[p^k] → B)
local notation "Idx" => (Fin l × ℕ)

private def expo (d : Fin p) (a : Fin (p^k)) := p ^ j * (d.val + p * a.val)

private theorem expo_lt (d : Fin p) (a : Fin (p^k)) : expo p j k d a < Q := by
  rw [expo, pow_add, pow_succ']
  apply Nat.mul_lt_mul_of_pos_left _ (pow_pos (NeZero.pos _) _)
  rw [Nat.add_comm]
  exact (Nat.add_lt_add_left d.isLt _).trans_le
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left p a.isLt)

private def key (d : Digits[p]) (a : Digits[p^k]) : Digits[Q] :=
  fun i => ⟨expo p j k (d i) (a i), expo_lt p j k _ _⟩

private theorem key_inj (d : Digits[p]) : Function.Injective (key p j k d) := by
  intro a b h
  funext i
  have hi : expo p j k (d i) (a i) = expo p j k (d i) (b i) :=
    congrArg Fin.val (congrFun h i)
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos p) (Nat.add_left_cancel
    (Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos p) j) hi))

private theorem cast_mod {N a b : ℕ} [NeZero N] :
    (a : Fin N) = b ↔ a ≡ b [MOD N] := by
  rw [Fin.ext_iff, Fin.val_natCast, Fin.val_natCast]
  rfl

private theorem lower_at (s : Idx) (d : Digits[p]) :
    lowerDigit p s d s.1 = d s.1 - ((p ^ s.2 : ℕ) : Fin p) := by
  rw [lowerDigit]
  split_ifs with h
  · rw [Function.update_self, h, pow_zero, Nat.cast_one]
  · rw [Fin.natCast_eq_zero.mpr (dvd_pow_self _ h), sub_zero]

private theorem lower_expo (s : Idx) (d : Digits[p]) (a : Fin (p^k)) :
    ∃ a' : Fin (p^k), ((expo p j k ((lowerDigit p s d) s.1) a' : ℕ) : Fin Q) =
      (expo p j k (d s.1) a : Fin Q) - ((p ^ (j+s.2) : ℕ) : Fin Q) := by
  let u := (d s.1).val + p * a.val
  let b : Fin (p^(k+1)) := (u : Fin (p^(k+1))) - ((p ^ s.2 : ℕ) : Fin (p^(k+1)))
  have hb : b.val + p ^ s.2 ≡ u [MOD p^(k+1)] := by
    rw [← cast_mod, Nat.cast_add, Fin.cast_val_eq_self]
    exact sub_add_cancel _ _
  have hb' := hb.of_dvd (dvd_pow_self p (Nat.succ_ne_zero _))
  have hb₀ : b.val % p = (lowerDigit p s d s.1).val := by
    change (b.val : Fin p).val = _
    apply congrArg Fin.val
    rw [lower_at, eq_sub_iff_add_eq, ← Nat.cast_add]
    exact (cast_mod.mpr (hb'.trans (show u ≡ (d s.1).val [MOD p] by
      simp only [u, Nat.ModEq, Nat.add_mul_mod_self_left]))).trans (Fin.cast_val_eq_self _)
  have hk : b.val / p < p ^ k := by
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos p), ← pow_succ]
    exact b.isLt
  refine ⟨⟨_,hk⟩, ?_⟩
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, cast_mod, expo, ← hb₀, Nat.mod_add_div, pow_add p j s.2,
    ← Nat.mul_add, pow_add]
  exact hb.mul_left' _

private def term (d : Digits[p]) (a : Digits[p^k]) (b : B) : R :=
  inc b * ∏ i, x i ^ expo p j k (d i) (a i)

private def block (d : Digits[p]) : A →ₗ[V] R where
  toFun z := ∑ a, term x inc p j k d a (z a)
  map_add' z w := by simp only [term, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [term, Pi.smul_apply, map_smul, smul_mul_assoc, RingHom.id_apply, Finset.smul_sum]

private theorem block_eq (d : Digits[p]) (z : A) :
    block x inc p j k d z = digitBlock p j k x inc d z := by
  simp only [block, term, digitBlock, digitSum, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg (inc (z a) * ·) (Finset.prod_congr rfl fun i _ => by
    rw [expo, Nat.mul_add, ← Nat.mul_assoc, ← pow_succ, Nat.add_comm, pow_add])

private theorem term_block (d : Digits[p]) (a : Digits[p^k]) (b : B) :
    block x inc p j k d (Pi.single a b) = term x inc p j k d a b := by
  change (∑ c, term x inc p j k d c (Pi.single (M := fun _ => B) a b c)) = _
  rw [Finset.sum_eq_single a, Pi.single_eq_same]
  · intro e _ he
    rw [Pi.single_eq_of_ne he, term, map_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

private def readBlock (u : Expansion Q x inc) (d : Digits[p]) : R →ₗ[V] A :=
  LinearMap.pi (fun a => projection Q x inc u (key p j k d a))

private theorem read_block (u : Expansion Q x inc) (d : Digits[p]) (z : A) :
    readBlock x inc p j k u d (block x inc p j k d z) = z := by
  have he (a : Digits[p^k]) : term x inc p j k d a (z a) =
      u.e (Pi.single (key p j k d a) (z a)) := by
    rw [u.expansion, Finset.sum_eq_single (key p j k d a), Pi.single_eq_same]
    · rfl
    · intro e _ hh
      rw [Pi.single_eq_of_ne hh, map_zero, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  funext a
  change u.e.symm (∑ c, term x inc p j k d c (z c)) (key p j k d a) = z a
  simp only [he, map_sum, LinearEquiv.symm_apply_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single a, Pi.single_eq_same]
  · intro b _ hb
    exact Pi.single_eq_of_ne (fun h => hb (key_inj p j k d h.symm)) _
  · exact fun h => (h (Finset.mem_univ _)).elim

private def rest (i : Fin l) (d : Digits[p]) (a : Digits[p^k]) : R :=
  ∏ h ∈ Finset.univ.erase i, x h ^ expo p j k (d h) (a h)

private theorem split_term (i : Fin l) (d : Digits[p]) (a : Digits[p^k]) (b : B) :
    term x inc p j k d a b =
      inc b * x i ^ expo p j k (d i) (a i) * rest x p j k i d a := by
  rw [term, rest, mul_assoc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

private theorem rest_lower (s : Idx) (d : Digits[p]) (a a' : Digits[p^k])
    (h : ∀ i, i ≠ s.1 → a' i = a i) :
    rest x p j k s.1 (lowerDigit p s d) a' = rest x p j k s.1 d a := by
  refine Finset.prod_congr rfl fun i hi => ?_
  have hne := (Finset.mem_erase.mp hi).1
  rw [h i hne, lowerDigit]
  split_ifs
  · rw [Function.update_of_ne hne]
  · rfl

private theorem term_range (u : Expansion Q x inc) [IsHausdorff (Ideal.span {t}) B]
    (ht : IsSMulRegular B t) (he : UnramifiedAt t y) (hy : ∀ i, inc (y i) = x i ^ Q)
    (s : Idx) (D : ℕ → Module.End V R) (hd : TaylorAt x s.1 D)
    (d : Digits[p]) (a : Digits[p^k]) (b : B) :
    D (p^(j+s.2)) (term x inc p j k d a b) ∈
      LinearMap.range (block x inc p j k (lowerDigit p s d)) := by
  obtain ⟨a',ha⟩ := lower_expo p j k s d (a s.1)
  have h := slot_monomial t y Q x inc u ht he hy s.1 D hd (p^(j+s.2))
    (expo p j k (d s.1) (a s.1)) b
  rw [← ha, slot_iff] at h
  obtain ⟨c,hc⟩ := h
  rw [atom, Fin.val_cast_of_lt (expo_lt p j k _ _)] at hc
  let w := Function.update a s.1 a'
  refine ⟨Pi.single w c, ?_⟩
  rw [term_block, split_term _ _ _ _ _ s.1, split_term x inc p j k s.1 d,
    rest_lower _ _ _ _ s d a w (fun i hi => Function.update_of_ne hi _ _),
    show w s.1 = a' from Function.update_self _ _ _, ← hc, rest,
    fixed_product x s.1 D hd _ (Finset.notMem_erase _ _) (fun i => expo p j k (d i) (a i))]

private theorem choose_digit (hp : p.Prime) (hpt : t ∣ (p : V)) (d : Fin p) (a : Fin (p^k)) :
    ∃ c : V, ((expo p j k d a).choose (p ^ j) : V) = (d.val : V) + t * c := by
  have : Fact p.Prime := ⟨hp⟩
  have hm := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p)
    (k := j) (a := d.val + p * a.val) (b := 1)
  rw [Nat.mul_one, Nat.choose_one_right] at hm
  have hc : (expo p j k d a).choose (p ^ j) % p = d.val :=
    Eq.trans hm (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt])
  let m := (expo p j k d a).choose (p ^ j)
  obtain ⟨c,hc'⟩ := hpt
  refine ⟨c * ↑(m / p), ?_⟩
  have he : d.val + p * (m / p) = m := by rw [← hc]; exact Nat.mod_add_div m p
  have h := congrArg (Nat.cast : ℕ → V) he
  rw [Nat.cast_add, Nat.cast_mul, hc', mul_assoc] at h
  exact h.symm

private theorem term_congr (u : Expansion Q x inc)
    (he : UnramifiedAt t y) (hy : ∀ i, inc (y i) = x i ^ Q)
    (hp : p.Prime) (hpt : t ∣ (p : V)) (i : Fin l) (D : ℕ → Module.End V R)
    (hd : TaylorAt x i D) (d : Digits[p]) (hi : d i ≠ 0) (a : Digits[p^k]) (b : B) :
    ∃ z, D (p^j) (term x inc p j k d a b) -
      ((d i).val : V) • term x inc p j k (lowerDigit p (i,0) d) a b = t • z := by
  have hbin (n : ℕ) (hn : 0 < n) (hlt : n < Q) : t ∣ ((Q).choose n : V) :=
    hpt.trans (Nat.cast_dvd_cast (hp.dvd_choose_pow hn.ne' hlt.ne))
  have hn : p ^ j < Q := Nat.pow_lt_pow_right hp.one_lt (by omega)
  obtain ⟨z,hz⟩ := div_monomial t y Q x inc u he hy hbin i D hd (p^j)
    (expo p j k (d i) (a i)) hn b
  obtain ⟨c,hc⟩ := choose_digit t p j k hp hpt (d i) (a i)
  have heq : expo p j k (lowerDigit p (i,0) d i) (a i) = expo p j k (d i) (a i) - p ^ j := by
    have hi' : 0 < (d i).val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    rw [expo, expo, lowerDigit, ite_eq_left rfl, Function.update_self, Fin.val_sub_one_of_ne_zero hi,
      show (d i).val-1 + p * (a i).val = (d i).val + p * (a i).val - 1 by omega,
      Nat.mul_sub, Nat.mul_one]
  rw [hc, add_smul, mul_smul, sub_add_eq_sub_sub] at hz
  have hr := rest_lower x p j k (i,0) d a a (fun _ _ => rfl)
  rw [split_term _ _ _ _ _ i, split_term _ _ _ _ _ i, hr, heq, rest,
    fixed_product x i D hd _ (Finset.notMem_erase _ _) (fun i => expo p j k (d i) (a i)),
    ← smul_mul_assoc, ← sub_mul, sub_eq_iff_eq_add.mp hz, ← smul_add, smul_mul_assoc]
  exact ⟨_,rfl⟩

private theorem bijective_of_congr {W : Type} [AddCommGroup W] [Module V W]
    [IsAdicComplete (Ideal.span {t}) W] (hr : IsSMulRegular W t)
    (g : Module.End V W) {a : V} (ha : IsUnit a)
    (h : ∀ x, ∃ z, g x - a • x = t • z) : Function.Bijective g := by
  constructor
  · refine (injective_iff_map_eq_zero g).mpr fun x hx => adic_zero t x ?_
    intro n
    induction n generalizing x with
    | zero => exact ⟨_, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := h x
      obtain ⟨y,hy⟩ := (ha.smul_bijective (β := W)).2 (-z)
      change a • y = -z at hy
      have he : x = t • y := by
        apply ha.isSMulRegular W
        change a • x = a • (t • y)
        rw [hx, zero_sub] at hz
        rw [smul_comm, hy, smul_neg, ← hz, neg_neg]
      rw [he, map_smul] at hx
      have hg : g y = 0 := hr (hx.trans (smul_zero _).symm)
      obtain ⟨w,hw⟩ := ih y hg
      exact ⟨w, by rw [he, hw, smul_smul, pow_succ']⟩
  · apply surjective_of_mkQ_comp_surjective (I := Ideal.span {t})
    intro b
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨y,rfl⟩ := (ha.smul_bijective (β := W)).2 x
    obtain ⟨z,hz⟩ := h y
    refine ⟨y, (Submodule.Quotient.eq ((Ideal.span {t}) • (⊤ : Submodule V W))).mpr ?_⟩
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨z,Submodule.mem_top,hz.symm⟩

private theorem transfer (u : Expansion Q x inc)
    [IsAdicComplete (Ideal.span {t}) B] (ht : IsSMulRegular B t)
    (he : UnramifiedAt t y) (hy : ∀ i, inc (y i) = x i ^ Q)
    (hp : p.Prime) (hpt : t ∣ (p : V)) (hdigit : ∀ d : Fin p, d ≠ 0 → IsUnit (d.val : V))
    (s : Idx) (D : ℕ → Module.End V R) (hd : TaylorAt x s.1 D) (d : Digits[p]) :
    ∃ T : Module.End V A, (s.2 = 0 → d s.1 ≠ 0 → Function.Bijective T) ∧
      ∀ z, D (p^(j+s.2)) (block x inc p j k d z) =
        block x inc p j k (lowerDigit p s d) (T z) := by
  let U := block x inc p j k d
  let W := block x inc p j k (lowerDigit p s d)
  let P := readBlock x inc p j k u (lowerDigit p s d)
  have hP (z : A) : P (W z) = z := read_block x inc p j k u _ _
  refine ⟨P.comp ((D (p^(j+s.2))).comp U), fun hs hi => ?_, fun z => ?_⟩
  · have hr : IsSMulRegular A t := fun _ _ h => funext fun i => ht (congrFun h i)
    apply bijective_of_congr t hr _ (hdigit _ hi)
    intro z
    obtain ⟨i,m⟩ := s
    change m = 0 at hs
    subst m
    have h : ∃ w, D (p^j) (U z) - ((d i).val : V) • W z = t • w := by
      choose w hw using fun a => term_congr t y x inc p j k u he hy hp hpt
        i D hd d hi a (z a)
      refine ⟨∑ a, w a, ?_⟩
      change D (p^j) (∑ a, term x inc p j k d a (z a)) -
        ((d i).val : V) • ∑ a, term x inc p j k (lowerDigit p (i,0) d) a (z a) = _
      rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => hw a
    obtain ⟨w,hw⟩ := h
    have hh := congrArg P hw
    rw [map_sub, map_smul, hP, map_smul] at hh
    exact ⟨P w, hh⟩
  · have hz : D (p^(j+s.2)) (U z) ∈ LinearMap.range W := by
      change D (p^(j+s.2)) (∑ a, term x inc p j k d a (z a)) ∈ _
      rw [map_sum]
      exact Submodule.sum_mem _ fun a _ => term_range t y x inc p j k u ht he hy s D hd d a (z a)
    obtain ⟨w, hw⟩ := hz
    change D (p^(j+s.2)) (U z) = W (P (D (p^(j+s.2)) (U z)))
    rw [← hw, hP]

end Digits

/-- Paper: Complete (III.4.5.2.4), pp. 345–346. The Hasse action on the marked
monomial basis respects the digit weights. Étaleness on the special fibre
determines the off-diagonal coefficients, and Lucas's congruence gives
invertibility on each nonzero digit. -/
theorem digitAction_of_taylor [IsAdicComplete (Ideal.span {t}) B]
    (ht : IsSMulRegular B t) (he : UnramifiedAt t y) (p J : ℕ) [NeZero p] (hp : p.Prime)
    (hpt : t ∣ (p : V)) (hdigit : ∀ d : Fin p, d ≠ 0 → IsUnit (d.val : V))
    (hy : ∀ i, inc (y i) = x i ^ (p ^ J))
    (hb : Function.Bijective (fun z : Digits[p^J] → B =>
      ∑ d, inc (z d) * ∏ i, x i ^ (d i).val))
    (D : Fin l → ℕ → Module.End V R) (hd : ∀ i, TaylorAt x i (D i))
    (r : ℕ → V) :
    DigitAction p J x inc r (fun s => r s.2 • D s.1 (p ^ s.2)) := by
  intro j k hjk
  subst J
  let S : (Digits[p^(j+(k+1))] → B) →ₗ[V] R := {
    toFun z := ∑ d, inc (z d) * ∏ i, x i ^ (d i).val
    map_add' z w := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    map_smul' c z := by
      simp only [Pi.smul_apply, map_smul, smul_mul_assoc, RingHom.id_apply, Finset.smul_sum] }
  let u : Expansion (p^(j+(k+1))) x inc := ⟨LinearEquiv.ofBijective S hb, fun _ => rfl⟩
  choose T hT hact using fun s => transfer t y x inc p j k u ht he hy hp hpt hdigit s
    (D s.1) (hd s.1)
  refine ⟨fun s d => r (j+s.2) • T s d, fun i d hi => ?_, fun s d z => ?_⟩
  · exact ⟨LinearEquiv.ofBijective _ (hT (i,0) d rfl hi), rfl⟩
  · rw [← block_eq, ← block_eq, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    exact congrArg (r (j+s.2) • ·) (hact s d z)

section RestrictedTaylor

private theorem divide_derivation (ht : IsSMulRegular B t) (he : UnramifiedAt t y)
    (e : ℕ) (f : Module.End V B) (hm : ∀ a b, f (a*b) = a*f b + b*f a)
    (w : Fin l → B) (hf : ∀ j, f (y j) = t^e • w j) :
    ∃ δ : Derivation V B B, (∀ j, δ (y j) = w j) ∧ ∀ a, f a = t^e • δ a := by
  induction e generalizing f with
  | zero =>
    exact ⟨Derivation.mk' f hm,fun j => by change f (y j) = w j; simpa only [pow_zero, one_smul] using hf j,
      fun a => by rw [pow_zero,one_smul]; rfl⟩
  | succ e ih =>
    choose g hg using mod_deriv_zero t y he f
      (fun a b => ⟨0,by rw [hm, sub_self, smul_zero]⟩)
      (fun j => ⟨_,by rw [hf, pow_succ', mul_smul]⟩)
    let G : Module.End V B := {
      toFun := g
      map_add' x z := ht (by dsimp only; rw [smul_add, ← hg, ← hg, ← hg, map_add])
      map_smul' c x := ht (by dsimp only; rw [RingHom.id_apply, smul_comm, ← hg, ← hg, map_smul]) }
    have hG (x : B) : f x = t • G x := hg x
    have hmul (x z : B) : G (x*z) = x*G z + z*G x := by
      apply ht
      dsimp only
      rw [smul_add, ← mul_smul_comm, ← mul_smul_comm, ← hG, ← hG, ← hG, hm]
    obtain ⟨δ,hδ,h⟩ := ih G hmul (fun j => ht (by
      dsimp only; rw [← hG,hf,pow_succ',mul_smul]))
    exact ⟨δ,hδ,fun a => by rw [hG,h,pow_succ',mul_smul]⟩

private theorem P_atom (u : Expansion q x inc) (i : Fin l) (n : Fin q) (a : B) :
    projection q x inc u (tag q i n) (inc a * x i ^ n.val) = a := by
  change u.e.symm (atom q x inc i n a) (tag q i n) = _
  rw [← expand_atom q x inc u, LinearEquiv.symm_apply_apply, Pi.single_eq_same]

private theorem P_inc (u : Expansion q x inc) (i : Fin l) (a : B) :
    projection q x inc u (tag q i 0) (inc a) = a := by
  simpa only [Fin.val_zero, pow_zero, mul_one] using P_atom q x inc u i 0 a

private theorem first_derivation (u : Expansion q x inc)
    [IsHausdorff (Ideal.span {t}) B] (ht : IsSMulRegular B t)
    (he : UnramifiedAt t y) (hy : ∀ i, inc (y i) = x i ^ q)
    (e : ℕ) (hq : Associated (t^e) (q : V))
    (i : Fin l) (D : ℕ → Module.End V R) (hd : TaylorAt x i D) :
    ∃ δ : Derivation V B B, (∀ j, δ (y j) = if i = j then 1 else 0) ∧
      ∀ a, D 1 (inc a) = (q : V) • (inc (δ a) * x i ^ (q-1)) := by
  have hq' : 1 ≤ q := NeZero.pos q
  let m : Fin q := ⟨q-1,by omega⟩
  have hm : -(1 : Fin q) = m := by
    have h := nat_sub_fin q hq'
    rw [Fin.natCast_self, Nat.cast_one, zero_sub] at h
    exact h.symm.trans (Fin.ext (Nat.mod_eq_of_lt m.isLt))
  let P := projection q x inc u (tag q i m)
  let f := P.comp ((D 1).comp inc.toLinearMap)
  have hf (a : B) : D 1 (inc a) = inc (f a) * x i ^ (q-1) := by
    have ha := slot_restrict t y q x inc u ht he hy i D hd 1 a
    rw [Nat.cast_one, hm, slot_iff] at ha
    obtain ⟨z,hz⟩ := ha
    change D 1 (inc a) = inc (P (D 1 (inc a))) * _
    rw [hz, atom, show P (inc z * x i ^ m.val) = z from P_atom q x inc u i m z]
  have hmul (a b : B) : f (a*b) = a * f b + b * f a := by
    change P (D 1 (inc (a*b))) = a * P (D 1 (inc b)) + b * P (D 1 (inc a))
    rw [map_mul,taylor_endpoints x i D hd 1 one_ne_zero, Finset.range_one,
      Finset.erase_singleton, Finset.sum_empty, add_zero, map_add, projection_mul, projection_mul]
  let w := fun j => if i = j then (1 : B) else 0
  have hval (j : Fin l) : f (y j) = (q : V) • w j := by
    change P (D 1 (inc (y j))) = _
    rw [hy]
    by_cases h : i = j
    · subst j
      rw [hd.pow, Nat.choose_one_right]
      have h1 : P (x i ^ (q-1)) = 1 := by
        simpa only [map_one, one_mul] using P_atom q x inc u i m 1
      rw [← nsmul_eq_mul, map_nsmul, h1, Nat.cast_smul_eq_nsmul, show w i = 1 from ite_eq_left rfl]
    rw [hd.other _ _ _ one_ne_zero (Ne.symm h), map_zero, show w j = 0 from ite_eq_right h, smul_zero]
  obtain ⟨c,hc⟩ := hq
  have hw (j : Fin l) : f (y j) = t ^ e • ((c : V) • w j) := by rw [hval, ← hc, mul_smul]
  obtain ⟨δ,hδ,hd'⟩ := divide_derivation t y ht he e f hmul _ hw
  let d := (↑c⁻¹ : V) • δ
  have hdv (a : B) : (c : V) • d a = δ a := by
    change (c : V) • ((↑c⁻¹ : V) • δ a) = _
    rw [← mul_smul, Units.mul_inv, one_smul]
  refine ⟨d, fun j => ?_, fun a => ?_⟩
  · apply c.isUnit.isSMulRegular B
    exact (hdv _).trans (hδ _)
  rw [hf, hd', ← hdv, ← mul_smul, hc, map_smul, smul_mul_assoc]

private theorem taylor_unit (u : Expansion q x inc)
    [IsAdicComplete (Ideal.span {t}) B] (ht : IsSMulRegular B t)
    (he : UnramifiedAt t y) (hy : ∀ i, inc (y i) = x i ^ q)
    (hbin : ∀ n, 0 < n → n < q → t ∣ (q.choose n : V))
    (i : Fin l) (D : ℕ → Module.End V R) (hd : TaylorAt x i D) :
    ∃ U : B ≃ₗ[V] B, ∀ a, inc (U a) = D (q-1) (inc a * x i ^ (q-1)) := by
  let P := projection q x inc u (tag q i 0)
  let W := (D (q-1)).comp ((LinearMap.mulRight V (x i ^ (q-1))).comp inc.toLinearMap)
  let U := P.comp W
  have hx (a : B) : inc (U a) = D (q-1) (inc a * x i ^ (q-1)) := by
    have ha := slot_monomial t y q x inc u ht he hy i D hd (q-1) (q-1) a
    rw [sub_self, slot_iff] at ha
    obtain ⟨z,hz⟩ := ha
    rw [atom, Fin.val_zero, pow_zero, mul_one] at hz
    change inc (P (D (q-1) (inc a * x i ^ (q-1)))) = _
    rw [hz, show P (inc z) = z from P_inc q x inc u i z]
  have hc (a : B) : ∃ z, U a - (1 : V) • a = t • z := by
    obtain ⟨z,hz⟩ := div_monomial t y q x inc u he hy hbin i D hd (q-1) (q-1)
      (Nat.sub_lt (NeZero.pos q) one_pos) a
    rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_smul] at hz
    refine ⟨P z,?_⟩
    rw [one_smul, ← map_smul, ← hz, map_sub, show P (inc a) = a from P_inc q x inc u i a]
    rfl
  exact ⟨LinearEquiv.ofBijective U (bijective_of_congr t ht U isUnit_one hc),hx⟩

private theorem fixed_power (i j : Fin l) (h : i ≠ j) (D : ℕ → Module.End V R)
    (hd : TaylorAt x i D) (z : R) (n k : ℕ) :
    D n (z * x j ^ k) = D n z * x j ^ k := by
  simpa only [Finset.prod_singleton] using fixed_product x i D hd {j}
    (by simpa only [Finset.mem_singleton] using h) (fun _ => k) n z

/-- Paper: Complete (III.4.5.2.7), pp. 346–347. The Hasse operator on the lift
factors as a coordinate derivation followed by an invertible linear operator.
The latter is obtained by multiplying by the power q-1 of the frame coordinate
and then taking the Hasse coefficient of that order. -/
theorem restrictedTaylorUnits [IsAdicComplete (Ideal.span {t}) B]
    (ht : IsSMulRegular B t) (he : UnramifiedAt t y) (hy : ∀ i, inc (y i) = x i ^ q)
    (e : ℕ) (hq : Associated (t^e) (q : V))
    (hbin : ∀ n, 0 < n → n < q → t ∣ (q.choose n : V))
    (hb : Function.Bijective (fun z : Digits[q] → B =>
      ∑ d, inc (z d) * ∏ i, x i ^ (d i).val))
    (D : Fin l → ℕ → Module.End V R) (hd : ∀ i, TaylorAt x i (D i))
    (hc : ∀ i j n m, Commute (D i n) (D j m))
    (hf : ∀ i n a, D i n (D i 1 a) = ((n+1 : ℕ) : V) • D i (n+1) a)
    (s : V) (Z : Fin l → Module.End V B)
    (hZ : ∀ i a, inc (Z i a) = s • D i q (inc a)) :
    ∃ (δ : Fin l → Derivation V B B) (U : Fin l → B ≃ₗ[V] B),
      (∀ i j, δ i (y j) = if i = j then 1 else 0) ∧
      (∀ i a, Z i a = s • U i (δ i a)) ∧
      (∀ i j a, U i (U j a) = U j (U i a)) ∧
      ∀ i j, i ≠ j → ∀ a, U i (Z j a) = Z j (U i a) := by
  let S : (Digits[q] → B) →ₗ[V] R := {
    toFun z := ∑ d, inc (z d) * ∏ i, x i ^ (d i).val
    map_add' z w := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    map_smul' c z := by
      simp only [Pi.smul_apply, map_smul, smul_mul_assoc, RingHom.id_apply, Finset.smul_sum] }
  let u : Expansion q x inc := ⟨LinearEquiv.ofBijective S hb, fun _ => rfl⟩
  choose δ hδ hfirst using fun i => first_derivation t y q x inc u ht he hy e hq i (D i) (hd i)
  choose U hU using fun i => taylor_unit t y q x inc u ht he hy hbin i (D i) (hd i)
  have hi (i : Fin l) : Function.Injective inc := fun a b h => by
    have h' := congrArg (projection q x inc u (tag q i 0)) h
    rwa [P_inc,P_inc] at h'
  have hr : IsSMulRegular B (q : V) := by
    obtain ⟨c,hc'⟩ := hq
    rw [← hc']
    exact (ht.pow e).mul (c.isUnit.isSMulRegular B)
  have comm (i j : Fin l) (n m : ℕ) (a : R) : D i n (D j m a) = D j m (D i n a) :=
    DFunLike.congr_fun (hc i j n m).eq a
  refine ⟨δ,U,hδ,?_,?_,?_⟩
  · intro i a
    apply hr
    apply hi i
    have h := hf i (q-1) (inc a)
    rw [Nat.sub_add_cancel (NeZero.pos q), hfirst, map_smul] at h
    rw [map_smul, hZ, map_smul, map_smul, hU, smul_comm (q : V) s, smul_comm (q : V) s (D i (q-1) _), h]
  · intro i j a
    by_cases h : i = j
    · rw [h]
    apply hi i
    rw [hU, hU, hU, hU, ← fixed_power x j i (Ne.symm h) _ (hd j),
      ← fixed_power x i j h _ (hd i), mul_right_comm, comm]
  intro i j h a
  apply hi i
  rw [hU, hZ, hZ, hU, smul_mul_assoc, map_smul,
    ← fixed_power x j i (Ne.symm h) _ (hd j), comm]

end RestrictedTaylor

end Taylor

section Completion

open scoped TensorProduct
open PowerSeries

variable {V B R : Type} [CommRing V] [CommRing B] [Algebra B V]
  [CommRing R] [Algebra B R]

private theorem dense_ext {T A : Type} [AddCommGroup T] [Module V T] [AddCommGroup A] [Module V A]
    (t : V) [IsHausdorff (Ideal.span {t}) A] (f g : AdicCompletion (Ideal.span {t}) T →ₗ[V] A)
    (h : ∀ b, f (AdicCompletion.of _ _ b) = g (AdicCompletion.of _ _ b)) : f = g := by
  apply LinearMap.ext
  intro z
  apply sub_eq_zero.mp
  apply adic_zero t
  intro n
  let I := Ideal.span {t}
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I T n z)
  have he : z - AdicCompletion.of I T a ∈ I ^ n • (⊤ : Submodule V (AdicCompletion I T)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
      LinearMap.mem_ker, map_sub, AdicCompletion.eval_of, sub_eq_zero]
    exact ha.symm
  dsimp only [I] at he
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at he
  obtain ⟨b,_,hb⟩ := he
  refine ⟨f b - g b, ?_⟩
  rw [smul_sub, ← map_smul, ← map_smul, hb, map_sub, map_sub, h]
  abel

local notation "T" => (V ⊗[B] R)

private theorem tensor_ext (t : V) (J : Ideal T)
    (hJ : J = (Ideal.span {t}).map (algebraMap V T))
    [IsHausdorff (Ideal.span {t}) (AdicCompletion J T)]
    (f g : Module.End V (AdicCompletion J T))
    (h : ∀ a : R, f (algebraMap T _ (1 ⊗ₜ[B] a)) = g (algebraMap T _ (1 ⊗ₜ[B] a))) :
    f = g := by
  subst J
  let I := Ideal.span {t}
  let e := AdicCompletion.mapAlgebraMapLinearEquiv I T T
  suffices f.comp e.toLinearMap = g.comp e.toLinearMap from
    LinearMap.ext fun z => by
      obtain ⟨w,rfl⟩ := e.surjective z
      exact DFunLike.congr_fun this w
  apply dense_ext t
  intro b
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    AdicCompletion.mapAlgebraMapLinearEquiv_of]
  induction b using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul a b =>
    have hm : a ⊗ₜ[B] b = a • (1 ⊗ₜ[B] b : T) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hm, Algebra.smul_def, ← smul_eq_mul, map_smul, IsScalarTower.algebraMap_smul, map_smul, map_smul]
    exact congrArg (a • ·) (h b)

private theorem coeff_shift (a : R) (m n : ℕ) :
    coeff n ((C a + X : PowerSeries R)^m) = (m.choose n : R) * a^(m-n) := by
  rw [add_comm, add_pow, map_sum]
  have h (i : ℕ) :
      coeff n ((X : PowerSeries R)^i * C a ^ (m-i) * (m.choose i : PowerSeries R)) =
        (if n = i then 1 else 0) * a^(m-i) * (m.choose i : R) := by
    rw [← map_natCast (C (R := R)) (m.choose i), ← map_pow, coeff_mul_C, coeff_mul_C, coeff_X_pow]
  rw [Finset.sum_eq_single n, h, ite_eq_left rfl, one_mul, mul_comm]
  · intro i _ hi
    rw [h, ite_eq_right (Ne.symm hi), zero_mul, zero_mul]
  · intro hn
    have ht : m < n := by rw [Finset.mem_range] at hn; omega
    rw [h, Nat.choose_eq_zero_of_lt ht, Nat.cast_zero, mul_zero]

end Completion

section ExtendedOperators
open PowerSeries NumberField

variable {V A R : Type} [CommRing V] [CommRing A] [Algebra V A] [CommRing R]

private theorem dense_mul (φ : R →+* A)
    (he : ∀ f g : Module.End V A, (∀ a : R, f (φ a) = g (φ a)) → f = g)
    (D : ℕ → Module.End V A) (n : ℕ)
    (h : ∀ a b : R, D n (φ a * φ b) = ∑ k ∈ Finset.range (n+1), D k (φ a) * D (n-k) (φ b))
    (a b : A) : D n (a*b) = ∑ k ∈ Finset.range (n+1), D k a * D (n-k) b := by
  have hx (x : R) : D n (φ x * b) = ∑ k ∈ Finset.range (n+1), D k (φ x) * D (n-k) b := by
    let L := (D n).comp (LinearMap.mulLeft V (φ x))
    let U := fun k => (LinearMap.mulLeft V (D k (φ x))).comp (D (n-k))
    have ha (y : A) : (∑ k ∈ Finset.range (n+1), U k) y =
        ∑ k ∈ Finset.range (n+1), D k (φ x) * D (n-k) y := by
      rw [LinearMap.sum_apply]
      rfl
    have hh := he L (∑ k ∈ Finset.range (n+1), U k) (fun y => (h x y).trans (ha _).symm)
    exact (DFunLike.congr_fun hh b).trans (ha b)
  let L := (D n).comp (LinearMap.mulRight V b)
  let U := fun k => (LinearMap.mulRight V (D (n-k) b)).comp (D k)
  have ha (y : A) : (∑ k ∈ Finset.range (n+1), U k) y =
      ∑ k ∈ Finset.range (n+1), D k y * D (n-k) b := by
    rw [LinearMap.sum_apply]
    rfl
  have hh := he L (∑ k ∈ Finset.range (n+1), U k) (fun x => (hx x).trans (ha _).symm)
  exact (DFunLike.congr_fun hh a).trans (ha a)

private theorem extended_frame {H : Type} [Field H] [NumberField H] [Algebra (𝓞 H) R]
    {l : ℕ} {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (φ : R →+* A) (he : ∀ g h : Module.End V A, (∀ a : R, g (φ a) = h (φ a)) → g = h)
    (i : Fin l) (D : ℕ → Module.End V A)
    (hd : ∀ n a, D n (φ a) = φ (frameTaylorDir t.ofFrameTaylor i n a)) :
    TaylorAt (fun j => φ (f (MvPolynomial.X j))) i D := by
  have hD (n : ℕ) (a : R) : D n (φ a) = φ (coeff n (t.lift i a)) := hd n a
  constructor
  · have h : D 0 = LinearMap.id := he _ _ (fun a => by
      rw [hD, coeff_zero_eq_constantCoeff_apply, t.origin]; rfl)
    exact fun a => DFunLike.congr_fun h a
  · intro n
    refine dense_mul φ he D n ?_
    intro a b
    rw [← map_mul, hD, map_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, hD, hD]
  · intro n a
    rw [← map_pow, hD, map_pow, t.shift, ite_eq_left rfl, coeff_shift, map_mul, map_natCast, map_pow]
  · intro n j a hn hj
    rw [← map_pow, hD, map_pow, t.shift, ite_eq_right (Ne.symm hj), add_zero,
      ← map_pow, coeff_C, ite_eq_right hn, map_zero]

end ExtendedOperators

section CompletedChart

open scoped TensorProduct
open NumberField

variable {H R V : Type} [Field H] [NumberField H] [CommRing V] [Algebra (𝓞 H) V]
  [CommRing R] [Algebra (𝓞 H) R] {l : ℕ}
local notation "T" => (V ⊗[𝓞 H] R)

-- The argument of FormalGroupDerivative_RationalGauge.taylor_first_then_coeff,
-- applied here before the scalar extension.
/-- Paper: Complete (III.4.1.2.2), p. 305. The iterated first derivative
identity for Hasse Taylor coefficients used to factor the directional derivative. -/
private theorem taylor_first_then_coeff {d : ℕ}
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R}
    (t : FrameTaylor f) (i : Fin d) (a : R) (n : ℕ) :
    PowerSeries.coeff n (t.lift i (PowerSeries.coeff 1 (t.lift i a))) =
      PowerSeries.coeff (n + 1) (t.lift i a) * (n + 1) := by
  let B := 𝓞 H
  let A := MvPolynomial (Fin d) B
  let S := PowerSeries R
  let l := t.lift i
  let : Algebra A R := f.toRingHom.toAlgebra
  let : IsScalarTower B A R := IsScalarTower.of_algebraMap_eq fun b ↦ (f.commutes b).symm
  let : Algebra.Etale A R := t.etale.toAlgebra
  let b := ((KaehlerDifferential.mvPolynomialBasis B (Fin d)).baseChange R).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale B A R)
  have hb (j : Fin d) : b j = KaehlerDifferential.D B R (f (MvPolynomial.X j)) := by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
      KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rfl
  let δ : Derivation B R R :=
    { toFun := fun x ↦ PowerSeries.coeff 1 (l x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [map_mul, l.commutes, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul]
      map_one_eq_zero' := by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, PowerSeries.coeff_one,
          ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      leibniz' := fun x y ↦ by
        simp only [l, LinearMap.coe_mk, AddHom.coe_mk, map_mul, PowerSeries.coeff_one_mul,
          t.origin, smul_eq_mul]
        ring }
  let dS : S → S := PowerSeries.derivative
  have hdMul (x y : S) : dS (x * y) = x * dS y + y * dS x := by
    simpa only [smul_eq_mul] using PowerSeries.derivative.leibniz x y
  have hdAdd (x y : S) : dS (x + y) = dS x + dS y := map_add PowerSeries.derivative x y
  have hdC (r : R) : dS (PowerSeries.C r) = 0 := PowerSeries.derivative_C
  have hdX : dS PowerSeries.X = 1 := PowerSeries.derivative_X
  have hdZero : dS 0 = 0 := map_zero PowerSeries.derivative
  have hdOne : dS 1 = 0 := PowerSeries.derivative_one
  let alg := l.toRingHom.toAlgebra
  let : Module R S := alg.toModule
  have hsmul (r : R) (x : S) : r • x = l r * x := by rfl
  have hBS (c : B) (x : S) : c • x = algebraMap B S c * x := Algebra.smul_def c x
  let : IsScalarTower B R S := ⟨fun c r s ↦ by
    rw [hsmul, hBS, hsmul, Algebra.smul_def, map_mul, l.commutes, mul_assoc]⟩
  let δ₁ : Derivation B R S :=
    { toFun := fun x ↦ dS (l x)
      map_add' := fun x y ↦ by rw [map_add, hdAdd]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, hBS, Algebra.smul_def]
        rw [map_mul, l.commutes, PowerSeries.algebraMap_apply, hdMul, hdC, mul_zero, add_zero]
      map_one_eq_zero' := by
        change dS (l 1) = _
        rw [map_one, hdOne]
      leibniz' := fun x y ↦ by
        change dS (l (x * y)) = x • dS (l y) + y • dS (l x)
        rw [map_mul, hdMul, hsmul, hsmul] }
  let mapL : R →ₗ[R] S :=
    { toFun := l
      map_add' := l.map_add
      map_smul' := fun r x ↦ by
        change l (r * x) = r • l x
        rw [map_mul, hsmul] }
  let δ₂ := mapL.compDer δ
  let e := KaehlerDifferential.linearMapEquivDerivation B R (M := S)
  have h : e.symm δ₁ = e.symm δ₂ := by
    apply b.ext
    intro j
    rw [hb]
    have happ (δ : Derivation B R S) :
        (e.symm δ) (KaehlerDifferential.D B R (f (MvPolynomial.X j))) =
          δ (f (MvPolynomial.X j)) := by
      rw [← KaehlerDifferential.linearMapEquivDerivation_apply_apply, LinearEquiv.apply_symm_apply]
    rw [happ, happ]
    show dS (l (f (MvPolynomial.X j))) = l (PowerSeries.coeff 1 (l (f (MvPolynomial.X j))))
    change dS (t.lift i (f (MvPolynomial.X j))) = l (PowerSeries.coeff 1 (t.lift i (f (MvPolynomial.X j))))
    rw [t.shift i j, hdAdd, map_add, hdC, PowerSeries.coeff_C,
      ite_eq_right (by decide : (1 : ℕ) ≠ 0), zero_add, zero_add]
    by_cases hij : i = j
    · rw [ite_eq_left hij, hdX, PowerSeries.coeff_one_X, map_one]
    · simp only [ite_eq_right hij, hdZero, map_zero]
  have ha := congrArg (fun D : Derivation B R S ↦ PowerSeries.coeff n (D a))
    (e.symm.injective h)
  exact ha.symm.trans (PowerSeries.coeff_derivative _ _)

/-- Extend all Hasse derivatives on the frame to the scalar-extended completion.
The values on the original frame determine even the prescribed prime-power operators. -/
theorem completedTaylor (t : V) (J : Ideal T)
    (hJ : J = (Ideal.span {t}).map (algebraMap V T))
    [IsHausdorff (Ideal.span {t}) (AdicCompletion J T)]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (u : FrameTaylor f)
    (p : ℕ) (D : Fin l × ℕ → Module.End V (AdicCompletion J T)) :
    let φ := (algebraMap T (AdicCompletion J T)).comp
      (Algebra.TensorProduct.includeRight : R →ₐ[𝓞 H] T).toRingHom
    (∀ i j a, D (i,j) (φ a) = φ (frameTaylorDir u.ofFrameTaylor i (p ^ j) a)) →
    ∃ d : Fin l → ℕ → Module.End V (AdicCompletion J T),
      (∀ i, TaylorAt (fun j => φ (f (MvPolynomial.X j))) i (d i)) ∧
      (∀ i j, D (i,j) = d i (p ^ j)) ∧
      (∀ i j n m, Commute (d i n) (d j m)) ∧
      ∀ i n a, d i n (d i 1 a) = ((n+1 : ℕ) : V) • d i (n+1) a := by
  intro φ hD
  obtain ⟨Φ,hΦ⟩ := extendFrameEnd (Ideal.span {t}) J hJ
  let d (i : Fin l) (n : ℕ) := Φ (frameTaylorDir u.ofFrameTaylor i n)
  have he (g h : Module.End V (AdicCompletion J T)) (heq : ∀ a, g (φ a) = h (φ a)) :
      g = h := tensor_ext t J hJ g h heq
  have hd (i n a) : d i n (φ a) = φ (frameTaylorDir u.ofFrameTaylor i n a) := hΦ _ _
  refine ⟨d, fun i => extended_frame u φ he i (d i) (hd i),
    fun i j => he _ _ fun a => (hD i j a).trans (hd i (p^j) a).symm, ?_, ?_⟩
  · intro i j n m
    change d i n * d j m = d j m * d i n
    apply he
    intro a
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hd, hd, hd, hd]
    exact congrArg φ (taylor_coeff_commute u i j n m a)
  intro i n a
  have h : d i n * d i 1 = (n+1 : ℕ) • d i (n+1) := by
    apply he
    intro b
    rw [mul_apply_eq_comp,hd,hd,LinearMap.smul_apply,hd,← map_nsmul]
    apply congrArg φ
    rw [nsmul_eq_mul, mul_comm, Nat.cast_add, Nat.cast_one]
    exact taylor_first_then_coeff u i b n
  rw [← mul_apply_eq_comp, h, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]

end CompletedChart

end Masullo.ADIII.IntegralTate
