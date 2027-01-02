module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Closure

/-!
# The retraction of the infinite torus onto a finite level

Paper: Complete I.3.5.3.2, p. 103; BS Theorem 17.2, p. 118.
The completed group ring of the infinite lattice retracts onto that of
a finite lattice by forgetting the exponents outside the finite lattice.
The retraction is additive, linear over the finite level, integral, and
persists after inverting p. It is the tool by which integrality over
the infinite torus is brought back to a finite level.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.KummerTorus

open Ideal AdicCompletion
open scoped nonZeroDivisors

section Complete

variable (p : ℕ) {S T : Type} [CommRing S] [CommRing T]

private theorem add_dvd {S T : Type} [CommRing S] [CommRing T] (r : S →+ T) {k : ℕ} {x : S}
    (h : (p : S) ^ k ∣ x) : (p : T) ^ k ∣ r x := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨r y, ?_⟩
  rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow]

private theorem separated {x : PComp(p, T)} (h : ∀ k, (p : PComp(p, T)) ^ k ∣ x) : x = 0 := by
  refine (complete p T).toIsHausdorff.haus x fun k ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, span_singleton_pow, mem_span_singleton]
  exact h k

private theorem exists_extension (r : S →+ T) (x : PComp(p, S)) :
    ∃ y : PComp(p, T), ∀ k s, (p : PComp(p, S)) ^ k ∣ x - algebraMap S _ s →
      (p : PComp(p, T)) ^ k ∣ y - algebraMap T _ (r s) := by
  choose s hs using fun k ↦ approx p k x
  have key : ∀ {k l t}, k ≤ l → (p : PComp(p, S)) ^ k ∣ x - algebraMap S _ t →
      (p : PComp(p, T)) ^ k ∣ algebraMap T _ (r (s l)) - algebraMap T _ (r t) := by
    intro k l t hkl ht
    rw [← map_sub, ← map_sub, dvd_iff]
    refine add_dvd p r ((dvd_iff p k _).mp ?_)
    rw [map_sub, ← sub_sub_sub_cancel_left _ _ x]
    exact dvd_sub ht ((pow_dvd_pow _ hkl).trans (hs l))
  obtain ⟨y, hy⟩ := (complete p T).toIsPrecomplete.prec
    (f := fun k ↦ algebraMap T _ (r (s k))) (by
      intro m n h
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, span_singleton_pow, mem_span_singleton,
        dvd_sub_comm]
      exact key h (hs m))
  refine ⟨y, fun k t ht ↦ ?_⟩
  have h := hy k
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, span_singleton_pow, mem_span_singleton,
    dvd_sub_comm] at h
  rw [← sub_add_sub_cancel _ (algebraMap T PComp(p, T) (r (s k)))]
  exact dvd_add h (key le_rfl ht)

/-- An additive map of rings extends to the p-adic completions. -/
def extendAdd (r : S →+ T) : PComp(p, S) →+ PComp(p, T) :=
  AddMonoidHom.mk' (fun x ↦ (exists_extension p r x).choose) (by
    intro x y
    rw [← sub_eq_zero]
    refine separated p fun k ↦ ?_
    obtain ⟨s, hs⟩ := approx p k x
    obtain ⟨t, ht⟩ := approx p k y
    have h := (exists_extension p r (x + y)).choose_spec k (s + t)
      (by rw [map_add, add_sub_add_comm]; exact dvd_add hs ht)
    have hx := (exists_extension p r x).choose_spec k s hs
    have hy := (exists_extension p r y).choose_spec k t ht
    have e := dvd_sub h (dvd_add hx hy)
    rw [map_add, map_add] at e
    convert e using 1
    abel)

/-- The extension is computed to any precision by approximations. -/
theorem extendAdd_dvd (r : S →+ T) (x : PComp(p, S)) (k : ℕ) (s : S)
    (h : (p : PComp(p, S)) ^ k ∣ x - algebraMap S _ s) :
    (p : PComp(p, T)) ^ k ∣ extendAdd p r x - algebraMap T _ (r s) :=
  (exists_extension p r x).choose_spec k s h

theorem extendAdd_of (r : S →+ T) (s : S) :
    extendAdd p r (algebraMap S _ s) = algebraMap T _ (r s) := by
  rw [← sub_eq_zero]
  refine separated p fun k ↦ extendAdd_dvd p r _ k s ?_
  rw [sub_self]
  exact dvd_zero _

/-- Linearity over a ring map extends to the completions. -/
theorem extendAdd_mul (r : S →+ T) (f : T →+* S) (g : PComp(p, T) →+* PComp(p, S))
    (hg : ∀ t, g (algebraMap T _ t) = algebraMap S _ (f t))
    (hr : ∀ t s, r (f t * s) = t * r s) (a : PComp(p, T)) (x : PComp(p, S)) :
    extendAdd p r (g a * x) = a * extendAdd p r x := by
  rw [← sub_eq_zero]
  refine separated p fun k ↦ ?_
  obtain ⟨t, ht⟩ := approx p k a
  obtain ⟨s, hs⟩ := approx p k x
  have hga : (p : PComp(p, S)) ^ k ∣ g a - algebraMap S _ (f t) := by
    rw [← hg, ← map_sub]
    simpa only [map_pow, map_natCast] using map_dvd g ht
  have h1 := extendAdd_dvd p r (g a * x) k (f t * s) (by
    rw [map_mul, show g a * x - algebraMap S _ (f t) * algebraMap S _ s =
      (g a - algebraMap S _ (f t)) * x + algebraMap S _ (f t) * (x - algebraMap S _ s) by ring]
    exact dvd_add (hga.mul_right _) (hs.mul_left _))
  have h2 := extendAdd_dvd p r x k s hs
  rw [hr, map_mul (algebraMap T PComp(p, T))] at h1
  have e := dvd_sub (dvd_sub h1 (h2.mul_left (algebraMap T _ t))) (ht.mul_right (extendAdd p r x))
  convert e using 1
  ring

end Complete

section Support

variable (p : ℕ) (R : Type) [CommRing R] {M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- Restrict a finite sum to the exponents of a subgroup. -/
def restrictSupport (f : M →+ N) (hf : Function.Injective f) :
    AddMonoidAlgebra R N →+ AddMonoidAlgebra R M :=
  AddMonoidHom.mk' (fun x ↦ .ofCoeff (x.coeff.comapDomain f hf.injOn)) (by
    intro x y
    refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
    rfl)

theorem restrictSupport_coeff (f : M →+ N) (hf : Function.Injective f)
    (x : AddMonoidAlgebra R N) (m : M) :
    (restrictSupport R f hf x).coeff m = x.coeff (f m) := by rfl

theorem restrictSupport_mul (f : M →+ N) (hf : Function.Injective f)
    (a : AddMonoidAlgebra R M) (x : AddMonoidAlgebra R N) :
    restrictSupport R f hf (AddMonoidAlgebra.mapDomainAlgHom R R f a * x) =
      a * restrictSupport R f hf x := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [_root_.map_zero, zero_mul, _root_.map_zero, zero_mul]
  | add _ _ hx hy => rw [map_add, add_mul, map_add, hx, hy, add_mul]
  | single m r =>
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    rw [restrictSupport_coeff, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single, ← add_sub_cancel m n, map_add,
      AddMonoidAlgebra.coeff_single_mul_add, AddMonoidAlgebra.coeff_single_mul_add,
      restrictSupport_coeff]

/-- Forgetting the exponents outside a subgroup, on completed group rings. -/
def pull (f : M →+ N) (hf : Function.Injective f) : Torus(p, R, N) →+ Torus(p, R, M) :=
  extendAdd p (restrictSupport R f hf)

theorem pull_of (f : M →+ N) (hf : Function.Injective f) (x : AddMonoidAlgebra R N) :
    pull p R f hf (algebraMap _ _ x) = algebraMap _ _ (restrictSupport R f hf x) :=
  extendAdd_of p _ x

/-- The retraction is linear over the smaller torus. -/
theorem pull_mul (f : M →+ N) (hf : Function.Injective f) (a : Torus(p, R, M))
    (x : Torus(p, R, N)) :
    pull p R f hf (push p R f a * x) = a * pull p R f hf x :=
  extendAdd_mul p _ (AddMonoidAlgebra.mapDomainAlgHom R R f).toRingHom (push p R f).toRingHom
    (push_of p R f) (restrictSupport_mul R f hf) a x

theorem pull_one (f : M →+ N) (hf : Function.Injective f) : pull p R f hf 1 = 1 := by
  rw [← map_one (algebraMap (AddMonoidAlgebra R N) Torus(p, R, N)), pull, extendAdd_of,
    ← map_one (algebraMap (AddMonoidAlgebra R M) Torus(p, R, M))]
  refine congrArg _ (AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_))
  classical
  rw [restrictSupport_coeff, AddMonoidAlgebra.one_def, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  simp only [← map_zero f, hf.eq_iff]

end Support

section Away

variable (p : ℕ) {A B : Type} [CommRing A] [CommRing B]
  (S T : Type) [CommRing S] [CommRing T] [Algebra A S] [Algebra B T]
  [IsLocalization.Away (p : A) S] [IsLocalization.Away (p : B) T]

private theorem exists_local (hA : (p : A) ∈ A⁰) (hB : (p : B) ∈ B⁰) (r : B →+ A) (x : T) :
    ∃ y : S, ∀ k b, x * (p : T) ^ k = algebraMap B T b →
      y * (p : S) ^ k = algebraMap A S (r b) := by
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (p : B) x
  rw [map_natCast] at hb
  have hu : IsUnit ((p : S) ^ n) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := S) (p : A)
    rw [map_natCast] at h
    exact h.pow n
  refine ⟨algebraMap A S (r b) * ↑hu.unit⁻¹, fun k c hc ↦ ?_⟩
  have e : (p : B) ^ k * b = (p : B) ^ n * c := by
    apply away_injective (p := p) T hB
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, ← hb, ← hc]
    ring
  have e' : (p : A) ^ k * r b = (p : A) ^ n * r c := by
    have h := congrArg r e
    simpa only [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul] using h
  apply hu.mul_left_cancel
  have h := congrArg (algebraMap A S) e'
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast] at h
  rw [← h, show (p : S) ^ n * (algebraMap A S (r b) * ↑hu.unit⁻¹ * (p : S) ^ k) =
    ((p : S) ^ n * ↑hu.unit⁻¹) * ((p : S) ^ k * algebraMap A S (r b)) by ring,
    IsUnit.mul_val_inv, one_mul]

variable {S T} in
private theorem local_ext {x y : S} (h : ∃ k : ℕ, x * (p : S) ^ k = y * (p : S) ^ k)
    [IsLocalization.Away (p : A) S] : x = y := by
  obtain ⟨k, hk⟩ := h
  have hu := IsLocalization.Away.algebraMap_isUnit (S := S) (p : A)
  rw [map_natCast] at hu
  exact (hu.pow k).mul_right_cancel hk

/-- An additive map extends after inverting p. -/
def localAdd (hA : (p : A) ∈ A⁰) (hB : (p : B) ∈ B⁰) (r : B →+ A) : T →+ S :=
  AddMonoidHom.mk' (fun x ↦ (exists_local p S T hA hB r x).choose) (by
    intro x y
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (p : B) x
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (p : B) y
    rw [map_natCast] at ha hb
    have h1 := (exists_local p S T hA hB r x).choose_spec _ _ ha
    have h2 := (exists_local p S T hA hB r y).choose_spec _ _ hb
    have h := (exists_local p S T hA hB r (x + y)).choose_spec (m + n)
      (p ^ n • a + p ^ m • b) (by
        rw [map_add, map_nsmul, map_nsmul, ← ha, ← hb, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        ring)
    refine local_ext (A := A) p ⟨m + n, h.trans ?_⟩
    rw [map_add, map_nsmul, map_nsmul, map_add, map_nsmul, map_nsmul, ← h1, ← h2,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring)

theorem localAdd_spec (hA : (p : A) ∈ A⁰) (hB : (p : B) ∈ B⁰) (r : B →+ A) (x : T)
    (k : ℕ) (b : B) (h : x * (p : T) ^ k = algebraMap B T b) :
    localAdd p S T hA hB r x * (p : S) ^ k = algebraMap A S (r b) :=
  (exists_local p S T hA hB r x).choose_spec k b h

theorem localAdd_apply (hA : (p : A) ∈ A⁰) (hB : (p : B) ∈ B⁰) (r : B →+ A) (b : B) :
    localAdd p S T hA hB r (algebraMap B T b) = algebraMap A S (r b) := by
  have h := localAdd_spec p S T hA hB r (algebraMap B T b) 0 b (by rw [pow_zero, mul_one])
  rwa [pow_zero, mul_one] at h

/-- Linearity persists after inverting p. -/
theorem localAdd_mul (hA : (p : A) ∈ A⁰) (hB : (p : B) ∈ B⁰) (r : B →+ A) (f : A →+* B)
    (hr : ∀ a b, r (f a * b) = a * r b) (a : S) (x : T) :
    localAdd p S T hA hB r (localMap p S T f a * x) = a * localAdd p S T hA hB r x := by
  obtain ⟨m, c, hc⟩ := IsLocalization.Away.surj (p : A) a
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (p : B) x
  rw [map_natCast] at hc hb
  have hm : localMap p S T f a * (p : T) ^ m = algebraMap B T (f c) := by
    rw [← localMap_apply p S T f c, ← hc, map_mul, map_pow, map_natCast]
  refine local_ext (A := A) p ⟨m + n, ?_⟩
  rw [localAdd_spec p S T hA hB r _ (m + n) (f c * b) (by
    rw [map_mul, ← hm, ← hb]; ring), hr, map_mul, ← hc,
    ← localAdd_spec p S T hA hB r x n b hb]
  ring

end Away

end Masullo.Foundations.PrismaticSite.KummerTorus
