module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreFlat
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Completed tensor squares for André covers

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for the overlap
in the direct Frobenius argument, §4 (BS §§7, 10). The universal property
at finite precision controls both inclusions. We use flatness only after
reduction, and cancel in the base before passing to the limit.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open Ideal TauCeti TauCeti.Perfectoid
open scoped TensorProduct nonZeroDivisors

variable {A T D E : Type} [CommRing A] [CommRing T] [CommRing D] [CommRing E]

section Pushouts

open Algebra.TensorProduct

/-- Universal property of a tensor square, also used when the base changes. -/
private structure Square (f : A →+* T) (l r : T →+* D) : Prop where
  agree : ∀ a, l (f a) = r (f a)
  lift : ∀ {B : Type} [CommRing B] (u v : T →+* B), (∀ a, u (f a) = v (f a)) →
    ∃ g : D →+* B, (∀ x, g (l x) = u x) ∧ ∀ x, g (r x) = v x
  unique : ∀ {B : Type} [CommRing B] (g k : D →+* B),
    (∀ x, g (l x) = k (l x)) → (∀ x, g (r x) = k (r x)) → g = k

private theorem tensor_square (A T : Type) [CommRing A] [CommRing T] [Algebra A T] :
    Square (algebraMap A T) (includeLeftRingHom : T →+* T ⊗[A] T)
      includeRight.toRingHom where
  agree a := DFunLike.congr_fun includeLeftRingHom_comp_algebraMap a
  lift {B} _ u v h := by
    let _ := (u.comp (algebraMap A T)).toAlgebra
    let i : T →ₐ[A] B := { toRingHom := u, commutes' := fun _ => rfl }
    let j : T →ₐ[A] B := { toRingHom := v, commutes' := fun a => (h a).symm }
    let hc : ∀ x y, Commute (i x) (j y) := fun _ _ => Commute.all _ _
    exact ⟨(lift i j hc).toRingHom, DFunLike.congr_fun (lift_comp_includeLeft i j hc),
      DFunLike.congr_fun (lift_comp_includeRight i j hc)⟩
  unique _ _ h k := ringHom_ext (RingHom.ext h) (RingHom.ext k)

variable {f : A →+* T} {l r : T →+* D}

private theorem Square.compare {u v : T →+* E} (s : Square f l r) (t : Square f u v) :
    ∃ e : D ≃+* E, (∀ x, e (l x) = u x) ∧ ∀ x, e (r x) = v x := by
  obtain ⟨g, gl, gr⟩ := s.lift u v t.agree
  obtain ⟨k, kl, kr⟩ := t.lift l r s.agree
  have h : k.comp g = RingHom.id D := s.unique _ _
    (fun x => (congrArg k (gl x)).trans (kl x)) (fun x => (congrArg k (gr x)).trans (kr x))
  have i : g.comp k = RingHom.id E := t.unique _ _
    (fun x => (congrArg g (kl x)).trans (gl x)) (fun x => (congrArg g (kr x)).trans (gr x))
  exact ⟨RingEquiv.ofBijective g ⟨Function.LeftInverse.injective
    (show Function.LeftInverse k g from DFunLike.congr_fun h),
    Function.RightInverse.surjective (show Function.RightInverse k g from DFunLike.congr_fun i)⟩,
    gl, gr⟩

private def descend (f : A →+* T) {a : A} {b : T} (h : f a = b) :
    A ⧸ span {a} →+* T ⧸ span {b} :=
  Ideal.quotientMap _ f ((span_singleton_le_iff_mem _).mpr
    (show f a ∈ span {b} by rw [h]; exact mem_span_singleton_self _))

private theorem Square.quotient (s : Square f l r) {a : A} {b : T} (hb : f a = b)
    {q : D →+* E} (hs : Function.Surjective q) (hk : RingHom.ker q = span {l b})
    {u v : T ⧸ span {b} →+* E}
    (hu : ∀ x, u (Ideal.Quotient.mk _ x) = q (l x))
    (hv : ∀ x, v (Ideal.Quotient.mk _ x) = q (r x)) :
    Square (descend f hb) u v where
  agree z := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (hu _).trans ((congrArg q (s.agree x)).trans (hv _).symm)
  lift {B} _ i j h := by
    obtain ⟨g, gl, gr⟩ := s.lift (i.comp (Ideal.Quotient.mk _))
      (j.comp (Ideal.Quotient.mk _)) (fun x => h (Ideal.Quotient.mk _ x))
    have hkg : RingHom.ker q ≤ RingHom.ker g := by
      rw [hk, span_singleton_le_iff_mem, RingHom.mem_ker, gl, RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self b), map_zero]
    let k := q.liftOfSurjective hs ⟨g, hkg⟩
    have hq : ∀ x, k (q x) = g x := DFunLike.congr_fun (q.liftOfSurjective_comp hs ⟨g, hkg⟩)
    refine ⟨k, ?_, ?_⟩
    · intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [hu, hq, gl, RingHom.comp_apply]
    · intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [hv, hq, gr, RingHom.comp_apply]
  unique g k i j := by
    have he : g.comp q = k.comp q := s.unique _ _
      (fun x => by rw [RingHom.comp_apply, RingHom.comp_apply, ← hu, i])
      (fun x => by rw [RingHom.comp_apply, RingHom.comp_apply, ← hv, j])
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := hs z
    exact DFunLike.congr_fun he x

end Pushouts

section Completion

open AdicCompletion

private theorem completion_complete (d : D) :
    IsAdicComplete (span {algebraMap D (AdicCompletion (span {d}) D) d})
      (AdicCompletion (span {d}) D) := by
  have h := (IsAdicComplete.map_algebraMap_iff (S := AdicCompletion (span {d}) D)
    (span {d}) (AdicCompletion (span {d}) D)).mpr
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton d))
  rwa [Ideal.map_span, Set.image_singleton] at h

/-- For any divisor of a power of the ideal generator, the composite from
the original ring onto the corresponding quotient of its completion is
surjective with the expected kernel. -/
private theorem completion_projection {d b : D} {n : ℕ} (h : b ∣ d ^ n) :
    let g := algebraMap D (AdicCompletion (span {d}) D)
    let q := (Ideal.Quotient.mk (span {g b})).comp g
    Function.Surjective q ∧ RingHom.ker q = span {b} := by
  intro g q
  let I := span {d}
  have hi : I ^ n ≤ span {b} := by
    rw [span_singleton_pow, span_singleton_le_span_singleton]
    exact h
  constructor
  · intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (evalₐ I n z)
    refine ⟨x, Ideal.Quotient.eq.mpr ?_⟩
    have he : evalₐ I n (g x - z) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hx
    have hm : g x - z ∈ (eval I D n).ker := by
      rw [LinearMap.mem_ker, ← factor_evalₐ_eq_eval I _ (by simp), he, _root_.map_zero]
    rw [← pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton d), smul_top_eq_map] at hm
    have hle : (I ^ n).map g ≤ span {g b} := by
      refine (Ideal.map_mono hi).trans ?_
      rw [Ideal.map_span, Set.image_singleton]
    exact hle hm
  · ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      mem_span_singleton, mem_span_singleton]
    refine ⟨fun hx => ?_, map_dvd g⟩
    have hxq := map_dvd (evalₐ I n) hx
    have hf := map_dvd (Ideal.Quotient.factor hi) hxq
    change Ideal.Quotient.mk (span {b}) b ∣ Ideal.Quotient.mk _ x at hf
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self b), zero_dvd_iff,
      Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at hf
    exact hf

end Completion

/-- The completed tensor square of the ring map `f`. -/
@[expose] def Overlap (p : ℕ) (f : A →+* T) : Type :=
  letI := f.toAlgebra
  AdicCompletion (span {(p : T ⊗[A] T)}) (T ⊗[A] T)

namespace Overlap

open Algebra.TensorProduct

variable (p : ℕ) (f : A →+* T)

instance instCommRing : CommRing (Overlap p f) :=
  inferInstanceAs (CommRing (letI := f.toAlgebra
    AdicCompletion (span {(p : T ⊗[A] T)}) (T ⊗[A] T)))

/-- The first inclusion followed by completion. -/
@[expose] def left : T →+* Overlap p f :=
  letI := f.toAlgebra
  (algebraMap (T ⊗[A] T) (AdicCompletion (span {(p : T ⊗[A] T)}) (T ⊗[A] T))).comp
    includeLeftRingHom

/-- The second inclusion followed by completion. -/
@[expose] def right : T →+* Overlap p f :=
  letI := f.toAlgebra
  (algebraMap (T ⊗[A] T) (AdicCompletion (span {(p : T ⊗[A] T)}) (T ⊗[A] T))).comp
    includeRight.toRingHom

/-- The two maps agree on the base. -/
theorem agree (a : A) : left p f (f a) = right p f (f a) := by
  let _ := f.toAlgebra
  exact congrArg (algebraMap (T ⊗[A] T)
    (AdicCompletion (span {(p : T ⊗[A] T)}) (T ⊗[A] T))) ((tensor_square A T).agree a)

/-- Completeness holds for every ring map. -/
theorem complete : IsAdicComplete (span {(p : Overlap p f)}) (Overlap p f) := by
  let _ := f.toAlgebra
  have hc := completion_complete (p : T ⊗[A] T)
  rw [map_natCast] at hc
  exact hc

section Reduction

private theorem reduced_square {a : A} {b : T} {c : Overlap p f}
    (hb : f a = b) (hl : left p f b = c) (hr : right p f b = c)
    {n : ℕ} (hd : b ∣ (p : T) ^ n) :
    Square (descend f hb) (descend (left p f) hl) (descend (right p f) hr) := by
  let _ := f.toAlgebra
  let i : T →+* T ⊗[A] T := includeLeftRingHom
  let g := algebraMap (T ⊗[A] T) (AdicCompletion (span {(p : T ⊗[A] T)}) (T ⊗[A] T))
  let q := (Ideal.Quotient.mk (span {c})).comp (show T ⊗[A] T →+* Overlap p f from g)
  have hdg : i b ∣ (p : T ⊗[A] T) ^ n := by
    simpa only [map_pow, map_natCast] using map_dvd i hd
  have hq : Function.Surjective q ∧ RingHom.ker q = span {i b} := by
    dsimp only [q]
    rw [← hl]
    exact completion_projection hdg
  exact (tensor_square A T).quotient hb hq.1 hq.2 (fun _ => rfl) (fun _ => rfl)

end Reduction

/-- The scalar map between the two rings reduced modulo `p ^ n`. -/
@[expose] def modPow (n : ℕ) :
    A ⧸ span {(p : A) ^ n} →+* T ⧸ span {(p : T) ^ n} :=
  Ideal.quotientMap _ f ((span_singleton_le_iff_mem _).mpr
    (show f ((p : A) ^ n) ∈ span {(p : T) ^ n} by
      rw [map_pow, map_natCast]
      exact mem_span_singleton_self _))

theorem modPow_mk (n : ℕ) (x : A) :
    modPow p f n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) := rfl

/-- Exact finite-level identification with both structure maps. This
holds even at level zero, without regularity or flatness assumptions. -/
theorem quotient_tensor (n : ℕ) :
    letI := (modPow p f n).toAlgebra
    ∃ e : Overlap p f ⧸ span {(p : Overlap p f) ^ n} ≃+*
        (T ⧸ span {(p : T) ^ n}) ⊗[A ⧸ span {(p : A) ^ n}] (T ⧸ span {(p : T) ^ n}),
      (∀ x, e (Ideal.Quotient.mk _ (left p f x)) =
        Ideal.Quotient.mk _ x ⊗ₜ[A ⧸ span {(p : A) ^ n}] 1) ∧
      ∀ x, e (Ideal.Quotient.mk _ (right p f x)) =
        1 ⊗ₜ[A ⧸ span {(p : A) ^ n}] Ideal.Quotient.mk _ x := by
  let _ := (modPow p f n).toAlgebra
  have s := reduced_square p f (a := (p : A) ^ n) (b := (p : T) ^ n)
    (c := (p : Overlap p f) ^ n) (by rw [map_pow, map_natCast])
    (by rw [map_pow, map_natCast]) (by rw [map_pow, map_natCast]) (dvd_refl _)
  obtain ⟨e, hl, hr⟩ := s.compare
    (tensor_square (A ⧸ span {(p : A) ^ n}) (T ⧸ span {(p : T) ^ n}))
  exact ⟨e, fun x => hl (Ideal.Quotient.mk _ x), fun x => hr (Ideal.Quotient.mk _ x)⟩

section Flatness

private theorem flat_descend_iff {a : A} {b : T} (hb : f a = b) :
    (descend f hb).FaithfullyFlat ↔ (reduction f a).FaithfullyFlat := by
  subst b
  rfl

private theorem flat_modPow (ht : (p : T) ∈ T⁰) (hf : (ModP.map p f).FaithfullyFlat)
    (n : ℕ) : (modPow p f (n + 1)).Flat := by
  apply RingHom.FaithfullyFlat.flat
  apply (flat_descend_iff f (a := (p : A) ^ (n + 1)) (b := (p : T) ^ (n + 1))
    (by rw [map_pow, map_natCast])).mpr
  apply faithfullyFlat_pow _ _ _ (Nat.succ_pos n)
  · rw [map_natCast, isRegular_iff_mem_nonZeroDivisors]
    exact ht
  · have he : ModP.map p f = descend f (map_natCast f p) :=
      Ideal.Quotient.ringHom_ext (RingHom.ext (fun a => ModP.map_mk p f a))
    rw [he] at hf
    exact (flat_descend_iff f (map_natCast f p)).mp hf

/-- The one-variable equational criterion transports an annihilator
bound through any flat algebra. -/
private theorem flat_annihilator [Algebra D E] [Module.Flat D E] (n : ℕ)
    (hd : ∀ x : D, (p : D) * x = 0 → (p : D) ^ n ∣ x)
    (y : E) (hy : (p : E) * y = 0) : (p : E) ^ n ∣ y := by
  have he : ∑ _i : Unit, (p : D) • y = 0 := by
    simpa only [Fintype.sum_unique, Algebra.smul_def, map_natCast] using hy
  obtain ⟨k, c, z, hz, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit => (p : D)) (x := fun _ => y) he
  dsimp only at hz
  rw [hz ()]
  apply Finset.dvd_sum
  intro j _
  have hdj := hd (c () j) (by simpa only [Fintype.sum_unique] using hc j)
  rw [Algebra.smul_def]
  apply dvd_mul_of_dvd_left
  simpa only [map_pow, map_natCast] using map_dvd (algebraMap D E) hdj

private theorem base_annihilator (ha : (p : A) ∈ A⁰) (n : ℕ)
    (x : A ⧸ span {(p : A) ^ (n + 1)}) (hx : (p : A ⧸ span {(p : A) ^ (n + 1)}) * x = 0) :
    (p : A ⧸ span {(p : A) ^ (n + 1)}) ^ n ∣ x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  let q := Ideal.Quotient.mk (span {(p : A) ^ (n + 1)})
  rw [← map_natCast q, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at hx
  obtain ⟨z, hz⟩ := hx
  have hd : (p : A) ^ n ∣ x := by
    refine ⟨z, (isRegular_iff_mem_nonZeroDivisors.mpr ha).left ?_⟩
    dsimp only
    rw [hz, ← mul_assoc, ← pow_succ']
  simpa only [map_pow, map_natCast] using map_dvd q hd

private theorem transfer_annihilator (n : ℕ) (e : D ≃+* E)
    (he : ∀ y : E, (p : E) * y = 0 → (p : E) ^ n ∣ y)
    (x : D) (hx : (p : D) * x = 0) : (p : D) ^ n ∣ x := by
  have hy : (p : E) * e x = 0 := by
    rw [← map_natCast e, ← map_mul, hx, map_zero]
  simpa only [map_pow, map_natCast, RingEquiv.symm_apply_apply] using
    map_dvd e.symm (he (e x) hy)

local notation "Q" n:max => Overlap p f ⧸ span {(p : Overlap p f) ^ n}

/-- At precision `n + 1`, the annihilator of `p` is generated by `p ^ n`. -/
theorem annihilator (ha : (p : A) ∈ A⁰) (ht : (p : T) ∈ T⁰)
    (hf : (ModP.map p f).FaithfullyFlat) (n : ℕ) (x : Q (n + 1)) :
    (p : Q (n + 1)) * x = 0 ↔ (p : Q (n + 1)) ^ n ∣ x := by
  constructor
  · let _ := (modPow p f (n + 1)).toAlgebra
    have : Module.Flat (A ⧸ span {(p : A) ^ (n + 1)}) (T ⧸ span {(p : T) ^ (n + 1)}) :=
      flat_modPow p f ht hf n
    obtain ⟨e, -, -⟩ := quotient_tensor p f (n + 1)
    exact transfer_annihilator p n e (flat_annihilator p n (base_annihilator p ha n)) x
  · rintro ⟨z, rfl⟩
    have hz : (p : Q (n + 1)) ^ (n + 1) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (span {(p : Overlap p f) ^ (n + 1)})),
        ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact mem_span_singleton_self _
    rw [← mul_assoc, ← pow_succ', hz, zero_mul]

private theorem regular_of_annihilator (hc : IsAdicComplete (span {(p : D)}) D)
    (hd : ∀ (n : ℕ) (x : D ⧸ span {(p : D) ^ (n + 1)}),
      (p : D ⧸ span {(p : D) ^ (n + 1)}) * x = 0 →
      (p : D ⧸ span {(p : D) ^ (n + 1)}) ^ n ∣ x) : (p : D) ∈ D⁰ := by
  rw [← isRegular_iff_mem_nonZeroDivisors, Commute.isRegular_iff (mul_comm _),
    isLeftRegular_iff_right_eq_zero_of_mul]
  intro x hx
  apply IsHausdorff.haus hc.toIsHausdorff x
  intro n
  let q := Ideal.Quotient.mk (span {(p : D) ^ (n + 1)})
  obtain ⟨z, hz⟩ := hd n (q x) (by rw [← map_natCast q, ← map_mul, hx, map_zero])
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_natCast q, ← map_pow, ← map_mul, Ideal.Quotient.eq, mem_span_singleton] at hz
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, span_singleton_pow,
    mem_span_singleton]
  exact (dvd_sub_left (dvd_mul_right ((p : D) ^ n) y)).mp
    ((pow_dvd_pow (p : D) (Nat.le_succ n)).trans hz)

/-- Regularity is obtained in the separated limit by lowering the
precision one step after cancellation. -/
theorem regular (ha : (p : A) ∈ A⁰) (ht : (p : T) ∈ T⁰)
    (hf : (ModP.map p f).FaithfullyFlat) : (p : Overlap p f) ∈ (Overlap p f)⁰ :=
  regular_of_annihilator p (complete p f) fun n x => (annihilator p f ha ht hf n x).mp

end Flatness

section Frobenius

variable {B U : Type} [CommRing B] [CommRing U]

/-- The map on pushouts is invertible if the map on each factor is
invertible and the map on the base is onto. The inverse is obtained by
lifting the two inverse maps. -/
private theorem square_bijective {f : A →+* T} {k : B →+* U}
    {l r : T →+* D} {i j : U →+* E} (s : Square f l r) (t : Square k i j)
    (a : A →+* B) (b : T →+* U) (c : D →+* E)
    (ha : Function.Surjective a) (hb : Function.Bijective b)
    (hf : ∀ x, b (f x) = k (a x))
    (hl : ∀ x, c (l x) = i (b x)) (hr : ∀ x, c (r x) = j (b x)) :
    Function.Bijective c := by
  let e := RingEquiv.ofBijective b hb
  let u := e.symm.toRingHom
  have hu (x) : u (b x) = x := e.symm_apply_apply x
  have h (y) : (l.comp u) (k y) = (r.comp u) (k y) := by
    obtain ⟨x, rfl⟩ := ha y
    rw [RingHom.comp_apply, RingHom.comp_apply, ← hf, hu, s.agree]
  obtain ⟨g, gi, gj⟩ := t.lift _ _ h
  have hgc : g.comp c = RingHom.id D := by
    apply s.unique
    · intro x
      rw [RingHom.comp_apply, hl, gi, RingHom.comp_apply, hu, RingHom.id_apply]
    · intro x
      rw [RingHom.comp_apply, hr, gj, RingHom.comp_apply, hu, RingHom.id_apply]
  have hcg : c.comp g = RingHom.id E := by
    apply t.unique
    · intro y
      obtain ⟨x, rfl⟩ := hb.2 y
      rw [RingHom.comp_apply, gi, RingHom.comp_apply, hu, hl, RingHom.id_apply]
    · intro y
      obtain ⟨x, rfl⟩ := hb.2 y
      rw [RingHom.comp_apply, gj, RingHom.comp_apply, hu, hr, RingHom.id_apply]
  exact ⟨Function.LeftInverse.injective (show Function.LeftInverse g c from
    DFunLike.congr_fun hgc), Function.RightInverse.surjective (show Function.RightInverse g c from
      DFunLike.congr_fun hcg)⟩

variable [hp : Fact p.Prime]

private theorem frobenius_natural {a : A} {b : T} (ha : a ^ p ∣ (p : A))
    (hb : b ^ p ∣ (p : T)) (he : f a = b) (hepow : f (a ^ p) = b ^ p)
    (x : A ⧸ span {a}) :
    frobeniusModPow p hb (descend f he x) =
      descend f hepow (frobeniusModPow p ha x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [frobeniusModPow_mk]
  change frobeniusModPow p hb (Ideal.Quotient.mk _ (f y)) = Ideal.Quotient.mk _ (f (y ^ p))
  rw [frobeniusModPow_mk, map_pow f]

private theorem complete_root {d : D} (hc : IsAdicComplete (span {(p : D)}) D)
    (hd : d ^ p = p) : IsAdicComplete (span {d}) D := by
  have : IsAdicComplete (span {d} ^ p) D := by
    rw [span_singleton_pow, hd]
    exact hc
  exact .of_pow hp.out.ne_zero

private theorem relative_bijective [IsIntegralPerfectoid p T] {b : T} (hb : b ^ p = p) :
    Function.Bijective (frobeniusModPow p hb.dvd) := by
  have := complete_root p (by infer_instance) hb
  exact IsIntegralPerfectoid.frobeniusModPow_bijective hb.dvd

variable [IsIntegralPerfectoid p A] [IsIntegralPerfectoid p T]

private theorem overlap_frobenius {a : A} (ha : a ^ p = p)
    {b : T} (hb : f a = b) {c : Overlap p f} (hl : left p f b = c)
    (hr : right p f b = c) (hc : c ^ p = p) :
    Function.Bijective (frobeniusModPow p hc.dvd) := by
  have hbpow : b ^ p = p := by rw [← hb, ← map_pow, ha, map_natCast]
  have hd : b ∣ (p : T) ^ 1 := by
    rw [pow_one, ← hbpow]
    exact dvd_pow_self _ hp.out.ne_zero
  have hb2 : f (a ^ p) = b ^ p := by rw [map_pow, hb]
  have hl2 : left p f (b ^ p) = c ^ p := by rw [map_pow, hl]
  have hr2 : right p f (b ^ p) = c ^ p := by rw [map_pow, hr]
  have s := reduced_square p f hb hl hr hd
  have t := reduced_square p f hb2 hl2 hr2 (n := 1) (by rw [pow_one, hbpow])
  exact square_bijective s t (frobeniusModPow p ha.dvd) (frobeniusModPow p hbpow.dvd)
    (frobeniusModPow p hc.dvd) (relative_bijective p ha).2 (relative_bijective p hbpow)
    (frobenius_natural p f ha.dvd hbpow.dvd hb hb2)
    (frobenius_natural p (left p f) hbpow.dvd hc.dvd hl hl2)
    (frobenius_natural p (right p f) hbpow.dvd hc.dvd hr hr2)

/-- The common image of a chosen root of `p` is a root in the overlap. -/
theorem root_pow {π : A} (hπ : π ^ p = p) : left p f (f π) ^ p = p := by
  rw [← map_pow, ← map_pow, hπ, map_natCast, map_natCast]

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The completed tensor square
of the André cover is integral perfectoid. The relative Frobenius is the
map on tensor squares induced by relative Frobenius on the factors. -/
theorem integralPerfectoid (ha : (p : A) ∈ A⁰) (ht : (p : T) ∈ T⁰)
    (hf : (ModP.map p f).FaithfullyFlat) {π : A} (hπ : π ^ p = p) :
    IsIntegralPerfectoid p (Overlap p f) := by
  have hc := root_pow p f hπ
  have := complete_root p (complete p f) hc
  have hd : left p f (f π) ∣ (p : Overlap p f) := hc ▸ dvd_pow_self _ hp.out.ne_zero
  have hr : left p f (f π) ∈ (Overlap p f)⁰ := by
    obtain ⟨z, hz⟩ := hd
    have hreg := isRegular_iff_mem_nonZeroDivisors.mpr (regular p f ha ht hf)
    rw [hz] at hreg
    exact isRegular_iff_mem_nonZeroDivisors.mp hreg.of_mul_left
  exact IsIntegralPerfectoid.of_bijective_frobeniusModPow hr
    (overlap_frobenius p f hπ rfl rfl (agree p f π).symm hc)

end Frobenius

end Overlap

end Masullo.Foundations.PrismaticSite.AOmega.Andre
