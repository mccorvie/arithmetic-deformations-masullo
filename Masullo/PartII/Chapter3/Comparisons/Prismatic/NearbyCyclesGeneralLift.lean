module

public import TauCeti.RingTheory.DeltaRing.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.DeltaRing.Free
import TauCeti.RingTheory.DeltaRing.Torsion
import Mathlib.LinearAlgebra.SModEq.Pow
import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# Lifting from perfect tests

Complete II.3.8.4.1, p. 211. To compute the fixed unit on perfect
affines one must lift the marking to every bounded prism, even if its
ring has p-torsion. We construct the lift one power of the joint ideal
at a time. For x = φ(y), use the two representatives of y and δ(y).
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open TauCeti DeltaRing

section Lifting

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    [DeltaRing p A] {I : Ideal B}

private theorem improve (hp : (p : B) ∈ I) {n : ℕ} (hn : n ≠ 0)
    {x y z w : B} (h : Ideal.Quotient.mk (I ^ n) x = Ideal.Quotient.mk _ y)
    (k : Ideal.Quotient.mk (I ^ n) z = Ideal.Quotient.mk _ w) :
    Ideal.Quotient.mk (I ^ (n+1)) (x ^ p + (p : B) * z) =
      Ideal.Quotient.mk _ (y ^ p + (p : B) * w) := by
  apply SModEq.idealQuotientMk.mp
  refine (SModEq.pow_add_one hp hn (SModEq.idealQuotientMk.mpr h)).add ?_
  rw [SModEq.sub_mem, ← mul_sub, pow_succ']
  exact Ideal.mul_mem_mul hp (Ideal.Quotient.eq.mp k)

private theorem lift_one_power (hp : (p : B) ∈ I) (ha : IsPerfect p A)
    {n : ℕ} (hn : n ≠ 0) (f : A →+* B ⧸ I ^ n) :
    ∃ g : A →+* B ⧸ I ^ (n + 1), (Ideal.Quotient.factorPow I n.le_succ).comp g = f := by
  choose b hb using fun x : A => Ideal.Quotient.mk_surjective (f x)
  let q := Ideal.Quotient.mk (I ^ (n+1))
  let v := fun x : A => q (b x ^ p + (p : B) * b (delta p x))
  have val (x : A) (y z : B) (hy : f x = Ideal.Quotient.mk _ y)
      (hz : f (delta p x) = Ideal.Quotient.mk _ z) :
      v x = q (y ^ p + (p : B) * z) :=
    improve hp hn ((hb x).trans hy) ((hb _).trans hz)
  let g : A →+* B ⧸ I ^ (n+1) :=
    { toFun := v
      map_zero' := by
        rw [val 0 0 0 (by simp) (by simp), zero_pow (Fact.out : p.Prime).ne_zero,
          mul_zero, add_zero, map_zero]
      map_one' := by
        rw [val 1 1 0 (by simp) (by simp), one_pow, mul_zero, add_zero, map_one]
      map_add' := fun x y => by
        rw [val (x+y) (b x + b y) (b (delta p x) + b (delta p y) + addCorrection p (b x) (b y))
          (by rw [map_add, map_add, hb, hb])
          (by simp only [delta_add, map_add, map_addCorrection, hb])]
        dsimp only [v]
        rw [← map_add, mul_add, natCast_mul_addCorrection]
        congr 1
        ring
      map_mul' := fun x y => by
        rw [val (x*y) (b x * b y) (b x ^ p * b (delta p y) + b y ^ p * b (delta p x) +
          (p : B) * b (delta p x) * b (delta p y))
          (by rw [map_mul, map_mul, hb, hb])
          (by simp only [delta_mul, map_add, map_mul, map_pow, map_natCast, hb])]
        dsimp only [v]
        rw [← map_mul, mul_pow]
        congr 1
        ring }
  refine ⟨g.comp ha.frobeniusEquiv.symm.toRingHom, RingHom.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ := ha.bijective.2 x
  rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, ha.frobeniusEquiv_symm_frobenius]
  change Ideal.Quotient.mk (I ^ n) (b x ^ p + (p : B) * b (delta p x)) = _
  rw [map_add, map_pow, map_mul, map_natCast, hb, hb, frobenius_apply,
    map_add, map_pow, map_mul, map_natCast]

omit [Fact p.Prime] [DeltaRing p A] in
private theorem assemble [IsAdicComplete I B]
    (w : ∀ n : ℕ, A →+* B ⧸ I ^ (n + 1))
    (hw : ∀ n : ℕ, (Ideal.Quotient.factorPow I (n+1).le_succ).comp (w (n+1)) = w n) :
    ∃ g : A →+* B, (Ideal.Quotient.mk (I ^ (0+1))).comp g = w 0 := by
  have ha : StrictMono (fun n : ℕ => n + 1) := fun _ _ h => Nat.succ_lt_succ h
  exact ⟨_, IsAdicComplete.StrictMono.mk_comp_liftRingHom I ha w (fun {m} => hw m) (n := 0)⟩

private theorem successive {C : ℕ → Type*} (v : C 0)
    (R : ∀ n, C (n+1) → C n → Prop) (h : ∀ n (x : C n), ∃ y, R n y x) :
    ∃ w : ∀ n, C n, w 0 = v ∧ ∀ n, R n (w (n+1)) (w n) := by
  let w := Nat.rec (motive := C) v (fun n x => (h n x).choose)
  exact ⟨w, rfl, fun n => (h n (w n)).choose_spec⟩

private theorem lift_complete [IsAdicComplete I B] (hp : (p : B) ∈ I) (ha : IsPerfect p A)
    (f : A →+* B ⧸ I) : ∃ g : A →+* B, (Ideal.Quotient.mk I).comp g = f := by
  suffices h : ∀ K : Ideal B, K = I ^ (0+1) → ∀ v : A →+* B ⧸ K,
      ∃ g : A →+* B, (Ideal.Quotient.mk K).comp g = v from h I (pow_one I).symm f
  rintro _ rfl v
  obtain ⟨w, hw₀, hw⟩ := successive (C := fun n => A →+* B ⧸ I ^ (n+1)) v
    (fun n g u => (Ideal.Quotient.factorPow I (n+1).le_succ).comp g = u)
    (fun n => lift_one_power hp ha n.succ_ne_zero)
  obtain ⟨g, hg⟩ := assemble w hw
  exact ⟨g, hg.trans hw₀⟩

/-- Maps out of a perfect δ-ring into a separated ring are determined
by reduction at any ideal of definition containing p. -/
theorem perfectHom_ext [IsHausdorff I B] (hp : (p : B) ∈ I) (ha : IsPerfect p A)
    {f g : A →+* B} (h : (Ideal.Quotient.mk I).comp f = (Ideal.Quotient.mk I).comp g) :
    f = g := by
  have eq (n : ℕ) (x : A) : Ideal.Quotient.mk (I ^ (n+1)) (f x) =
      Ideal.Quotient.mk _ (g x) := by
    induction n generalizing x with
    | zero =>
      rw [zero_add, pow_one]
      exact RingHom.congr_fun h x
    | succ n ih =>
      obtain ⟨y, rfl⟩ := ha.bijective.2 x
      simp only [frobenius_apply, map_add f, map_add g, map_mul f, map_mul g, map_pow f,
        map_pow g, map_natCast f, map_natCast g]
      exact improve hp n.succ_ne_zero (ih y) (ih (delta p y))
  refine RingHom.ext fun x => (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => ?_
  rw [smul_eq_mul, Ideal.mul_top]
  exact (SModEq.idealQuotientMk.mpr (eq n x)).mono (Ideal.pow_le_pow_right n.le_succ)

variable [DeltaRing p B]

/-- Rigidity forces the lift to preserve δ, even with p-torsion in B. -/
theorem perfectHom_delta [IsHausdorff I B] (hp : (p : B) ∈ I) (ha : IsPerfect p A)
    (f : A →+* B) : IsDeltaMap p f := by
  have hc : f.comp (frobenius p A) = (frobenius p B).comp f := by
    apply perfectHom_ext hp ha
    have hq := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply, frobenius_apply, map_add, map_mul, map_pow, map_natCast,
      show (p : B ⧸ I) = 0 by simpa only [map_natCast] using hq, zero_mul, add_zero]
  have comm (y : A) : f (frobenius p A y) = frobenius p B (f y) := RingHom.congr_fun hc y
  refine ⟨fun x => ?_⟩
  obtain ⟨y, rfl⟩ := ha.bijective.2 x
  rw [delta_frobenius, comm, comm, delta_frobenius, ← sub_eq_zero, ← map_sub]
  apply frobenius_eq_zero_of_natCast_mul_eq_zero
  have h := comm y
  rw [frobenius_apply, frobenius_apply, map_add, map_pow, map_mul, map_natCast] at h
  rw [mul_sub, add_left_cancel h, sub_self]

omit [DeltaRing p B] in
/-- Paper: Complete II.3.8.4.1, p. 211. A marking from a perfect
δ-ring lifts uniquely through the prism ideal, using joint completeness
upstairs and p-adic separation downstairs. -/
theorem perfectResidue_lift (ha : IsPerfect p A)
    [IsAdicComplete (Ideal.span {(p : B)} ⊔ I) B]
    [IsHausdorff (Ideal.span {(p : B ⧸ I)}) (B ⧸ I)] (f : A →+* B ⧸ I) :
    ∃! g : A →+* B, (Ideal.Quotient.mk I).comp g = f := by
  let J := Ideal.span {(p : B)} ⊔ I
  have hp : (p : B) ∈ J :=
    (le_sup_left : Ideal.span {(p : B)} ≤ J) (Ideal.mem_span_singleton_self _)
  let q := Ideal.Quotient.factor (show I ≤ J from le_sup_right)
  obtain ⟨g, hg⟩ := lift_complete hp ha (q.comp f)
  refine ⟨g, perfectHom_ext (Ideal.mem_span_singleton_self (p : B ⧸ I)) ha ?_,
    fun k hk => perfectHom_ext hp ha ?_⟩
  · let m := (Ideal.Quotient.mk (Ideal.span {(p : B ⧸ I)})).comp (Ideal.Quotient.mk I)
    have hJ : J ≤ RingHom.ker m := by
      refine sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) ?_
      · change m (p : B) = 0
        rw [RingHom.comp_apply, map_natCast]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      · intro x hx
        rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    refine RingHom.ext fun x => ?_
    have h := congrArg (Ideal.Quotient.lift J m hJ) (RingHom.congr_fun hg x)
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (f x)
    rw [RingHom.comp_apply q, ← hy] at h
    rw [RingHom.comp_apply _ f, ← hy]
    exact h
  · rw [hg, ← hk]
    rfl

end Lifting

end Masullo.Foundations.PrismaticSite.NearbyAssembly
