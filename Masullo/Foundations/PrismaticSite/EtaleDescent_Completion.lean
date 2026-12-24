module

public import Masullo.Foundations.PrismaticSite.EtaleDescent_Products
public import Mathlib.RingTheory.RingHom.Etale
import Masullo.Foundations.PrismaticSite.EtaleDescent_Completion_Imports

/-!
# Completing an étale algebra over a bounded prism

For BS Construction 4.4 we only need a lift of the special fibre. We extend δ
by lifting length-two Witt sections at finite levels, then use the bound on
p-power torsion modulo the invertible ideal to show that the completed prism
is bounded. To check complete flatness we first reduce by the invertible ideal.
On this quotient the completion map has uniquely p-divisible kernel and
cokernel, both of which have zero Tor with any module killed by p.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EtaleDescent

open TauCeti TauCeti.DeltaRing
open CategoryTheory CategoryTheory.Limits MonoidalCategory RingTheory.TorIndependence
open scoped TensorProduct

universe u

variable {p : ℕ} [Fact p.Prime] {A R : Type u} [CommRing A] [CommRing R]

section Witt

open TruncatedWittVector

/-- A product of k+1 vectors with zero first coordinate has second coordinate
divisible by p^k. This works with p-torsion in the coefficient ring. -/
private theorem witt_ker_pow (k : ℕ) {x : TruncatedWittVector p 2 R}
    (hx : x ∈ RingHom.ker constantCoeff ^ (k+1)) :
    x.coeff 0 = 0 ∧ (p : R)^k ∣ x.coeff 1 := by
  induction k generalizing x with
  | zero =>
    rw [zero_add, pow_one, RingHom.mem_ker, constantCoeff_apply] at hx
    exact ⟨hx, by rw [pow_zero]; exact one_dvd _⟩
  | succ k ih =>
    rw [pow_succ] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨ha0, ha1⟩ := ih ha
      have hb0 : b.coeff 0 = 0 := by simpa only [RingHom.mem_ker, constantCoeff_apply] using hb
      rw [mul_coeff_zero, mul_coeff_one, ha0, hb0, zero_pow (Fact.out : Nat.Prime p).ne_zero,
        zero_mul, zero_mul, zero_mul, add_zero, zero_add]
      exact ⟨rfl, by rw [pow_succ']; exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ ha1) _⟩
    | add a b _ _ ia ib =>
      rw [add_coeff_zero, add_coeff_one, ia.1, ib.1, addCorrection_zero_left, add_zero, add_zero]
      exact ⟨rfl, dvd_add ia.2 ib.2⟩

private theorem witt_nil {k : ℕ} (hp : (p : R)^k = 0) :
    RingHom.ker (constantCoeff (p := p) (A := R) (n := 2)) ^ (k+1) = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨h, he⟩ := witt_ker_pow k hx
  rw [hp, zero_dvd_iff] at he
  change x = 0
  ext i
  fin_cases i
  · simpa using h
  · simpa using he

variable [DeltaRing p A] [Algebra A R] [Algebra.FormallyEtale A R]

private theorem witt_lift (I : Ideal R) (hp : (p : R) ∈ I) (k : ℕ) :
    ∃ s : R →+* TruncatedWittVector p 2 (R ⧸ I^k),
      (∀ r, (s r).coeff 0 = Ideal.Quotient.mk _ r) ∧
      (∀ a, (s (algebraMap A R a)).coeff 1 = Ideal.Quotient.mk _ (algebraMap A R (delta p a))) := by
  let t := Ideal.Quotient.mkₐ A (I^k)
  let r := (t.toRingHom.comp (algebraMap A R))
  let alg := ((TruncatedWittVector.map 2 r).comp (wittSection p A)).toAlgebra
  let g : TruncatedWittVector p 2 (R ⧸ I^k) →ₐ[A] (R ⧸ I^k) :=
    { __ := constantCoeff
      commutes' := fun a => by
        change constantCoeff ((TruncatedWittVector.map 2 r) (wittSection p A a)) = _
        rw [constantCoeff_apply, map_coeff, wittSection_coeff_zero]
        exact t.commutes a }
  have h : (p : R ⧸ I^k)^k = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (I^k)), ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hp k)
  have hn : IsNilpotent (RingHom.ker g.toRingHom) := ⟨k+1, witt_nil h⟩
  have hs : Function.Surjective g := constantCoeff_surjective
  let s := Algebra.FormallySmooth.liftOfSurjective t g hs hn
  refine ⟨s.toRingHom, fun x => ?_, fun a => ?_⟩
  · rw [← constantCoeff_apply]
    exact Algebra.FormallySmooth.liftOfSurjective_apply t g hs hn x
  change (s _).coeff 1 = _
  rw [s.commutes]
  change ((TruncatedWittVector.map 2 r) (wittSection p A a)).coeff 1 = _
  rw [map_coeff, wittSection_coeff_one]
  rfl

private theorem witt_unique {T : Type u} [CommRing T] {k : ℕ} (hp : (p : T)^k = 0)
    (s t : R →+* TruncatedWittVector p 2 T)
    (h0 : ∀ r, (s r).coeff 0 = (t r).coeff 0)
    (h1 : ∀ a, (s (algebraMap A R a)).coeff 1 = (t (algebraMap A R a)).coeff 1) : s = t := by
  let alg := (s.comp (algebraMap A R)).toAlgebra
  let u : R →ₐ[A] TruncatedWittVector p 2 T := { __ := s, commutes' := fun _ => rfl }
  let v : R →ₐ[A] TruncatedWittVector p 2 T :=
    { __ := t
      commutes' := fun a => by
        change t (algebraMap A R a) = s (algebraMap A R a)
        ext i
        fin_cases i
        · exact (h0 _).symm
        · exact (h1 _).symm }
  have eq := Algebra.FormallyUnramified.ext' constantCoeff ⟨k+1, witt_nil hp⟩ u v
    (fun x => by rw [constantCoeff_apply, constantCoeff_apply]; exact h0 x)
  exact congrArg AlgHom.toRingHom eq

/-- The image of I^k lies in the kernel of the zeroth coordinate, so the lift
factors through the quotient at precision k(k+1). -/
private theorem witt_extend (I : Ideal R) {k : ℕ} (hp : (p : R) ∈ I)
    (s : R →+* TruncatedWittVector p 2 (R ⧸ I^k))
    (h0 : ∀ r, (s r).coeff 0 = Ideal.Quotient.mk _ r) :
    ∃ t : AdicCompletion I R →+* TruncatedWittVector p 2 (R ⧸ I^k),
      ∀ x r, AdicCompletion.evalₐ I (k*(k+1)) x = Ideal.Quotient.mk _ r → t x = s r := by
  have h : (p : R ⧸ I^k)^k = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (I^k)), ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hp k)
  have le : (I^k).map s ≤ RingHom.ker constantCoeff := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, constantCoeff_apply, h0, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  have hl : I^(k*(k+1)) ≤ RingHom.ker s := by
    rw [pow_mul, ← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
    exact le_bot_iff.mp ((pow_le_pow_left' le _).trans (witt_nil h).le)
  let t := (Ideal.Quotient.lift _ s (fun x hx => show s x = 0 from hl hx)).comp
    (AdicCompletion.evalₐ I (k*(k+1))).toRingHom
  refine ⟨t, fun x r hr => ?_⟩
  unfold t
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr,
    Ideal.Quotient.lift_mk]

open AdicCompletion

private theorem exists_eval (I : Ideal R) (x : ∀ n : ℕ, R ⧸ I^n)
    (h : ∀ {m n} (hle : m ≤ n), Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (x n) = x m) :
    ∃ y : AdicCompletion I R, ∀ n, evalₐ I n y = x n := by
  choose r hr using fun n => Ideal.Quotient.mk_surjective (x n)
  have hc : IsAdicCauchy I R r := by
    intro m n hmn
    rw [show (I^m • ⊤ : Ideal R) = I^m by simp]
    change Ideal.Quotient.mk (I^m) (r m) = Ideal.Quotient.mk (I^m) (r n)
    rw [hr, ← h hmn, ← hr n]
    rfl
  refine ⟨AdicCompletion.mk I R ⟨r, hc⟩, fun n => ?_⟩
  exact (evalₐ_mk I n ⟨r, hc⟩).trans (hr n)

private theorem lift_coeff (I : Ideal R) (hp : (p : R) ∈ I) :
    ∃ d : AdicCompletion I R → AdicCompletion I R,
      (∀ x y, d (x + y) = d x + d y + addCorrection p x y) ∧
      (∀ x y, d (x * y) = x^p * d y + y^p * d x + p * d x * d y) ∧
      ∀ a, d (algebraMap R (AdicCompletion I R) (algebraMap A R a)) =
        algebraMap R (AdicCompletion I R) (algebraMap A R (delta p a)) := by
  choose s h0 h1 using witt_lift (A := A) I hp
  choose t ht using fun k => witt_extend I hp (s k) (h0 k)
  have first (k) (x : AdicCompletion I R) : (t k x).coeff 0 = evalₐ I k x := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I (k*(k+1)) x)
    rw [ht k x a ha.symm, h0]
    exact (evalₐ_eq_mk_of_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)) ha.symm).symm
  have compat (x : AdicCompletion I R) {m n} (h : m ≤ n) :
      Ideal.Quotient.factor (Ideal.pow_le_pow_right h) ((t n x).coeff 1) = (t m x).coeff 1 := by
    let q := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) h)
    have e : ((TruncatedWittVector.map 2 q).comp (s n)) = s m := by
      apply witt_unique (A := A) (k := m)
      · rw [← map_natCast (Ideal.Quotient.mk (I^m)), ← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hp m)
      · intro r
        rw [RingHom.comp_apply, map_coeff, h0, h0]
        rfl
      · intro a
        rw [RingHom.comp_apply, map_coeff, h1, h1]
        rfl
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I (n*(n+1)) x)
    rw [ht n x a ha.symm, ht m x a (evalₐ_eq_mk_of_le (Nat.mul_le_mul h (Nat.succ_le_succ h))
      ha.symm), ← e, RingHom.comp_apply, map_coeff]
  choose d hd using fun x => exists_eval I (fun k => (t k x).coeff 1) (compat x)
  refine ⟨d, fun x y => ?_, fun x y => ?_, fun a => ?_⟩
  · apply ext_evalₐ
    intro n
    rw [hd, map_add, add_coeff_one, first, first, map_add, map_add, hd, hd, map_addCorrection]
  · apply ext_evalₐ
    intro n
    simp only [hd, map_add, map_mul, map_natCast, map_pow, mul_coeff_one, first]
  · apply ext_evalₐ
    intro n
    rw [hd, ht n _ (algebraMap A R a) ((evalₐ I _).commutes _), h1]
    exact ((evalₐ I _).commutes _).symm

/-- Reconstruction: BS Lemma 2.18, pp. 17–18. The completion of a formally
étale algebra along an ideal containing p admits a δ-structure over the base.
Each finite-level Witt section is lifted along a nilpotent kernel. -/
private theorem completion_delta (I : Ideal R) (hp : (p : R) ∈ I) :
    ∃ _ : DeltaRing p (AdicCompletion I R),
      IsDeltaMap p ((algebraMap R (AdicCompletion I R)).comp (algebraMap A R)) := by
  obtain ⟨d, ha, hm, h⟩ := lift_coeff (A := A) I hp
  have hz := h 0
  have ho := h 1
  rw [_root_.map_zero, _root_.map_zero, delta_zero, _root_.map_zero, _root_.map_zero] at hz
  rw [map_one, map_one, delta_one, _root_.map_zero, _root_.map_zero] at ho
  let D : DeltaRing p (AdicCompletion I R) := ⟨d, hz, ho, ha, hm⟩
  exact ⟨D, ⟨fun a => (h a).symm⟩⟩

end Witt

section Bounds

private def BoundedAt (p : ℕ) (I : Ideal R) (b : ℕ) : Prop :=
  ∀ (x : R) (m : ℕ), (p : R)^m * x ∈ I → (p : R)^b * x ∈ I

variable {I K : Ideal R} {b : ℕ}

private theorem cancel (I K : Ideal R) [Module.Invertible R I]
    {x : R} (h : ∀ a ∈ I, x * a ∈ K * I) : x ∈ K := by
  let e := Module.Invertible.linearEquiv R I
  obtain ⟨S, hS⟩ := (e.symm 1).exists_finset
  have he : ∑ i ∈ S, i.1 i.2 = 1 := by
    simpa [e, Module.Invertible.linearEquiv] using ((LinearEquiv.symm_apply_eq _).mp hS).symm
  rw [← mul_one x, ← he, Finset.mul_sum]
  apply Ideal.sum_mem
  rintro ⟨f, a⟩ _
  change x * f a ∈ K
  have ha : x • a ∈ K • (⊤ : Submodule R I) := by
    rw [Submodule.mem_smul_top_iff]
    exact h a a.property
  rw [← smul_eq_mul, ← map_smul]
  have : f (x • a) ∈ Submodule.map f (K • ⊤ : Submodule R I) := Submodule.mem_map_of_mem ha
  rw [Submodule.map_smul''] at this
  exact (show K * Submodule.map f ⊤ ≤ K from Ideal.mul_le_left) this

private theorem pow_split (K I : Ideal R) (e : K = I ⊔ Ideal.span {(p : R)}) (n : ℕ) :
    K^(n+1) ≤ K^n * I ⊔ Ideal.span {(p : R)^(n+1)} := by
  induction n with
  | zero => rw [pow_zero, one_mul, zero_add, pow_one, pow_one, e]
  | succ n ih =>
    have hp : Ideal.span {(p : R)} ≤ K := e ▸ le_sup_right
    rw [pow_succ, show K^(n+1) * K = K^(n+1) * (I ⊔ Ideal.span {(p : R)}) from
      congrArg (K^(n+1) * ·) e, Ideal.mul_sup]
    apply sup_le le_sup_left
    refine (Ideal.mul_mono_left (K := Ideal.span {(p : R)}) ih).trans ?_
    rw [Ideal.sup_mul, mul_right_comm, Ideal.span_singleton_mul_span_singleton, ← pow_succ]
    exact sup_le_sup (Ideal.mul_mono_left (by rw [pow_succ]; exact Ideal.mul_mono_right hp)) le_rfl

/-- If p^b kills all p-power torsion modulo I, then the filtration on I induced
by K agrees with its own K-adic filtration up to a shift by b+1. -/
private theorem strict_bound (e : K = I ⊔ Ideal.span {(p : R)}) (hb : BoundedAt p I b)
    (n : ℕ) {x : R} (hx : x ∈ I) (hk : x ∈ K^(n+b+1)) : x ∈ K^n * I := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (pow_split K I e (n+b) hk)
  have hz' : z ∈ I := by
    simpa only [add_sub_cancel_left] using I.sub_mem hx (Ideal.mul_le_right hy)
  apply Ideal.add_mem _ ((Ideal.mul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_right n b))) hy)
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
  have hp : (p : R) ∈ K := by rw [e]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  rw [Nat.add_assoc, pow_add, mul_assoc]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hp n) (by
    rw [pow_succ', mul_assoc]
    exact Ideal.mul_mem_left _ _ (hb w _ hz'))

private theorem eval_mem (K I : Ideal R) {x : AdicCompletion K R}
    (h : x ∈ I.map (algebraMap R (AdicCompletion K R))) (n : ℕ) {a : R}
    (ha : AdicCompletion.evalₐ K n x = Ideal.Quotient.mk _ a) : a ∈ I ⊔ K^n := by
  have hm := Ideal.mem_map_of_mem (AdicCompletion.evalₐ K n).toRingHom h
  have eq : (AdicCompletion.evalₐ K n).toRingHom.comp (algebraMap R (AdicCompletion K R)) =
      Ideal.Quotient.mk (K^n) := RingHom.ext (AdicCompletion.evalₐ_of K n)
  rw [Ideal.map_map, eq, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ha] at hm
  exact (show (I.map (Ideal.Quotient.mk (K^n))).comap (Ideal.Quotient.mk (K^n)) = I ⊔ K^n by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]; exact congrArg (I ⊔ ·) Ideal.mk_ker) ▸
    (show a ∈ (I.map (Ideal.Quotient.mk (K^n))).comap (Ideal.Quotient.mk (K^n)) from hm)

private theorem regular_completion [Module.Invertible R I] (e : K = I ⊔ Ideal.span {(p : R)})
    (hb : BoundedAt p I b) :
    Module.Invertible (AdicCompletion K R) (I.map (algebraMap R (AdicCompletion K R))) := by
  apply (Ideal.invertible_map_iff _).mpr
  intro x hx
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ K (n+b+1) x)
  rw [_root_.map_zero, AdicCompletion.evalₐ_eq_mk_of_le (by omega : n ≤ n+b+1) hr.symm,
    Ideal.Quotient.eq_zero_iff_mem]
  apply cancel I _
  intro a ha
  apply strict_bound e hb n (I.mul_mem_left r ha)
  have h := congrArg (AdicCompletion.evalₐ K (n+b+1)) (hx a ha)
  rw [map_mul, AlgHom.commutes, ← hr, _root_.map_zero] at h
  rw [mul_comm, ← Ideal.Quotient.eq_zero_iff_mem, map_mul]
  exact h

/-- Lift successive approximations in I. The filtration estimate turns them
into a Cauchy sequence inside the extended ideal, which is finite. -/
private theorem closed_completion [Module.Invertible R I] (e : K = I ⊔ Ideal.span {(p : R)})
    (hb : BoundedAt p I b) {x : AdicCompletion K R}
    (h : ∀ n, ∃ r ∈ I, AdicCompletion.evalₐ K n x = Ideal.Quotient.mk _ r) :
    x ∈ I.map (algebraMap R (AdicCompletion K R)) := by
  let D := AdicCompletion K R
  let f := algebraMap R D
  let J := I.map f
  let L := K.map f
  have : Module.Invertible D J := regular_completion e hb
  have fg : K.FG := e.symm ▸ (Module.Finite.iff_fg.mp (inferInstance : Module.Finite R I)).sup
    (Submodule.fg_span_singleton (p : R))
  have : IsAdicComplete L D :=
    (IsAdicComplete.map_algebraMap_iff K D).mpr (AdicCompletion.isAdicComplete fg)
  choose a ha he using h
  let u (n : ℕ) : J := ⟨f (a (n+b+1)), Ideal.mem_map_of_mem f (ha _)⟩
  have hu {m n : ℕ} (hle : m ≤ n) : u m - u n ∈ L^m • (⊤ : Submodule D J) := by
    rw [Submodule.mem_smul_top_iff]
    have hd : a (m+b+1) - a (n+b+1) ∈ K^(m+b+1) := by
      rw [← Ideal.Quotient.eq, ← he]
      exact AdicCompletion.evalₐ_eq_mk_of_le (by omega) (he _)
    have hm := Ideal.mem_map_of_mem f (strict_bound e hb m (I.sub_mem (ha _) (ha _)) hd)
    rw [Ideal.map_mul, Ideal.map_pow, map_sub] at hm
    exact hm
  obtain ⟨l, hl⟩ := (IsPrecomplete.of_finite L J).prec (f := u)
    fun hle => SModEq.sub_mem.mpr (hu hle)
  suffices x = l.val by rw [this]; exact l.property
  apply AdicCompletion.ext_evalₐ
  intro n
  have hd : (u n).val - l.val ∈ L^n * J :=
    (Submodule.mem_smul_top_iff _ _ _).mp (SModEq.sub_mem.mp (hl n))
  have hz : L^n ≤ RingHom.ker (AdicCompletion.evalₐ K n).toRingHom := by
    unfold L
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro z hz
    change AdicCompletion.evalₐ K n (AdicCompletion.of K R z) = 0
    rw [AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem]
    exact hz
  have heq := RingHom.mem_ker.mp (hz (Ideal.mul_le_left hd))
  rw [map_sub, sub_eq_zero] at heq
  exact (AdicCompletion.evalₐ_eq_mk_of_le (by omega : n ≤ n+b+1) (he _)).trans
    ((AdicCompletion.evalₐ_of K n (a _)).symm.trans heq)

private theorem bounded_completion [Module.Invertible R I] (e : K = I ⊔ Ideal.span {(p : R)})
    (hb : BoundedAt p I b) :
    BoundedAt p (I.map (algebraMap R (AdicCompletion K R))) b := by
  intro x m hx
  apply closed_completion e hb
  intro n
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ K (n+m) x)
  have hm : (p : R)^m * r ∈ I ⊔ K^(n+m) := by
    apply eval_mem K I hx
    rw [map_mul, map_pow, map_natCast, ← hr, map_mul, map_pow, map_natCast]
  have le : K^(n+m) ≤ I ⊔ Ideal.span {(p : R)^(n+m)} := by
    cases n+m with
    | zero => simp
    | succ k => exact (pow_split K I e k).trans (sup_le_sup_right Ideal.mul_le_right _)
  obtain ⟨y, hy, z, hz, eq⟩ := Submodule.mem_sup.mp ((sup_le le_sup_left le) hm)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hz
  have hy' : (p : R)^m * (r - p^n*t) ∈ I := by
    rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_comm m, ← eq, add_sub_cancel_right]
    exact hy
  refine ⟨_, hb _ m hy', ?_⟩
  rw [map_mul, map_pow, map_natCast, AdicCompletion.evalₐ_eq_mk_of_le
    (Nat.le_add_right n m) hr.symm, map_mul, map_pow, map_natCast, map_sub]
  have hp : (p : R) ∈ K := by rw [e]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp n)), sub_zero]

end Bounds

section FlatBounds

variable {b : ℕ}

private theorem bounded_iff (I : Ideal R) : BoundedAt p I b ↔
    ∀ x : R ⧸ I, (∃ m : ℕ, (p : R ⧸ I)^m * x = 0) → (p : R ⧸ I)^b * x = 0 := by
  have eq (x : R) (m : ℕ) : (p : R)^m*x ∈ I ↔
      (p : R ⧸ I)^m * Ideal.Quotient.mk I x = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_natCast]
  constructor
  · rintro h y ⟨k, hk⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (eq x b).mp (h _ k ((eq x k).mpr hk))
  · exact fun h x m hx => (eq x b).mpr (h _ ⟨m, (eq x m).mp hx⟩)

private theorem flat_torsion [Algebra A R] [Module.Flat A R]
    (h : ∀ x : A, (∃ m : ℕ, (p : A)^m * x = 0) → (p : A)^b * x = 0) :
    ∀ x : R, (∃ m : ℕ, (p : R)^m * x = 0) → (p : R)^b * x = 0 := by
  let k (m : ℕ) : Ideal A := (LinearMap.mul A A ((p : A)^m)).ker
  have eq (m : ℕ) (x : R) : x ∈ (k m).map (algebraMap A R) ↔ (p : R)^m * x = 0 := by
    unfold k
    rw [LinearMap.mem_map_ker_iff_of_flat, LinearMap.baseChange_tmul,
      ← (Algebra.TensorProduct.rid A R R).injective.eq_iff, Algebra.TensorProduct.rid_tmul,
      map_zero, LinearMap.mul_apply', mul_one, Algebra.smul_def, map_pow, map_natCast]
  rintro x ⟨m, hm⟩
  have le : k m ≤ k b := fun z hz => h z ⟨m, hz⟩
  exact (eq b x).mp (Ideal.map_mono le ((eq m x).mpr hm))

private theorem flat_bounds [Algebra A R] [Module.Flat A R] (I : Ideal A)
    [Module.Invertible A I] (h : BoundedAt p I b) :
    Module.Invertible R (I.map (algebraMap A R)) ∧ BoundedAt p (I.map (algebraMap A R)) b := by
  constructor
  · exact Module.Invertible.congr (LinearEquiv.ofBijective _
      (Ideal.liftBaseChange_idealMap_bijective R I))
  · have : Module.Flat (A ⧸ I) (R ⧸ I.map (algebraMap A R)) := Module.Flat.of_linearEquiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor R I).toLinearEquiv
    exact (bounded_iff _).mpr (flat_torsion ((bounded_iff I).mp h))

end FlatBounds

section Tor

private def quotientSequence {M : Type u} [AddCommGroup M] [Module R M] (I : Submodule R M) :
    ShortComplex (ModuleCat.{u} R) :=
  ModuleCat.shortComplexOfCompEqZero I.subtype I.mkQ (by
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).mpr x.property)

private theorem quotient_exact {M : Type u} [AddCommGroup M] [Module R M] (I : Submodule R M) :
    (quotientSequence I).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => (LinearMap.exact_subtype_mkQ I x).mp hx
  mono_f := (ModuleCat.mono_iff_injective _).mpr I.subtype_injective
  epi_g := (ModuleCat.epi_iff_surjective _).mpr I.mkQ_surjective

/-- By symmetry of Tor, multiplication by p acts both by zero and invertibly. -/
private theorem tor_inverted {p : ℕ} (N M : ModuleCat.{u} R)
    (hN : ∀ x : N, p • x = 0) (hM : Function.Bijective (fun x : M => p • x)) (k : ℕ) :
    IsZero (((Tor (ModuleCat R) k).obj N).obj M) := by
  have hi : IsIso (p • 𝟙 M) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (p • 𝟙 M).hom
    rw [ModuleCat.hom_nsmul]
    exact hM
  have hz : p • 𝟙 N = 0 := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_nsmul]
    exact LinearMap.ext hN
  let F := ((tensoringLeft (ModuleCat R)).obj N).leftDerived k
  let G := ((tensoringLeft (ModuleCat R)).obj M).leftDerived k
  have hF : IsIso (p • 𝟙 (F.obj M)) := by rw [← F.map_id, ← F.map_nsmul]; infer_instance
  have hG : p • 𝟙 (G.obj N) = 0 := by rw [← G.map_id, ← G.map_nsmul, hz, G.map_zero]
  obtain ⟨e⟩ := tor_symm_canonically_iso R k
  let i : F.obj M ≅ G.obj N := (e.app N).app M
  have he : 𝟙 (F.obj M) = 0 := by
    apply (cancel_mono (p • 𝟙 (F.obj M))).mp
    rw [Category.id_comp, zero_comp]
    apply (cancel_mono i.hom).mp
    rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp]
    simpa only [Preadditive.comp_nsmul, Category.comp_id, comp_zero] using
      congrArg (i.hom ≫ ·) hG
  exact (IsZero.iff_id_eq_zero _).mpr he

private theorem tor_of_kernel_cokernel {p : ℕ} (N : ModuleCat.{u} R)
    (hN : ∀ x : N, p • x = 0)
    {S : Type u} [AddCommGroup S] [Module R S] (f : R →ₗ[R] S)
    (hk : Function.Bijective (fun x : LinearMap.ker f => p • x))
    (hc : Function.Bijective (fun x : S ⧸ LinearMap.range f => p • x)) (k : ℕ) :
    IsZero (((Tor (ModuleCat R) (k+1)).obj N).obj (ModuleCat.of R S)) := by
  let F := (tensoringLeft (ModuleCat R)).obj N
  let U : ShortComplex (ModuleCat.{u} R) :=
    ModuleCat.shortComplexOfCompEqZero f.ker.subtype f.rangeRestrict (by
      ext x
      exact x.property)
  have hU : U.ShortExact := by
    have : Mono U.f := (ModuleCat.mono_iff_injective _).mpr f.ker.subtype_injective
    have : Epi U.g := (ModuleCat.epi_iff_surjective _).mpr (by
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩)
    refine ⟨?_⟩
    rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => ⟨⟨x, congrArg Subtype.val (show f.rangeRestrict x = 0 from hx)⟩, rfl⟩
  have h₁ : IsZero ((F.leftDerived k).obj U.X₁) := tor_inverted N _ hN hk k
  have h₂ : IsZero ((F.leftDerived (k+1)).obj U.X₂) :=
    isZero_Tor_succ_of_projective _ N (ModuleCat.of R R) k
  have h₃ : IsZero ((F.leftDerived (k+1)).obj U.X₃) :=
    (F.leftDerived_exact_δ₁ hU k).isZero_X₂ (h₂.eq_of_src _ _) (h₁.eq_of_tgt _ _)
  have h₄ := tor_inverted N (ModuleCat.of R (S ⧸ f.range)) hN hc (k+1)
  exact (F.leftDerived_exact (quotient_exact f.range) (k+1)).isZero_X₂
    (h₃.eq_of_src _ _) (h₄.eq_of_tgt _ _)

end Tor

section InvertibleTor

variable {S : Type u} [CommRing S] [Algebra R S] (I : Ideal R) [Module.Invertible R I]
  [Module.Invertible S (I.map (algebraMap R S))]

private theorem injective_tensored :
    Function.Injective (I.subtype.lTensor S) := by
  let e := TensorProduct.AlgebraTensorModule.rid R S S
  let f := (Algebra.idealMap S I).liftBaseChange S
  have eq (t : S ⊗[R] I) : (f t).val = e (I.subtype.lTensor S t) := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, ← hx, ← hy]; rfl
    | tmul s i =>
      rw [LinearMap.lTensor_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def,
        mul_comm]
      rfl
  have hf : Function.Injective f := Ideal.liftBaseChange_idealMap_injective_of_invertible S
    ((Ideal.invertible_map_iff S).mp inferInstance)
  intro x y h
  apply hf
  exact Subtype.ext (by rw [eq, eq, h])

private theorem tor_invertible : TorIndependent R S (R ⧸ I) := by
  let N := ModuleCat.of R S
  let F := (tensoringLeft (ModuleCat R)).obj N
  let U := quotientSequence I
  have hU : U.ShortExact := quotient_exact I
  have : PreservesFiniteColimits F := by
    have : PreservesColimitsOfSize.{0, 0} (tensorLeft N) :=
      (ihom.adjunction N).leftAdjoint_preservesColimits
    exact PreservesColimitsOfSize.preservesFiniteColimits (tensorLeft N)
  rw [torIndependent_iff_isZero_tor]
  rintro (_ | k) hk
  · exact (lt_irrefl _ hk).elim
  have h₂ : IsZero ((F.leftDerived (k+1)).obj U.X₂) :=
    isZero_Tor_succ_of_projective _ N (ModuleCat.of R R) k
  refine (F.leftDerived_exact_δ₁ hU k).isZero_X₂ (h₂.eq_of_src _ _) ?_
  cases k with
  | succ k =>
    have h₁ : IsZero ((F.leftDerived (k+1)).obj U.X₁) :=
      isZero_Tor_succ_of_projective _ N (ModuleCat.of R I) k
    exact h₁.eq_of_tgt _ _
  | zero =>
    have : Mono (F.map U.f) := (ModuleCat.mono_iff_injective _).mpr (injective_tensored I)
    have : Mono ((F.leftDerived 0).map U.f) := mono_of_mono_fac
      (F.leftDerivedZeroIsoSelf.hom.naturality U.f)
    exact zero_of_comp_mono ((F.leftDerived 0).map U.f) (F.leftDerivedδ_comp_map_f hU 0)

end InvertibleTor

section CompletionMap

variable {S : Type u} [CommRing S] [Module R S] {p b : ℕ}

/-- For a map inducing isomorphisms modulo every power of p, the common torsion
bound makes its kernel and cokernel uniquely p-divisible. -/
private theorem ker_coker (f : R →ₗ[R] S)
    (hR : ∀ x : R, (∃ m : ℕ, (p : R)^m * x = 0) → (p : R)^b * x = 0)
    (hS : ∀ x : S, (∃ m : ℕ, (p : S)^m * x = 0) → (p : S)^b * x = 0)
    (hs : ∀ (x : S) (n : ℕ), ∃ r : R, (p : S)^n ∣ x - f r)
    (hi : ∀ (r : R) (n : ℕ), (p : S)^n ∣ f r → (p : R)^n ∣ r) :
    Function.Bijective (fun x : LinearMap.ker f => p • x) ∧
    Function.Bijective (fun x : S ⧸ LinearMap.range f => p • x) := by
  have hf (r : R) (n : ℕ) : f (p^n*r) = (p : S)^n * f r := by
    rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  have kill {T : Type u} [CommRing T]
      (h : ∀ x : T, (∃ m : ℕ, (p : T)^m * x = 0) → (p : T)^b * x = 0)
      {x : T} (hx : (p : T) * x = 0) (hd : (p : T)^b ∣ x) : x = 0 := by
    obtain ⟨y, rfl⟩ := hd
    exact h y ⟨b+1, by rwa [pow_succ', mul_assoc]⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply kill hR
    · rw [mul_sub, ← nsmul_eq_mul, ← nsmul_eq_mul]
      exact sub_eq_zero.mpr (congrArg Subtype.val h)
    · apply hi
      rw [map_sub, show f x = 0 from x.property, show f y = 0 from y.property, sub_zero]
      exact dvd_zero _
  · rintro ⟨x, hx⟩
    change f x = 0 at hx
    obtain ⟨r, rfl⟩ := hi x (b+1) (hx.symm ▸ dvd_zero _)
    rw [hf] at hx
    refine ⟨⟨p^b*r, show f _ = 0 by rw [hf]; exact hS _ ⟨b+1, hx⟩⟩, ?_⟩
    apply Subtype.ext
    change p • ((p : R)^b*r) = (p : R)^(b+1)*r
    rw [nsmul_eq_mul, pow_succ', mul_assoc]
  · suffices ∀ x : S ⧸ f.range, p • x = 0 → x = 0 by
      intro x y h
      exact sub_eq_zero.mp (this _ (by rw [smul_sub]; exact sub_eq_zero.mpr h))
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective f.range x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, nsmul_eq_mul] at hx
    obtain ⟨z, hz⟩ := hx
    obtain ⟨r, t, ht⟩ := hs y b
    have hv : (p : S)^(b+1) ∣ f (z - p*r) := by
      rw [map_sub, hz, ← nsmul_eq_mul p r, map_nsmul, nsmul_eq_mul, ← mul_sub, ht,
        ← mul_assoc, ← pow_succ']
      exact dvd_mul_right _ _
    obtain ⟨u, hu⟩ := hi _ _ hv
    have hu' := congrArg f hu
    rw [map_sub, hz, ← nsmul_eq_mul p r, map_nsmul, nsmul_eq_mul, hf,
      ← mul_sub, pow_succ', mul_assoc] at hu'
    have eq : y - f r - p^b * f u = 0 := kill hS
      (by rw [mul_sub, hu', sub_self]) (by rw [ht, ← mul_sub]; exact dvd_mul_right _ _)
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨p^b*u+r, by rw [map_add, hf, ← sub_eq_zero.mp eq, sub_add_cancel]⟩
  · intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective f.range x
    obtain ⟨r, t, ht⟩ := hs y 1
    rw [pow_one] at ht
    refine ⟨Submodule.Quotient.mk t, ?_⟩
    dsimp only
    rw [← Submodule.Quotient.mk_smul, nsmul_eq_mul, ← ht, Submodule.Quotient.mk_sub,
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self f r), sub_zero]

end CompletionMap

section JointIdeal

variable {S : Type u} [CommRing S] [Algebra R S] (I : Ideal R) [Module.Invertible R I]
  [Module.Invertible S (I.map (algebraMap R S))]

/-- First base change along the invertible ideal. On the quotient, the Tor
comparison with the base ring follows from the two short exact sequences for
the kernel and cokernel of the reduction map. -/
private theorem tor_joint {p b : ℕ} (K : Ideal R) (e : K = I ⊔ Ideal.span {(p : R)})
    (hR : ∀ x : R ⧸ I, (∃ m : ℕ, (p : R ⧸ I)^m * x = 0) → (p : R ⧸ I)^b * x = 0)
    (hS : ∀ x : S ⧸ I.map (algebraMap R S),
      (∃ m : ℕ, (p : S ⧸ I.map (algebraMap R S))^m * x = 0) →
        (p : S ⧸ I.map (algebraMap R S))^b * x = 0)
    (hs : ∀ (x : S ⧸ I.map (algebraMap R S)) (n : ℕ), ∃ r : R ⧸ I,
      (p : S ⧸ I.map (algebraMap R S))^n ∣ x - algebraMap (R ⧸ I) (S ⧸ I.map (algebraMap R S)) r)
    (hi : ∀ (r : R ⧸ I) (n : ℕ),
      (p : S ⧸ I.map (algebraMap R S))^n ∣ algebraMap (R ⧸ I) (S ⧸ I.map (algebraMap R S)) r →
      (p : R ⧸ I)^n ∣ r) : TorIndependent R S (R ⧸ K) := by
  let T := R ⧸ I
  let L := S ⧸ I.map (algebraMap R S)
  let q : T →+* R ⧸ K := Ideal.Quotient.factor (show I ≤ K by rw [e]; exact le_sup_left)
  let alg := q.toAlgebra
  have : IsScalarTower R T (R ⧸ K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply TorIndependent.symm
  refine torIndependent_of_torIndependent_tensorProduct (tor_invertible (S := S) I).symm ?_
  have hp : (p : R ⧸ K) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk K), Ideal.Quotient.eq_zero_iff_mem]
    exact (show Ideal.span {(p : R)} ≤ K by rw [e]; exact le_sup_right) (Ideal.subset_span rfl)
  have hn (x : R ⧸ K) : p • x = 0 := by rw [nsmul_eq_mul, hp, zero_mul]
  obtain ⟨hk, hc⟩ := ker_coker (Algebra.linearMap T L) hR hS hs hi
  rw [torIndependent_iff_isZero_tor]
  rintro (_ | k) h
  · exact (lt_irrefl _ h).elim
  let j := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toLinearEquiv.toModuleIso
  let N := ModuleCat.of T (R ⧸ K)
  exact (tor_of_kernel_cokernel N hn (Algebra.linearMap T L) hk hc k).of_iso
    (((Tor (ModuleCat T) (k+1)).obj N).mapIso j.symm)

end JointIdeal

section TorCompletion

private theorem mod_dvd (I : Ideal R) (x : R) (p n : ℕ) :
    (p : R ⧸ I)^n ∣ Ideal.Quotient.mk I x ↔ x ∈ I ⊔ Ideal.span {(p : R)^n} := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_natCast (Ideal.Quotient.mk I), ← map_pow, ← map_mul,
      Ideal.Quotient.eq] at hy
    exact Submodule.mem_sup.mpr ⟨_, hy, _, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
      sub_add_cancel _ _⟩
  · intro hx
    obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, map_mul, map_pow, map_natCast]
    exact dvd_mul_right _ _

private theorem completion_flat {b : ℕ} (I K : Ideal R) (e : K = I ⊔ Ideal.span {(p : R)})
    (fg : K.FG) [Module.Invertible R I]
    [Module.Invertible (AdicCompletion K R) (I.map (algebraMap R (AdicCompletion K R)))]
    (hR : ∀ x : R ⧸ I, (∃ m : ℕ, (p : R ⧸ I)^m * x = 0) → (p : R ⧸ I)^b * x = 0)
    (hS : let S := AdicCompletion K R
          let J := I.map (algebraMap R S)
          ∀ x : S ⧸ J, (∃ m : ℕ, (p : S ⧸ J)^m * x = 0) → (p : S ⧸ J)^b * x = 0) :
    IsCompletelyFlatModule R K (ModuleCat.of R (AdicCompletion K R)) := by
  let S := AdicCompletion K R
  let f := algebraMap R S
  let J := I.map f
  have le (n : ℕ) : K^n ≤ I ⊔ Ideal.span {(p : R)^n} := by
    cases n with
    | zero => simp
    | succ n => exact (pow_split K I e n).trans (sup_le_sup_right Ideal.mul_le_right _)
  have he (n : ℕ) :
      (I ⊔ Ideal.span {(p : R)^n}).map f = J ⊔ Ideal.span {(p : S)^n} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  constructor
  · apply (torIndependent_iff_isZero_tor R S (R ⧸ K)).mp
    refine tor_joint I K e hR hS ?_ ?_
    · intro x n
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨r, hr⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg n a
      refine ⟨Ideal.Quotient.mk I r, ?_⟩
      change (p : S ⧸ J)^n ∣ Ideal.Quotient.mk J a - Ideal.Quotient.mk J (f r)
      rw [← map_sub, mod_dvd, ← he]
      exact Ideal.map_mono (le n) hr
    · intro r n
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
      change (p : S ⧸ J)^n ∣ Ideal.Quotient.mk J (f x) → _
      rw [mod_dvd, mod_dvd, ← he, ← AdicCompletion.ker_toQuotient K ⟨n, le n⟩ fg,
        RingHom.mem_ker]
      intro h
      exact Ideal.Quotient.eq_zero_iff_mem.mp
        ((AdicCompletion.toQuotient_of K ⟨n, le n⟩ x).symm.trans h)
  · have hq : Function.Bijective (algebraMap (R ⧸ K) (S ⧸ K.map f)) :=
      AdicCompletion.quotientMap_algebraMap_bijective_one fg
    let i := LinearEquiv.ofBijective (Algebra.linearMap (R ⧸ K) (S ⧸ K.map f)) hq
    exact Module.Flat.of_linearEquiv
      ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor S K).toLinearEquiv.symm.trans i.symm)

end TorCompletion

section Lift

private theorem joint_ideal (B : BP.{u} p) :
    testIdeal B 0 = B.obj.prism.ideal ⊔ Ideal.span {(p : B.obj.carrier)} := by
  rw [testIdeal, pow_one]

private theorem quotient_projection (K : Ideal R) (fg : K.FG) (J : Ideal (AdicCompletion K R))
    (e : K.map (algebraMap R (AdicCompletion K R)) = J) :
    Function.Surjective ((Ideal.Quotient.mk J).comp (algebraMap R _)) ∧
    RingHom.ker ((Ideal.Quotient.mk J).comp (algebraMap R _)) = K := by
  subst J
  let f := algebraMap R (AdicCompletion K R)
  let q := Ideal.quotientMap (K.map f) f (Ideal.le_comap_map (I := K))
  have h : Function.Bijective q := AdicCompletion.quotientMap_algebraMap_bijective_one fg
  have he : (Ideal.Quotient.mk (K.map f)).comp f = q.comp (Ideal.Quotient.mk K) := by
    rfl
  rw [he]
  exact ⟨h.2.comp Ideal.Quotient.mk_surjective, by
    ext r
    rw [RingHom.mem_ker, RingHom.comp_apply, ← map_zero q, h.1.eq_iff,
      Ideal.Quotient.eq_zero_iff_mem]⟩

/-- Reconstruction: BS Lemma 2.18, pp. 17–18, and Lemma 3.7, p. 30. The joint-adic
completion of an étale algebra over a bounded prism is a completely flat bounded
test. Its reduction modulo the joint ideal is the original special fibre. -/
theorem lift_etale (B : BP.{u} p) (f : B.obj.carrier →+* R) (hf : f.Etale) :
    ∃ (C : BP.{u} p) (a : B ⟶ C) (r : R →+* (C.obj.carrier ⧸ testIdeal C 0)),
      TestFlat a ∧ r.comp f = (Ideal.Quotient.mk _).comp a.hom.toRingHom ∧
      Function.Surjective r ∧ RingHom.ker r = (testIdeal B 0).map f := by
  let alg := f.toAlgebra
  have := hf.toAlgebra
  have : Module.Flat B.obj.carrier R := (RingHom.Etale.iff_flat_and_formallyUnramified.mp hf).1
  let I := B.obj.prism.ideal.map f
  let K := (testIdeal B 0).map f
  have e : K = I ⊔ Ideal.span {(p : R)} := by
    unfold K
    rw [joint_ideal, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
  obtain ⟨b, hb⟩ := B.obj.prism.isBounded_iff.mp B.property
  obtain ⟨hI, hR⟩ := flat_bounds (R := R) _ ((bounded_iff _).mpr hb)
  have fg : K.FG := e.symm ▸ (Module.Finite.iff_fg.mp (inferInstance : Module.Finite R I)).sup
    (Submodule.fg_span_singleton (p : R))
  let S := AdicCompletion K R
  let g := algebraMap R S
  have hJ : Module.Invertible S (I.map g) := regular_completion e hR
  have hS := bounded_completion e hR
  have hp : (p : R) ∈ K := by rw [e]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  obtain ⟨δ, hδ⟩ := completion_delta (A := B.obj.carrier) K hp
  let alg' := (g.comp f).toAlgebra
  have eq : B.obj.prism.ideal.map (algebraMap B.obj.carrier S) = I.map g :=
    (Ideal.map_map f g).symm
  have he : K.map g = I.map g ⊔ Ideal.span {(p : S)} := by
    refine (congrArg (Ideal.map g) e).trans ?_
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
  have hc : IsDerivedComplete (Ideal.span {(p : S)} ⊔
      B.obj.prism.ideal.map (algebraMap B.obj.carrier S)) S := by
    rw [eq, sup_comm, ← he]
    have : IsAdicComplete (K.map g) S := (IsAdicComplete.map_algebraMap_iff K S).mpr
      (AdicCompletion.isAdicComplete fg)
    exact IsDerivedComplete.of_isAdicComplete
  have hi : Module.Invertible S (B.obj.prism.ideal.map (algebraMap B.obj.carrier S)) := eq.symm ▸ hJ
  let Q := B.obj.prism.baseChange (B := S) hδ hc ((Ideal.invertible_map_iff S).mp hi)
  have heq : Q.ideal = I.map g := (Prism.baseChange_ideal _ _ _ _).trans eq
  have hQ : Q.IsBounded := by
    apply Q.isBounded_iff.mpr
    refine ⟨b, (bounded_iff _).mp ?_⟩
    rw [heq]
    exact hS
  let C : BP.{u} p := ⟨PrismCat.of Q, hQ⟩
  let a : B ⟶ C := ObjectProperty.homMk (show Prism.Hom B.obj.prism Q from
    ⟨g.comp f, hδ, (Prism.baseChange_ideal _ _ _ _).ge⟩)
  have hK : K.map g = testIdeal C 0 := by
    rw [joint_ideal, he]
    exact congrArg (· ⊔ Ideal.span {(p : S)}) heq.symm
  refine ⟨C, a, (Ideal.Quotient.mk _).comp g, ?_, rfl, quotient_projection K fg _ hK⟩
  exact completelyFlat_comp f g rfl (isCompletelyFlatModule_of_flat (ModuleCat.of B.obj.carrier R))
    (completion_flat I K e fg ((bounded_iff I).mp hR) ((bounded_iff _).mp hS))

end Lift

end Masullo.Foundations.PrismaticSite.EtaleDescent

end
end
