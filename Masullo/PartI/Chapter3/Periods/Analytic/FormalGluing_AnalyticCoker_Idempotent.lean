module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Tilt
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Away

/-!
# Idempotents of the rational tilted sheaf

Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 Theorem 9.3; BMS §5. Let
`𝒪̂^♭ = 𝒪̂^+♭[1/p♭]` be the rational tilted sheaf on a pro-étale site, whose étale site has the
properties of `StageGeometry`.

* `rationalTilt_idempotents`: every idempotent section of `𝒪̂^♭` is locally `0` or `1`.
* `rationalTilt_nontrivial`: an object on which `1 = 0` in `𝒪̂^♭` is covered by the empty sieve.
* `rationalTilt_prime`: the prime `p` is zero in `𝒪̂^♭`.

The proof for idempotents: write the idempotent locally as `r / t ^ N` with `t = p♭` and
`r ^ 2 = t ^ N r` in `𝒪̂^+♭`. The `n`-th coefficient of `r` is locally the class of an integral
function `f`, and `p` divides `f (w ^ N - f)` with `w ^ (p ^ n) = p`. For `p ^ n > 2 N` the object is
covered by the part where `p` divides `f w ^ N` and the part where `p` divides `(w ^ N - f) w ^ N`. On
the first part `t ^ N r = 0`, on the second `t ^ N (t ^ N - r) = 0`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker
open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open AnalyticASRoot
open scoped NormedField Valued nonZeroDivisors
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Roots
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

theorem primeRoots_add (n k : ℕ) : primeRoots c (n + k) ^ p.val ^ k = primeRoots c n := by
  induction k with
  | zero => rw [pow_zero, pow_one, add_zero]
  | succ k ih => rw [pow_succ', pow_mul, ← add_assoc, primeRoots_pow, ih]

theorem primeRoots_prime (n : ℕ) : primeRoots c n ^ p.val ^ n = (p.val : 𝒪[c.C]) := by
  have h := primeRoots_add c 0 n
  rwa [zero_add, primeRoots_zero] at h

theorem primeRoots_dvd (n k : ℕ) : primeRoots c n ^ k ∣ (p.val : 𝒪[c.C]) ^ k :=
  pow_dvd_pow_of_dvd ⟨primeRoots c n ^ (p.val ^ n - 1), by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow n p.val hp.out.pos), primeRoots_prime]⟩ k

end Roots

section Generic
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {p : Nat.Primes} [hp : Fact p.val.Prime] {c : Cyclo p}
  {b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C))}

local notation "D" => ObjectProperty.FullSubcategory (objects S)

variable (S Γ p) in
/-- The class of an integral function in the sheaf of integral functions modulo `p`. -/
@[expose] def classHom (V : D) :
    (integralPresheaf S Γ).obj (op V) →+* (modSheaf S Γ p.val).obj.obj (op V) :=
  ((toMod S Γ p.val).app (op V)).hom.comp (modClass S Γ p.val (op V))

theorem classHom_map {U V : D} (g : V ⟶ U) (x : (integralPresheaf S Γ).obj (op U)) :
    ((modSheaf S Γ p.val).obj.map g.op).hom (classHom S Γ p U x) =
      classHom S Γ p V (((integralPresheaf S Γ).map g.op).hom x) :=
  (toMod_natural S Γ p.val g.op _).trans
    (congrArg ((toMod S Γ p.val).app (op V)) (modClass_map S Γ p.val g.op x))

theorem StageGeometry.classHom_eq (G : StageGeometry S Γ c b) {V : D}
    {x y : (integralPresheaf S Γ).obj (op V)} :
    classHom S Γ p V x = classHom S Γ p V y ↔ (p.val : (integralPresheaf S Γ).obj (op V)) ∣ x - y :=
  ((toMod_injective S Γ p.val G.testable (op V)).eq_iff).trans (modClass_eq S Γ p.val)

theorem StageGeometry.classHom_zero (G : StageGeometry S Γ c b) {V : D}
    {x : (integralPresheaf S Γ).obj (op V)} :
    classHom S Γ p V x = 0 ↔ (p.val : (integralPresheaf S Γ).obj (op V)) ∣ x := by
  rw [← map_zero (classHom S Γ p V), G.classHom_eq, sub_zero]

/-- The coefficients of `p♭` are the classes of the chosen roots of `p`. -/
theorem coefficient_parameter (n : ℕ) (V : D) :
    coefficient S Γ p.val n (op V) ((tiltParameter S Γ c b (primeFlat c)).val (op V)) =
      classHom S Γ p V (proScalar S Γ c b V (primeRoots c n)) := by
  refine (tiltBase_proj S Γ c b (op V) (primeFlat c) n).trans ?_
  refine congrArg (fun x ↦ ((toMod S Γ p.val).app (op V)).hom (ULift.up x)) ?_
  refine (congrArg _ (coeff_primeFlat c n)).trans ((ModP.map_mk p.val _ _).trans ?_)
  exact congrArg (Ideal.Quotient.mk _) (integralBase_constant S Γ c b (op V) (primeRoots c n))

include c b in
theorem coefficient_add (n k : ℕ) (V : D) (x : (tiltedSheaf S Γ p.val).obj.obj (op V)) :
    coefficient S Γ p.val (n + k) (op V) x ^ p.val ^ k = coefficient S Γ p.val n (op V) x := by
  induction k with
  | zero => rw [pow_zero, pow_one, add_zero]
  | succ k ih => rw [pow_succ', pow_mul, ← add_assoc, coefficient_succ S Γ c b, ih]

theorem proScalar_prime (n : ℕ) (V : D) : proScalar S Γ c b V (primeRoots c n) ^ p.val ^ n =
    (p.val : (integralPresheaf S Γ).obj (op V)) := by
  rw [← map_pow, primeRoots_prime, map_natCast]

theorem StageGeometry.scalar_regular (G : StageGeometry S Γ c b) (n : ℕ) (V : D) :
    proScalar S Γ c b V (primeRoots c n) ∈ ((integralPresheaf S Γ).obj (op V))⁰ := by
  have h := integral_regular S Γ p.val G.regular (op V)
  rw [← proScalar_prime (c := c) (b := b) n V,
    ← Nat.sub_add_cancel (Nat.one_le_pow n p.val hp.out.pos), pow_succ] at h
  exact (mul_mem_nonZeroDivisors.mp h).2

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. Let `r ^ 2 = t ^ N r` in
`𝒪̂^+♭` with `t = p♭`. If `p` divides `f w ^ N`, where the integral function `f` represents the `n`-th
coefficient of `r`, `w ^ (p ^ n) = p` and `p ^ n > 2 N`, then `t ^ N r = 0`. -/
theorem StageGeometry.vanish (G : StageGeometry S Γ c b) {U : D} {N n : ℕ} (hn : 2 * N < p.val ^ n)
    (r : (tiltedSheaf S Γ p.val).obj.obj (op U))
    (hr : r ^ 2 = (tiltParameter S Γ c b (primeFlat c)).val (op U) ^ N * r)
    (f : (integralPresheaf S Γ).obj (op U))
    (hf : classHom S Γ p U f = coefficient S Γ p.val n (op U) r)
    (hd : (p.val : (integralPresheaf S Γ).obj (op U)) ∣
      f * proScalar S Γ c b U (primeRoots c n ^ N)) :
    (tiltParameter S Γ c b (primeFlat c)).val (op U) ^ N * r = 0 := by
  have main (k : ℕ) : coefficient S Γ p.val (n + k) (op U)
      ((tiltParameter S Γ c b (primeFlat c)).val (op U) ^ N * r) = 0 := by
    have hr' := congrArg (coefficient S Γ p.val (n + k) (op U)) hr
    have hpw := coefficient_add (c := c) (b := b) n k U r
    rw [map_pow, map_mul, map_pow, coefficient_parameter] at hr'
    rw [map_mul, map_pow, coefficient_parameter]
    generalize coefficient S Γ p.val (n + k) (op U) r = y at hr' hpw ⊢
    obtain ⟨R, hR, hl⟩ := toMod_local S Γ p.val y
    refine ring_separated (modSheaf S Γ p.val) hR fun V g hg ↦ ?_
    obtain ⟨x, hx⟩ := hl g hg
    change classHom S Γ p V x = ((modSheaf S Γ p.val).obj.map g.op).hom y at hx
    change ((modSheaf S Γ p.val).obj.map g.op).hom _ = ((modSheaf S Γ p.val).obj.map g.op).hom 0
    have hwm : ((modSheaf S Γ p.val).obj.map g.op).hom
        (classHom S Γ p U (proScalar S Γ c b U (primeRoots c (n + k)))) =
          classHom S Γ p V (proScalar S Γ c b V (primeRoots c (n + k))) := by
      rw [classHom_map, proScalar_map]
    have h₁ : classHom S Γ p V (x ^ 2) =
        classHom S Γ p V (proScalar S Γ c b V (primeRoots c (n + k)) ^ N * x) := by
      have h := congrArg ((modSheaf S Γ p.val).obj.map g.op).hom hr'
      rw [map_pow, map_mul, map_pow, hwm, ← hx] at h
      rw [map_pow, map_mul, map_pow]
      exact h
    have h₂ : classHom S Γ p V (x ^ p.val ^ k) =
        classHom S Γ p V (((integralPresheaf S Γ).map g.op).hom f) := by
      have h := congrArg ((modSheaf S Γ p.val).obj.map g.op).hom hpw
      rw [map_pow, ← hx, ← hf, classHom_map] at h
      rw [map_pow]
      exact h
    rw [map_mul, map_pow, hwm, ← hx, ← map_pow, ← map_mul, map_zero, G.classHom_zero, mul_comm]
    obtain ⟨h, h₁⟩ := G.classHom_eq.mp h₁
    have h₂ := G.classHom_eq.mp h₂
    rw [← proScalar_prime (c := c) (b := b) (n + k) V] at h₁ ⊢
    refine dvd_of_approximate (G.scalar_regular (n + k) V) hn
      (Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right n k)) h₁ ?_
    rw [← map_pow]
    refine G.pro_root _ ⟨_, primeRoots_dvd c _ _⟩ (pow_ne_zero k hp.out.ne_zero) ?_
    have hd' := map_dvd ((integralPresheaf S Γ).map g.op).hom hd
    rw [map_natCast, map_mul, proScalar_map] at hd'
    have e₁ : proScalar S Γ c b V (primeRoots c (n + k) ^ p.val ^ n) ^ p.val ^ k =
        (p.val : (integralPresheaf S Γ).obj (op V)) := by
      rw [map_pow, ← pow_mul, ← pow_add, proScalar_prime]
    have e₂ : (x * proScalar S Γ c b V (primeRoots c (n + k)) ^ N) ^ p.val ^ k =
        x ^ p.val ^ k * proScalar S Γ c b V (primeRoots c n ^ N) := by
      rw [mul_pow, ← pow_mul, mul_comm N, pow_mul, ← map_pow, primeRoots_add, map_pow]
    rw [e₁, e₂]
    have e₃ := dvd_add (h₂.mul_right (proScalar S Γ c b V (primeRoots c n ^ N))) hd'
    rwa [sub_mul, sub_add_cancel] at e₃
  refine coefficient_ext S Γ p.val fun m ↦ ?_
  rw [← coefficient_add (c := c) (b := b) m n U, ← coefficient_add (c := c) (b := b) m n U 0,
    Nat.add_comm m n, main m, map_zero]

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. A solution of
`r ^ 2 = t ^ N r` in `𝒪̂^+♭` with `t = p♭` is locally `0` or `t ^ N`, up to the factor `t ^ N`. -/
theorem StageGeometry.separate (G : StageGeometry S Γ c b) (U : D)
    (r : (tiltedSheaf S Γ p.val).obj.obj (op U)) (N : ℕ)
    (hr : r ^ 2 = (tiltParameter S Γ c b (primeFlat c)).val (op U) ^ N * r) :
    ∃ R ∈ ProEtaleSite S U, ∀ ⦃V : D⦄ (g : V ⟶ U), R g →
      (tiltParameter S Γ c b (primeFlat c)).val (op V) ^ N *
          ((tiltedSheaf S Γ p.val).obj.map g.op).hom r = 0 ∨
        (tiltParameter S Γ c b (primeFlat c)).val (op V) ^ N *
          ((tiltParameter S Γ c b (primeFlat c)).val (op V) ^ N -
            ((tiltedSheaf S Γ p.val).obj.map g.op).hom r) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * N < p.val ^ n := ⟨2 * N, Nat.lt_pow_self hp.out.one_lt⟩
  let t (V : D) := (tiltParameter S Γ c b (primeFlat c)).val (op V)
  have ht {V W : D} (h : W ⟶ V) : ((tiltedSheaf S Γ p.val).obj.map h.op).hom (t V) = t W :=
    (tiltParameter S Γ c b (primeFlat c)).map_val h.op
  have comp {V W : D} (g : V ⟶ U) (h : W ⟶ V) :
      ((tiltedSheaf S Γ p.val).obj.map (h ≫ g).op).hom r =
        ((tiltedSheaf S Γ p.val).obj.map h.op).hom (((tiltedSheaf S Γ p.val).obj.map g.op).hom r) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      ((tiltedSheaf S Γ p.val).obj.map_comp g.op h.op)) r
  refine covering_trans ?_ (toMod_local S Γ p.val (coefficient S Γ p.val n (op U) r)).choose_spec.1 ?_
  · intro V W g h hg
    have e := ht h
    rw [comp]
    change t W ^ N * _ = 0 ∨ t W ^ N * (t W ^ N - _) = 0
    rw [← e]
    refine hg.imp (fun h' ↦ ?_) (fun h' ↦ ?_)
    · rw [← map_pow, ← map_mul]
      exact (congrArg _ h').trans (map_zero _)
    · rw [← map_pow, ← map_sub, ← map_mul]
      exact (congrArg _ h').trans (map_zero _)
  · intro V g hg
    obtain ⟨f, hf⟩ := (toMod_local S Γ p.val (coefficient S Γ p.val n (op U) r)).choose_spec.2 g hg
    have hf : classHom S Γ p V f = coefficient S Γ p.val n (op V)
        (((tiltedSheaf S Γ p.val).obj.map g.op).hom r) :=
      hf.trans (coefficient_map S Γ p.val g.op n r)
    have hr' : ((tiltedSheaf S Γ p.val).obj.map g.op).hom r ^ 2 =
        t V ^ N * ((tiltedSheaf S Γ p.val).obj.map g.op).hom r := by
      have h := congrArg ((tiltedSheaf S Γ p.val).obj.map g.op).hom hr
      rw [map_pow, map_mul, map_pow] at h
      rw [← ht g]
      exact h
    have hw : classHom S Γ p V (proScalar S Γ c b V (primeRoots c n ^ N)) =
        coefficient S Γ p.val n (op V) (t V ^ N) := by
      rw [map_pow, map_pow, map_pow, coefficient_parameter]
    have hd : (p.val : (integralPresheaf S Γ).obj (op V)) ∣
        f * (proScalar S Γ c b V (primeRoots c n ^ N) - f) := by
      rw [← G.classHom_zero, map_mul, map_sub, hf, hw, ← map_sub, ← map_mul, mul_sub, ← sq, hr',
        mul_comm, sub_self, map_zero]
    obtain ⟨R, hR, hl⟩ := G.pro_split f _ hd
    refine ⟨R, hR, fun W h hh ↦ ?_⟩
    rw [comp]
    have hr'' : ((tiltedSheaf S Γ p.val).obj.map h.op).hom
        (((tiltedSheaf S Γ p.val).obj.map g.op).hom r) ^ 2 = t W ^ N *
          ((tiltedSheaf S Γ p.val).obj.map h.op).hom
            (((tiltedSheaf S Γ p.val).obj.map g.op).hom r) := by
      have h' := congrArg ((tiltedSheaf S Γ p.val).obj.map h.op).hom hr'
      rw [map_pow, map_mul, map_pow] at h'
      rw [← ht h]
      exact h'
    have hf' : classHom S Γ p W (((integralPresheaf S Γ).map h.op).hom f) =
        coefficient S Γ p.val n (op W) (((tiltedSheaf S Γ p.val).obj.map h.op).hom
          (((tiltedSheaf S Γ p.val).obj.map g.op).hom r)) := by
      rw [← classHom_map, hf]
      exact coefficient_map S Γ p.val h.op n _
    generalize ((tiltedSheaf S Γ p.val).obj.map h.op).hom
      (((tiltedSheaf S Γ p.val).obj.map g.op).hom r) = ρ at hr'' hf' ⊢
    refine (hl h hh).imp (fun h' ↦ ?_) (fun h' ↦ ?_)
    · rw [map_mul, proScalar_map] at h'
      exact G.vanish hn ρ hr'' _ hf' h'
    · rw [map_mul, map_sub, proScalar_map] at h'
      refine G.vanish hn (t W ^ N - ρ) ?_ _ ?_ h'
      · change _ = t W ^ N * (t W ^ N - ρ)
        linear_combination hr''
      · rw [map_sub, map_sub, hf', map_pow, map_pow, map_pow, coefficient_parameter]

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 Theorem 9.3. **Idempotents of the rational
tilted sheaf are locally trivial.** -/
theorem rationalTilt_idempotents (G : StageGeometry S Γ c b) :
    LocallyTrivialIdempotents (rationalTilt S Γ c b (primeFlat c)) :=
  away_idempotents _ _ G.separate

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 Theorem 9.3. An object over which the
sections of the rational tilted sheaf form the zero ring is covered by the empty sieve. -/
theorem rationalTilt_nontrivial (G : StageGeometry S Γ c b) :
    LocallyNontrivial (rationalTilt S Γ c b (primeFlat c)) := by
  refine away_nontrivial _ _ fun U N h ↦ ?_
  obtain ⟨n, hn⟩ : ∃ n, N < p.val ^ n := ⟨N, Nat.lt_pow_self hp.out.one_lt⟩
  have h' := congrArg (coefficient S Γ p.val n (op U)) h
  rw [map_pow, coefficient_parameter, ← map_pow, map_zero, G.classHom_zero,
    ← proScalar_prime (c := c) (b := b) n U] at h'
  obtain ⟨z, hz⟩ := h'
  obtain ⟨k, hk⟩ : ∃ k, p.val ^ n = N + k + 1 := ⟨p.val ^ n - N - 1, by omega⟩
  have hu : proScalar S Γ c b U (primeRoots c n) * (proScalar S Γ c b U (primeRoots c n) ^ k * z) =
      1 := by
    have hreg := pow_mem (G.scalar_regular n U) N
    refine (sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hreg _ ?_))
    rw [hk] at hz
    linear_combination -hz
  refine G.pro_empty ?_
  rw [← proScalar_prime (c := c) (b := b) n U]
  exact (IsUnit.of_mul_eq_one _ hu).pow _

/-- The prime `p` is zero in the rational tilted sheaf. -/
theorem rationalTilt_prime (G : StageGeometry S Γ c b)
    (X : (ObjectProperty.FullSubcategory (objects S))ᵒᵖ) :
    (p.val : (rationalTilt S Γ c b (primeFlat c)).obj.obj X) = 0 := by
  refine away_natCast _ _ (fun U ↦ coefficient_ext S Γ p.val fun n ↦ ?_) X
  have h : classHom S Γ p U.unop (p.val : (integralPresheaf S Γ).obj U) = 0 :=
    G.classHom_zero.mpr dvd_rfl
  rw [map_natCast] at h
  rw [map_natCast, map_zero]
  exact h

end Generic
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker
