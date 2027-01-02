module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsError_Series

/-!
# Division by powers of `p♭` in the integral tilted sheaf

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3; BMS §5. Let `t = p♭`, and let
`r` be a section of the integral tilted sheaf `𝒪̂^+♭` over an arbitrary object `U` of a pro-étale site
with the properties of `StageGeometry`.

* `torsion_pow`: an element `x` of the sheaf modulo `p` which is killed by `t_l ^ N` satisfies
  `x ^ p = 0` if `p N + p ^ l ≤ p ^ (l + 1)`.
* `local_quotient`: if the `n`-th coefficient of `r` is zero, then for `l ≥ n` the `l`-th coefficient of
  `r` is locally divisible by `t_l ^ (p ^ n)`.
* `dvd_of_coefficient_zero`: if the `n`-th coefficient of `r` is zero, then `t ^ (p ^ n)` divides `r`
  over `U`.
* `exists_root_of_coefficient_zero`: if the `n`-th coefficient of `r` is zero and `M < p ^ n`, then
  `r = t ^ M s` and `z ^ p - z = s` for sections `s` and `z` over `U`.

The object `U` is not assumed to be perfectoid, and the evaluation of `𝒪̂^+♭` on `U` is not used. The
quotients are only unique up to elements with `p`-th power zero, so the local quotients of the `l`-th
coefficient are glued after taking `p`-th powers.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRootsError
open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open AnalyticASRoot AnalyticCoker
open scoped NormedField Valued nonZeroDivisors
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {p : Nat.Primes} [hp : Fact p.val.Prime] {c : Cyclo p}
  {b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C))}

local notation "D" => ObjectProperty.FullSubcategory (objects S)

variable (S Γ c b) in
/-- The `l`-th coefficient of `p♭`, as a section of the sheaf of integral functions modulo `p`. It is
the class of the chosen `p ^ l`-th root of `p`. -/
@[expose] def rootClass (l : ℕ) (V : D) : (modSheaf S Γ p.val).obj.obj (op V) :=
  classHom S Γ p V (proScalar S Γ c b V (primeRoots c l))

theorem rootClass_map (l : ℕ) {U V : D} (g : V ⟶ U) :
    ((modSheaf S Γ p.val).obj.map g.op).hom (rootClass S Γ c b l U) = rootClass S Γ c b l V := by
  rw [rootClass, classHom_map, proScalar_map, rootClass]

theorem coefficient_rootClass (l : ℕ) (V : D) :
    coefficient S Γ p.val l (op V) ((tiltParameter S Γ c b (primeFlat c)).val (op V)) =
      rootClass S Γ c b l V := coefficient_parameter l V

theorem rootClass_add (l k : ℕ) (V : D) :
    rootClass S Γ c b (l + k) V ^ p.val ^ k = rootClass S Γ c b l V := by
  rw [← coefficient_rootClass, coefficient_add (c := c) (b := b), coefficient_rootClass]

theorem rootClass_pow (l : ℕ) (V : D) : rootClass S Γ c b l V ^ p.val ^ l = 0 := by
  rw [rootClass, ← map_pow, proScalar_prime, map_natCast, mod_prime]

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3. **The ambiguity of division.** An element of
the sheaf modulo `p` which is killed by `t_l ^ N` has `p`-th power zero if
`p N + p ^ l ≤ p ^ (l + 1)`. -/
theorem torsion_pow (G : StageGeometry S Γ c b) {l N : ℕ}
    (h : p.val * N + p.val ^ l ≤ p.val * p.val ^ l) (V : D)
    (x : (modSheaf S Γ p.val).obj.obj (op V)) (hx : rootClass S Γ c b l V ^ N * x = 0) :
    x ^ p.val = 0 := by
  obtain ⟨R, hR, hl⟩ := toMod_local S Γ p.val x
  refine ring_separated (modSheaf S Γ p.val) hR fun W g hg ↦ ?_
  obtain ⟨f, hf⟩ := hl g hg
  change classHom S Γ p W f = ((modSheaf S Γ p.val).obj.map g.op).hom x at hf
  change ((modSheaf S Γ p.val).obj.map g.op).hom _ = ((modSheaf S Γ p.val).obj.map g.op).hom 0
  have h₁ := congrArg ((modSheaf S Γ p.val).obj.map g.op).hom hx
  rw [map_mul, map_pow, rootClass_map, ← hf, rootClass, ← map_pow, ← map_mul, map_zero,
    G.classHom_zero, ← proScalar_prime (c := c) (b := b) l W] at h₁
  rw [map_pow, ← hf, ← map_pow, map_zero, G.classHom_zero, ← proScalar_prime (c := c) (b := b) l W]
  have hN : N ≤ p.val ^ l := Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans h) hp.out.pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hN
  rw [hk, pow_add] at h₁
  have h₂ : proScalar S Γ c b W (primeRoots c l) ^ k ∣ f := by
    obtain ⟨e, he⟩ := h₁
    rw [mul_assoc] at he
    exact ⟨e, (mul_cancel_left_mem_nonZeroDivisors (pow_mem (G.scalar_regular l W) N)).mp he⟩
  refine (pow_dvd_pow _ ?_).trans ((pow_mul _ k p.val).dvd.trans (pow_dvd_pow_of_dvd h₂ p.val))
  rw [hk, mul_add] at h
  rw [hk, mul_comm k]
  omega

/-- Two quotients by `t_l ^ N` have the same `p`-th power. -/
theorem quotient_unique (G : StageGeometry S Γ c b) {l N : ℕ}
    (h : p.val * N + p.val ^ l ≤ p.val * p.val ^ l) (V : D)
    (x y : (modSheaf S Γ p.val).obj.obj (op V))
    (hx : rootClass S Γ c b l V ^ N * x = rootClass S Γ c b l V ^ N * y) :
    x ^ p.val = y ^ p.val := by
  rw [← sub_eq_zero, ← sub_pow_of_zero hp.out (mod_prime S Γ V)]
  exact torsion_pow G h V _ (by rw [mul_sub, hx, sub_self])

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3. **Local division.** If the `n`-th coefficient
of `r` is zero, the coefficient of `r` at `n + k` is locally divisible by `t_(n + k) ^ (p ^ n)`. The
`p ^ k`-th power of a local lift is divisible by `p`, and the integral functions are root closed. -/
theorem local_quotient (G : StageGeometry S Γ c b) {U : D} {n : ℕ}
    (r : (tiltedSheaf S Γ p.val).obj.obj (op U)) (hr : coefficient S Γ p.val n (op U) r = 0) (k : ℕ) :
    ∃ R ∈ ProEtaleSite S U, ∀ ⦃V : D⦄ (g : V ⟶ U), R g →
      ∃ x : (modSheaf S Γ p.val).obj.obj (op V), rootClass S Γ c b (n + k) V ^ p.val ^ n * x =
        ((modSheaf S Γ p.val).obj.map g.op).hom (coefficient S Γ p.val (n + k) (op U) r) := by
  obtain ⟨R, hR, hl⟩ := toMod_local S Γ p.val (coefficient S Γ p.val (n + k) (op U) r)
  refine ⟨R, hR, fun V g hg ↦ ?_⟩
  obtain ⟨f, hf⟩ := hl g hg
  change classHom S Γ p V f = ((modSheaf S Γ p.val).obj.map g.op).hom _ at hf
  have h₁ : (p.val : (integralPresheaf S Γ).obj (op V)) ∣ f ^ p.val ^ k := by
    rw [← G.classHom_zero, map_pow, hf, ← map_pow, coefficient_add (c := c) (b := b), hr, map_zero]
  have h₂ : proScalar S Γ c b V (primeRoots c (n + k) ^ p.val ^ n) ∣ f := by
    refine G.pro_root f ⟨_, primeRoots_dvd c _ _⟩ (pow_ne_zero k hp.out.ne_zero) ?_
    rwa [map_pow, ← pow_mul, ← pow_add, proScalar_prime]
  obtain ⟨q, hq⟩ := h₂
  refine ⟨classHom S Γ p V q, ?_⟩
  rw [← hf, hq, map_mul, rootClass, map_pow, map_pow]

/-- The numerical condition for division by `t_l ^ (p ^ n)` with `n < l`. -/
private theorem ambiguity_bound {p : ℕ} (hp : 2 ≤ p) (n k : ℕ) :
    p * p ^ n + p ^ (n + (k + 1)) ≤ p * p ^ (n + (k + 1)) := by
  have h₁ : p * p ^ n ≤ p ^ (n + (k + 1)) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc p * p ^ n + p ^ (n + (k + 1)) ≤ 2 * p ^ (n + (k + 1)) := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ hp

/-- The `p`-th power of the local quotients of one coefficient is a section over the whole object. -/
private theorem glued_quotient (G : StageGeometry S Γ c b) {U : D} {n : ℕ}
    (r : (tiltedSheaf S Γ p.val).obj.obj (op U)) (hr : coefficient S Γ p.val n (op U) r = 0) (k : ℕ) :
    ∃ y : (modSheaf S Γ p.val).obj.obj (op U), ∃ R ∈ ProEtaleSite S U, ∀ ⦃V : D⦄ (g : V ⟶ U), R g →
      ∃ x : (modSheaf S Γ p.val).obj.obj (op V),
        rootClass S Γ c b (n + (k + 1)) V ^ p.val ^ n * x = ((modSheaf S Γ p.val).obj.map g.op).hom
          (coefficient S Γ p.val (n + (k + 1)) (op U) r) ∧
        ((modSheaf S Γ p.val).obj.map g.op).hom y = x ^ p.val := by
  obtain ⟨R, hR, hl⟩ := local_quotient G r hr (k + 1)
  obtain ⟨y, hy⟩ := glue_unique (modSheaf S Γ p.val) hR
    (fun V g y ↦ ∃ x : (modSheaf S Γ p.val).obj.obj (op V),
      rootClass S Γ c b (n + (k + 1)) V ^ p.val ^ n * x = ((modSheaf S Γ p.val).obj.map g.op).hom
        (coefficient S Γ p.val (n + (k + 1)) (op U) r) ∧ y = x ^ p.val)
    (by
      rintro V W g h _ ⟨x, hx, rfl⟩
      refine ⟨((modSheaf S Γ p.val).obj.map h.op).hom x, ?_, map_pow _ _ _⟩
      rw [map_comp_apply, ← hx, map_mul, map_pow, rootClass_map])
    (by
      rintro V g _ _ ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
      exact quotient_unique G (ambiguity_bound hp.out.two_le n k) V x x' (hx.trans hx'.symm))
    (fun V g hg ↦ (hl g hg).imp' (· ^ p.val) fun x hx ↦ ⟨x, hx, rfl⟩)
  exact ⟨y, R, hR, hy⟩

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **Division by a power of `p♭`.**
Let `r` be a section of `𝒪̂^+♭` over an arbitrary object `U`. If the `n`-th coefficient of `r` is zero,
then `(p♭) ^ (p ^ n)` divides `r` over `U`. -/
theorem dvd_of_coefficient_zero (G : StageGeometry S Γ c b) {U : D} {n : ℕ}
    (r : (tiltedSheaf S Γ p.val).obj.obj (op U)) (hr : coefficient S Γ p.val n (op U) r = 0) :
    (tiltParameter S Γ c b (primeFlat c)).val (op U) ^ p.val ^ n ∣ r := by
  choose y R hR hy using glued_quotient G r hr
  have lower (l : ℕ) (V : D) : rootClass S Γ c b (l + 1) V ^ p.val = rootClass S Γ c b l V := by
    have h := rootClass_add (c := c) (b := b) (S := S) (Γ := Γ) l 1 V
    rwa [pow_one] at h
  have quotient {V : D} (g : V ⟶ U) (k : ℕ) (x : (modSheaf S Γ p.val).obj.obj (op V))
      (hx : rootClass S Γ c b (n + (k + 1)) V ^ p.val ^ n * x =
        ((modSheaf S Γ p.val).obj.map g.op).hom (coefficient S Γ p.val (n + (k + 1)) (op U) r)) :
      rootClass S Γ c b (n + k) V ^ p.val ^ n * x ^ p.val =
        ((modSheaf S Γ p.val).obj.map g.op).hom (coefficient S Γ p.val (n + k) (op U) r) := by
    have h₂ : coefficient S Γ p.val (n + (k + 1)) (op U) r ^ p.val =
        coefficient S Γ p.val (n + k) (op U) r := coefficient_succ S Γ c b (n + k) (op U) r
    have h₁ : rootClass S Γ c b (n + (k + 1)) V ^ p.val = rootClass S Γ c b (n + k) V :=
      lower (n + k) V
    rw [← h₂, map_pow, ← hx, mul_pow, ← h₁, ← pow_mul, ← pow_mul, mul_comm p.val]
  have step (k : ℕ) : y (k + 1) ^ p.val = y k := by
    refine ring_separated (modSheaf S Γ p.val)
      ((ProEtaleSite S).intersection_covering (hR k) (hR (k + 1))) fun V g hg ↦ ?_
    obtain ⟨x, hx, e⟩ := hy k g hg.1
    obtain ⟨x', hx', e'⟩ := hy (k + 1) g hg.2
    change ((modSheaf S Γ p.val).obj.map g.op).hom _ = ((modSheaf S Γ p.val).obj.map g.op).hom _
    rw [map_pow, e, e']
    exact quotient_unique G (ambiguity_bound hp.out.two_le n k) V _ _
      ((quotient g (k + 1) x' hx').trans hx.symm)
  have root (k : ℕ) : rootClass S Γ c b (n + k) U ^ p.val ^ n * y k =
      coefficient S Γ p.val (n + k) (op U) r := by
    refine ring_separated (modSheaf S Γ p.val) (hR k) fun V g hg ↦ ?_
    obtain ⟨x, hx, e⟩ := hy k g hg
    change ((modSheaf S Γ p.val).obj.map g.op).hom _ = ((modSheaf S Γ p.val).obj.map g.op).hom _
    rw [map_mul, map_pow, rootClass_map, e]
    exact quotient g k x hx
  obtain ⟨s, hs⟩ := ofCoefficients S Γ c b U (fun j ↦ y j ^ p.val ^ n) (fun j ↦ by
    rw [← pow_mul, mul_comm, pow_mul, step])
  refine ⟨s, coefficient_ext S Γ p.val fun j ↦ ?_⟩
  have h := congrArg (· ^ p.val ^ n) (root j)
  change _ ^ p.val ^ n = _ ^ p.val ^ n at h
  rw [Nat.add_comm n j, coefficient_add (c := c) (b := b), mul_pow, ← pow_mul,
    mul_comm (p.val ^ n), pow_mul, pow_right_comm, rootClass_add] at h
  rw [map_mul, map_pow, coefficient_rootClass, hs]
  exact h.symm

/-- The coefficients of a multiple of `p♭` are nilpotent: `s_j ^ (p ^ j) = 0`. -/
theorem nilpotent_of_dvd {U : D} (s : (tiltedSheaf S Γ p.val).obj.obj (op U))
    (h : (tiltParameter S Γ c b (primeFlat c)).val (op U) ∣ s) (j : ℕ) :
    coefficient S Γ p.val j (op U) s ^ p.val ^ j = 0 := by
  obtain ⟨e, rfl⟩ := h
  rw [map_mul, coefficient_rootClass, mul_pow, rootClass_pow, zero_mul]

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **The integral error.** Let
`r` be a section of `𝒪̂^+♭` over an arbitrary object `U` with `n`-th coefficient zero, and let
`M < p ^ n`. Then `r = (p♭) ^ M s` for a section `s` of `𝒪̂^+♭` over `U` which is divisible by `p♭`, hence
topologically nilpotent, and `z ^ p - z = s` has a solution over `U`. The solution is minus the
sum of the powers `s ^ (p ^ i)`, which is finite in each coefficient. -/
theorem exists_root_of_coefficient_zero (G : StageGeometry S Γ c b) {U : D} {n M : ℕ}
    (hM : M < p.val ^ n) (r : (tiltedSheaf S Γ p.val).obj.obj (op U))
    (hr : coefficient S Γ p.val n (op U) r = 0) :
    ∃ s z : (tiltedSheaf S Γ p.val).obj.obj (op U),
      r = (tiltParameter S Γ c b (primeFlat c)).val (op U) ^ M * s ∧
      (tiltParameter S Γ c b (primeFlat c)).val (op U) ∣ s ∧
      z ^ p.val - z = s ∧
      ∀ j, coefficient S Γ p.val j (op U) z =
        -∑ i ∈ Finset.range j, coefficient S Γ p.val j (op U) s ^ p.val ^ i := by
  obtain ⟨e, rfl⟩ := dvd_of_coefficient_zero G r hr
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hM
  have hd : (tiltParameter S Γ c b (primeFlat c)).val (op U) ∣
      (tiltParameter S Γ c b (primeFlat c)).val (op U) ^ (k + 1) * e :=
    (dvd_pow_self _ k.succ_ne_zero).mul_right e
  obtain ⟨z, hz, hj⟩ := exists_root_of_nilpotent S Γ c b U _ (nilpotent_of_dvd _ hd)
  exact ⟨_, z, by rw [← mul_assoc, ← pow_add, ← add_assoc, hk], hd, hz, hj⟩

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRootsError
