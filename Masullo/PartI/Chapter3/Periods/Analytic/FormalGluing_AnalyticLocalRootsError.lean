module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsError_Division
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker

/-!
# Local Artin–Schreier roots from one coefficient

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3; BMS §5. Let `t = p♭` and let
`𝒪̂^♭ = 𝒪̂^+♭[1/t]` be the rational tilted sheaf on a pro-étale site with the properties of
`StageGeometry`. A section of `𝒪̂^♭` is locally `b / t ^ d` with `b` in `𝒪̂^+♭`.

* `IsCoefficientRoot`: the section `x` of `𝒪̂^+♭` solves `x ^ p - t ^ (m (p - 1)) x = t ^ (p m - d) b` in
  the `n`-th coefficient.
* `root_of_coefficientRoot`: if `d ≤ p m < p ^ n`, such an `x` gives a solution of `y ^ p - y = b / t ^ d`
  in `𝒪̂^♭` over the same object, `y = x / t ^ m + z` with `z` in `𝒪̂^+♭`.
* `LocalCoefficientRoots`: the local solutions in one coefficient, for all objects over a given one.
* `localRoots_of_coefficientRoots`: they give local Artin–Schreier roots in `𝒪̂^♭`.
* `circleLocalRoots_of_coefficientRoots`: the case of the perfectoid circle `U∞`.

Scope: the local solution in one coefficient is a hypothesis, and it is not proved here. The coefficient
`n` may depend on the section and its denominator. No other hypothesis is made in the case of the circle.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRootsError
open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.Analytification Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.KummerTorus
open Masullo.Foundations.PrismaticSite.AOmega Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open KummerCircle AnalyticASRoot AnalyticCoker
open scoped NormedField Valued nonZeroDivisors
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Away
variable {E : Type 1} [Category.{0} E] {J : GrothendieckTopology E} [HasSheafify J CommRingCat.{1}]
  (F : Sheaf J CommRingCat.{1}) (s : GlobalSection F.obj)

/-- The given section is invertible in the localized sheaf. -/
theorem away_isUnit (U : E) :
    IsUnit (((toAwaySheaf F s).hom.app (op U)).hom (s.val (op U))) :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (s.val (op U)))
    (s.val (op U))).map ((awayToSheaf F s).app (op U)).hom

theorem away_natural {U V : E} (g : V ⟶ U) (x : F.obj.obj (op U)) :
    ((awaySheaf F s).obj.map g.op).hom (((toAwaySheaf F s).hom.app (op U)).hom x) =
      ((toAwaySheaf F s).hom.app (op V)).hom ((F.obj.map g.op).hom x) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ((toAwaySheaf F s).hom.naturality g.op).symm) x

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. A section of `F[1/s]` is locally of
the form `b / s ^ d` with `b` in `F`. -/
theorem away_denominator [J.WEqualsLocallyBijective CommRingCat.{1}] {U : E}
    (a : (awaySheaf F s).obj.obj (op U)) :
    ∃ R ∈ J U, ∀ ⦃V : E⦄ (g : V ⟶ U), R g → ∃ (d : ℕ) (b : F.obj.obj (op V)),
      ((toAwaySheaf F s).hom.app (op V)).hom (s.val (op V)) ^ d *
        ((awaySheaf F s).obj.map g.op).hom a = ((toAwaySheaf F s).hom.app (op V)).hom b := by
  have : Presheaf.IsLocallySurjective J (awayToSheaf F s) :=
    Presheaf.isLocallySurjective_toSheafify' J (awayPresheaf F.obj s)
  refine ⟨_, Presheaf.imageSieve_mem J (awayToSheaf F s) a, ?_⟩
  rintro V g ⟨e, he⟩
  change ((awayToSheaf F s).app (op V)).hom e = ((awaySheaf F s).obj.map g.op).hom a at he
  change Localization.Away (s.val (op V)) at e
  obtain ⟨d, x, hx⟩ := IsLocalization.Away.surj (s.val (op V)) e
  refine ⟨d, x, ?_⟩
  rw [← he, mul_comm]
  let ψ : Localization.Away (s.val (op V)) →+* (awaySheaf F s).obj.obj (op V) :=
    ((awayToSheaf F s).app (op V)).hom
  have h := congrArg ψ hx
  rw [map_mul, map_pow] at h
  exact h

end Away

section Algebra

/-- The Artin–Schreier root from an approximate integral root, in a ring in which `p = 0` and `t` is a
unit. -/
private theorem root_identity {B : Type*} [CommRing B] {p : ℕ} (hp : p.Prime) (h : (p : B) = 0)
    {t : B} (ht : IsUnit t) {m d : ℕ} (hd : d ≤ p * m) {a b x s z : B} (ha : t ^ d * a = b)
    (hz : z ^ p - z = s)
    (hr : t ^ (p * m - d) * b - (x ^ p - t ^ (m * (p - 1)) * x) = t ^ (p * m) * s) :
    ∃ y, t ^ m * y = x + t ^ m * z ∧ y ^ p - y = a := by
  obtain ⟨u, rfl⟩ := ht
  refine ⟨↑(u⁻¹ ^ m) * x + z, ?_, ?_⟩
  · rw [mul_add, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel,
      Units.val_one, one_mul]
  · refine ((u ^ (p * m)).isUnit.mul_right_inj).mp ?_
    have e₁ : ((u ^ (p * m) : Bˣ) : B) * (↑(u⁻¹ ^ m) * x) ^ p = x ^ p := by
      rw [mul_pow, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← pow_mul,
        mul_comm m p, inv_pow, mul_inv_cancel, Units.val_one, one_mul]
    have e₂ : ((u ^ (p * m) : Bˣ) : B) * (↑(u⁻¹ ^ m) * x) = (u : B) ^ (m * (p - 1)) * x := by
      have hm : p * m = m * (p - 1) + m := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le, mul_comm]
      rw [← mul_assoc, ← Units.val_mul, hm, pow_add, mul_assoc, inv_pow, mul_inv_cancel, mul_one,
        Units.val_pow_eq_pow_val]
    have e₃ : (u : B) ^ (p * m) * a = (u : B) ^ (p * m - d) * b := by
      rw [← ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
    rw [add_pow_of_zero hp h]
    have e₄ : ((u ^ (p * m) : Bˣ) : B) = (u : B) ^ (p * m) := Units.val_pow_eq_pow_val _ _
    rw [e₄] at e₁ e₂ ⊢
    linear_combination e₁ - e₂ - e₃ + (u : B) ^ (p * m) * hz - hr

end Algebra

section Generic
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {p : Nat.Primes} [hp : Fact p.val.Prime] {c : Cyclo p}
  {b₀ : 𝒪[c.C] →+* Γ.obj (op (⊤_ C))}

local notation "D" => ObjectProperty.FullSubcategory (objects S)

variable (S Γ c b₀) in
/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. The section `x` of `𝒪̂^+♭` solves
the integral equation `x ^ p - t ^ (m (p - 1)) x = t ^ (p m - d) b` in the `n`-th coefficient, where
`t = p♭`. -/
@[expose] def IsCoefficientRoot (V : D) (b : (tiltedSheaf S Γ p.val).obj.obj (op V)) (d m n : ℕ)
    (x : (tiltedSheaf S Γ p.val).obj.obj (op V)) : Prop :=
  coefficient S Γ p.val n (op V)
      (x ^ p.val - (tiltParameter S Γ c b₀ (primeFlat c)).val (op V) ^ (m * (p.val - 1)) * x) =
    coefficient S Γ p.val n (op V)
      ((tiltParameter S Γ c b₀ (primeFlat c)).val (op V) ^ (p.val * m - d) * b)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The equation in one coefficient in
terms of integral functions. Let `f` represent the `n`-th coefficient of `t ^ (p m - d) b`, and let `g` be
a root modulo `p` of `X ^ p - w ^ (m (p - 1)) X - f` with `w ^ (p ^ n) = p`. Any section `x` of `𝒪̂^+♭` whose
`n`-th coefficient is the class of `g` is a solution in the `n`-th coefficient. -/
theorem isCoefficientRoot_of_function {V : D} {b : (tiltedSheaf S Γ p.val).obj.obj (op V)}
    {d m n : ℕ} {x : (tiltedSheaf S Γ p.val).obj.obj (op V)} (f g : (integralPresheaf S Γ).obj (op V))
    (hf : classHom S Γ p V f = coefficient S Γ p.val n (op V)
      ((tiltParameter S Γ c b₀ (primeFlat c)).val (op V) ^ (p.val * m - d) * b))
    (hg : classHom S Γ p V g = coefficient S Γ p.val n (op V) x)
    (h : (p.val : (integralPresheaf S Γ).obj (op V)) ∣
      g ^ p.val - proScalar S Γ c b₀ V (primeRoots c n) ^ (m * (p.val - 1)) * g - f) :
    IsCoefficientRoot S Γ c b₀ V b d m n x := by
  obtain ⟨e, he⟩ := h
  have h' := congrArg (classHom S Γ p V) he
  rw [map_mul, map_natCast, mod_prime, zero_mul, map_sub, sub_eq_zero, map_sub, map_mul, map_pow,
    map_pow, hf, hg] at h'
  rw [IsCoefficientRoot, map_sub, map_mul, map_pow, map_pow, coefficient_rootClass, rootClass]
  exact h'

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **One coefficient suffices.** Let
`t ^ d a = b` with `a` in `𝒪̂^♭` and `b` in `𝒪̂^+♭` over an arbitrary object `V`, and let `d ≤ p m < p ^ n`. If
`x` in `𝒪̂^+♭` solves `x ^ p - t ^ (m (p - 1)) x = t ^ (p m - d) b` in the `n`-th coefficient, then
`y ^ p - y = a` has a solution `y` in `𝒪̂^♭` over `V`, and `t ^ m y = x + t ^ m z` with `z` in `𝒪̂^+♭`. -/
theorem root_of_coefficientRoot (G : StageGeometry S Γ c b₀) {V : D} {d m n : ℕ} (hd : d ≤ p.val * m)
    (hn : p.val * m < p.val ^ n) (a : (rationalTilt S Γ c b₀ (primeFlat c)).obj.obj (op V))
    (b x : (tiltedSheaf S Γ p.val).obj.obj (op V))
    (ha : ((toRationalTilt S Γ c b₀ (primeFlat c)).hom.app (op V)).hom
        ((tiltParameter S Γ c b₀ (primeFlat c)).val (op V)) ^ d * a =
      ((toRationalTilt S Γ c b₀ (primeFlat c)).hom.app (op V)).hom b)
    (hx : IsCoefficientRoot S Γ c b₀ V b d m n x) :
    ∃ (y : (rationalTilt S Γ c b₀ (primeFlat c)).obj.obj (op V))
      (z : (tiltedSheaf S Γ p.val).obj.obj (op V)),
      ((toRationalTilt S Γ c b₀ (primeFlat c)).hom.app (op V)).hom
          ((tiltParameter S Γ c b₀ (primeFlat c)).val (op V)) ^ m * y =
        ((toRationalTilt S Γ c b₀ (primeFlat c)).hom.app (op V)).hom
          (x + (tiltParameter S Γ c b₀ (primeFlat c)).val (op V) ^ m * z) ∧
      y ^ p.val - y = a := by
  obtain ⟨s, z, hr, -, hz, -⟩ := exists_root_of_coefficient_zero G hn
    ((tiltParameter S Γ c b₀ (primeFlat c)).val (op V) ^ (p.val * m - d) * b -
      (x ^ p.val - (tiltParameter S Γ c b₀ (primeFlat c)).val (op V) ^ (m * (p.val - 1)) * x))
    (by rw [map_sub, hx, sub_self])
  let φ := ((toRationalTilt S Γ c b₀ (primeFlat c)).hom.app (op V)).hom
  have hr' := congrArg φ hr
  have hz' := congrArg φ hz
  rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow] at hr'
  rw [map_sub, map_pow] at hz'
  obtain ⟨y, hy, h⟩ := root_identity hp.out (rationalTilt_prime G (op V))
    (away_isUnit (tiltedSheaf S Γ p.val) (tiltParameter S Γ c b₀ (primeFlat c)) V) hd ha hz' hr'
  refine ⟨y, z, ?_, h⟩
  rw [map_add, map_mul, map_pow]
  exact hy

variable (S Γ c b₀) in
/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **Local solutions in one
coefficient over `V`.** For every object `U` over `V`, every section `b` of `𝒪̂^+♭` over `U` and every exponent
`d` there are `m` and `n` with `d ≤ p m < p ^ n` such that `x ^ p - t ^ (m (p - 1)) x = t ^ (p m - d) b` has
solutions in the `n`-th coefficient on a covering of `U`. This is a hypothesis of the theorems below. -/
@[expose] def LocalCoefficientRoots (V : D) : Prop :=
  ∀ ⦃U : D⦄ (_ : U ⟶ V) (b : (tiltedSheaf S Γ p.val).obj.obj (op U)) (d : ℕ),
    ∃ m n : ℕ, d ≤ p.val * m ∧ p.val * m < p.val ^ n ∧
      ∃ R ∈ ProEtaleSite S U, ∀ ⦃W : D⦄ (g : W ⟶ U), R g →
        ∃ x, IsCoefficientRoot S Γ c b₀ W (((tiltedSheaf S Γ p.val).obj.map g.op).hom b) d m n x

/-- The local solutions in one coefficient, for a choice of `m ≥ 1` with `d ≤ p m` and of one `n` with
`2 p m < p ^ n` which depend only on `d`. -/
theorem localCoefficientRoots_of_choice (V : D) (m n : ℕ → ℕ)
    (hm : ∀ d, 1 ≤ m d ∧ d ≤ p.val * m d) (hn : ∀ d, 2 * (p.val * m d) < p.val ^ n d)
    (H : ∀ ⦃U : D⦄ (_ : U ⟶ V) (b : (tiltedSheaf S Γ p.val).obj.obj (op U)) (d : ℕ),
      ∃ R ∈ ProEtaleSite S U, ∀ ⦃W : D⦄ (g : W ⟶ U), R g → ∃ x, IsCoefficientRoot S Γ c b₀ W
        (((tiltedSheaf S Γ p.val).obj.map g.op).hom b) d (m d) (n d) x) :
    LocalCoefficientRoots S Γ c b₀ V := fun _ f b d ↦
  ⟨m d, n d, (hm d).2, lt_of_le_of_lt (Nat.le_mul_of_pos_left _ two_pos) (hn d), H f b d⟩

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **Local Artin–Schreier roots from
one coefficient.** If the integral equations have local solutions in one coefficient over all objects over
`V`, then for every object `U` over `V` and every section `a` of `𝒪̂^♭` over `U` the equation `y ^ p - y = a`
has a solution in `𝒪̂^♭` on a covering of `U`. -/
theorem localRoots_of_coefficientRoots (G : StageGeometry S Γ c b₀) {V : D}
    (H : LocalCoefficientRoots S Γ c b₀ V) ⦃U : D⦄ (f : U ⟶ V)
    (a : (rationalTilt S Γ c b₀ (primeFlat c)).obj.obj (op U)) :
    ∃ R ∈ ProEtaleSite S U, ∀ ⦃W : D⦄ (g : W ⟶ U), R g →
      ∃ y : (rationalTilt S Γ c b₀ (primeFlat c)).obj.obj (op W),
        y ^ p.val - y = ((rationalTilt S Γ c b₀ (primeFlat c)).obj.map g.op).hom a := by
  obtain ⟨R, hR, hl⟩ := away_denominator (tiltedSheaf S Γ p.val)
    (tiltParameter S Γ c b₀ (primeFlat c)) a
  refine covering_trans ?_ hR fun W g hg ↦ ?_
  · rintro W X g h ⟨y, hy⟩
    refine ⟨((rationalTilt S Γ c b₀ (primeFlat c)).obj.map h.op).hom y, ?_⟩
    rw [map_comp_apply, ← hy, map_sub, map_pow]
  · obtain ⟨d, b, hb⟩ := hl g hg
    obtain ⟨m, n, hd, hn, R', hR', h'⟩ := H (g ≫ f) b d
    refine ⟨R', hR', fun X h hh ↦ ?_⟩
    obtain ⟨x, hx⟩ := h' h hh
    have e := congrArg ((rationalTilt S Γ c b₀ (primeFlat c)).obj.map h.op).hom hb
    have e₁ := away_natural (tiltedSheaf S Γ p.val) (tiltParameter S Γ c b₀ (primeFlat c)) h
      ((tiltParameter S Γ c b₀ (primeFlat c)).val (op W))
    rw [GlobalSection.map_val] at e₁
    obtain ⟨y, -, -, hy⟩ := root_of_coefficientRoot G hd hn
      (((rationalTilt S Γ c b₀ (primeFlat c)).obj.map h.op).hom
        (((rationalTilt S Γ c b₀ (primeFlat c)).obj.map g.op).hom a)) _ x (by
          refine Eq.trans ?_ (e.trans (away_natural _ _ h b))
          refine Eq.trans ?_ (map_mul _ _ _).symm
          refine congrArg (· * _) ?_
          exact (congrArg (· ^ d) e₁.symm).trans (map_pow _ _ _).symm) hx
    exact ⟨y, hy.trans (map_comp_apply _ g h a).symm⟩

end Generic

section Circle
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
attribute [local instance] KummerTorus.nonunit cycloGeometry

local notation "Dc" => fibreTest c circleRing
local notation "Pro" => ProEtale.analyticTopology (Test.space Dc) (test_noetherian Dc)
local notation "Sc" => analyticData (Test.space Dc) (test_noetherian Dc)
local notation "Γc" => analyticPlus (Test.space Dc)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **Local Artin–Schreier roots over
the perfectoid circle from one coefficient.** Suppose that over all objects over `U∞` the integral equations
`x ^ p - t ^ (m (p - 1)) x = t ^ (p m - d) b` have local solutions in one coefficient `n` with
`d ≤ p m < p ^ n`. Then for every object `U` over `U∞` and every section `a` of `𝒪̂^♭` over `U` the equation
`y ^ p - y = a` has a solution in `𝒪̂^♭` on a covering of `U`. -/
theorem circleLocalRoots_of_coefficientRoots
    (H : LocalCoefficientRoots Sc Γc c (circleScalars c) (circleCover c))
    ⦃U : ProEtale.AnalyticProEtale (Test.space Dc) (test_noetherian Dc)⦄ (f : U ⟶ circleCover c)
    (a : (circleRational c).obj.obj (op U)) :
    ∃ R ∈ Pro U, ∀ ⦃W : ProEtale.AnalyticProEtale (Test.space Dc) (test_noetherian Dc)⦄ (g : W ⟶ U),
      R g → ∃ y : (circleRational c).obj.obj (op W),
        y ^ p.val - y = ((circleRational c).obj.map g.op).hom a :=
  localRoots_of_coefficientRoots (circle_stageGeometry c) H f a

end Circle
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRootsError
