module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Kernel
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Parameter
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Evaluation

/-!
# Integral functions and scalars on the pro-étale site

Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 Theorem 9.3; BMS §5. Preparations for the
idempotents of the rational tilted sheaf `𝒪̂^♭ = 𝒪̂^+♭[1/p♭]`.

* `dvd_of_approximate`: a solution `x` of `x ^ 2 = w ^ N x` modulo `w ^ P` with `w ^ N x` divisible by a
  power of `w` with exponent larger than `2 N` satisfies `w ^ N x = 0` modulo `w ^ P`.
* `StageGeometry`: the properties of the integral functions on the objects of the étale site which
  are used. They are proved for analytic adic spaces in `FormalGluing_AnalyticCoker_Geometry`.
* `StageGeometry.pro_root`, `StageGeometry.pro_split`, `StageGeometry.pro_empty`: the same
  properties on the objects of the pro-étale site.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker
open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity
open AnalyticASRoot
open scoped NormedField Valued nonZeroDivisors
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Algebra
variable {B : Type*} [CommRing B]

/-- One step in the improvement of divisibility for an approximate idempotent. -/
private theorem dvd_step {w x h y : B} (hw : w ∈ B⁰) {P N a : ℕ} (ha : 2 * N < a) (haP : a < P)
    (h₁ : x ^ 2 - w ^ N * x = w ^ P * h) (h₂ : x * w ^ N = w ^ a * y) : w ∣ y := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * N + k + 1 := ⟨a - 2 * N - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, P = 2 * N + k + 1 + l + 1 := ⟨P - (2 * N + k + 1) - 1, by omega⟩
  have e : w ^ (2 * N + (2 * N + k + 1)) * y =
      w ^ (2 * N + (2 * N + k + 1)) * (w * (w ^ k * y ^ 2 - w ^ l * h)) := by
    have e₁ : w ^ (2 * N) * (x ^ 2 - w ^ N * x) = w ^ (2 * N) * (w ^ (2 * N + k + 1 + l + 1) * h) :=
      congrArg _ h₁
    have e₂ : w ^ (2 * N) * (x ^ 2 - w ^ N * x) =
        (x * w ^ N) ^ 2 - w ^ (2 * N) * (x * w ^ N) := by ring
    rw [e₂, h₂] at e₁
    linear_combination -e₁
  exact ⟨_, (mem_nonZeroDivisors_iff_right.mp (pow_mem hw _) |> fun hz ↦
    sub_eq_zero.mp (hz _ (by rw [mul_comm, mul_sub, e, sub_self])))⟩

/-- Let `x ^ 2 = w ^ N x` modulo `w ^ P`. If `w ^ a` divides `w ^ N x` for an exponent `a` larger than
`2 N`, then `w ^ P` divides `w ^ N x`. -/
theorem dvd_of_approximate {w x h : B} (hw : w ∈ B⁰) {P N a : ℕ} (ha : 2 * N < a) (haP : a ≤ P)
    (h₁ : x ^ 2 - w ^ N * x = w ^ P * h) (h₂ : w ^ a ∣ x * w ^ N) : w ^ P ∣ x * w ^ N := by
  have H (j : ℕ) (hj : a ≤ j) : j ≤ P → w ^ j ∣ x * w ^ N := by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ ↦ h₂
    | succ j hj ih =>
      intro hP
      obtain ⟨y, hy⟩ := ih (Nat.le_of_succ_le hP)
      obtain ⟨z, rfl⟩ := dvd_step hw (ha.trans_le hj) hP h₁ hy
      exact ⟨z, by rw [hy, pow_succ, mul_assoc]⟩
  exact H P haP le_rfl

end Algebra

section Generic
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

local notation "D" => ObjectProperty.FullSubcategory (objects S)

/-- The integers of `C` as functions on an object of the étale site. -/
@[expose] def stageScalar (W : C) : 𝒪[c.C] →+* Γ.obj (op W) :=
  (Γ.map (terminal.from W).op).hom.comp b

/-- The integers of `C` as functions on an object of the pro-étale site. -/
@[expose] def proScalar (V : D) : 𝒪[c.C] →+* (integralPresheaf S Γ).obj (op V) := (constantAt S Γ V).hom.comp b

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 Theorem 9.3. The properties of the integral
functions on the objects of the étale site which are used for the idempotents of `𝒪̂^♭`. -/
structure StageGeometry : Prop where
  /-- Divisibility by `p` is local. -/
  testable : Testable S Γ (p.val : Γ.obj (op (⊤_ C)))
  /-- The prime `p` is regular. -/
  regular : ∀ i, (p.val : Γ.obj i) ∈ (Γ.obj i)⁰
  /-- The integral functions are root closed for the scalars. -/
  root : ∀ (W : C) (z : Γ.obj (op W)) (x : 𝒪[c.C]) (q : ℕ),
    (∃ k : ℕ, x ∣ (p.val : 𝒪[c.C]) ^ k) → q ≠ 0 →
    stageScalar Γ c b W x ^ q ∣ z ^ q → stageScalar Γ c b W x ∣ z
  /-- If `p` divides `f (x - f)`, the object is covered by the parts on which `p` divides `f x`
  and `(x - f) x`. -/
  split : ∀ (W : C) (f : Γ.obj (op W)) (x : 𝒪[c.C]),
    (p.val : Γ.obj (op W)) ∣ f * (stageScalar Γ c b W x - f) →
      ∃ R ∈ EtaleSite S W, ∀ ⦃V : C⦄ (g : V ⟶ W), R g →
        (p.val : Γ.obj (op V)) ∣ (Γ.map g.op).hom (f * stageScalar Γ c b W x) ∨
          (p.val : Γ.obj (op V)) ∣
            (Γ.map g.op).hom ((stageScalar Γ c b W x - f) * stageScalar Γ c b W x)
  /-- The prime `p` is a unit only on an empty object. -/
  empty : ∀ W : C, IsUnit (p.val : Γ.obj (op W)) → (⊥ : Sieve W) ∈ EtaleSite S W

variable {S Γ c b}

theorem proScalar_map {U V : D} (g : V ⟶ U) (x : 𝒪[c.C]) :
    ((integralPresheaf S Γ).map g.op).hom (proScalar S Γ c b U x) = proScalar S Γ c b V x :=
  constantAt_map_apply S Γ g (b x)

theorem stageMap_scalar {U : D} {W : C} (g : U ⟶ (ν S).obj W) (x : 𝒪[c.C]) :
    (stageMap S Γ g).hom (stageScalar Γ c b W x) = proScalar S Γ c b U x :=
  constantAt_stage_apply S Γ g (b x)

/-- Root closure on objects of the pro-étale site. -/
theorem StageGeometry.pro_root (G : StageGeometry S Γ c b) {U : D} (z : (integralPresheaf S Γ).obj (op U)) {x : 𝒪[c.C]} {q : ℕ}
    (hx : ∃ k : ℕ, x ∣ (p.val : 𝒪[c.C]) ^ k) (hq : q ≠ 0) (h : proScalar S Γ c b U x ^ q ∣ z ^ q) :
    proScalar S Γ c b U x ∣ z := by
  obtain ⟨I, _, _, A, -⟩ := Stages.of_mem S U.property
  obtain ⟨i, y, rfl⟩ := stage_exists S Γ A z
  let σ (j : I) := (stageMap S Γ (leg S A j)).hom
  have h' : (stageMap S Γ (leg S A i)).hom (stageScalar Γ c b _ x ^ q) ∣
      (stageMap S Γ (leg S A i)).hom (y ^ q) := by
    rw [map_pow, map_pow, stageMap_scalar]
    exact h
  obtain ⟨j, r, hj⟩ := stage_divides S Γ A _ _ h'
  have e : (Γ.map (A.F.map r).op).hom (stageScalar Γ c b _ x) = stageScalar Γ c b _ x := by
    refine (ConcreteCategory.congr_hom (Γ.map_comp _ _) (b x)).symm.trans ?_
    exact congrArg (fun t ↦ (Γ.map (Quiver.Hom.op t)).hom (b x)) (terminal.hom_ext _ _)
  change (Γ.map (A.F.map r).op).hom _ ∣ (Γ.map (A.F.map r).op).hom _ at hj
  rw [map_pow, map_pow, e] at hj
  have hd := map_dvd (stageMap S Γ (leg S A j)).hom (G.root _ _ x q hx hq hj)
  rw [stageMap_scalar] at hd
  refine hd.trans (dvd_of_eq ?_)
  refine (stageMap_target_apply S Γ (leg S A j) (A.F.map r) y).trans ?_
  rw [leg_comp]

/-- The sieve on an object of the pro-étale site given by a sieve on a stage. -/
private theorem pull_cover {U : D} {W : C} (g : U ⟶ (ν S).obj W) {R : Sieve W}
    (hR : R ∈ EtaleSite S W) : ((R.functorPushforward (ν S)).pullback g) ∈ ProEtaleSite S U :=
  (ProEtaleSite S).pullback_stable g ((ν_coverPreserving S).cover_preserve hR)

/-- The prime `p` is a unit only on an empty object of the pro-étale site. -/
theorem StageGeometry.pro_empty (G : StageGeometry S Γ c b) {U : D}
    (h : IsUnit (p.val : (integralPresheaf S Γ).obj (op U))) : (⊥ : Sieve U) ∈ ProEtaleSite S U := by
  obtain ⟨I, _, _, A, -⟩ := Stages.of_mem S U.property
  obtain ⟨i⟩ : Nonempty I := IsCofiltered.nonempty
  have h' : (stageMap S Γ (leg S A i)).hom (p.val : Γ.obj (op (A.F.obj i))) ∣
      (stageMap S Γ (leg S A i)).hom 1 := by
    rw [map_natCast, map_one]
    exact h.dvd
  obtain ⟨j, r, hj⟩ := stage_divides S Γ A _ _ h'
  change (Γ.map (A.F.map r).op).hom _ ∣ (Γ.map (A.F.map r).op).hom _ at hj
  rw [map_one, map_natCast] at hj
  refine (ProEtaleSite S).superset_covering ?_
    (pull_cover (leg S A j) (G.empty _ (isUnit_of_dvd_one hj)))
  rintro V f ⟨_, _, _, hf, -⟩
  exact hf

/-- The covering by the two parts on objects of the pro-étale site. -/
theorem StageGeometry.pro_split (G : StageGeometry S Γ c b) {U : D} (f : (integralPresheaf S Γ).obj (op U)) (x : 𝒪[c.C])
    (h : (p.val : (integralPresheaf S Γ).obj (op U)) ∣ f * (proScalar S Γ c b U x - f)) :
    ∃ R ∈ ProEtaleSite S U, ∀ ⦃V : D⦄ (g : V ⟶ U), R g →
      (p.val : (integralPresheaf S Γ).obj (op V)) ∣ ((integralPresheaf S Γ).map g.op).hom (f * proScalar S Γ c b U x) ∨
        (p.val : (integralPresheaf S Γ).obj (op V)) ∣ ((integralPresheaf S Γ).map g.op).hom
          ((proScalar S Γ c b U x - f) * proScalar S Γ c b U x) := by
  obtain ⟨I, _, _, A, -⟩ := Stages.of_mem S U.property
  obtain ⟨i, y, rfl⟩ := stage_exists S Γ A f
  have h' : (stageMap S Γ (leg S A i)).hom (p.val : Γ.obj (op (A.F.obj i))) ∣
      (stageMap S Γ (leg S A i)).hom (y * (stageScalar Γ c b _ x - y)) := by
    rw [map_natCast, map_mul, map_sub, stageMap_scalar]
    exact h
  obtain ⟨j, r, hj⟩ := stage_divides S Γ A _ _ h'
  have e : (Γ.map (A.F.map r).op).hom (stageScalar Γ c b _ x) = stageScalar Γ c b _ x := by
    refine (ConcreteCategory.congr_hom (Γ.map_comp _ _) (b x)).symm.trans ?_
    exact congrArg (fun t ↦ (Γ.map (Quiver.Hom.op t)).hom (b x)) (terminal.hom_ext _ _)
  change (Γ.map (A.F.map r).op).hom _ ∣ (Γ.map (A.F.map r).op).hom _ at hj
  rw [map_natCast, map_mul, map_sub, e] at hj
  have hy : (stageMap S Γ (leg S A j)).hom ((Γ.map (A.F.map r).op).hom y) =
      (stageMap S Γ (leg S A i)).hom y := by
    refine (stageMap_target_apply S Γ (leg S A j) (A.F.map r) y).trans ?_
    rw [leg_comp]
  generalize (Γ.map (A.F.map r).op).hom y = z at hj hy
  obtain ⟨R, hR, hl⟩ := G.split _ z x hj
  refine ⟨_, pull_cover (leg S A j) hR, ?_⟩
  rintro V g ⟨W, k, l, hk, hg⟩
  have move (t : Γ.obj (op (A.F.obj j))) :
      ((integralPresheaf S Γ).map g.op).hom ((stageMap S Γ (leg S A j)).hom t) =
        (stageMap S Γ l).hom ((Γ.map k.op).hom t) := by
    refine (stageMap_source_apply S Γ g (leg S A j) t).trans ?_
    rw [hg]
    exact (stageMap_target_apply S Γ l k t).symm
  change (p.val : (integralPresheaf S Γ).obj (op V)) ∣ ((integralPresheaf S Γ).map g.op).hom
      ((stageMap S Γ (leg S A i)).hom y * _) ∨ (p.val : (integralPresheaf S Γ).obj (op V)) ∣
        ((integralPresheaf S Γ).map g.op).hom ((_ - (stageMap S Γ (leg S A i)).hom y) * _)
  rw [← hy, ← stageMap_scalar (b := b) (leg S A j) x, ← map_mul, ← map_sub, ← map_mul, move, move]
  exact (hl k hk).imp
    (fun h ↦ (dvd_of_eq (map_natCast _ _).symm).trans (map_dvd (stageMap S Γ l).hom h))
    (fun h ↦ (dvd_of_eq (map_natCast _ _).symm).trans (map_dvd (stageMap S Γ l).hom h))

end Generic
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker
