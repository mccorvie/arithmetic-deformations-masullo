module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Idempotent

/-!
# Frobenius sums in the integral tilted sheaf

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3; BMS §5. Let `𝒪̂^+♭` be the
integral tilted sheaf on a pro-étale site. A section over `U` is a sequence of sections `y n` of
the sheaf of integral functions modulo `p` with `y (n + 1) ^ p = y n`.

* `glue_unique`: local solutions of a problem with a unique solution in a sheaf of rings glue.
* `ofCoefficients`: the section of `𝒪̂^+♭` with prescribed coefficients.
* `exists_root_of_nilpotent`: let `s` be a section of `𝒪̂^+♭` whose `j`-th coefficient satisfies
  `s_j ^ (p ^ j) = 0` for all `j`. Then `z ^ p - z = s` has a solution over the same object. It is
  `z = - ∑ s ^ (p ^ i)`, and the sum is finite in each coefficient.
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

section Glue
variable {E : Type 1} [Category.{0} E] {J : GrothendieckTopology E}

theorem map_comp_apply (F : Eᵒᵖ ⥤ CommRingCat.{1}) {U V W : E} (g : V ⟶ U) (h : W ⟶ V)
    (x : F.obj (op U)) :
    (F.map (h ≫ g).op).hom x = (F.map h.op).hom ((F.map g.op).hom x) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (F.map_comp g.op h.op)) x

/-- Local solutions of a problem in a sheaf of rings glue if the solutions are unique and stable
under restriction. -/
theorem glue_unique (F : Sheaf J CommRingCat.{1}) {U : E} {R : Sieve U} (hR : R ∈ J U)
    (P : ∀ ⦃V : E⦄, (V ⟶ U) → F.obj.obj (op V) → Prop)
    (stable : ∀ ⦃V W : E⦄ (g : V ⟶ U) (h : W ⟶ V) (x : F.obj.obj (op V)), P g x →
      P (h ≫ g) ((F.obj.map h.op).hom x))
    (unique : ∀ ⦃V : E⦄ (g : V ⟶ U) (x y : F.obj.obj (op V)), P g x → P g y → x = y)
    (ex : ∀ ⦃V : E⦄ (g : V ⟶ U), R g → ∃ x, P g x) :
    ∃ x : F.obj.obj (op U), ∀ ⦃V : E⦄ (g : V ⟶ U), R g → P g ((F.obj.map g.op).hom x) := by
  have hs := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((Presheaf.isSheaf_iff_isSheaf_forget J _ (forget CommRingCat)).mp F.property)
  choose x hx using ex
  let x' : Presieve.FamilyOfElements (F.obj ⋙ forget CommRingCat) R.arrows := fun V g hg ↦ x g hg
  have hc : x'.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V W g h hg
    exact unique _ _ _ (hx _ _) (stable g h _ (hx g hg))
  refine ⟨(hs R hR).amalgamate x' hc, fun V g hg ↦ ?_⟩
  have e : (F.obj.map g.op).hom ((hs R hR).amalgamate x' hc) = x g hg :=
    (hs R hR).valid_glue hc g hg
  rw [e]
  exact hx g hg

end Glue

section Sum
variable {A : Type*} [CommRing A] {p : ℕ}

/-- In a ring in which the prime `p` is zero, the `p`-th power map is additive. -/
theorem add_pow_of_zero (hp : p.Prime) (h : (p : A) = 0) (x y : A) :
    (x + y) ^ p = x ^ p + y ^ p := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp x y
  rw [hr, h, zero_mul, zero_mul, zero_mul, add_zero]

/-- The `p`-th power map of a ring in which the prime `p` is zero, as an additive map. -/
private def powerHom (hp : p.Prime) (h : (p : A) = 0) : A →+ A where
  toFun x := x ^ p
  map_zero' := zero_pow hp.ne_zero
  map_add' := add_pow_of_zero hp h

theorem sub_pow_of_zero (hp : p.Prime) (h : (p : A) = 0) (x y : A) :
    (x - y) ^ p = x ^ p - y ^ p := map_sub (powerHom hp h) x y

/-- The `p`-th power of the partial sum `- ∑_{i < N} s ^ (p ^ i)`. -/
theorem neg_sum_pow (hp : p.Prime) (h : (p : A) = 0) (s : A) (N : ℕ) :
    (-∑ i ∈ Finset.range N, s ^ p ^ i) ^ p = -∑ i ∈ Finset.range N, (s ^ p) ^ p ^ i := by
  change powerHom hp h _ = _
  rw [map_neg, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  change (s ^ p ^ i) ^ p = _
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- The partial sum solves the Artin–Schreier equation up to `s ^ (p ^ N)`. -/
theorem neg_sum_root (hp : p.Prime) (h : (p : A) = 0) (s : A) (N : ℕ) :
    (-∑ i ∈ Finset.range N, s ^ p ^ i) ^ p - -∑ i ∈ Finset.range N, s ^ p ^ i =
      s - s ^ p ^ N := by
  rw [neg_sum_pow hp h]
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, pow_one, sub_self]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← pow_mul, ← pow_succ']
    linear_combination ih

end Sum

section Generic
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {p : Nat.Primes} [hp : Fact p.val.Prime]

local notation "D" => ObjectProperty.FullSubcategory (objects S)

/-- The prime `p` is zero in the sheaf of integral functions modulo `p`. -/
theorem mod_prime (V : D) : (p.val : (modSheaf S Γ p.val).obj.obj (op V)) = 0 := by
  have h : modClass S Γ p.val (op V) (p.val : (integralPresheaf S Γ).obj (op V)) =
      modClass S Γ p.val (op V) 0 := (modClass_eq S Γ p.val).mpr (by rw [sub_zero])
  have h' := congrArg ((toMod S Γ p.val).app (op V)).hom h
  rw [map_natCast, map_natCast, map_zero, map_zero] at h'
  exact h'

variable (c : Cyclo p) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

private def coefficientCone (V : D) (y : ℕ → (modSheaf S Γ p.val).obj.obj (op V))
    (hy : ∀ n, y (n + 1) ^ p.val = y n) : Cone (tiltTower S Γ p.val ⋙
      (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj (op V)) ⋙
        forget CommRingCat.{1}) where
  pt := PUnit
  π := NatTrans.ofOpSequence (G := tiltTower S Γ p.val ⋙
      (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj (op V)) ⋙
        forget CommRingCat.{1})
    (fun n ↦ ↾fun _ ↦ y n) (by
      intro n
      ext
      simp only [Functor.comp_map, tiltTower, Functor.ofOpSequence_map_homOfLE_succ]
      exact (hy n).symm.trans (transition_pow S Γ c b (op V) (y (n + 1))).symm)

include c b in
/-- Paper: BMS Definition 5.4(v). A sequence of sections modulo `p` which is compatible under the
`p`-th power map is the sequence of coefficients of a section of the integral tilted sheaf. -/
theorem ofCoefficients (V : D) (y : ℕ → (modSheaf S Γ p.val).obj.obj (op V))
    (hy : ∀ n, y (n + 1) ^ p.val = y n) :
    ∃ x : (tiltedSheaf S Γ p.val).obj.obj (op V), ∀ n, coefficient S Γ p.val n (op V) x = y n := by
  let h := isLimitOfPreserves
    ((sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj (op V)) ⋙
      forget CommRingCat.{1}) (limit.isLimit (tiltTower S Γ p.val))
  exact ⟨h.lift (coefficientCone S Γ c b V y hy) PUnit.unit, fun n ↦
    ConcreteCategory.congr_hom (h.fac (coefficientCone S Γ c b V y hy) (op n)) PUnit.unit⟩

include c b in
/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **The Frobenius sum.**
Let `s` be a section of `𝒪̂^+♭` with `s_j ^ (p ^ j) = 0` for the `j`-th coefficient `s_j`, for all
`j`. There is a section `z` with `z ^ p - z = s` over the same object. Its `j`-th coefficient is
the finite sum `- ∑_{i < j} s_j ^ (p ^ i)`. -/
theorem exists_root_of_nilpotent (V : D) (s : (tiltedSheaf S Γ p.val).obj.obj (op V))
    (hs : ∀ j, coefficient S Γ p.val j (op V) s ^ p.val ^ j = 0) :
    ∃ z : (tiltedSheaf S Γ p.val).obj.obj (op V), z ^ p.val - z = s ∧
      ∀ j, coefficient S Γ p.val j (op V) z =
        -∑ i ∈ Finset.range j, coefficient S Γ p.val j (op V) s ^ p.val ^ i := by
  obtain ⟨z, hz⟩ := ofCoefficients S Γ c b V
    (fun j ↦ -∑ i ∈ Finset.range j, coefficient S Γ p.val j (op V) s ^ p.val ^ i) (by
      intro j
      rw [neg_sum_pow hp.out (mod_prime S Γ V), coefficient_succ S Γ c b, Finset.sum_range_succ,
        hs j, add_zero])
  refine ⟨z, coefficient_ext S Γ p.val fun j ↦ ?_, hz⟩
  rw [map_sub, map_pow, hz, neg_sum_root hp.out (mod_prime S Γ V), hs j, sub_zero]

end Generic
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRootsError
