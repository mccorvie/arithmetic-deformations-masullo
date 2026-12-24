module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Lattice
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Basis_Imports

/-!
# A monomial basis at finite level

BMS Theorem 9.4(iii), p. 70. The finite quotient of exponent groups
indexes a basis even after completion. We lift the coordinates by
completeness, using their uniqueness at every precision.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.KummerTorus

open Ideal AddMonoidAlgebra

section Lifting

variable {p : ℕ} {A B : Type} [CommRing A] [CommRing B]

private theorem limit_exists [IsAdicComplete (span {(p : A)}) A]
    (x : ℕ → A) (hx : ∀ m n, m ≤ n → (p : A) ^ m ∣ x m - x n) :
    ∃ a, ∀ n, (p : A) ^ n ∣ x n - a := by
  obtain ⟨a, ha⟩ := IsPrecomplete.prec (I := span {(p : A)}) inferInstance (f := x)
    (fun {m n} h => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, span_singleton_pow, mem_span_singleton]
      exact hx m n h)
  exact ⟨a, fun n => by
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, span_singleton_pow,
      mem_span_singleton] using ha n⟩

theorem eq_of_dvd (p : ℕ) [IsHausdorff (span {(p : A)}) A]
    {x y : A} (h : ∀ n : ℕ, (p : A) ^ n ∣ x - y) : x = y := by
  apply (IsHausdorff.eq_iff_smodEq (I := span {(p : A)})).mpr
  simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, span_singleton_pow,
    mem_span_singleton] using h

private theorem lift_bijective (p : ℕ) [IsAdicComplete (span {(p : A)}) A]
    [IsHausdorff (span {(p : B)}) B] {ι : Type} (f : (ι → A) → B)
    (h : ∀ k : ℕ, ∀ x y, (p : B) ^ k ∣ f x - f y ↔ ∀ i, (p : A) ^ k ∣ x i - y i)
    (hs : ∀ b k, ∃ x, (p : B) ^ (k : ℕ) ∣ f x - b) :
    Function.Bijective f := by
  constructor
  · intro x y hxy
    exact funext fun i => eq_of_dvd p fun k => (h k x y).mp (by rw [hxy, sub_self]; exact dvd_zero _) i
  intro b
  choose x hx using hs b
  have hc (i : ι) (m n : ℕ) (hmn : m ≤ n) : (p : A) ^ m ∣ x m i - x n i := by
    apply (h m _ _).mp _ i
    simpa only [sub_sub_sub_cancel_right] using
      dvd_sub (hx m) ((pow_dvd_pow (p : B) hmn).trans (hx n))
  choose a ha using fun i => limit_exists (fun k => x k i) (hc i)
  refine ⟨a, eq_of_dvd p fun n => ?_⟩
  simpa only [sub_sub_sub_cancel_left] using
    dvd_sub (hx n) ((h n (x n) a).mpr fun i => ha i n)

end Lifting

section Regroup

variable {ι M N : Type} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
  (R : Type) [CommRing R] (f : M →+ N) (r : ι → N)

/-- Decomposing an exponent as a coset representative plus an element
of the smaller lattice gives a decomposition of every finite sum. -/
theorem regroup (hb : Function.Bijective (fun t : ι × M => f t.2 + r t.1)) :
    Function.Bijective (fun x : ι → AddMonoidAlgebra R M =>
      ∑ i, mapDomainRingHom R f (x i) * single (r i) 1) := by
  classical
  let e := Equiv.ofBijective _ hb
  let E : (ι →₀ AddMonoidAlgebra R M) ≃+ AddMonoidAlgebra R N :=
    (Finsupp.mapRange.addEquiv coeffAddEquiv).trans <|
      Finsupp.curryAddEquiv.symm.trans <|
        (Finsupp.domCongr e).trans coeffAddEquiv.symm
  have hsingle (i : ι) (m : M) (a : R) :
      E (Finsupp.single i (single m a)) = single (f m + r i) a := by
    simp [E, Finsupp.curryAddEquiv, Finsupp.curryEquiv, e]
  have he (x : ι →₀ AddMonoidAlgebra R M) :
      E x = ∑ i, mapDomainRingHom R f (x i) * single (r i) 1 := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
    | single i a =>
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Finsupp.single_eq_of_ne hj])
        (by simp), Finsupp.single_eq_same]
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [Finsupp.single_add, map_add, ha, hb, map_add, add_mul]
      | single m a =>
        rw [hsingle]
        change _ = mapDomain f (single m a) * _
        rw [mapDomain_single, single_mul_single, mul_one]
  have eq : (fun x : ι → AddMonoidAlgebra R M =>
      ∑ i, mapDomainRingHom R f (x i) * single (r i) 1) =
      E ∘ Finsupp.equivFunOnFinite.symm := funext fun x => (he (Finsupp.equivFunOnFinite.symm x)).symm
  rw [eq]
  exact E.bijective.comp Finsupp.equivFunOnFinite.symm.bijective

variable (p : ℕ)

local notation "A" => Torus(p, R, M)
local notation "B" => Torus(p, R, N)

/-- Monomials on a finite set of coset representatives give unique
expansions with coefficients in the smaller completed group ring. -/
theorem regroupComplete (hb : Function.Bijective (fun t : ι × M => f t.2 + r t.1)) :
    Function.Bijective (fun x : ι → A =>
      ∑ i, push p R f (x i) * algebraMap (AddMonoidAlgebra R N) B (single (r i) 1)) := by
  have := complete p (AddMonoidAlgebra R M)
  have := complete p (AddMonoidAlgebra R N)
  let F := fun x : ι → A =>
    ∑ i, push p R f (x i) * algebraMap (AddMonoidAlgebra R N) B (single (r i) 1)
  let G := fun k (x : ι → AddMonoidAlgebra (R ⧸ span {(p : R) ^ (k : ℕ)}) M) =>
    ∑ i, mapDomainRingHom _ f (x i) * single (r i) 1
  have hG (k) : Function.Bijective (G k) := regroup _ f r hb
  have he (k) (x : ι → A) : reduce N p R k (F x) = G k (fun i => reduce M p R k (x i)) := by
    simp only [F, G, map_sum, map_mul, reduce_push, reduce_of, mapRingHom_single, map_one]
  apply lift_bijective p F
  · intro k x y
    rw [← reduce_zero, map_sub, sub_eq_zero, he, he, (hG k).injective.eq_iff, funext_iff]
    simp only [← reduce_zero, map_sub, sub_eq_zero]
  · intro b k
    obtain ⟨y, hy⟩ := (hG k).surjective (reduce N p R k b)
    choose x hx using fun i => reduce_surjective M p R k (y i)
    exact ⟨x, by rw [← reduce_zero, map_sub, sub_eq_zero, he, funext hx, hy]⟩

end Regroup

variable (p d n : ℕ) [hp : Fact p.Prime]

local notation "J" => (Fin d → ZMod (p ^ n))

/-- Representatives in the box [0,p^n)^d, scaled by p^(-n). -/
@[expose] def rep (j : J) : stage p d n := numerators p d n (fun i => (j i).val)

theorem inc_zero (x : Fin d → ℤ) :
    inc p d (Nat.zero_le n) (numerators p d 0 x) = numerators p d n (p ^ n • x) := by
  apply into_injective p d n
  change frac p d 0 x = frac p d n (p ^ n • x)
  simpa only [zero_add] using (frac_add p d 0 n x).symm

theorem cosets :
    Function.Bijective (fun t : J × stage p d 0 =>
      inc p d (Nat.zero_le n) t.2 + rep p d n t.1) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let F := fun t : J × (Fin d → ℤ) => p ^ n • t.2 + fun i => ((t.1 i).val : ℤ)
  have hF : Function.Bijective F := by
    have h (j : J) (x : Fin d → ℤ) (i : Fin d) :
        F (j,x) i = (p ^ n : ℕ) * x i + ((j i).val : ℤ) := by
      dsimp only [F]
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    constructor
    · rintro ⟨a,x⟩ ⟨b,y⟩ hxy
      have hab : a = b := by
        funext i
        have hi := congrArg (fun z : ℤ => (z : ZMod (p ^ n))) (congrFun hxy i)
        rw [h, h] at hi
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
          zero_mul, zero_add, ZMod.natCast_zmod_val] using hi
      subst b
      congr 1
      funext i
      have hi := congrFun hxy i
      rw [h, h] at hi
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne _)) (add_right_cancel hi)
    · intro x
      refine ⟨(fun i => (x i : ZMod (p ^ n)), fun i => x i / (p ^ n : ℕ)), funext fun i => ?_⟩
      rw [h, ZMod.val_intCast, add_comm, Int.emod_add_mul_ediv]
  let e := Equiv.prodCongr (Equiv.refl J) (numerators p d 0).symm.toEquiv
  have eq : (fun t : J × stage p d 0 => inc p d (Nat.zero_le n) t.2 + rep p d n t.1) =
      numerators p d n ∘ F ∘ e := by
    funext t
    obtain ⟨j, x⟩ := t
    obtain ⟨z, rfl⟩ := (numerators p d 0).surjective x
    simp only [Function.comp_apply, F, e, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      inc_zero, rep, map_add]
    rw [show (numerators p d 0).symm.toEquiv (numerators p d 0 z) = z from
      (numerators p d 0).symm_apply_apply z]
  rw [eq]
  exact (numerators p d n).bijective.comp (hF.comp e.bijective)

theorem rank_card : Nat.card J = p ^ (n * d) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [Nat.card_pi]
  simp [Nat.card_eq_fintype_card, ZMod.card, pow_mul]

variable (R : Type) [CommRing R]

local notation "A" => Torus(p, R, stage p d 0)
local notation "B" => Torus(p, R, stage p d n)
local notation "φ" => AlgHom.toRingHom (transition p d R (Nat.zero_le n))

/-- The explicit base algebra structure used for the finite free assertion. -/
@[expose, instance_reducible] def baseAlgebra : Algebra A B := RingHom.toAlgebra φ

/-- Paper: BMS Theorem 9.4(iii), p. 70. The p^(nd) coset monomials
form a basis over the completed integral torus at level zero. -/
def basis : letI := baseAlgebra p d n R
    Module.Basis J A B := by
  letI := baseAlgebra p d n R
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let f : (J → A) →ₗ[A] B := {
    toFun := fun x => ∑ i, φ (x i) * algebraMap (AddMonoidAlgebra R (stage p d n)) B
      (single (rep p d n i) 1)
    map_add' := by intros; simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Finset.mul_sum,
        Algebra.smul_def, mul_assoc]
      rfl }
  exact Module.Basis.ofEquivFun (LinearEquiv.ofBijective f
    (regroupComplete R _ _ p (cosets p d n))).symm

theorem basis_apply (j : J) :
    letI := baseAlgebra p d n R
    basis p d n R j = algebraMap (AddMonoidAlgebra R (stage p d n)) B
      (single (rep p d n j) 1) := by
  let := baseAlgebra p d n R
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  classical
  rw [basis, Module.Basis.coe_ofEquivFun]
  change ∑ i, φ ((Pi.single j 1 : J → A) i) *
      algebraMap (AddMonoidAlgebra R (stage p d n)) B (single (rep p d n i) 1) = _
  rw [Finset.sum_eq_single j (fun i _ hi => by
    rw [Pi.single_eq_of_ne hi, map_zero, zero_mul]) (by simp), Pi.single_eq_same, map_one, one_mul]

theorem finite_free :
    letI := baseAlgebra p d n R
    Module.Finite A B ∧ Module.Free A B := by
  let := baseAlgebra p d n R
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact ⟨Module.Finite.of_basis (basis p d n R), Module.Free.of_basis (basis p d n R)⟩

theorem finrank [Nontrivial A] :
    letI := baseAlgebra p d n R
    Module.finrank A B = p ^ (n * d) := by
  let := baseAlgebra p d n R
  exact (Module.finrank_eq_nat_card_basis (basis p d n R)).trans (rank_card p d n)

end Masullo.Foundations.PrismaticSite.KummerTorus
