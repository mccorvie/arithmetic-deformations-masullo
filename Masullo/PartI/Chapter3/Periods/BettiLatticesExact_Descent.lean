module

public import Masullo.AppendixA.SingularComparison.ElementaryDivisors
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodFlat
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_Descent_Imports

/-!
# Descent of the period comparisons

Paper: Complete proof of Theorem I.3.5.3.2, pp. 103–104.

The local comparisons over `A_inf[1/μ]` give equality of Fitting ideals over
`L = ℤ[1/N]((h))` by joint faithful flatness. The PID classification then gives
an isomorphism over `L`. No descent datum on the local isomorphisms is needed.

Finiteness of the Betti module over `L` is proved here from the local hypotheses.
This avoids assuming a finite cellular model or using the later finiteness
argument in Appendix A, which itself uses Theorem I.3.5.3.2.

* At one prime the local generators bound the denominators of rational
  functionals at that prime. A singular class killed by all integral functionals
  satisfies a family of recurrences modulo coboundaries. If the class had
  infinite order, the recurrences would inject the subsets of ℕ into ℚ.
  Thus the kernel of evaluation into the double dual is torsion.
* The image of evaluation is finitely generated. To the generators modulo
  torsion add local generators at the finitely many primes dividing a uniform
  annihilator of the integer torsion of the crystalline module. Flatness
  preserves this bound and joint faithfulness detects that the generators suffice.
* `comparison_of_etale` takes the two geometric inputs separately, using
  the actual inverse limit of cohomology with finite constant coefficients.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices

section Recurrence

-- Using factorials makes the cokernel of this operator divisible by every integer.
private def step (b : ℤ) (n : ℕ) : ℤ := b * (n.factorial : ℤ)

private def difference (b : ℤ) : (ℕ → ℤ) →ₗ[ℤ] (ℕ → ℤ) where
  toFun u n := u n - step b n * u (n + 1)
  map_add' u v := by ext n; simp only [Pi.add_apply]; ring
  map_smul' r u := by ext n; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem dvd_step (b m : ℤ) (hm : m ≠ 0) (n : ℕ) (hn : m.natAbs ≤ n) :
    m ∣ step b n :=
  dvd_mul_of_dvd_right (Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr
    (Nat.dvd_factorial (Int.natAbs_pos.mpr hm) hn))) _

private theorem difference_injective (b : ℤ) : Function.Injective (difference b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have h (n : ℕ) : u n = step b n * u (n + 1) := sub_eq_zero.mp (congrFun hu n)
  ext n
  let m := (u n).natAbs + 1
  have hd (k : ℕ) : u (n + k) ∣ u n := by
    induction k with
    | zero => exact dvd_refl _
    | succ k ih => exact dvd_trans (h (n + k) ▸ dvd_mul_left _ _ : u (n + k + 1) ∣ u (n + k)) ih
  have hd' : (m : ℤ) ∣ u n := by
    apply dvd_trans _ (hd m)
    rw [h (n + m)]
    exact dvd_mul_of_dvd_left (dvd_step b m (by unfold m; omega) _ (by omega)) _
  exact by_contra fun hn => by have := Int.natAbs_le_of_dvd_ne_zero hd' hn; unfold m at this; omega

private theorem difference_injective_cokernel (b : ℤ) :
    Module.Injective ℤ ((ℕ → ℤ) ⧸ LinearMap.range (difference b)) := by
  let K := LinearMap.range (difference b)
  suffices DivisibleBy ((ℕ → ℤ) ⧸ K) ℤ from (Module.Baer.of_divisible _).injective
  apply divisibleByOfSMulRightSurj
  intro m hm x
  obtain ⟨a, rfl⟩ := K.mkQ_surjective x
  have solve (k : ℕ) (hk : k ≤ m.natAbs) :
      ∃ u : ℕ → ℤ, ∀ n ≥ k, m ∣ a n - difference b u n := by
    induction hk using Nat.decreasingInduction with
    | self =>
      refine ⟨a, fun n hn => ?_⟩
      change m ∣ a n - (a n - step b n * a (n + 1))
      rw [sub_sub_cancel]
      exact dvd_mul_of_dvd_left (dvd_step b m hm n hn) _
    | of_succ k _ ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨Function.update u k (a k + step b k * u (k + 1)), fun n hn => ?_⟩
      simp only [difference, LinearMap.coe_mk, AddHom.coe_mk, Function.update_of_ne
        (show n + 1 ≠ k by omega)]
      rcases hn.eq_or_lt with rfl | h
      · rw [Function.update_self, add_sub_cancel_right, sub_self]
        exact dvd_zero _
      · rw [Function.update_of_ne h.ne']
        exact hu n h
  obtain ⟨u, hu⟩ := solve 0 (Nat.zero_le _)
  choose v hv using fun n => hu n (Nat.zero_le _)
  refine ⟨K.mkQ v, ?_⟩
  change m • K.mkQ v = _
  rw [← map_smul]
  apply (Submodule.Quotient.eq K).mpr
  exact ⟨-u, by rw [map_neg]; ext n; simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, ← hv]; abel⟩

/-- For a functional on the image of a boundary map the recurrence can be solved
modulo restrictions of functionals on the codomain. -/
private theorem solve_functional {U W : Type} [AddCommGroup U] [mu : Module ℤ U] [AddCommGroup W] [mw : Module ℤ W]
    [Module.Projective ℤ W] (d : U →ₗ[ℤ] W) (f : U →ₗ[ℤ] ℤ) (hf : d.ker ≤ f.ker)
    (b : ℤ) (a : ℕ → ℤ) :
    ∃ v : ℕ → U →ₗ[ℤ] ℤ, (∀ n, d.ker ≤ (v n).ker) ∧
      ∀ n, ∃ w : W →ₗ[ℤ] ℤ, v n - step b n • v (n + 1) = a n • f - w.comp d := by
  obtain rfl : mu = AddCommGroup.toIntModule U := Subsingleton.elim _ _
  obtain rfl : mw = AddCommGroup.toIntModule W := Subsingleton.elim _ _
  let K := LinearMap.range (difference b)
  have : Module.Injective ℤ ((ℕ → ℤ) ⧸ K) := difference_injective_cokernel b
  let F := (LinearMap.toSpanSingleton ℤ (ℕ → ℤ) a).comp f
  let g := (d.ker.liftQ F (hf.trans (f.ker_le_ker_comp _))).comp
    d.quotKerEquivRange.symm.toLinearMap
  obtain ⟨G, hG⟩ := Module.Injective.extension_property ℤ _ _ _ d.range.subtype
    d.range.injective_subtype (K.mkQ.comp g)
  obtain ⟨w, hw⟩ := Module.projective_lifting_property K.mkQ G K.mkQ_surjective
  have h (x : U) : F x - w (d x) ∈ K := by
    apply (Submodule.Quotient.eq K).mp
    change K.mkQ (F x) = (K.mkQ.comp w) (d.range.subtype (d.rangeRestrict x))
    rw [hw, ← LinearMap.comp_apply G, hG]
    change K.mkQ (F x) = K.mkQ (d.ker.liftQ F (hf.trans (f.ker_le_ker_comp _))
      (d.quotKerEquivRange.symm ⟨d x, LinearMap.mem_range_self d x⟩))
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let e := LinearEquiv.ofInjective _ (difference_injective b)
  let v := e.symm.toLinearMap.comp ((F - w.comp d).codRestrict K h)
  have hv (x : U) : difference b (v x) = F x - w (d x) :=
    LinearEquiv.ofInjective_symm_apply (difference b) (h := difference_injective b)
      ⟨F x - w (d x), h x⟩
  refine ⟨fun n => (LinearMap.proj n).comp v, fun n x hx => ?_, fun n =>
    ⟨(LinearMap.proj n).comp w, ?_⟩⟩
  · have hz : v x = 0 := by
      apply difference_injective b
      rw [hv, map_zero, LinearMap.mem_ker.mp hx, map_zero, sub_zero]
      exact LinearMap.mem_ker.mp ((hf.trans (f.ker_le_ker_comp _)) hx)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, hz, map_zero]
  · ext x
    change v x n - step b n * v x (n + 1) = a n * f x - w (d x) n
    rw [mul_comm (a n)]
    exact congrFun (hv x) n

variable {H : Type} [AddCommGroup H]

private theorem clear_values (φ : H →ₗ[ℤ] ℚ) (G : Submodule ℤ H) (hG : G.FG) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x ∈ G, ∃ z : ℤ, (d : ℚ) * φ x = z := by
  induction G, hG using Submodule.fg_induction with
  | singleton x =>
    refine ⟨(φ x).den, Int.natCast_ne_zero.mpr (φ x).den_ne_zero, fun y hy => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨c * (φ x).num, ?_⟩
    rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_left_comm, Rat.den_mul_eq_num]
  | sup G K _ _ hG hK =>
    obtain ⟨d, hd, h⟩ := hG
    obtain ⟨e, he, h'⟩ := hK
    refine ⟨d * e, mul_ne_zero hd he, fun z hz => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨u, hu⟩ := h x hx
    obtain ⟨v, hv⟩ := h' y hy
    refine ⟨e * u + d * v, ?_⟩
    rw [map_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, ← hu, ← hv]
    ring

/-- If the image misses `1/b`, two binary right hand sides with the same initial
value of a rational solution agree digit by digit, contradicting countability. -/
private theorem no_recurrence (φ : H →ₗ[ℤ] ℚ) (b : ℤ) (hb : b ≠ 0)
    (h : ∀ y, (b : ℚ) * φ y ≠ 1)
    (sol : ∀ a : ℕ → ℤ, ∃ v : ℕ → H, ∀ n,
      φ (v n) - (step b n : ℚ) * φ (v (n + 1)) = (a n : ℚ)) : False := by
  classical
  let a (s : Set ℕ) (n : ℕ) : ℤ := if n ∈ s then 1 else 0
  choose v hv using fun s => sol (a s)
  obtain ⟨i, hi⟩ := Countable.exists_injective_nat ℚ
  apply Function.cantor_injective (fun s => i (φ (v s 0)))
  intro s t he
  have one (s t : Set ℕ) (n : ℕ) (he : φ (v s n) = φ (v t n)) (hs : n ∈ s) : n ∈ t := by
    by_contra ht
    apply h ((n.factorial : ℤ) • (v t (n + 1) - v s (n + 1)))
    have h₁ := hv s n
    have h₂ := hv t n
    simp only [step, a, ite_eq_left hs, ite_eq_right ht, Int.cast_mul, Int.cast_zero, Int.cast_one,
      he] at h₁ h₂
    rw [map_zsmul, zsmul_eq_mul, map_sub]
    linear_combination h₁ - h₂
  have eq (n : ℕ) : φ (v s n) = φ (v t n) := by
    induction n with
    | zero => exact hi he
    | succ n ih =>
      have hn : n ∈ s ↔ n ∈ t := ⟨one s t n ih, one t s n ih.symm⟩
      have h₁ := hv s n
      have h₂ := hv t n
      simp only [a, hn, ih] at h₁ h₂
      have hstep : (step b n : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr (mul_ne_zero hb (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      exact mul_left_cancel₀ hstep (sub_right_injective (h₁.trans h₂.symm))
  exact Set.ext fun n => ⟨one s t n (eq n), one t s n (eq n).symm⟩

private theorem torsion_of_recurrence (p : ℤ) (hp : p ≠ 0)
    (G : Submodule ℤ H) (hG : G.FG) (hgen : ∀ y : H, ∃ s : ℤ, ¬ p ∣ s ∧ s • y ∈ G)
    (x : H) (sol : ∀ (b : ℤ) (a : ℕ → ℤ), ∃ v : ℕ → H, ∀ n,
      v n - step b n • v (n + 1) = a n • x) :
    ∃ m : ℤ, m ≠ 0 ∧ m • x = 0 := by
  by_contra hx
  have inj : Function.Injective (LinearMap.toSpanSingleton ℤ H x) :=
    (injective_iff_map_eq_zero _).mpr fun m hm => by_contra fun h => hx ⟨m, h, hm⟩
  obtain ⟨φ, hφ⟩ := (Module.injective_iff _ _).mp (Module.Baer.of_divisible ℚ).injective
    _ inj (LinearMap.toSpanSingleton ℤ ℚ 1)
  have hx1 : φ x = 1 := by simpa only [LinearMap.toSpanSingleton_apply, one_smul] using hφ 1
  obtain ⟨d, hd, h⟩ := clear_values φ G hG
  refine no_recurrence φ (p * d) (mul_ne_zero hp hd) ?_ ?_
  · intro y hy
    obtain ⟨s, hs, hg⟩ := hgen y
    obtain ⟨z, hz⟩ := h _ hg
    apply hs
    refine ⟨z, Int.cast_injective (α := ℚ) ?_⟩
    rw [map_zsmul, zsmul_eq_mul] at hz
    rw [Int.cast_mul, ← hz]
    rw [Int.cast_mul] at hy
    linear_combination - (s : ℚ) * hy
  · intro a
    obtain ⟨v, hv⟩ := sol (p * d) a
    refine ⟨v, fun n => ?_⟩
    simpa only [map_sub, map_zsmul, zsmul_eq_mul, hx1, mul_one] using congrArg φ (hv n)

end Recurrence

section Dual
variable {H : Type} [AddCommGroup H]

private theorem fg_dual_eval (p : ℤ)
    (G : Submodule ℤ H) (hG : G.FG) (hgen : ∀ y : H, ∃ s : ℤ, ¬ p ∣ s ∧ s • y ∈ G) :
    (Module.Dual.eval ℤ H).range.FG := by
  have : Module.Finite ℤ G := Module.Finite.iff_fg.mpr hG
  have hinj : Function.Injective G.subtype.dualMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    ext y
    obtain ⟨s, hs, hy⟩ := hgen y
    have h : f (s • y) = 0 := DFunLike.congr_fun hf (⟨_, hy⟩ : G)
    rw [map_zsmul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left fun he => hs (he ▸ dvd_zero _)
  have : IsNoetherian ℤ (Module.Dual ℤ G) := isNoetherian_linearMap ℤ ℤ G
  have : Module.Finite ℤ (Module.Dual ℤ H) := Module.Finite.of_injective G.subtype.dualMap hinj
  have : IsNoetherian ℤ (Module.Dual ℤ (Module.Dual ℤ H)) :=
    isNoetherian_linearMap ℤ ℤ (Module.Dual ℤ H)
  exact IsNoetherian.noetherian _

private theorem fg_mod_torsion [mH : Module ℤ H] (p : ℤ) (hp : p ≠ 0)
    (G : Submodule ℤ H) (hG : G.FG) (hgen : ∀ y : H, ∃ s : ℤ, ¬ p ∣ s ∧ s • y ∈ G)
    (sol : ∀ x : H, (∀ f : H →ₗ[ℤ] ℤ, f x = 0) →
      ∀ (b : ℤ) (a : ℕ → ℤ), ∃ v : ℕ → H, ∀ n,
        v n - step b n • v (n + 1) = a n • x) :
    ∃ M : Submodule ℤ H, M.FG ∧ ∀ x : H, ∃ y ∈ M, ∃ m : ℤ, m ≠ 0 ∧ m • (x - y) = 0 := by
  obtain rfl : mH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  classical
  let E := Module.Dual.eval ℤ H
  obtain ⟨S, hS, hspan⟩ := Submodule.fg_def.mp (fg_dual_eval p G hG hgen)
  have hsub : S ⊆ E.range := hspan ▸ Submodule.subset_span
  choose g hg using fun z : S => LinearMap.mem_range.mp (hsub z.2)
  have : Finite S := hS
  let M := Submodule.span ℤ (Set.range g)
  refine ⟨M, Submodule.fg_span (Set.finite_range _), fun x => ?_⟩
  have hle : E.range ≤ M.map E := by
    rw [← show Submodule.span ℤ S = E.range from hspan]
    exact Submodule.span_le.mpr fun z hz => ⟨_, Submodule.subset_span (Set.mem_range_self
      (f := g) ⟨z, hz⟩), hg _⟩
  obtain ⟨y, hy, he⟩ := hle (LinearMap.mem_range_self E x)
  refine ⟨y, hy, torsion_of_recurrence p hp G hG hgen (x - y) (sol _ fun f => ?_)⟩
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun he.symm f)
end Dual

section Singular

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Masullo.ADI.Scholze

private def chains (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj X

private theorem projective_chains (X : TopCat.{0}) (n : ℕ) :
    Module.Projective ℤ ((chains X).X n) := by
  open scoped Simplicial in
    have : Projective ((chains X).X n) :=
      inferInstanceAs (Projective (∐ fun _ : (TopCat.toSSet.obj X) _⦋n⦌ => ModuleCat.of ℤ ℤ))
    exact ModuleCat.projective_of_module_projective _

private theorem cochain_d (X : TopCat.{0}) (i j : ℕ) (f : ((chains X).X i) →ₗ[ℤ] ℤ) :
    (singularCochainComplexInt X).d i j f = f.comp ((chains X).d j i).hom := by
  by_cases h : i + 1 = j
  · subst j
    simp only [singularCochainComplexInt, CochainComplex.of_d]
    rfl
  · rw [HomologicalComplex.shape (singularCochainComplexInt X) i j h,
      HomologicalComplex.shape (chains X) j i h]
    exact (LinearMap.comp_zero _).symm

/-- A cycle of the chain complex defines a functional on cohomology by evaluation.
Thus a representative of a class annihilated by the dual vanishes on all cycles,
so we can apply `solve_functional` to the boundary map. -/
private theorem solve_quotient {U W H : Type} [AddCommGroup U] [Module ℤ U]
    [AddCommGroup W] [Module ℤ W] [AddCommGroup H] [Module ℤ H]
    [Module.Projective ℤ W] (d : U →ₗ[ℤ] W)
    (Z : Submodule ℤ (U →ₗ[ℤ] ℤ)) (K : Submodule ℤ Z)
    (hZ : ∀ f, d.ker ≤ LinearMap.ker f → f ∈ Z)
    (hK : ∀ z : Z, z ∈ K ↔ ∃ w : W →ₗ[ℤ] ℤ, w.comp d = z.val)
    (e : H ≃ₗ[ℤ] (Z ⧸ K)) (x : H) (hx : ∀ f : H →ₗ[ℤ] ℤ, f x = 0)
    (b : ℤ) (a : ℕ → ℤ) :
    ∃ v : ℕ → H, ∀ n, v n - step b n • v (n + 1) = a n • x := by
  obtain ⟨z, hz⟩ := K.mkQ_surjective (e x)
  have h : d.ker ≤ LinearMap.ker z.val := by
    intro u hu
    let f := (Module.Dual.eval ℤ U u).comp Z.subtype
    have hf : K ≤ f.ker := by
      intro y hy
      obtain ⟨w, hw⟩ := (hK y).mp hy
      change y.val u = 0
      rw [← hw, LinearMap.comp_apply, LinearMap.mem_ker.mp hu, map_zero]
    have := hx ((K.liftQ f hf).comp e.toLinearMap)
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← hz] at this
    exact this
  obtain ⟨v, hv, hsolve⟩ := solve_functional d z.val h b a
  let w (n : ℕ) : Z := ⟨v n, hZ _ (hv n)⟩
  refine ⟨fun n => e.symm (K.mkQ (w n)), fun n => ?_⟩
  apply e.injective
  rw [map_sub, map_zsmul, map_zsmul, e.apply_symm_apply, e.apply_symm_apply, ← hz,
    ← map_zsmul, ← map_sub, ← map_zsmul]
  symm
  apply (Submodule.Quotient.eq K).mpr
  obtain ⟨u, hu⟩ := hsolve n
  refine (hK _).mpr ⟨u, ?_⟩
  change _ = a n • z.val - (v n - step b n • v (n + 1))
  rw [hu, sub_sub_cancel]

private theorem solve_singular (X : TopCat.{0}) (i : ℕ)
    (x : singularCohomologyInt X i) (hx : ∀ f : singularCohomologyInt X i →ₗ[ℤ] ℤ, f x = 0)
    (b : ℤ) (a : ℕ → ℤ) :
    ∃ v : ℕ → singularCohomologyInt X i, ∀ n,
      v n - step b n • v (n + 1) = a n • x := by
  let S := (singularCochainComplexInt X).sc i
  let j := (ComplexShape.up ℕ).prev i
  let k := (ComplexShape.up ℕ).next i
  let d := ((chains X).d i j).hom
  have := projective_chains X j
  refine solve_quotient (U := (chains X).X i) (W := (chains X).X j)
    (H := singularCohomologyInt X i) d S.g.hom.ker S.moduleCatToCycles.range ?_ ?_
    S.moduleCatHomologyIso.toLinearEquiv x hx b a
  · intro f hf
    change (singularCochainComplexInt X).d i k f = 0
    rw [cochain_d]
    apply LinearMap.ext
    intro v
    apply hf
    exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp ((chains X).d_comp_d k i j)) v
  · intro z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w, (cochain_d X j i w).symm⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, Subtype.ext ((cochain_d X j i w).trans hw)⟩

open AlgebraicGeometry

/-- Local finite generation at one prime implies finite generation modulo torsion
for integral singular cohomology, even without a finite cellular model. -/
private theorem betti_fg_mod_torsion {N : ℕ+} {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))) (i : ℤ) (p : ℤ) (hp : p ≠ 0)
    (G : Submodule ℤ (bettiCoh g i)) (hG : G.FG) (hgen : ∀ y, ∃ s : ℤ, ¬ p ∣ s ∧ s • y ∈ G) :
    ∃ M : Submodule ℤ (bettiCoh g i), M.FG ∧
      ∀ x : bettiCoh g i, ∃ y ∈ M, ∃ m : ℤ, m ≠ 0 ∧ m • (x - y) = 0 := by
  refine fg_mod_torsion (H := bettiCoh g i) p hp G hG hgen ?_
  cases i with
  | ofNat n => exact solve_singular (complexPoints g) n
  | negSucc n =>
    have : Subsingleton (bettiCoh g (.negSucc n)) := inferInstanceAs (Subsingleton PUnit)
    exact fun _ _ _ _ => ⟨0, fun _ => Subsingleton.elim _ _⟩

end Singular

open scoped TensorProduct

section LocalGeneration

variable {T H : Type} [CommRing T] [AddCommGroup H]

private theorem detects_at_prime [Module.Flat ℤ T] (p : ℤ) (hp : ¬ IsUnit (p : T))
    (x : H) (hx : (1 : T) ⊗ₜ[ℤ] x = 0) : ∃ s : ℤ, ¬ p ∣ s ∧ s • x = 0 := by
  let f := LinearMap.toSpanSingleton ℤ H x
  have hz : (f.lTensor T) ((1 : T) ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by
    rw [LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply, one_smul, hx]
  obtain ⟨y, hy⟩ := (Module.Flat.lTensor_exact T (LinearMap.exact_subtype_ker_map f) _).mp hz
  by_contra h
  apply hp
  rw [isUnit_iff_dvd_one]
  have hd : (p : T) ∣ TensorProduct.rid ℤ T ((f.ker.subtype.lTensor T) y) := by
    clear hy
    induction y using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add]; exact dvd_add hu hv
    | tmul t z =>
      have hdiv : p ∣ z.val := by_contra fun hn => h ⟨z.val, hn, z.2⟩
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, zsmul_eq_mul]
      exact dvd_mul_of_dvd_left (map_dvd (Int.castRingHom T) hdiv) _
  rwa [hy, TensorProduct.rid_tmul, one_smul] at hd

private theorem span_pure (T H : Type) [CommRing T] [AddCommGroup H] [Module ℤ H] :
    Submodule.span T (Set.range fun x : H => (1 : T) ⊗ₜ[ℤ] x) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul t x =>
    have he : t ⊗ₜ[ℤ] x = t • ((1 : T) ⊗ₜ[ℤ] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add _ _ h k => exact Submodule.add_mem _ h k

private theorem local_generators [m : Module ℤ H] [Module.Flat ℤ T]
    (p : ℤ) (hp : ¬ IsUnit (p : T)) (hfin : Module.Finite T (T ⊗[ℤ] H)) :
    ∃ G : Submodule ℤ H, G.FG ∧ ∀ x : H, ∃ s : ℤ, ¬ p ∣ s ∧ s • x ∈ G := by
  obtain rfl : m = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  have hs := span_pure T H
  have hfg : (Submodule.span T (Set.range fun x : H => (1 : T) ⊗ₜ[ℤ] x)).FG := by
    rw [hs]; exact hfin.fg_top
  obtain ⟨s, hsub, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  choose g hg using fun z : s => hsub z.2
  let G := Submodule.span ℤ (Set.range g)
  have hle : ⊤ ≤ LinearMap.ker (G.mkQ.baseChange T) := by
    rw [← hs, hspan]
    apply Submodule.span_le.mpr
    intro z hz
    have he : (1 : T) ⊗ₜ[ℤ] g ⟨z, hz⟩ = z := hg ⟨z, hz⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← he, LinearMap.baseChange_tmul,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero G).mpr
        (Submodule.subset_span (Set.mem_range_self _)), TensorProduct.tmul_zero]
  refine ⟨G, Submodule.fg_span (Set.finite_range g), fun x => ?_⟩
  have hz : (1 : T) ⊗ₜ[ℤ] G.mkQ x = 0 := hle (Submodule.mem_top (x := (1 : T) ⊗ₜ[ℤ] x))
  obtain ⟨s, hs, h⟩ := detects_at_prime p hp _ hz
  rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  exact ⟨s, hs, h⟩

end LocalGeneration

section UniformTorsion
variable {L : Type} [CommRing L] {Q : Type} [AddCommGroup Q] [Module L Q]

-- A single integer annihilates all integer torsion, and this persists under flat extension.
private theorem bounded_torsion (L Q : Type) [CommRing L] [AddCommGroup Q] [Module L Q]
    [IsNoetherian L Q] :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ (m : ℤ), m ≠ 0 → ∀ x : Q, m • x = 0 → d • x = 0 := by
  let K (m : ℤ) := LinearMap.ker (m • (LinearMap.id : Q →ₗ[L] Q))
  obtain ⟨J, ⟨d, hd, rfl⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun J : Submodule L Q => ∃ d : ℤ, d ≠ 0 ∧ K d = J) ⟨_, 1, one_ne_zero, rfl⟩
  refine ⟨d, hd, fun m hm x hx => ?_⟩
  have hle : K d ≤ K (d * m) := by
    intro y hy
    change (d*m) • y = 0
    rw [mul_comm, mul_smul, show d • y = 0 from hy, smul_zero]
  exact hmax ⟨_, mul_ne_zero hd hm, rfl⟩ hle
    (show (d*m) • x = 0 by rw [mul_smul, hx, smul_zero])

private theorem bounded_torsion_baseChange (T : Type) [CommRing T] [Algebra L T] [Module.Flat L T]
    (d m : ℤ) (h : ∀ x : Q, m • x = 0 → d • x = 0) (z : T ⊗[L] Q)
    (hz : m • z = 0) : d • z = 0 := by
  let f := m • (LinearMap.id : Q →ₗ[L] Q)
  have hf : (f.lTensor T) z = 0 := by
    have he : f.lTensor T = m • (LinearMap.id : T ⊗[L] Q →ₗ[L] _) := by
      ext t x
      exact map_zsmul (TensorProduct.mk L T Q t) m x
    rw [he]
    exact hz
  obtain ⟨w, rfl⟩ := (Module.Flat.lTensor_exact T (LinearMap.exact_subtype_ker_map f) _).mp hf
  clear hf hz
  induction w using TensorProduct.inductionOn with
  | tmul t x =>
    rw [LinearMap.lTensor_tmul]
    exact (map_zsmul (TensorProduct.mk L T Q t) d x.val).symm.trans
      ((congrArg (TensorProduct.mk L T Q t) (h x x.2)).trans (map_zero _))
  | add _ _ h k => rw [map_add, smul_add, h, k, zero_add]

end UniformTorsion

section GlobalGeneration

variable {L H : Type} [CommRing L] [AddCommGroup H] [Module ℤ H]

-- Only local generators for primes dividing the uniform annihilator are needed
-- in addition to the generators modulo torsion.
private theorem collect_generators (N : ℕ+) (d : ℤ) (hd : d ≠ 0)
    (M : Submodule ℤ H) (hM : M.FG)
    (loc : ∀ p : Nat.Primes, ¬ p.val ∣ N.val →
      ∃ G : Submodule ℤ H, G.FG ∧ ∀ x : H, ∃ s : ℤ, ¬(p.val : ℤ) ∣ s ∧ s • x ∈ G) :
    ∃ G : Submodule ℤ H, G.FG ∧ M ≤ G ∧
      ∀ p : Nat.Primes, ¬ p.val ∣ N.val → (p.val : ℤ) ∣ d →
        ∀ x : H, ∃ s : ℤ, ¬(p.val : ℤ) ∣ s ∧ s • x ∈ G := by
  let P := {p : Nat.Primes // ¬ p.val ∣ N.val ∧ (p.val : ℤ) ∣ d}
  have : Finite P := by
    let f : P → ↥d.natAbs.primeFactors := fun p => ⟨p.val.val, Nat.mem_primeFactors.mpr
      ⟨p.val.property, by simpa only [Int.natAbs_natCast] using
        Int.natAbs_dvd_natAbs.mpr p.property.2, Int.natAbs_ne_zero.mpr hd⟩⟩
    exact Finite.of_injective f fun x y h => Subtype.ext (Subtype.ext (congrArg (fun t : ↥d.natAbs.primeFactors => t.val) h))
  choose G hG h using fun p : P => loc p.val p.property.1
  refine ⟨M ⊔ ⨆ p, G p, hM.sup (Submodule.fg_iSup G hG), le_sup_left, fun p hn hp x => ?_⟩
  obtain ⟨s, hs, ht⟩ := h ⟨p, hn, hp⟩ x
  exact ⟨s, hs, Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨p, hn, hp⟩ ht)⟩

private theorem finite_tensor (L : Type) [CommRing L] (G : Submodule ℤ H) (hG : G.FG)
    (h : ∀ (W : Type) [AddCommGroup W] [Module L W] (π : L ⊗[ℤ] H →ₗ[L] W),
      (∀ y ∈ G, π (1 ⊗ₜ[ℤ] y) = 0) → ∀ x : H, π (1 ⊗ₜ[ℤ] x) = 0) :
    Module.Finite L (L ⊗[ℤ] H) := by
  let u := TensorProduct.mk ℤ L H 1
  let K := Submodule.span L (G.map u : Set (L ⊗[ℤ] H))
  have hK : K.FG := (hG.map u).span
  have heq : K = ⊤ := by
    apply top_unique
    rw [← span_pure L H]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    apply (Submodule.Quotient.mk_eq_zero K).mp
    refine h _ K.mkQ (fun y hy => ?_) x
    exact (Submodule.Quotient.mk_eq_zero K).mpr (Submodule.subset_span ⟨y, hy, rfl⟩)
  exact ⟨heq ▸ hK⟩

private theorem kill_local {Q W T : Type} [AddCommGroup Q] [Module L Q] [AddCommGroup W]
    [Module L W] [CommRing T] [Algebra L T] [Module.Flat L T]
    (e : (T ⊗[L] Q) ≃ₗ[T] (T ⊗[L] (L ⊗[ℤ] H)))
    (d : ℤ) (hbound : ∀ m : ℤ, m ≠ 0 → ∀ z : Q, m • z = 0 → d • z = 0)
    (π : L ⊗[ℤ] H →ₗ[L] W) (x : H) (h : ∃ y : H, π (1 ⊗ₜ[ℤ] y) = 0 ∧
      ∃ m : ℤ, m ≠ 0 ∧ m • (x - y) = 0)
    (hu : IsUnit (d : T) ∨ ∃ s : ℤ, IsUnit (s : T) ∧ π (1 ⊗ₜ[ℤ] (s • x)) = 0) :
    (1 : T) ⊗ₜ[L] π (1 ⊗ₜ[ℤ] x) = 0 := by
  let u := TensorProduct.mk ℤ L H 1
  let v := TensorProduct.mk L T (L ⊗[ℤ] H) 1
  let w := TensorProduct.mk L T W 1
  rcases hu with hd | ⟨s, hs, he⟩
  · obtain ⟨y, hy, m, hm, hx⟩ := h
    have hmz : m • e.symm (v (u (x-y))) = 0 := by
      rw [← map_zsmul, ← map_zsmul, ← map_zsmul, hx, map_zero, map_zero, map_zero]
    have hz := bounded_torsion_baseChange T d m (hbound m hm) _ hmz
    have ht := (hd.smul_eq_zero).mp (by rw [Int.cast_smul_eq_zsmul]; exact hz :
      (d : T) • e.symm (v (u (x-y))) = 0)
    have hx' := e.symm.injective (ht.trans (map_zero e.symm).symm)
    have hπ := congrArg (π.lTensor T) hx'
    change w (π (u (x-y))) = _ at hπ
    rw [map_zero, map_sub, map_sub, show π (u y) = 0 from hy, sub_zero] at hπ
    exact hπ
  · apply hs.smul_eq_zero.mp
    change (s : T) • w (π (u x)) = 0
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_zsmul, ← map_zsmul,
      show π (u (s • x)) = 0 from he, map_zero]

end GlobalGeneration

open CategoryTheory AlgebraicGeometry Masullo.ADI.Scholze Masullo.ADI.Primewise
open Masullo.ADII (h)
open Masullo.ADII.Scholze (valuationRing IsRootSystem mu)
local notation "S" => Polynomial ℤ
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "DpH[" p "]" => Localization.Away (algebraMap S (AdicCompletion (phIdeal p S) S) h)
local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries (Localization.Away ((N : ℕ+) : ℤ))

section Prime
private theorem dpH_int_unit (p : Nat.Primes) (z : ℤ) :
    IsUnit (z : DpH[p]) ↔ ¬(p.val : ℤ) ∣ z := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  have heX : e (algebraMap S Dp[p] h) = PowerSeries.X := (he h).trans (toAp_h p)
  rw [← map_intCast (algebraMap Dp[p] DpH[p]), IsLocalization.Away.algebraMap_isUnit_iff
    (algebraMap S Dp[p] h), ← PadicInt.norm_intCast_lt_one_iff, ← PadicInt.not_isUnit_iff,
    not_not]
  constructor
  · rintro ⟨n, f, hf⟩
    have hpow := congrArg e hf
    rw [map_pow, heX, map_mul, map_intCast, ← map_intCast (PowerSeries.C (R := ℤ_[p.val]))] at hpow
    refine isUnit_iff_dvd_one.mpr ⟨PowerSeries.coeff n (e f), ?_⟩
    simpa only [PowerSeries.coeff_X_pow_self, PowerSeries.coeff_C_mul] using
      congrArg (PowerSeries.coeff n) hpow
  · intro hu
    have hu' := ((hu.map PowerSeries.C).map e.symm)
    rw [map_intCast, map_intCast] at hu'
    exact ⟨0, hu'.dvd⟩

private theorem flat_int_dpH (p : Nat.Primes) : Module.Flat ℤ DpH[p] := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  have : IsDomain Dp[p] := e.toMulEquiv.isDomain (PowerSeries ℤ_[p.val])
  have hne : algebraMap S Dp[p] h ≠ 0 := by
    intro hz
    have hX := (he h).trans (toAp_h p)
    rw [hz, map_zero] at hX
    exact PowerSeries.X_ne_zero hX.symm
  have := powers_le_nonZeroDivisors_of_noZeroDivisors hne
  have : IsDomain DpH[p] := IsLocalization.isDomain_localization this
  have hi := IsLocalization.injective DpH[p] (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  have : CharZero DpH[p] := ⟨fun i j hij => by
    rw [← map_natCast (algebraMap Dp[p] DpH[p]) i, ← map_natCast (algebraMap Dp[p] DpH[p]) j] at hij
    have heq := congrArg (PowerSeries.constantCoeff.comp e.toRingHom) (hi hij)
    rwa [map_natCast, map_natCast, Nat.cast_inj] at heq⟩
  infer_instance

private theorem lift_nonunit {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    [Module.FaithfullyFlat R T] (z : ℤ) (hz : ¬ IsUnit (z : R)) : ¬ IsUnit (z : T) := by
  intro hu
  apply hz
  rw [← Ideal.span_singleton_eq_top]
  apply Ideal.map_injective_of_faithfullyFlat (B := T)
  rw [Ideal.map_span, Set.image_singleton, map_intCast, Ideal.map_top, Ideal.span_singleton_eq_top]
  exact hu
end Prime

section Joint
private theorem joint_zero (N : ℕ+) (M : Type) [AddCommGroup M] [Module L(N) M] (x : M)
    (hx : ∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
      letI : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
      (1 : DpH[p]) ⊗ₜ[L(N)] x = 0) : x = 0 := by
  let K := Submodule.span L(N) {x}
  suffices Subsingleton K from congrArg K.subtype (this.elim (⟨x, Submodule.subset_span
    (Set.mem_singleton x)⟩ : K) 0)
  apply (bettiL_jointly_faithfully_flat N).2
  intro p hpN
  let : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
  have : Module.Flat L(N) DpH[p] := (bettiL_jointly_faithfully_flat N).1 p hpN
  have hinj : Function.Injective (K.subtype.lTensor DpH[p]) :=
    Module.Flat.lTensor_preserves_injective_linearMap K.subtype K.injective_subtype
  refine subsingleton_of_forall_eq 0 fun y => hinj ?_
  rw [map_zero]
  induction y using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, ha, hb, zero_add]
  | tmul a b =>
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp b.2
    have he : a ⊗ₜ[L(N)] x = 0 := by
      have e := congrArg (fun t : DpH[p] ⊗[L(N)] M => a • t) (hx p hpN)
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_zero] using e
    rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, ← hr, TensorProduct.tmul_smul, he, smul_zero]

private theorem joint_ideal (N : ℕ+) (I J : Ideal L(N))
    (he : ∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
      I.map (bettiLToDpH N p hpN) = J.map (bettiLToDpH N p hpN)) : I ≤ J := by
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply joint_zero N
  intro p hpN
  let : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
  have h : algebraMap L(N) DpH[p] x ∈ J.map (algebraMap L(N) DpH[p]) :=
    (he p hpN ▸ Ideal.mem_map_of_mem (bettiLToDpH N p hpN) hx :
      bettiLToDpH N p hpN x ∈ J.map (bettiLToDpH N p hpN))
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr h
  apply (Algebra.TensorProduct.quotIdealMapEquivTensorQuot DpH[p] J).symm.injective
  simp [← Algebra.algebraMap_eq_smul_one, hz]

private theorem base_fitting {R A M P : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup P] [Module R P] [Module.Finite R P]
    (e : (A ⊗[R] M) ≃ₗ[A] (A ⊗[R] P)) (k : ℕ) :
    Ideal.map (algebraMap R A) (_root_.fittingIdeal (R := R) (M := M) k) =
      Ideal.map (algebraMap R A) (_root_.fittingIdeal (R := R) (M := P) k) := by
  rw [← (fittingIdeal_basic_properties.{0,0,0,0} (R := R) (M := M)).2.2.1 A k,
    ← (fittingIdeal_basic_properties.{0,0,0,0} (R := R) (M := P)).2.2.1 A k]
  exact fittingIdeal_eq_of_linearEquiv e k

end Joint

section IntegerScalars

private theorem flat_int_trans {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    [m : Module ℤ R] [Module.Flat ℤ R] [Module.Flat R T] : Module.Flat ℤ T := by
  obtain rfl : m = AddCommGroup.toIntModule R := Subsingleton.elim _ _
  have h : @IsScalarTower ℤ R T Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq' (RingHom.ext_int _ _)
  exact Module.Flat.trans ℤ R T

private def cancel_int {R T H : Type} [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup H] [Module ℤ H] [m : Module ℤ R] [@SMulCommClass ℤ R R m.toSMul _] :
    T ⊗[R] (R ⊗[ℤ] H) ≃ₗ[T] T ⊗[ℤ] H := by
  obtain rfl : m = AddCommGroup.toIntModule R := Subsingleton.elim _ _
  have : @IsScalarTower ℤ R T Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq' (RingHom.ext_int _ _)
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ R T T H

end IntegerScalars

section Descent
variable {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
  (i : ℤ) (Q : Type) [AddCommGroup Q] [Module L(N) Q] [Module.Finite L(N) Q]

private def LocalComparisons : Prop :=
  ∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
    ∃ (T : Type) (_ : CommRing T) (f : DpH[p] →+* T), f.FaithfullyFlat ∧
      letI : Algebra L(N) T := (f.comp (bettiLToDpH N p hpN)).toAlgebra
      Nonempty ((T ⊗[L(N)] Q) ≃ₗ[T] (T ⊗[L(N)] (L(N) ⊗[ℤ] bettiCoh g i)))

private theorem betti_generators (hβ : LocalComparisons g i Q) (p : Nat.Primes)
    (hpN : ¬ p.val ∣ N.val) :
    ∃ G : Submodule ℤ (bettiCoh g i), G.FG ∧
      ∀ x : bettiCoh g i, ∃ s : ℤ, ¬(p.val : ℤ) ∣ s ∧ s • x ∈ G := by
  obtain ⟨T, _, f, hf, ⟨e⟩⟩ := hβ p hpN
  let : Algebra DpH[p] T := f.toAlgebra
  let : Algebra L(N) T := (f.comp (bettiLToDpH N p hpN)).toAlgebra
  have : Module.FaithfullyFlat DpH[p] T := hf
  have := flat_int_dpH p
  have : Module.Flat ℤ T := flat_int_trans (R := DpH[p])
  have hu : ¬ IsUnit ((p.val : ℤ) : T) := lift_nonunit (R := DpH[p]) _ fun h =>
    (dpH_int_unit p _).mp h (dvd_refl _)
  apply local_generators _ hu
  have : Module.Finite T (T ⊗[L(N)] Q) := Module.Finite.base_change L(N) T Q
  exact Module.Finite.equiv (e ≪≫ₗ cancel_int)

private theorem finite_betti_of_local (hβ : LocalComparisons g i Q) :
    Module.Finite L(N) (L(N) ⊗[ℤ] bettiCoh g i) := by
  obtain ⟨_, _⟩ := bettiL_pid N
  obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (N.val + 1)
  obtain ⟨G₀, hG₀, hgen⟩ := betti_generators g i Q hβ ⟨p, hp⟩
    (fun h => Nat.not_le_of_lt hpgt (Nat.le_of_dvd N.pos h))
  obtain ⟨M, hM, hmod⟩ := betti_fg_mod_torsion g i p (Int.natCast_ne_zero.mpr hp.ne_zero)
    G₀ hG₀ hgen
  obtain ⟨d, hd, hbound⟩ := bounded_torsion L(N) Q
  obtain ⟨G, hG, hle, hloc⟩ := collect_generators N d hd M hM (betti_generators g i Q hβ)
  refine finite_tensor L(N) G hG fun W _ _ π hπ x => ?_
  apply joint_zero N
  intro q hq
  obtain ⟨T, _, f, hf, ⟨e⟩⟩ := hβ q hq
  let : Algebra L(N) DpH[q] := (bettiLToDpH N q hq).toAlgebra
  let : Algebra DpH[q] T := f.toAlgebra
  let : Algebra L(N) T := (f.comp (bettiLToDpH N q hq)).toAlgebra
  have : IsScalarTower L(N) DpH[q] T := .of_algebraMap_eq' rfl
  have : Module.FaithfullyFlat DpH[q] T := hf
  have : Module.Flat L(N) DpH[q] := (bettiL_jointly_faithfully_flat N).1 q hq
  have : Module.Flat L(N) T := Module.Flat.trans L(N) DpH[q] T
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff (A := T) DpH[q] _ _).mp
  apply (TensorProduct.AlgebraTensorModule.cancelBaseChange L(N) DpH[q] T T W).injective
  rw [map_zero, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
  refine kill_local e d hbound π x ?_ ?_
  · obtain ⟨y, hy, h⟩ := hmod x
    exact ⟨y, hπ y (hle hy), h⟩
  · have hu (s : ℤ) (hs : ¬(q.val : ℤ) ∣ s) : IsUnit (s : T) := by
      simpa only [map_intCast] using ((dpH_int_unit q s).mpr hs).map f
    by_cases h : (q.val : ℤ) ∣ d
    · obtain ⟨s, hs, hx⟩ := hloc q hq h x
      exact Or.inr ⟨s, hu s hs, hπ _ hx⟩
    · exact Or.inl (hu d h)

private theorem compare_of_local (hβ : LocalComparisons g i Q) :
    Nonempty (Q ≃ₗ[L(N)] (L(N) ⊗[ℤ] bettiCoh g i)) := by
  let V := L(N) ⊗[ℤ] bettiCoh g i
  have : Module.Finite L(N) V := finite_betti_of_local g i Q hβ
  obtain ⟨_, _⟩ := bettiL_pid N
  apply Masullo.nonempty_linearEquiv_of_fittingIdeal_eq
  intro k
  let I := _root_.fittingIdeal (R := L(N)) (M := Q) k
  let J := _root_.fittingIdeal (R := L(N)) (M := V) k
  have he (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
      I.map (bettiLToDpH N p hpN) = J.map (bettiLToDpH N p hpN) := by
    obtain ⟨T, _, f, hf, ⟨e⟩⟩ := hβ p hpN
    let : Algebra DpH[p] T := f.toAlgebra
    let : Algebra L(N) T := (f.comp (bettiLToDpH N p hpN)).toAlgebra
    have : Module.FaithfullyFlat DpH[p] T := hf
    apply Ideal.map_injective_of_faithfullyFlat (B := T)
    rw [Ideal.map_map, Ideal.map_map]
    exact base_fitting (R := L(N)) (A := T) (M := Q) (P := V) e k
  exact le_antisymm (joint_ideal N I J he) (joint_ideal N J I fun p h => (he p h).symm)

end Descent

section PeriodMap

open Masullo.ADI.Globalization Masullo.ADI.Comparison

local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p

-- This localized form of Appendix A, Lemma A.7.5.12 is needed before ScalarDescent,
-- which in turn uses the conclusion of the present theorem.
private theorem shToDp_at_h (p : Nat.Primes) :
    shToDp p (algebraMap S (AdicCompletion (Ideal.span (Set.singleton h)) S) h) =
      algebraMap S Dp[p] h := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [shToDp_def, AdicCompletion.evalₐ_liftRingHom, RingHom.comp_apply]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalₐ_of, Ideal.Quotient.factor_mk]

private theorem periodMap_flat (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬ IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    (periodMapDpH p C ε hε).FaithfullyFlat := by
  let f := periodMapDp p C ε hε
  let x := algebraMap S Dp[p] h
  let A := Localization.Away (mu p.val C ε)
  have hx : f x = mu p.val C ε := calc
    f x = f (shToDp p (algebraMap S (AdicCompletion (Ideal.span {h}) S) h)) :=
      congrArg f (shToDp_at_h p).symm
    _ = Masullo.ADII.Scholze.periodBase p.val C ε hε
        (algebraMap S (AdicCompletion (Ideal.span {h}) S) h) :=
      RingHom.congr_fun (periodMapDp_spec p C ε hε).1 _
    _ = mu p.val C ε := Masullo.ADII.Scholze.periodBase_h p.val C ε hε
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  have heX : e x = PowerSeries.X := (he h).trans (toAp_h p)
  have hcomp := Masullo.ADII.Scholze.periodBaseDp_unique p.val C ε hε
    (f.comp e.symm.toRingHom) (by
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ← heX,
        e.symm_apply_apply, hx])
  have hf : f.FaithfullyFlat := by
    have heq : (f.comp e.symm.toRingHom).comp e.toRingHom = f :=
      RingHom.ext fun y ↦ congrArg f (e.symm_apply_apply y)
    rw [← heq, hcomp]
    exact RingHom.FaithfullyFlat.stableUnderComposition e.toRingHom _
      (RingHom.FaithfullyFlat.of_bijective (f := e.toRingHom) e.bijective)
      (Masullo.ADII.Scholze.periodBaseDp_faithfullyFlat p.val C ε hε)
  have : IsLocalization.Away (f x) A := by
    rw [hx]
    exact inferInstanceAs (IsLocalization.Away (mu p.val C ε) A)
  have hfA : (IsLocalization.Away.map DpH[p] A f x).FaithfullyFlat :=
    RingHom.FaithfullyFlat.isStableUnderBaseChange.localizationPreserves.away f x DpH[p] A hf
  have heq : IsLocalization.Away.map DpH[p] A f x = periodMapDpH p C ε hε := by
    apply (exists_periodMapDpH p C ε hε).unique _ (periodMapDpH_spec p C ε hε)
    exact IsLocalization.map_comp («S» := DpH[p]) (Q := A) (g := f) _
  rw [heq] at hfA
  exact hfA

end PeriodMap

section Etale

attribute [local instance] HasExt.standard HasDerivedCategory.standard

private def coefficients (p : Nat.Primes) (k : ℕ) : AddCommGrpCat.{1} :=
  AddCommGrpCat.of (ULift.{1} (ZMod (p.val ^ k)))

private def reduceCoeff (p : Nat.Primes) (k : ℕ) : coefficients p (k + 1) ⟶ coefficients p k :=
  AddCommGrpCat.ofHom ((ULift.ringEquiv.symm.toRingHom.comp
    ((ZMod.castHom (pow_dvd_pow p.val k.le_succ) _).comp
      ULift.ringEquiv.toRingHom)).toAddMonoidHom)

private def etaleFunctor (X : Scheme.{0}) (n : ℕ) :=
  constantSheaf X.smallEtaleTopology AddCommGrpCat.{1} ⋙ Sheaf.functorH.{2,1} X.smallEtaleTopology n

private def limitGroup (p : Nat.Primes) (F : AddCommGrpCat.{1} ⥤ AddCommGrpCat.{2}) :
    AddSubgroup (∀ k, F.obj (coefficients p k)) where
  carrier := {x | ∀ k, F.map (reduceCoeff p k) (x (k + 1)) = x k}
  zero_mem' k := map_zero (F.map (reduceCoeff p k)).hom
  add_mem' {x y} hx hy k := by
    simp only [Pi.add_apply, map_add, hx k, hy k]
  neg_mem' {x} hx k := by
    simp only [Pi.neg_apply, map_neg, hx k]

variable (p : Nat.Primes) [Fact p.val.Prime]

private def coeffMul (k : ℕ) (a : ℤ_[p.val]) : coefficients p k ⟶ coefficients p k :=
  AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (ULift.up (PadicInt.toZModPow k a) :
    ULift.{1} (ZMod (p.val ^ k))))

private theorem coeffMul_reduce (k : ℕ) (a : ℤ_[p.val]) :
    coeffMul p (k + 1) a ≫ reduceCoeff p k = reduceCoeff p k ≫ coeffMul p k a := by
  ext x
  apply ULift.ext
  let r := ZMod.castHom (pow_dvd_pow p.val k.le_succ) (ZMod (p.val ^ k))
  change r (PadicInt.toZModPow (k + 1) a * x.down) = PadicInt.toZModPow k a * r x.down
  rw [map_mul]
  exact congrArg (· * r x.down) (RingHom.congr_fun
    (PadicInt.zmod_cast_comp_toZModPow k (k + 1) k.le_succ) a)

@[instance_reducible] private def limitModule (F : AddCommGrpCat.{1} ⥤ AddCommGrpCat.{2}) [F.Additive] :
    Module ℤ_[p.val] (limitGroup p F) where
  smul a x := ⟨fun k => F.map (coeffMul p k a) (x.val k), fun k => by
    rw [← AddCommGrpCat.comp_apply, ← F.map_comp, coeffMul_reduce, F.map_comp,
      AddCommGrpCat.comp_apply, x.property k]⟩
  one_smul x := by
    refine Subtype.ext (funext fun k => ?_)
    have hm : coeffMul p k 1 = 𝟙 _ := by
      ext y
      apply ULift.ext
      change PadicInt.toZModPow k 1 * y.down = y.down
      rw [map_one, one_mul]
    change F.map (coeffMul p k 1) (x.val k) = x.val k
    rw [hm, F.map_id]
    rfl
  mul_smul a b x := by
    refine Subtype.ext (funext fun k => ?_)
    have hm : coeffMul p k (a * b) = coeffMul p k b ≫ coeffMul p k a := by
      ext y
      apply ULift.ext
      change PadicInt.toZModPow k (a * b) * y.down =
        PadicInt.toZModPow k a * (PadicInt.toZModPow k b * y.down)
      rw [map_mul, mul_assoc]
    change F.map (coeffMul p k (a * b)) (x.val k) = _
    rw [hm, F.map_comp]
    rfl
  smul_zero a := Subtype.ext (funext fun k => map_zero (F.map (coeffMul p k a)).hom)
  smul_add a x y := Subtype.ext (funext fun k => (F.map (coeffMul p k a)).hom.map_add _ _)
  add_smul a b x := by
    refine Subtype.ext (funext fun k => ?_)
    have hm : coeffMul p k (a + b) = coeffMul p k a + coeffMul p k b := by
      ext y
      apply ULift.ext
      change PadicInt.toZModPow k (a + b) * y.down =
        PadicInt.toZModPow k a * y.down + PadicInt.toZModPow k b * y.down
      rw [map_add, add_mul]
    change F.map (coeffMul p k (a + b)) (x.val k) = _
    rw [hm, F.map_add]
    rfl
  zero_smul x := by
    refine Subtype.ext (funext fun k => ?_)
    have hm : coeffMul p k 0 = 0 := by
      ext y
      apply ULift.ext
      change PadicInt.toZModPow k 0 * y.down = 0
      rw [map_zero, zero_mul]
    change F.map (coeffMul p k 0) (x.val k) = _
    rw [hm, F.map_zero]
    rfl

variable {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N))) (i : ℕ)

private def padicFiber : Scheme.{0} :=
  Limits.pullback g (Spec.map (CommRingCat.ofHom ((algebraMap ℚ ℂ_[p.val]).comp (bettiToRat N))))

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. The inverse limit of the étale
cohomology groups of the geometric generic fibre over ℂ_p with coefficients ℤ/p^k.
The transition maps are induced by reduction. -/
public def etaleCohomology : ModuleCat.{2} ℤ_[p.val] :=
  letI : (etaleFunctor (padicFiber p g) i).Additive := by
    unfold etaleFunctor
    infer_instance
  letI := limitModule p (etaleFunctor (padicFiber p g) i)
  ModuleCat.of ℤ_[p.val] (limitGroup p (etaleFunctor (padicFiber p g) i))

/-- Projections characterizing the integral étale module. They commute with reduction and
the coefficient action, and each compatible family has a unique lift. -/
public theorem etaleCohomology_spec :
    let X := Limits.pullback g
      (Spec.map (CommRingCat.ofHom ((algebraMap ℚ ℂ_[p.val]).comp (bettiToRat N))))
    let F := constantSheaf X.smallEtaleTopology AddCommGrpCat.{1} ⋙
      Sheaf.functorH.{2,1} X.smallEtaleTopology i
    let A (k : ℕ) := AddCommGrpCat.of (ULift.{1} (ZMod (p.val ^ k)))
    let r (k : ℕ) : A (k + 1) ⟶ A k := AddCommGrpCat.ofHom
      ((ULift.ringEquiv.symm.toRingHom.comp ((ZMod.castHom (pow_dvd_pow p.val k.le_succ) _).comp
        ULift.ringEquiv.toRingHom)).toAddMonoidHom)
    let m (k : ℕ) (a : ℤ_[p.val]) : A k ⟶ A k := AddCommGrpCat.ofHom
      (AddMonoidHom.mulLeft (ULift.up (PadicInt.toZModPow k a) : ULift.{1} (ZMod (p.val ^ k))))
    ∃ π : ∀ k, etaleCohomology p g i →+ F.obj (A k),
      (∀ k x, F.map (r k) (π (k + 1) x) = π k x) ∧
      (∀ k a x, π k (a • x) = F.map (m k a) (π k x)) ∧
      ∀ y : ∀ k, F.obj (A k), (∀ k, F.map (r k) (y (k + 1)) = y k) →
        ∃! x, ∀ k, π k x = y k := by
  let F := etaleFunctor (padicFiber p g) i
  let π (k : ℕ) : limitGroup p F →+ F.obj (coefficients p k) :=
    { toFun := fun x => x.val k
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨π, fun k x => x.property k, fun _ _ _ => rfl, fun y hy => ?_⟩
  exact ⟨⟨y, hy⟩, fun _ => rfl, fun _ hz => Subtype.ext (funext hz)⟩

end Etale

section EtaleComparison

variable {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N))) (i : ℕ)
  (Q : Type) [AddCommGroup Q] [Module L(N) Q]

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. The integral étale comparison
after inverting μ, for the geometric generic fibre over ℂ_p. -/
@[expose] public def HasEtalePeriods (p : Nat.Primes) [Fact p.val.Prime] (hpN : ¬ p.val ∣ N.val) : Prop :=
  ∃ (_ : Fact ¬ IsUnit ((p.val : ℕ) : valuationRing ℂ_[p.val]))
    (_ : IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing ℂ_[p.val])})
      (valuationRing ℂ_[p.val]))
    (ε : PreTilt (valuationRing ℂ_[p.val]) p.val) (hε : IsRootSystem p.val ℂ_[p.val] ε),
    let T := Localization.Away (mu p.val ℂ_[p.val] ε)
    letI : Algebra L(N) T :=
      ((periodMapDpH p ℂ_[p.val] ε hε).comp (bettiLToDpH N p hpN)).toAlgebra
    letI : Algebra ℤ_[p.val] T := ((algebraMap _ T).comp
      ((Masullo.ADII.Scholze.periodBaseDp p.val ℂ_[p.val] ε hε).comp PowerSeries.C)).toAlgebra
    Nonempty ((T ⊗[L(N)] Q) ≃ₗ[T] (T ⊗[ℤ_[p.val]] etaleCohomology p g i))

/-- Paper: Complete proof of Theorem I.3.5.3.2, pp. 103–104. Descent of the degreewise
period comparisons via Fitting ideals. Neither compatibility across primes nor
finite generation of integral singular cohomology is required as input. -/
public theorem comparison_of_etale [Module.Finite L(N) Q]
    (hq : ∀ (p : Nat.Primes) [Fact p.val.Prime] (hpN : ¬ p.val ∣ N.val),
      HasEtalePeriods g i Q p hpN)
    (hb : ∀ (p : Nat.Primes) [Fact p.val.Prime], ¬ p.val ∣ N.val →
      Nonempty (etaleCohomology p g i ≃ₗ[ℤ_[p.val]] (ℤ_[p.val] ⊗[ℤ] bettiCoh g i))) :
    Nonempty (Q ≃ₗ[L(N)] (L(N) ⊗[ℤ] bettiCoh g i)) := by
  apply compare_of_local g i Q
  intro p hpN
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨hn, hc, ε, hε, ⟨e⟩⟩ := hq p hpN
  obtain ⟨b⟩ := hb p hpN
  let T := Localization.Away (mu p.val ℂ_[p.val] ε)
  let f := periodMapDpH p ℂ_[p.val] ε hε
  let : Algebra L(N) T := (f.comp (bettiLToDpH N p hpN)).toAlgebra
  let : Algebra ℤ_[p.val] T := ((algebraMap _ T).comp
    ((Masullo.ADII.Scholze.periodBaseDp p.val ℂ_[p.val] ε hε).comp PowerSeries.C)).toAlgebra
  refine ⟨T, inferInstance, f, periodMap_flat p ℂ_[p.val] ε hε, ?_⟩
  exact ⟨e ≪≫ₗ LinearEquiv.baseChange ℤ_[p.val] T _ _ b ≪≫ₗ
    cancel_int ≪≫ₗ cancel_int.symm⟩

end EtaleComparison

/-! ### The actual projections and pullbacks on integral étale cohomology

Paper: Complete, proof of Theorem I.3.5.3.2, p. 103. We work with the coordinates
of the defining limit throughout. An arbitrary witness of `etaleCohomology_spec`
could differ from these projections by an automorphism of the limit.
-/

namespace IntegralEtale

attribute [local instance] HasExt.standard HasDerivedCategory.standard

local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "padicSpec(" p "," N ")" => Spec.map (CommRingCat.ofHom
  (RingHom.comp (algebraMap ℚ ℂ_[p]) (bettiToRat N)))

/-- Constant-coefficient étale cohomology in the Ext universe of `etaleCohomology`. -/
@[expose] public def etaleFunctor (U : Scheme.{0}) (n : ℕ) :
    AddCommGrpCat.{1} ⥤ AddCommGrpCat.{2} :=
  constantSheaf U.smallEtaleTopology _ ⋙ Sheaf.functorH.{2, 1} U.smallEtaleTopology n

public instance etaleFunctor_additive (U : Scheme.{0}) (n : ℕ) :
    (etaleFunctor U n).Additive := by
  unfold etaleFunctor
  infer_instance

section Projections

variable (p : Nat.Primes)

/-- The finite coefficient group at level `k`, lifted to the universe of the site. -/
@[expose] public def coefficients (k : ℕ) : AddCommGrpCat.{1} :=
  AddCommGrpCat.of (ULift.{1} (ZMod (p.val ^ k)))

/-- Reduction of coefficients from level `k + 1` to level `k`. -/
@[expose] public def reduce (k : ℕ) : coefficients p (k + 1) ⟶ coefficients p k :=
  AddCommGrpCat.ofHom ((ULift.ringEquiv.symm.toRingHom.comp
    ((ZMod.castHom (pow_dvd_pow p.val k.le_succ) _).comp
      ULift.ringEquiv.toRingHom)).toAddMonoidHom)

variable [Fact p.val.Prime]

/-- Multiplication by the reduction of a p-adic integer at level `k`. -/
@[expose] public def scale (k : ℕ) (a : ℤ_[p.val]) : coefficients p k ⟶ coefficients p k :=
  AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (ULift.up (PadicInt.toZModPow k a) :
    ULift.{1} (ZMod (p.val ^ k))))

variable {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Base(N)) (n : ℕ)

/-- The geometric generic fibre over ℂ_p used in the integral étale comparison. -/
@[expose] public def padicFiber : Scheme.{0} :=
  Limits.pullback g padicSpec(p.val, N)

/-- Evaluation of an integral class at its actual `ℤ/p^k` coordinate. -/
public def actualPi (k : ℕ) :
    etaleCohomology p g n →+ (etaleFunctor (padicFiber p g) n).obj (coefficients p k) where
  toFun x := x.val k
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Reduction carries each coordinate of an integral class to the preceding one. -/
public theorem actualPi_reduce (k : ℕ) (x : etaleCohomology p g n) :
    (etaleFunctor (padicFiber p g) n).map (reduce p k) (actualPi p g n (k + 1) x) =
      actualPi p g n k x :=
  x.property k

/-- The p-adic action is computed by multiplication on the finite coefficients. -/
public theorem actualPi_smul (k : ℕ) (a : ℤ_[p.val]) (x : etaleCohomology p g n) :
    actualPi p g n k (a • x) =
      (etaleFunctor (padicFiber p g) n).map (scale p k a) (actualPi p g n k x) := by
  rfl

/-- The projections jointly distinguish integral classes. -/
public theorem actualPi_ext {x y : etaleCohomology p g n}
    (hxy : ∀ k, actualPi p g n k x = actualPi p g n k y) : x = y :=
  Subtype.ext (funext hxy)

/-- Assemble a compatible family of finite classes into an integral class. -/
public def ofCompatible
    (y : ∀ k, (etaleFunctor (padicFiber p g) n).obj (coefficients p k))
    (hy : ∀ k, (etaleFunctor (padicFiber p g) n).map (reduce p k) (y (k + 1)) = y k) :
    etaleCohomology p g n :=
  ⟨y, hy⟩

/-- Evaluating an assembled class recovers its given coordinate. -/
public theorem actualPi_ofCompatible
    (y : ∀ k, (etaleFunctor (padicFiber p g) n).obj (coefficients p k))
    (hy : ∀ k, (etaleFunctor (padicFiber p g) n).map (reduce p k) (y (k + 1)) = y k) (k : ℕ) :
    actualPi p g n k (ofCompatible p g n y hy) = y k := by
  rfl

/-- The universal property of the inverse limit with the specified projections. -/
public theorem actualPi_lift
    (y : ∀ k, (etaleFunctor (padicFiber p g) n).obj (coefficients p k))
    (hy : ∀ k, (etaleFunctor (padicFiber p g) n).map (reduce p k) (y (k + 1)) = y k) :
    ∃! x, ∀ k, actualPi p g n k x = y k :=
  ⟨ofCompatible p g n y hy, actualPi_ofCompatible p g n y hy,
    fun _ hx => actualPi_ext p g n fun k => (hx k).trans (actualPi_ofCompatible p g n y hy k).symm⟩

end Projections

end IntegralEtale

end Masullo.Complete.BettiLattices
