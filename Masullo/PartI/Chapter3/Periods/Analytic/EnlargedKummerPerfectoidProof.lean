module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension
import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerPerfectoidProof_Imports

/-!
# Perfectoidness of the enlarged Kummer tower

Complete Theorem I.3.5.3.1, p. 102, via BS Theorem 17.2, p. 118, footnote 22.
We work in the uncompleted integral closure. The fixed ring for all extra
directions is the framed closure. Removing a direction amounts to taking
the union of the fixed rings for its successive p-powers. Each step is
handled by the cyclic Kummer calculation.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open Ideal KummerTorus EtaleKummerTower TauCeti
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Invariants

variable {M R : Type} [CommMonoid M] [CommRing R] (α : M →* (R ≃ₐ[ℤ] R))

private def invariants (H : Set M) : Subring R where
  carrier := {x | ∀ g ∈ H, α g x = x}
  add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  mul_mem' hx hy g hg := by rw [map_mul, hx g hg, hy g hg]
  one_mem' g _ := map_one _
  zero_mem' g _ := map_zero _
  neg_mem' hx g hg := by rw [map_neg, hx g hg]

private def fixedLift (p : ℕ) (H : Set M) : Prop :=
  ∀ x ∈ invariants α H, ∃ y ∈ invariants α H, (p : R) ∣ x - y ^ p

private theorem mem_insert (H : Set M) (g : M) (x : R) :
    x ∈ invariants α (insert g H) ↔ x ∈ invariants α H ∧ α g x = x := by
  constructor
  · exact fun h => ⟨fun j hj => h j (Set.mem_insert_of_mem _ hj), h _ (Set.mem_insert _ _)⟩
  · rintro ⟨h, e⟩ j (rfl | hj)
    · exact e
    · exact h j hj

private theorem fix_power {g : M} {x : R} (h : α g x = x) (n : ℕ) : α (g ^ n) x = x := by
  induction n with
  | zero => rw [pow_zero, map_one]; rfl
  | succ n ih => rw [pow_succ', map_mul, AlgEquiv.mul_apply, ih, h]

private def act (H : Set M) (g : M) : invariants α H →+* invariants α H :=
  ((α g).toAlgHom.toRingHom.comp (invariants α H).subtype).codRestrict _ (by
    intro x j hj
    change α j (α g x.val) = α g x.val
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_comm, map_mul, AlgEquiv.mul_apply,
      x.property j hj])

private theorem act_val (H : Set M) (g : M) (x : invariants α H) :
    (act α H g x).val = α g x.val := rfl

private theorem invariant_dvd (H : Set M) {x y : invariants α H} (hr : x.val ∈ R⁰)
    (h : x.val ∣ y.val) : x ∣ y := by
  obtain ⟨z, hz⟩ := h
  have hfix : z ∈ invariants α H := by
    intro g hg
    apply (mul_cancel_left_mem_nonZeroDivisors hr).mp
    rw [← hz, ← x.property g hg, ← map_mul, hz.symm, y.property g hg]
  exact ⟨⟨z, hfix⟩, Subtype.ext hz⟩

private theorem regular_subring (S : Subring R) {p : ℕ} (hr : (p : R) ∈ R⁰) :
    (p : S) ∈ (↥S)⁰ := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro x hx
  apply Subtype.ext
  apply mem_nonZeroDivisors_iff_right.mp hr
  simpa only [map_mul, map_natCast, map_zero, Subring.subtype_apply] using congrArg S.subtype hx

private theorem saturated_invariants (H : Set M) {p : ℕ} (hr : (p : R) ∈ R⁰)
    (hs : ∀ a x : R, a ∣ (p : R) → a ^ p ∣ x ^ p → a ∣ x)
    (a x : invariants α H) (ha : a ∣ (p : invariants α H)) (hx : a ^ p ∣ x ^ p) :
    a ∣ x := by
  have h : a.val ∣ (p : R) := by
    simpa only [map_natCast, Subring.subtype_apply] using map_dvd (invariants α H).subtype ha
  have hd : a.val ∣ x.val := hs _ _ h (map_dvd (invariants α H).subtype hx)
  obtain ⟨b, hb⟩ := h
  rw [hb] at hr
  exact invariant_dvd α H (mul_mem_nonZeroDivisors.mp hr).1 hd

private theorem unit_invariants (H : Set M) (t : invariants α H) (ht : IsUnit t.val) :
    IsUnit t := by
  apply isUnit_iff_dvd_one.mpr
  exact invariant_dvd α H ht.mem_nonZeroDivisors (isUnit_iff_dvd_one.mp ht)

private theorem lift_invariants {p : ℕ} (hr : (p : R) ∈ R⁰) (H : Set M) (g : M)
    (lift : fixedLift α p (insert g H)) :
    let T := insert (g ^ p) H
    ∀ x : invariants α T, act α T g x = x →
      ∃ y, act α T g y = y ∧ (p : invariants α T) ∣ x - y ^ p := by
  intro T x hx
  have hx' : α g x.val = x.val := congrArg Subtype.val hx
  have h := ((mem_insert α H (g ^ p) x.val).mp x.property).1
  obtain ⟨y, hy, hd⟩ := lift x.val ((mem_insert α H g _).mpr ⟨h, hx'⟩)
  obtain ⟨hy, hg⟩ := (mem_insert α H g _).mp hy
  let z : invariants α T := ⟨y, (mem_insert α H (g ^ p) _).mpr ⟨hy, fix_power α hg p⟩⟩
  refine ⟨z, Subtype.ext hg, invariant_dvd α T ?_ ?_⟩
  · simpa only [Subring.coe_natCast] using hr
  · rw [Subring.coe_natCast]; exact hd

/-- Relax the invariance condition from g to g^p. On this larger ring g
has order dividing p, and its fixed ring is precisely the previous ring. -/
private theorem fixed_step {p : ℕ} (hp : p.Prime) (hr : (p : R) ∈ R⁰)
    (hs : ∀ a x : R, a ∣ (p : R) → a ^ p ∣ x ^ p → a ∣ x)
    (H : Set M) (g : M) (lift : fixedLift α p (insert g H))
    (δ w : R) (hδ : δ ^ (p * p) = p) (hw : w ^ p = δ) (fw : ∀ i, α i w = w)
    (ζ : R) (order : ζ ^ p = 1) (product : ∏ i ∈ Finset.range (p - 1), (1 - ζ ^ (i + 1)) = (p : R))
    (fz : ∀ i, α i ζ = ζ) (t : R) (ht : t ∈ invariants α H) (hu : IsUnit t)
    (he : α g t = ζ * t) : fixedLift α p (insert (g ^ p) H) := by
  have eigen (n : ℕ) : α (g ^ n) t = ζ ^ n * t := by
    induction n with
    | zero => rw [pow_zero, map_one, pow_zero, one_mul]; rfl
    | succ n ih =>
      rw [pow_succ', map_mul, AlgEquiv.mul_apply, ih, map_mul, map_pow, fz, he,
        pow_succ ζ, mul_assoc]
  let T := insert (g ^ p) H
  let S := invariants α T
  let f (n : ℕ) := act α T (g ^ n)
  have hf (n : ℕ) (x : S) : f 1 (f n x) = f (n + 1) x := by
    apply Subtype.ext
    dsimp only [f]
    rw [act_val, act_val, act_val, pow_one, pow_succ' g n, map_mul, AlgEquiv.mul_apply]
  have hzero (x : S) : f 0 x = x := by
    apply Subtype.ext
    dsimp only [f]
    rw [act_val, pow_zero, map_one]
    rfl
  have hper (x : S) : f p x = x := Subtype.ext (x.property _ (Set.mem_insert _ _))
  have fd (i : M) : α i δ = δ := by rw [← hw, map_pow, fw]
  let a : S := ⟨δ, fun i _ => fd i⟩
  let z : S := ⟨ζ, fun i _ => fz i⟩
  let u : S := ⟨t, (mem_insert α H (g ^ p) t).mpr ⟨ht, by rw [eigen, order, one_mul]⟩⟩
  have hprod : ∏ i ∈ Finset.range (p - 1), (1 - z ^ (i + 1)) = (p : S) := by
    apply S.subtype_injective
    simp only [map_prod, map_sub, map_one, map_pow, map_natCast]
    exact product
  intro x hx
  obtain ⟨y, hy⟩ := cyclic_frobenius hp (regular_subring S hr)
    (saturated_invariants α T hr hs) f hf hzero hper
    (by simp only [f, pow_one]; exact lift_invariants α hr H g lift)
    a (by apply Subtype.ext; simpa only [Subring.coe_pow, Subring.coe_natCast] using hδ)
    (Subtype.ext (fd _)) ⟨⟨w, fun i _ => fw i⟩, Subtype.ext hw⟩ z (Subtype.ext order)
    hprod u (unit_invariants α T u hu) (fun n => Subtype.ext (eigen n)) ⟨x, hx⟩
  refine ⟨y.val, y.property, ?_⟩
  simpa only [map_natCast, map_sub, map_pow, Subring.subtype_apply] using map_dvd S.subtype hy

end Invariants

section Tower

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d e : ℕ} (U : Fin d → Aˣ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Γ" => gamma q d O
local notation "P" => plus c b U
local notation "L" => GenericLimit c b U
local notation "α" => plusAction c b U
local notation "ι" => RingHom.comp (algebraMap A P) b
local notation "γ" => direction c d

private theorem plus_regular : (q : P) ∈ (↥P)⁰ := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro x hx
  apply Subtype.ext
  have h := congrArg (plus c b U).val hx
  rw [map_mul, map_natCast, map_zero] at h
  exact (prime_unit c b U).mul_left_eq_zero.mp h

private theorem plus_saturated (a x : P) (ha : a ∣ (q : P)) (hx : a ^ q ∣ x ^ q) : a ∣ x := by
  have : IsIntegrallyClosedIn P L := inferInstanceAs (IsIntegrallyClosedIn (integralClosure A L) L)
  apply (IsIntegrallyClosedIn.pow_dvd_pow_iff (A := L) hp.out.ne_zero (a := a) ?_).mp hx
  apply isUnit_of_dvd_unit _ (prime_unit c b U)
  simpa only [map_natCast] using map_dvd (algebraMap P L) ha

private theorem coefficient_fixed (a : O) (g : Γ) : α g (ι a) = ι a := by
  apply Subtype.ext
  rw [plusAction_val]
  change genericAction c b U g (algebraMap A L (b a)) = algebraMap A L (b a)
  rw [← modelToK_base c b U 0, modelToK_apply, genericAction_stage,
    awayAction_apply q _ (finiteTwist c b U 0), finiteTwist_base]

private theorem eigen_root (n : ℕ) (i : Fin d) (g : Γ) :
    α g (toPlus c b U n (unitRoot c b U n i)) =
      ι (g.val n i).val.val * toPlus c b U n (unitRoot c b U n i) := by
  apply Subtype.ext
  rw [plusAction_val, Subalgebra.coe_mul, toPlus_val, modelToK_apply, genericAction_stage,
    awayAction_apply q _ (finiteTwist c b U n), finiteTwist_root, map_mul, map_mul,
    ← modelToK_apply, modelToK_base]
  rfl

private theorem coefficient_roots : ∃ δ w : P, δ ^ (q * q) = q ∧ w ^ q = δ ∧ ∀ i, α i w = w := by
  have : IsAbsolutelyIntegrallyClosed O := .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨a, ha⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (q : O)
    (Nat.mul_pos hp.out.pos hp.out.pos)
  obtain ⟨r, hr⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq a hp.out.pos
  exact ⟨ι a, ι r, by rw [← map_pow, ha, map_natCast], by rw [← map_pow, hr],
    coefficient_fixed c b U r⟩

private theorem root_product {n : ℕ} {R : Type} [CommRing R] [IsDomain R] {u : R}
    (hn : 0 < n) (hu : IsPrimitiveRoot u n) :
    ∏ i ∈ Finset.range (n - 1), (1 - u ^ (i + 1)) = (n : R) := by
  cases n with
  | zero => omega
  | succ n => rw [Nat.succ_sub_one, Nat.cast_succ, hu.prod_one_sub_pow_eq_order]

/-- The coordinate at depth n + 1 is an eigenvector for the p^n-th power
of its direction. Its eigenvalue is a primitive p-th root of unity. -/
private theorem lift_next (H : Set Γ) (i : Fin d)
    (hi : ∀ g ∈ H, ∀ n, g.val n i = 1) (n : ℕ)
    (h : fixedLift α q (insert (γ i ^ (q ^ n)) H)) :
    fixedLift α q (insert (γ i ^ (q ^ (n + 1))) H) := by
  obtain ⟨δ, w, hd, hw, hf⟩ := coefficient_roots c b U
  let ζ := (root c.ε c.roots.1 (n + 1)).val.val ^ (q ^ n)
  have hζ : IsPrimitiveRoot ζ q :=
    (primitive c (n + 1)).pow (pow_pos hp.out.pos _) (pow_succ q n)
  let t := toPlus c b U (n + 1) (unitRoot c b U (n + 1) i)
  rw [pow_succ q n, pow_mul]
  refine fixed_step α hp.out (plus_regular c b U) (plus_saturated c b U) H _ h
    δ w hd hw hf (ι ζ) ?_ ?_ (coefficient_fixed c b U ζ) t ?_
    ((unitRoot_unit c b U (n + 1) i).map _) ?_
  · rw [← map_pow, hζ.pow_eq_one, map_one]
  · simpa only [map_prod, map_sub, map_one, map_pow, map_natCast] using
      congrArg (ι) (root_product hp.out.pos hζ)
  · intro g hg
    dsimp only [t]
    rw [eigen_root, hi g hg, Subgroup.coe_one, Units.val_one, map_one, one_mul]
  · dsimp only [t]
    rw [eigen_root, Subgroup.coe_pow, Pi.pow_apply, Pi.pow_apply, direction_apply,
      ite_eq_left rfl, Subgroup.coe_pow, Units.val_pow_eq_pow_val]

/-- Each element of the uncompleted closure occurs at finite depth,
so a sufficiently high power of the chosen direction fixes it. -/
private theorem lift_union (H : Set Γ) (i : Fin d)
    (hi : ∀ g ∈ H, ∀ n, g.val n i = 1)
    (h : fixedLift α q (insert (γ i) H)) : fixedLift α q H := by
  have hh (n : ℕ) : fixedLift α q (insert (γ i ^ (q ^ n)) H) := by
    induction n with
    | zero => rwa [pow_zero, pow_one]
    | succ n ih => exact lift_next c b U H i hi n ih
  intro x hx
  obtain ⟨n, hn⟩ := plusAction_finite c b U x
  have he : (γ i ^ (q ^ n)).val n = (1 : Γ).val n := by
    funext j
    apply Subtype.ext
    rw [Subgroup.coe_pow, Pi.pow_apply, Pi.pow_apply, Subgroup.coe_pow]
    exact (mem_rootsOfUnity _ _).mp ((γ i).val n j).property
  have hfix := hn _ _ he
  rw [map_one] at hfix
  obtain ⟨y, hy, hd⟩ := hh n x ((mem_insert α H _ x).mpr ⟨hx, hfix⟩)
  exact ⟨y, ((mem_insert α H _ y).mp hy).1, hd⟩

private theorem remove_directions (I : Finset (Fin d))
    (h : fixedLift α q (γ '' (I : Set (Fin d)))) : ClosureFrobenius c b U := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty] at h
    apply (TauCeti.surjective_pow_modP_iff P).mpr
    intro x
    obtain ⟨y, _, hy⟩ := h x (fun _ hg => hg.elim)
    exact ⟨y, hy⟩
  | @insert i I hi ih =>
    rw [Finset.coe_insert, Set.image_insert_eq] at h
    apply ih
    apply lift_union c b U _ i _ h
    rintro _ ⟨j, hj, rfl⟩ n
    rw [direction_apply, ite_eq_right (show i ≠ j from fun e => hi (e ▸ hj))]

variable (V : Fin e → Aˣ) (j : Fin d → Fin e)

private theorem fixed_image (h : ∀ i, V (j i) = U i)
    (i : Fin e) (hi : i ∉ Set.range j) (x : P) :
    plusAction c b V (direction c e i) ((reindex c b U V j h).onPlus x) =
      (reindex c b U V j h).onPlus x := by
  have he : project c j (direction c e i) = 1 := by
    apply Subtype.ext
    funext n k
    rw [project_apply, direction_apply, ite_eq_right (fun hk => hi ⟨k, hk⟩)]
    rfl
  rw [plusAction_reindex, he, map_one]
  rfl

private theorem lift_sublist (h : ∀ i, V (j i) = U i) (hj : Function.Injective j)
    (hU : ClosureFrobenius c b U) : ClosureFrobenius c b V := by
  classical
  let I := Finset.univ.filter fun i => i ∉ Set.range j
  apply remove_directions c b V I
  intro x hx
  have hi (i : Fin e) : i ∈ I ↔ i ∉ Set.range j :=
    (Finset.mem_filter).trans (and_iff_right (Finset.mem_univ _))
  obtain ⟨y, rfl⟩ := exists_onPlus_of_fixed c b U V j h hj x fun i h' =>
    hx _ ⟨i, (hi i).mpr h', rfl⟩
  obtain ⟨z, hz⟩ := (surjective_pow_modP_iff P).mp hU y
  refine ⟨(reindex c b U V j h).onPlus z, ?_, ?_⟩
  · rintro _ ⟨i, h', rfl⟩
    exact fixed_image c b U V j h i ((hi i).mp h') z
  · simpa only [map_natCast, map_sub, map_pow] using map_dvd (reindex c b U V j h).onPlus hz

/-- Frobenius surjectivity is preserved when more Kummer roots of units
are included. To allow repeated labels, first use the concatenated list
and then identify the two occurrences of each old label by a retraction. -/
theorem closureFrobenius_reindex (h : ∀ i, V (j i) = U i)
    (hU : ClosureFrobenius c b U) : ClosureFrobenius c b V := by
  let W := Fin.append U V
  have hW := lift_sublist c b U W (Fin.castAdd e) (Fin.append_left U V)
    (Fin.castAdd_injective d e) hU
  let k := Fin.append j (id : Fin e → Fin e)
  have hk : ∀ i, V (k i) = W i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simp only [k, W, Fin.append_left, h]
    · simp only [k, W, Fin.append_right, id_eq]
  let l := reindex c b V W (Fin.natAdd d) (Fin.append_right U V)
  let r := reindex c b W V k hk
  have e0 : r.comp l = TowerMap.identity c b V := by
    apply TowerMap.ext_roots
    intro n i
    dsimp only [l, r]
    rw [TowerMap.comp_apply, reindex_root, reindex_root, TowerMap.identity_apply]
    rw [show k (Fin.natAdd d i) = i from Fin.append_right j id i]
  apply (surjective_pow_modP_iff (plus c b V)).mpr
  intro x
  obtain ⟨z, hz⟩ := (surjective_pow_modP_iff (plus c b W)).mp hW (l.onPlus x)
  refine ⟨r.onPlus z, ?_⟩
  have hd := map_dvd r.onPlus hz
  rw [map_natCast, map_sub, map_pow, ← TowerMap.onPlus_comp, e0, TowerMap.onPlus_id] at hd
  exact hd

end Tower

section Period

open CategoryTheory

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, via BS Theorem 17.2, p. 118,
footnote 22. Frobenius is surjective modulo p on the enlarged integral
closure before completion. -/
theorem period_closureFrobenius_proved
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c))) :
    ClosureFrobenius c (coeff c F) (periodUnits c F s) :=
  closureFrobenius_reindex c (coeff c F) (frameUnits c F) (periodUnits c F s)
    (frameSlots c F s) (periodUnits_frame c F s) (frameFrobenius c F)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, via BS Theorem 17.2, p. 118,
footnote 22. The p-completed integral closure in the Kummer tower of
any generating set containing the frame is integral perfectoid. -/
theorem bs_17_2_enlargedKummer_perfectoid_proved
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c))) :
    TauCeti.Perfectoid.IsIntegralPerfectoid p.val
      (Completed c (coeff c F) (periodUnits c F s)) :=
  (period_perfectoid_iff c F s).mpr (period_closureFrobenius_proved c F s)

end Period

end Masullo.Foundations.PrismaticSite.EnlargedKummer
