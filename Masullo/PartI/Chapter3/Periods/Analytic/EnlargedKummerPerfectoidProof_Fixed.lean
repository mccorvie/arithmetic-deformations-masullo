module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension

/-!
# Fixed elements in the enlarged Kummer tower

At each finite level, projection onto a sublist of labels is a quotient
of torsors. The same argument gives injectivity for the level transitions.
In the generic direct limit we can thus descend fixed elements to the
sublist, and test integrality there before completing.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open Ideal KummerTorus EtaleKummerTower
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Torsors

open TauCeti.Algebra

private theorem torsor_descent {B X Y H J : Type} [CommRing B] [CommRing X] [CommRing Y]
    [Group H] [Group J] [Finite H] [Finite J] [Algebra B X] [Algebra B Y]
    [MulSemiringAction H X] [SMulCommClass H B X]
    [MulSemiringAction J Y] [SMulCommClass J B Y]
    (hx : IsFiniteEtaleTorsor H B X) (hy : IsFiniteEtaleTorsor J B Y)
    (l : X →+* Y) (hl : ∀ b, l (algebraMap B X b) = algebraMap B Y b)
    (π : J →* H) (hs : Function.Surjective π)
    (he : ∀ j x, j • l x = l (π j • x)) :
    Function.Injective l ∧ ∀ y : Y, (∀ j, π j = 1 → j • y = y) → ∃ x, l x = y := by
  let := l.toAlgebra
  have : IsScalarTower B X Y := IsScalarTower.of_algebraMap_eq fun b => (hl b).symm
  have hπ : ∀ j x, j • algebraMap X Y x = algebraMap X Y (π j • x) := he
  have := smulCommClass_ker hπ
  have ht := IsFiniteEtaleTorsor.of_surjective (A := B) hs hπ
  obtain ⟨h, hi, _⟩ := isFiniteEtaleTorsor_iff.mp ht
  exact ⟨FaithfulSMul.algebraMap_injective X Y,
    fun y hfix => hi.isInvariant y (fun j => hfix j.val j.property)⟩

end Torsors

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d e : ℕ} (U : Fin d → Aˣ) (V : Fin e → Aˣ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "μ" k:max n:max => (Fin k → rootsOfUnity (q ^ n) O)
local notation "Γ" k:max => gamma q k O
local notation "D" u:max n:max => Aux(q, c, b, u, n)
local notation "K" u:max n:max => Kn(q, c, b, u, n)
local notation "K₀" => GenericRing q A

section Finite

/-- Apply torsor descent after inverting p. This works for a change of
depth and for an injection of lists at a single depth. -/
private theorem compare_levels (m n : ℕ)
    (l : D U m →+* D V n)
    (hl : ∀ a, l (base c b U m a) = base c b V n a)
    (π : μ e n →* μ d m) (hs : Function.Surjective π)
    (he : ∀ g x, finiteTwist c b V n g (l x) = l (finiteTwist c b U m (π g) x)) :
    letI := awayAction q (K V n) (finiteTwist c b V n)
    let i := localMap q (K U m) (K V n) l
    Function.Injective i ∧ ∀ y : K V n, (∀ g, π g = 1 → g • y = y) → ∃ x, i x = y := by
  have : NeZero (q ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have : NeZero (q ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  let := awayAlgebra q K₀ (K U m) (base c b U m)
  let := awayAction q (K U m) (finiteTwist c b U m)
  let := awayComm q K₀ (K U m) (base c b U m) (finiteTwist c b U m) (finiteTwist_base c b U m)
  let := awayAlgebra q K₀ (K V n) (base c b V n)
  let := awayAction q (K V n) (finiteTwist c b V n)
  let := awayComm q K₀ (K V n) (base c b V n) (finiteTwist c b V n) (finiteTwist_base c b V n)
  let i := localMap q (K U m) (K V n) l
  refine torsor_descent (B := K₀) (torsor c b U m) (torsor c b V n) i ?_ π hs ?_
  · have h : i.comp (localMap q K₀ (K U m) (base c b U m)) =
        localMap q K₀ (K V n) (base c b V n) := by
      apply generic_ext q
      intro a
      rw [RingHom.comp_apply, localMap_apply, localMap_apply, localMap_apply, hl]
    exact DFunLike.congr_fun h
  · intro g x
    have h : (MulSemiringAction.toRingHom (μ e n) (K V n) g).comp i =
        i.comp (MulSemiringAction.toRingHom (μ d m) (K U m) (π g)) := by
      apply generic_ext q
      intro z
      change g • localMap q (K U m) (K V n) l (algebraMap (D U m) _ z) =
        localMap q (K U m) (K V n) l (π g • algebraMap (D U m) (K U m) z)
      rw [localMap_apply, awayAction_apply q (K V n) (finiteTwist c b V n),
        awayAction_apply q (K U m) (finiteTwist c b U m), localMap_apply, he]
    exact DFunLike.congr_fun h x

/-- Lift a finite tuple as a product of coordinate directions. A trivial
coordinate uses exponent zero, which keeps the lift in the same kernel. -/
private theorem lift_tuple (d n : ℕ) (g : μ d n) :
    ∃ a : Fin d → ℕ, (∀ i, g i = 1 → a i = 0) ∧
      (∏ i, direction c d i ^ a i).val n = g := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have h (i : Fin d) : ∃ k : ℕ, (g i = 1 → k = 0) ∧ root c.ε c.roots.1 n ^ k = g i := by
    by_cases hi : g i = 1
    · exact ⟨0, fun _ => rfl, by rw [pow_zero, hi]⟩
    obtain ⟨k, _, hk⟩ := (primitive c n).eq_pow_of_pow_eq_one
      ((mem_rootsOfUnity' _ _).mp (g i).property)
    refine ⟨k, fun he => (hi he).elim, Subtype.ext (Units.ext ?_)⟩
    rwa [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
  choose a ha he using h
  refine ⟨a, ha, ?_⟩
  funext j
  let ev : Γ d →* rootsOfUnity (q ^ n) O :=
    { toFun := fun t => t.val n j
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  change ev _ = _
  rw [map_prod, Finset.prod_eq_single j]
  · rw [map_pow, show ev (direction c d j) = _ from direction_apply c d j j n,
      ite_eq_left rfl, he]
  · intro i _ hi
    rw [map_pow, show ev (direction c d i) = _ from direction_apply c d i j n,
      ite_eq_right (Ne.symm hi), one_pow]
  · simp

private def down (d n : ℕ) : μ d (n + 1) →* μ d n where
  toFun g i := ⟨(g i).val ^ q, (mem_rootsOfUnity _ _).mpr (by
    rw [← pow_mul, ← pow_succ']
    exact (mem_rootsOfUnity _ _).mp (g i).property)⟩
  map_one' := funext fun i => Subtype.ext (one_pow _)
  map_mul' g h := funext fun i => Subtype.ext (mul_pow (g i).val (h i).val _)

private theorem down_apply (n : ℕ) (g : Γ d) : down c d n (g.val (n + 1)) = g.val n :=
  funext fun i => Subtype.ext (g.property n i)

private theorem gamma_onto (d n : ℕ) (g : μ d n) : ∃ t : Γ d, t.val n = g := by
  obtain ⟨a, _, ha⟩ := lift_tuple c d n g
  exact ⟨_, ha⟩

private theorem injective_next (n : ℕ) :
    Function.Injective (transitionK c b U n (n + 1) n.le_succ) := by
  have eq : transitionK c b U n (n + 1) n.le_succ =
      localMap q (K U n) (K U (n + 1)) (advance c b U n.le_succ) := by
    apply generic_ext q
    intro a
    rw [transitionK_apply, localMap_apply]
  rw [eq]
  refine (compare_levels c b U U n (n + 1) (advance c b U n.le_succ)
    (advance_base c b U n.le_succ) (down c d n) ?_ ?_).1
  · intro g
    obtain ⟨t, rfl⟩ := gamma_onto c d n g
    exact ⟨_, down_apply c n t⟩
  · intro g x
    obtain ⟨t, rfl⟩ := gamma_onto c d (n + 1) g
    rw [down_apply]
    have h := (twistMap c b U t).natural n.le_succ x
    rwa [twistMap_apply, twistMap_apply] at h

/-- Each finite generic torsor embeds into the generic union. -/
theorem intoK_injective (n : ℕ) : Function.Injective (intoK c b U n) := by
  have h := directed c b U
  -- Compare via the universal property, using only the public API of intoK.
  let a := Ring.DirectLimit.of (fun i => K U i) (fun i j l => transitionK c b U i j l)
  have ha : ∀ m k l x, a k (transitionK c b U m k l x) = a m x :=
    fun _ _ l x => Ring.DirectLimit.of_f (G := fun i => K U i)
      (f := fun i j l => transitionK c b U i j l) l x
  suffices Function.Injective (a n) by
    intro x y e
    apply this
    rw [← descK_into c b U a ha n x, ← descK_into c b U a ha n y, e]
  refine Ring.DirectLimit.of_injective (G := fun i => K U i) (transitionK c b U) ?_ n
  intro i j hij
  induction hij with
  | refl => exact fun x y e => (h.map_self x).symm.trans (e.trans (h.map_self y))
  | @step j hij ih =>
    intro x y e
    apply ih
    apply injective_next c b U j
    rw [h.map_map, h.map_map]
    exact e

end Finite

section Labels

variable (j : Fin d → Fin e)

private def restrictTuple (n : ℕ) : μ e n →* μ d n where
  toFun g := g ∘ j
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem compare_labels (h : ∀ i, V (j i) = U i)
    (hj : Function.Injective j) (n : ℕ) :
    letI := awayAction q (K V n) (finiteTwist c b V n)
    let i := (reindex c b U V j h).atK n
    Function.Injective i ∧ ∀ y : K V n, (∀ g : μ e n, g ∘ j = 1 → g • y = y) →
      ∃ x, i x = y := by
  let l := reindex c b U V j h
  have eq : l.atK n = localMap q (K U n) (K V n) (l.app n) := by
    apply generic_ext q
    intro a
    rw [TowerMap.atK_apply, localMap_apply]
  dsimp only
  rw [show (reindex c b U V j h).atK n = _ from eq]
  apply compare_levels c b U V n n (l.app n) (l.over n) (restrictTuple c j n)
  · intro g
    exact ⟨Function.extend j g 1, funext fun i => hj.extend_apply _ _ i⟩
  · exact finiteTwist_reindex c b U V j h n

/-- Inserting additional independent labels embeds the generic tower. -/
theorem reindex_generic_injective (h : ∀ i, V (j i) = U i)
    (hj : Function.Injective j) :
    Function.Injective (reindex c b U V j h).generic := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n, y, rfl⟩ := exists_stage c b U x
  rw [TowerMap.generic_intoK] at hx
  have hy := (intoK_injective c b V n) (hx.trans (map_zero _).symm)
  have hz := (compare_labels c b U V j h hj n).1 (hy.trans (map_zero _).symm)
  rw [hz, map_zero]

private theorem fixed_prod {M T : Type} [CommMonoid M] [CommRing T]
    (a : M →* (T ≃ₐ[ℤ] T)) (x : T) (g : Fin e → M) (k : Fin e → ℕ)
    (hk : ∀ i, k i ≠ 0 → a (g i) x = x) :
    a (∏ i, g i ^ k i) x = x := by
  have h (i : Fin e) : a (g i ^ k i) x = x := by
    by_cases hi : k i = 0
    · rw [hi, pow_zero, map_one]; rfl
    have hfix := hk i hi
    suffices ∀ n : ℕ, a (g i ^ n) x = x from this (k i)
    intro n
    induction n with
    | zero => rw [pow_zero, map_one]; rfl
    | succ n ih => rw [pow_succ', map_mul, AlgEquiv.mul_apply, ih, hfix]
  induction (Finset.univ : Finset (Fin e)) using Finset.induction_on with
  | empty => rw [Finset.prod_empty, map_one]; rfl
  | @insert i I hi ih => rw [Finset.prod_insert hi, map_mul, AlgEquiv.mul_apply, ih, h]

/-- A fixed integral element comes from an integral element on the shorter
list. Injectivity on the generic union lets us reflect integrality. -/
theorem exists_onPlus_of_fixed (h : ∀ i, V (j i) = U i)
    (hj : Function.Injective j) (x : plus c b V)
    (hx : ∀ i, i ∉ Set.range j → plusAction c b V (direction c e i) x = x) :
    ∃ y, (reindex c b U V j h).onPlus y = x := by
  obtain ⟨n, z, hz⟩ := exists_stage c b V x.val
  let := awayAction q (K V n) (finiteTwist c b V n)
  have hfix (g : μ e n) (hg : g ∘ j = 1) : g • z = z := by
    obtain ⟨a, ha, he⟩ := lift_tuple c e n g
    have hf := fixed_prod (plusAction c b V) x (direction c e) a (by
      intro i hi
      apply hx
      rintro ⟨i, rfl⟩
      exact hi (ha _ (congrFun hg i)))
    apply intoK_injective c b V n
    rw [← he, ← genericAction_stage, hz, ← plusAction_val, hf]
  obtain ⟨y, hy⟩ := (compare_labels c b U V j h hj n).2 z hfix
  let f := reindex c b U V j h
  have eq : f.generic (intoK c b U n y) = x.val := by
    rw [TowerMap.generic_intoK, hy, hz]
  let l : GenericLimit c b U →ₐ[A] GenericLimit c b V :=
    { f.generic with commutes' := f.generic_base }
  have hi : IsIntegral A (intoK c b U n y) := by
    apply (isIntegral_algHom_iff l (reindex_generic_injective c b U V j h hj)).mp
    change IsIntegral A (f.generic _)
    rw [eq]
    exact (mem_plus c b V _).mp x.property
  exact ⟨⟨_, (mem_plus c b U _).mpr hi⟩, Subtype.ext ((f.onPlus_val _).trans eq)⟩

end Labels

end Masullo.Foundations.PrismaticSite.EnlargedKummer
