module

public import Masullo.PartII.Chapter3.Completed.SiteSectionsUncompleted_Completion
public import Masullo.PartII.Chapter2.UncompletedSite.Cohomology
import Mathlib.Algebra.Homology.Functor
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Filtered.Final
import StacksFrontier.Algebra.Homology.DerivedCategory.Products
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal
import StacksFrontier.Homology.KFlat.Bifunctor

/-!
# Completion of normalized chart diagrams

Paper: Complete Lemma II.3.3.3.1, pp. 179–180, Equations (II.3.3.2.3) and (II.3.3.3.2).
We work directly with limits of modules and test the map before taking derived
sections. The diagonal and mapping cone arguments adapt those for smooth
presentations in SmoothSiteEtalePullback. Here the torsion bound at order r
suffices, including when the generator is zero.
-/

public section
noncomputable section
namespace Masullo.ADIV.SiteSectionsUncompleted.ChartCompletion

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2

attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A]

section
open CategoryTheory.Pretriangulated CochainComplex HomologicalComplex
variable {S : Type u} [CommRing S]

/-- Exactness of `0 → M → M ⊕ N → N → 0` for the maps `(-r,g)` and `(g,r)`.
This tests derived reduction modulo r without requiring r to be regular. -/
private def ExactMod (r : S) {M N : ModuleCat.{u} S} (g : M ⟶ N) : Prop :=
  (∀ y : N, ∃ (b : M) (z : N), y = g b + r • z) ∧
  (∀ (b : M) (x : N), g b + r • x = 0 → ∃ s : M, r • s = -b ∧ g s = x) ∧
  (∀ b : M, r • b = 0 → g b = 0 → b = 0)

section Cone

variable {X Y : CochainComplex (ModuleCat.{u} S) ℤ}

private def pair (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j) (a : X.X j) (b : Y.X i) :
    (mappingCone f).X i :=
  (mappingCone.inl f).v j i (by omega) a + (mappingCone.inr f).f i b

private theorem pair_surj (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j)
    (v : (mappingCone f).X i) : ∃ (a : X.X j) (b : Y.X i), v = pair f h a b := by
  refine ⟨(mappingCone.fst f).val.v i j h v, (mappingCone.snd f).v i i (add_zero i) v, ?_⟩
  exact (congrArg (fun k : (mappingCone f).X i ⟶ (mappingCone f).X i => k v)
    (mappingCone.id_X f i j h)).symm

private theorem pair_zero (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j) (a : X.X j) (b : Y.X i)
    (he : pair f h a b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · have e := congrArg ((mappingCone.fst f).val.v i j h) he
    rw [pair, map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v, map_zero] at e
    exact (add_zero a).symm.trans e
  · have e := congrArg ((mappingCone.snd f).v i i (add_zero i)) he
    rw [pair, map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v, map_zero] at e
    exact (zero_add b).symm.trans e

private theorem pair_d (f : X ⟶ Y) {i j k : ℤ} (h : i + 1 = j) (h' : j + 1 = k)
    (a : X.X j) (b : Y.X i) :
    (mappingCone f).d i j (pair f h a b) =
      pair f h' (-X.d j k a) (f.f j a + Y.d i j b) := by
  rw [pair, map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    mappingCone.inl_v_d f j i k _ (by omega), mappingCone.inr_f_d]
  rw [pair, map_neg, map_add]
  change (mappingCone.inr f).f j (f.f j a) - (mappingCone.inl f).v k j (by omega) (X.d j k a) +
    (mappingCone.inr f).f j (Y.d i j b) = _
  abel

private theorem pair_add (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j)
    (a c : X.X j) (b d : Y.X i) :
    pair f h a b + pair f h c d = pair f h (a + c) (b + d) := by
  simp only [pair, map_add]
  abel

private theorem neg_pair (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j)
    (a : X.X j) (b : Y.X i) : -pair f h a b = pair f h (-a) (-b) := by
  simp only [pair, map_neg]
  abel

private theorem scalar_pair (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j) (r : S)
    (a : X.X j) (b : Y.X i) :
    (r • 𝟙 (mappingCone f)).f i (pair f h a b) = pair f h (r • a) (r • b) := by
  change r • pair f h a b = _
  rw [pair, pair, smul_add, map_smul, map_smul]

private theorem dd (X : CochainComplex (ModuleCat.{u} S) ℤ) (i j k : ℤ)
    (a : X.X i) : X.d j k (X.d i j a) = 0 := by
  rw [← ModuleCat.comp_apply, d_comp_d]
  rfl

private theorem fd (f : X ⟶ Y) (i j : ℤ) (a : X.X i) :
    f.f j (X.d i j a) = Y.d i j (f.f i a) := by
  rw [← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply]

private theorem primitive (r : S) (f : X ⟶ Y) (hf : ∀ i, ExactMod r (f.f i))
    {i j k : ℤ} (a : X.X k) (b : Y.X j) (x : X.X j) (y : Y.X i)
    (hb : f.f k a + Y.d j k b = 0) (hx : r • a + -X.d j k x = 0)
    (hy : r • b + (f.f j x + Y.d i j y) = 0) :
    ∃ (s : X.X j) (t : Y.X i) (z : X.X i), X.d j k s = a ∧
      -(f.f j s + Y.d i j t) = b ∧ r • s + -X.d i j z = x ∧ r • t + f.f i z = y := by
  obtain ⟨z, t, ht⟩ := (hf i).1 y
  have h : f.f j (x + X.d i j z) + r • (b + Y.d i j t) = 0 := by
    rw [ht, map_add, map_smul] at hy
    rw [map_add, fd, smul_add]
    exact (show _ = r • b + (f.f j x + (Y.d i j (f.f i z) + r • Y.d i j t)) by abel).trans hy
  obtain ⟨s, hs, hs'⟩ := (hf j).2.1 _ _ h
  refine ⟨-s, t, z, ?_, by rw [map_neg, hs']; abel, by rw [smul_neg, hs]; abel,
    (add_comm _ _).trans ht.symm⟩
  apply sub_eq_zero.mp
  apply (hf k).2.2
  · rw [smul_sub, ← map_smul, smul_neg, hs, neg_neg, map_add, dd, add_zero,
      eq_neg_of_add_eq_zero_left hx, neg_neg, sub_self]
  · rw [map_sub, fd, map_neg, hs', map_neg, map_add, dd, add_zero,
      eq_neg_of_add_eq_zero_left hb, sub_self]

/-- Invert r on the cone by solving for a primitive in its second cone. -/
private theorem quasiIso_scalar_cone (r : S) (f : X ⟶ Y) (hf : ∀ i, ExactMod r (f.f i)) :
    QuasiIso (r • 𝟙 (mappingCone f)) := by
  let g := r • 𝟙 (mappingCone f)
  apply (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone g).mpr
  intro i
  rw [exactAt_iff' _ (i-1) i (i+1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro v hv
  change (mappingCone g).d i (i+1) v = 0 at hv
  obtain ⟨ab, xy, rfl⟩ := pair_surj g (i := i) rfl v
  obtain ⟨a, b, rfl⟩ := pair_surj f (i := i+1) rfl ab
  obtain ⟨x, y, rfl⟩ := pair_surj f (i := i) rfl xy
  rw [pair_d _ _ rfl] at hv
  obtain ⟨hab, hxy⟩ := pair_zero _ _ _ _ hv
  rw [neg_eq_zero, pair_d _ _ rfl] at hab
  have hb := (pair_zero _ _ _ _ hab).2
  dsimp only [g] at hxy
  rw [scalar_pair, pair_d _ _ rfl, pair_add] at hxy
  obtain ⟨hx, hy⟩ := pair_zero _ _ _ _ hxy
  obtain ⟨s, t, z, hs, ht, hz, he⟩ := primitive r f hf a b x y hb hx hy
  have h : i - 1 + 1 = i := by omega
  refine ⟨pair g h (pair f rfl s t) (pair f h z 0), ?_⟩
  change (mappingCone g).d (i-1) i _ = _
  rw [pair_d _ _ rfl, pair_d _ _ rfl, neg_pair, neg_neg, hs, ht]
  dsimp only [g]
  rw [scalar_pair, pair_d _ _ rfl, pair_add, map_zero, add_zero, hz, he]

end Cone

private theorem cone_diagram {C : Type (u + 1)} [Category.{u} C]
    {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ} (f : K ⟶ L) (x : A)
    (h : ∀ (i : ℤ) (c : C), ExactMod x ((f.f i).app c)) :
    QuasiIso (x • 𝟙 (mappingCone f)) := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun c => ?_
  let E := (evaluation C (ModuleCat.{u} A)).obj c
  let e := mappingCone.mapHomologicalComplexIso f E
  let t := (E.mapHomologicalComplex (.up ℤ)).map f
  have ht : QuasiIso (x • 𝟙 (mappingCone t)) := quasiIso_scalar_cone x t (fun i => h i c)
  have he : QuasiIso (x • 𝟙 ((E.mapHomologicalComplex _).obj (mappingCone f))) := by
    refine (quasiIso_iff_comp_right _ e.hom).mp ?_
    rw [Linear.smul_comp, Category.id_comp,
      ← Category.comp_id e.hom, ← Linear.comp_smul]
    exact quasiIso_comp e.hom (x • 𝟙 (mappingCone t))
  exact he

end

/-- The square of multiplication by h is exact as a three-term complex,
and the target is derived complete at h. -/
def LevelComparison (h : A) {M P : ModuleCat.{u} A} (f : M ⟶ P) : Prop :=
  ExactMod h f ∧ IsDerivedCompleteAt P h

section
variable {D E : ModuleCat.{u} A} {f : D ⟶ E} {h : A}

-- The cofinal diagonal, indexed by n with both precisions n+1.
private structure Tower (f : D ⟶ E) (h : A) where
  M : ℕ → ModuleCat.{u} A
  P : ℕ → ModuleCat.{u} A
  t (n : ℕ) : M (n+1) ⟶ M n
  u (n : ℕ) : P (n+1) ⟶ P n
  q (n : ℕ) : M n ⟶ P n
  d (n : ℕ) : D ⟶ M n
  e (n : ℕ) : E ⟶ P n
  sur (n : ℕ) : Function.Surjective (t n)
  lift (n : ℕ) : Function.Surjective (q n)
  ker (n : ℕ) (z : M n) : q n z = 0 ↔ ∃ w : M n, z = h ^ (n+1) • w
  kill (n : ℕ) (z : M (n+1)) : h • z = 0 → q n (t n z) = 0 → t n z = 0
  comm (n : ℕ) (z : M (n+1)) : q n (t n z) = u n (q (n+1) z)
  wd (n : ℕ) (x : D) : t n (d (n+1) x) = d n x
  we (n : ℕ) (x : E) : u n (e (n+1) x) = e n x
  wf (n : ℕ) (x : D) : e n (f x) = q n (d n x)
  limD (a : ∀ n, M n) : (∀ n, t n (a (n+1)) = a n) → ∃! x : D, ∀ n, d n x = a n
  limE (a : ∀ n, P n) : (∀ n, u n (a (n+1)) = a n) → ∃! x : E, ∀ n, e n x = a n

-- Choose arbitrary lifts of y. Their successive differences are multiples
-- of h^(n+1), so we can make the lifts compatible by subtracting h • c.
private theorem sur (T : Tower f h) (y : E) :
    ∃ (b : D) (z : E), y = f b + h • z := by
  choose a ha using fun n => T.lift n (T.e n y)
  have hd (n : ℕ) : T.q n (T.t n (a (n+1)) - a n) = 0 := by
    rw [map_sub, T.comm, ha, ha, T.we, sub_self]
  choose w hw using fun n => (T.ker n _).mp (hd n)
  choose r hr using fun n (v : T.M n) => T.sur n (v + h ^ n • w n)
  let c : ∀ n, T.M n := Nat.rec (motive := fun n => T.M n) 0 r
  have hc (n : ℕ) : T.t n (c (n+1)) = c n + h ^ n • w n := hr n (c n)
  -- Start the correction one order deeper, so it descends at order n+1.
  let v (n : ℕ) := T.t n (c (n+1))
  have hv (n : ℕ) : T.u n (T.q (n+1) (v (n+1))) = T.q n (v n) := by
    rw [← T.comm, show v (n+1) = _ from hc (n+1), map_add, map_smul, map_add,
      (T.ker n (h ^ (n+1) • T.t n (w (n+1)))).mpr ⟨_, rfl⟩, add_zero]
  obtain ⟨z, hz, -⟩ := T.limE (fun n => T.q n (v n)) hv
  have hb (n : ℕ) : T.t n (a (n+1) - h • c (n+1)) = a n - h • c n := by
    rw [map_sub, map_smul, hc, smul_add, ← mul_smul, ← pow_succ', ← hw]
    abel
  obtain ⟨b, hb', -⟩ := T.limD (fun n => a n - h • c n) hb
  refine ⟨b, z, (T.limE (fun n => T.e n y) (fun n => T.we n y)).unique (fun _ => rfl) ?_⟩
  intro n
  rw [map_add, map_smul, T.wf, hb', hz, show v n = _ from hc n, map_sub, map_smul, ha,
    map_add, smul_add, ← map_smul (T.q n).hom h (h ^ n • w n), ← mul_smul, ← pow_succ',
    (T.ker n (h ^ (n+1) • w n)).mpr ⟨_, rfl⟩, add_zero, sub_add_cancel]

-- Correct each lift of x so its multiple by h is -b. After one transition
-- this correction is invisible in the quotient. The torsion bound kills
-- the discrepancy between consecutive corrected lifts.
private theorem middle (T : Tower f h) (b : D) (x : E)
    (hx : f b + h • x = 0) : ∃ s : D, h • s = -b ∧ f s = x := by
  choose a ha using fun n => T.lift n (T.e n x)
  have hd (n : ℕ) : T.q n (T.d n b + h • a n) = 0 := by
    rw [map_add, map_smul, ha, ← T.wf, ← map_smul, ← map_add, hx, map_zero]
  choose w hw using fun n => (T.ker n _).mp (hd n)
  let c (n : ℕ) := a n - h ^ n • w n
  have hc (n : ℕ) : h • c n = -T.d n b := by
    dsimp only [c]
    rw [smul_sub, ← mul_smul, ← pow_succ', ← hw]
    abel
  have hq (n : ℕ) : T.q n (T.t n (c (n+1))) = T.e n x := by
    dsimp only [c]
    rw [map_sub, map_smul, map_sub, (T.ker n (h ^ (n+1) • T.t n (w (n+1)))).mpr ⟨_, rfl⟩,
      sub_zero, T.comm, ha, T.we]
  have ht (n : ℕ) : T.t n (T.t (n+1) (c (n+2))) = T.t n (c (n+1)) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply T.kill n
    · rw [smul_sub, ← map_smul, hc, hc, map_neg, T.wd, sub_self]
    · rw [map_sub, map_sub, hq, T.comm, hq, T.we, sub_self]
  obtain ⟨s, hs, -⟩ := T.limD (fun n => T.t n (c (n+1))) ht
  refine ⟨s, (T.limD (fun n => T.d n (-b)) (fun n => T.wd n (-b))).unique ?_ (fun _ => rfl),
    (T.limE (fun n => T.e n x) (fun n => T.we n x)).unique ?_ (fun _ => rfl)⟩
  · intro n
    rw [map_smul, hs, ← map_smul, hc, map_neg, T.wd, map_neg]
  · intro n
    rw [T.wf, hs, hq]

private theorem tower (T : Tower f h) : ExactMod h f := by
  refine ⟨sur T, middle T, fun b hb he =>
    (T.limD (fun n => T.d n 0) (fun n => T.wd n 0)).unique ?_ (fun _ => rfl)⟩
  intro n
  rw [map_zero, ← T.wd]
  apply T.kill
  · rw [← map_smul, hb, map_zero]
  · rw [T.wd, ← T.wf, he, map_zero]
end

section
local notation "ν" => Nat.succPNat

private theorem diagonal {J : Type} [SmallCategory J] (F : J ⥤ ModuleCat.{u} A)
    (p : ℕᵒᵈ ⥤ J) [p.Initial] (a : ∀ n : ℕ, F.obj (p.obj (OrderDual.toDual n)))
    (ha : ∀ n : ℕ, (F.map (p.map (homOfLE (show OrderDual.toDual (n+1) ≤ OrderDual.toDual n
      from Nat.le_succ n)))).hom (a (n+1)) = a n) :
    ∃! x : ↑(limit F), ∀ n : ℕ, (limit.π F (p.obj (OrderDual.toDual n))).hom x = a n := by
  have hl := isLimitOfPreserves (forget (ModuleCat.{u} A))
    ((Functor.Initial.isLimitWhiskerEquiv p _).symm (limit.isLimit F))
  let D := p ⋙ F
  let v {i j : ℕ} (h : i ≤ j) : OrderDual.toDual j ⟶ OrderDual.toDual i := homOfLE h
  have h (i j : ℕ) (hij : i ≤ j) : (D.map (v hij)).hom (a j) = a i := by
    induction hij with
    | refl =>
      rw [Subsingleton.elim (v (le_refl i)) (𝟙 _), D.map_id]
      rfl
    | @step j e ih =>
      rw [Subsingleton.elim (v (Nat.le.step e)) (v (Nat.le_succ j) ≫ v e), D.map_comp]
      exact (congrArg (D.map (v e)).hom (ha j)).trans ih
  exact (Types.isLimit_iff _).mp ⟨hl⟩ (fun n => a n) (fun {i j} f => h j i (leOfHom f))

private def positive : ℕᵒᵈ ⥤ ℕ+ᵒᵈ :=
  (show Monotone (fun i : ℕᵒᵈ => OrderDual.toDual (ν (OrderDual.ofDual i))) from
    fun _ _ e => Nat.succ_le_succ e).functor

private theorem initial : positive.Initial :=
  Functor.initial_of_exists_of_isCofiltered _ (fun j =>
    ⟨OrderDual.toDual (OrderDual.ofDual j).val,
      ⟨homOfLE (show OrderDual.toDual (ν (OrderDual.ofDual j).val) ≤ j from
        Nat.le_succ (OrderDual.ofDual j).val)⟩⟩)
    (fun {_ c} _ _ => ⟨c, 𝟙 _, Subsingleton.elim _ _⟩)

private theorem initial_pair : (positive.prod' positive).Initial := by
  refine Functor.initial_of_exists_of_isCofiltered _ (fun j => ?_)
    (fun {_ c} _ _ => ⟨c, 𝟙 _, Prod.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩)
  let i := (OrderDual.ofDual j.1).val
  let l := (OrderDual.ofDual j.2).val
  have h₁ : OrderDual.toDual (ν (i+l)) ≤ j.1 := Nat.le_succ_of_le (Nat.le_add_right i l)
  have h₂ : OrderDual.toDual (ν (i+l)) ≤ j.2 := Nat.le_succ_of_le (Nat.le_add_left l i)
  exact ⟨OrderDual.toDual (i+l), ⟨(homOfLE h₁, homOfLE h₂)⟩⟩

end

private theorem moduleProducts :
    HasLimitsOfShape (Discrete ℕ) (ModuleCat.{u} A) :=
  hasLimitsOfShape_of_essentiallySmall.{u} _ _

attribute [local instance 2000] moduleProducts

private theorem diagramProducts {C : Type*} [Category* C] :
    HasLimitsOfShape (Discrete ℕ) (C ⥤ ModuleCat.{u} A) :=
  functorCategoryHasLimitsOfShape

attribute [local instance 2000] diagramProducts

section Completeness
-- Compare the countable product used in the completeness criterion with
-- its image under a linear functor (evaluation or a limit).
private theorem shift_iff {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear A C] [Linear A D]
    [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D] (F : C ⥤ D) [F.Additive] [F.Linear A]
    (M : C) (x : A) [IsIso (piComparison F (fun _ : ℕ => M))] :
    IsIso (F.map (oneSubSmulShift M x)) ↔ IsDerivedCompleteAt (F.obj M) x := by
  let e := piComparison F (fun _ : ℕ => M)
  have he : F.map (oneSubSmulShift M x) ≫ e = e ≫ oneSubSmulShift (F.obj M) x := by
    refine Pi.hom_ext _ _ fun n => ?_
    rw [Category.assoc, piComparison_comp_π, ← F.map_comp, oneSubSmulShift_π,
      F.map_sub, F.map_smul, Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub,
      Linear.comp_smul, piComparison_comp_π, piComparison_comp_π]
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_right_iff _ e, he, isIso_comp_left_iff]

private theorem lim_linear {S : Type*} [Category* S] [HasLimitsOfShape S (ModuleCat.{u} A)] :
    (lim : (S ⥤ ModuleCat.{u} A) ⥤ _).Linear A := by
  constructor
  intro M K g r
  apply limit.hom_ext
  intro j
  change limMap (r • g) ≫ _ = (r • limMap g) ≫ _
  rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]

private theorem diagram {C : Type*} [Category* C] (D : C ⥤ ModuleCat.{u} A) (x : A)
    (h : ∀ c, IsDerivedCompleteAt (D.obj c) x) : IsDerivedCompleteAt D x := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro c
  let E := (evaluation C (ModuleCat.{u} A)).obj c
  have : E.Linear A := ⟨fun {_ _} _ _ => rfl⟩
  exact (shift_iff E D x).mpr (h c)

private theorem limit_complete {S : Type} [SmallCategory S] (D : S ⥤ ModuleCat.{u} A) (x : A)
    (h : ∀ i, ∃ n : ℕ, ∀ z : D.obj i, x ^ n • z = 0) : IsDerivedCompleteAt (limit D) x := by
  have := lim_linear (S := S) (A := A)
  have : (Functor.const S (C := ModuleCat.{u} A)).Additive := ⟨by intros; rfl⟩
  have : (lim : (S ⥤ ModuleCat.{u} A) ⥤ _).Additive := constLimAdj.right_adjoint_additive
  apply isDerivedCompleteAt_map lim D x
  apply diagram
  intro i
  obtain ⟨n, hn⟩ := h i
  apply isDerivedCompleteAt_of_isNilpotent
  refine ⟨n, End.ext ?_⟩
  rw [smul_id_pow]
  exact ModuleCat.hom_ext (LinearMap.ext hn)

end Completeness

section Diagonal

local notation "δ" => OrderDual.toDual

/-- At order r the quotient by h^m is the level of precision (m,r).
On the cofinal diagonal, the torsion bound gives uniqueness of the corrections
used to prove exactness modulo h. -/
theorem of_limits (h : A) (D : ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) (E : ℕ+ᵒᵈ × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)
    (f : limit D ⟶ limit E) (q : ∀ m r : ℕ+, D.obj (δ r) ⟶ E.obj (δ m, δ r))
    (sur : ∀ r : ℕ+, Function.Surjective (D.map (homOfLE
      (show δ (r+1) ≤ δ r from (PNat.lt_add_right r 1).le))))
    (lift : ∀ m r, Function.Surjective (q m r))
    (ker : ∀ m r z, q m r z = 0 ↔ ∃ w, z = h ^ m.val • w)
    (bound : ∀ (r : ℕ+) (z : D.obj (δ r)), h ^ (r.val+1) • z = 0 → h ^ r.val • z = 0)
    (comm : ∀ (m r m' r' : ℕ+) (hm : m ≤ m') (hr : r ≤ r') (z : D.obj (δ r')),
      q m r (D.map (homOfLE hr) z) = E.map (homOfLE hm, homOfLE hr) (q m' r' z))
    (proj : ∀ m r, f ≫ limit.π E (δ m, δ r) = limit.π D (δ r) ≫ q m r) :
    LevelComparison h f := by
  refine ⟨?_, limit_complete E h ?_⟩
  · let p : ℕ → ℕ+ᵒᵈ := fun n => δ (Nat.succPNat n)
    let b : ℕ → ℕ+ᵒᵈ × ℕ+ᵒᵈ := fun n => (p n, p n)
    have hp : Antitone p := fun _ _ e => Nat.succ_le_succ e
    have := initial
    have := initial_pair
    let t (n : ℕ) : b (n+1) ⟶ b n :=
      (homOfLE (hp (Nat.le_succ n)), homOfLE (hp (Nat.le_succ n)))
    refine tower {
      M := fun n => D.obj (p n)
      P := fun n => E.obj (b n)
      t := fun n => D.map (homOfLE (hp (Nat.le_succ n)))
      u := fun n => E.map (t n)
      q := fun n => q (Nat.succPNat n) (Nat.succPNat n)
      d := fun n => limit.π D (p n)
      e := fun n => limit.π E (b n)
      sur := fun n => sur (Nat.succPNat n)
      lift := fun n => lift _ _
      ker := fun n => ker _ _
      kill := ?_
      comm := fun n => comm _ _ _ _ (hp (Nat.le_succ n)) (hp (Nat.le_succ n))
      wd := fun n x => ConcreteCategory.congr_hom (limit.w D (homOfLE (hp (Nat.le_succ n)))) x
      we := fun n x => ConcreteCategory.congr_hom (limit.w E (t n)) x
      wf := fun n x => ConcreteCategory.congr_hom (proj _ _) x
      limD := diagonal D positive
      limE := diagonal E (positive.prod' positive) }
    intro n z hz hq
    obtain ⟨w, hw⟩ := (ker _ _ _).mp hq
    rw [hw]
    apply bound
    rw [pow_succ', mul_smul, ← hw, ← map_smul, hz, map_zero]
  · rintro ⟨m, r⟩
    let i := OrderDual.ofDual m
    let j := OrderDual.ofDual r
    refine ⟨i.val, fun z => ?_⟩
    obtain ⟨y, rfl⟩ := lift i j z
    exact (map_smul (q i j).hom (h ^ i.val) y).symm.trans ((ker i j _).mpr ⟨y, rfl⟩)

end Diagonal

section

open AlgebraicTopology DoldKan Opposite
open scoped Simplicial

/- Use the dual Dold–Kan projector directly on the intersection of the
codegeneracy kernels. Its naturality makes each normalized arrow a retract. -/
variable {C : Type*} [Category* C] [Preadditive C]

private def projector (X : CosimplicialObject C) (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := X.op)).f n).unop

private theorem projector_natural {X Y : CosimplicialObject C} (f : X ⟶ Y) (n : ℕ) :
    projector X n ≫ f.app ⦋n⦌ = f.app ⦋n⦌ ≫ projector Y n :=
  congrArg Quiver.Hom.unop (PInfty_f_naturality n (NatTrans.op f))

private theorem projector_kills (X : CosimplicialObject C) {n : ℕ} (i : Fin (n+1)) :
    projector X (n+1) ≫ X.σ i = 0 :=
  (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)

private theorem projector_fixed (X : CosimplicialObject C) {Z : C} {n : ℕ} (a : Z ⟶ X.obj ⦋n⦌)
    (hvan : DegeneraciesVanish (X := X.op) (n := n) a.op) :
    a ≫ projector X n = a := by
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) a.op).mp hvan
  have he := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  exact congrArg Quiver.Hom.unop he

open Foundations.ChartSite
private theorem norm_mem (M : CosimplicialObject (ModuleCat.{u} A)) (n : ℕ)
    (x : M.obj (.mk n)) : projector M n x ∈ cosimplicialNormSubmodule M n := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [mem_cosimplicialNormSubmodule_succ]
    intro i
    exact ConcreteCategory.congr_hom (projector_kills M i) x

private theorem norm_fixed (M : CosimplicialObject (ModuleCat.{u} A)) (n : ℕ)
    (x : cosimplicialNormSubmodule M n) : projector M n x.val = x.val := by
  let a : ModuleCat.of A (cosimplicialNormSubmodule M n) ⟶ M.obj (.mk n) :=
    ModuleCat.ofHom (cosimplicialNormSubmodule M n).subtype
  have hv : DegeneraciesVanish (X := M.op) (n := n) a.op := by
    cases n with
    | zero => exact (degeneraciesVanish_zero_iff_true _).2 trivial
    | succ n =>
      apply (degeneraciesVanish_succ_iff _).2
      intro i
      have hz : a ≫ M.σ i = 0 := by
        refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
        exact (mem_cosimplicialNormSubmodule_succ _ _ _).mp y.property i
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  exact ConcreteCategory.congr_hom (projector_fixed M a hv) x

private theorem norm {M P : CosimplicialObject (ModuleCat.{u} A)}
    (g : M ⟶ P) (n : ℕ) (h : A) (he : ExactMod h (g.app (.mk n))) :
    ExactMod h (ModuleCat.ofHom ((g.app (.mk n)).hom.restrict
      (Masullo.PartII.Chapter2.normMap_mem g n))) := by
  have hn (x : M.obj (.mk n)) : g.app (.mk n) (projector M n x) =
      projector P n (g.app (.mk n) x) :=
    ConcreteCategory.congr_hom (projector_natural g n) x
  refine ⟨fun y => ?_, fun b x hx => ?_, fun b hb he' => ?_⟩
  · obtain ⟨b, z, e⟩ := he.1 y.val
    refine ⟨⟨_, norm_mem M n b⟩, ⟨_, norm_mem P n z⟩, Subtype.ext ?_⟩
    have hw := congrArg (projector P n) e
    rw [norm_fixed P n y, map_add, map_smul, ← hn] at hw
    exact hw
  · obtain ⟨s, hs, hs'⟩ := he.2.1 b.val x.val (congrArg Subtype.val hx)
    refine ⟨⟨_, norm_mem M n s⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · exact (map_smul (projector M n).hom h s).symm.trans
        ((congrArg (projector M n) hs).trans ((map_neg (projector M n).hom b.val).trans
          (congrArg Neg.neg (norm_fixed M n b))))
    · exact (hn s).trans ((congrArg (projector P n) hs').trans (norm_fixed P n x))
  · exact Subtype.ext (he.2.2 b.val (congrArg Subtype.val hb) (congrArg Subtype.val he'))
end

section
variable {M P M' P' : ModuleCat.{u} A} {r : A}
private theorem conjugate {g : M ⟶ P} (h : ExactMod r g) (a : M' ≅ M) (b : P' ≅ P) :
    ExactMod r (a.hom ≫ g ≫ b.inv) := by
  refine ⟨fun y => ?_, fun x y hy => ?_, fun x hx h0 => ?_⟩
  · obtain ⟨x, z, hz⟩ := h.1 (b.hom y)
    refine ⟨a.inv x, b.inv z, ?_⟩
    simpa [map_smul] using congrArg b.inv hz
  · have eq : g (a.hom x) + r • b.hom y = 0 := by
      simpa [map_smul] using congrArg b.hom hy
    obtain ⟨s, hs, hs'⟩ := h.2.1 _ _ eq
    refine ⟨a.inv s, ?_, ?_⟩
    · simpa [map_smul] using congrArg a.inv hs
    · simpa using congrArg b.inv hs'
  · have eq := h.2.2 (a.hom x) (by rw [← map_smul, hx, map_zero])
      (by simpa using congrArg b.hom h0)
    simpa using congrArg a.inv eq

private theorem extend {C : Type (u+1)} [Category.{u} C] (c : C)
    {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ} (f : K ⟶ L)
    (hf : ∀ n, ExactMod r ((f.f n).app c)) (j : ℤ) :
    ExactMod r (((HomologicalComplex.extendMap f ComplexShape.embeddingUpNat).f j).app c) := by
  let E := (evaluation C (ModuleCat.{u} A)).obj c
  by_cases hj : ∃ i, ComplexShape.embeddingUpNat.f i = j
  · obtain ⟨i, hi⟩ := hj
    rw [HomologicalComplex.extendMap_f _ _ hi, NatTrans.comp_app, NatTrans.comp_app]
    exact conjugate (hf i) (E.mapIso (K.extendXIso ComplexShape.embeddingUpNat hi))
      (E.mapIso (L.extendXIso ComplexShape.embeddingUpNat hi))
  · have : Subsingleton (((K.extend ComplexShape.embeddingUpNat).X j).obj c) :=
      ModuleCat.isZero_iff_subsingleton.mp (E.map_isZero
        (K.isZero_extend_X ComplexShape.embeddingUpNat j (not_exists.mp hj)))
    have : Subsingleton (((L.extend ComplexShape.embeddingUpNat).X j).obj c) :=
      ModuleCat.isZero_iff_subsingleton.mp (E.map_isZero
        (L.isZero_extend_X ComplexShape.embeddingUpNat j (not_exists.mp hj)))
    exact ⟨fun _ => ⟨0, 0, Subsingleton.elim _ _⟩,
      fun _ _ _ => ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ _ => Subsingleton.elim _ _⟩
end

section
-- Transport the inverse of 1 - x • shift across a retraction. In particular,
-- the same Dold–Kan projector used for exactness gives completeness.
private theorem complete_retract {M P : ModuleCat.{u} A} (i : M ⟶ P) (p : P ⟶ M)
    (e : i ≫ p = 𝟙 M) (x : A) (h : IsDerivedCompleteAt P x) : IsDerivedCompleteAt M x := by
  let j := Limits.Pi.map (fun _ : ℕ => i)
  let q := Limits.Pi.map (fun _ : ℕ => p)
  have hj : j ≫ q = 𝟙 _ := by
    apply Pi.hom_ext
    intro n
    simp only [j, q, Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, e,
      Category.comp_id, Category.id_comp]
  have : IsIso (oneSubSmulShift P x) := h
  refine ⟨j ≫ inv (oneSubSmulShift P x) ≫ q, ?_, ?_⟩
  · rw [← Category.assoc, oneSubSmulShift_naturality x i, Category.assoc,
      IsIso.hom_inv_id_assoc]
    exact hj
  · rw [Category.assoc, Category.assoc, ← oneSubSmulShift_naturality x p,
      IsIso.inv_hom_id_assoc]
    exact hj

private theorem normalized (M : CosimplicialObject (ModuleCat.{u} A)) (x : A) (n : ℕ)
    (h : IsDerivedCompleteAt (M.obj (.mk n)) x) :
    IsDerivedCompleteAt (ModuleCat.of A (Foundations.ChartSite.cosimplicialNormSubmodule M n)) x :=
  complete_retract (ModuleCat.ofHom (Foundations.ChartSite.cosimplicialNormSubmodule M n).subtype)
    (ModuleCat.ofHom ((projector M n).hom.codRestrict _ (norm_mem M n)))
    (ModuleCat.hom_ext (LinearMap.ext fun y => Subtype.ext (norm_fixed M n y))) x h

private theorem complete_extend {C : Type (u+1)} [Category.{u} C] (c : C)
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) (x : A)
    (h : ∀ n, IsDerivedCompleteAt ((K.X n).obj c) x) (j : ℤ) :
    IsDerivedCompleteAt (((K.extend ComplexShape.embeddingUpNat).X j).obj c) x := by
  let E := (evaluation C (ModuleCat.{u} A)).obj c
  by_cases hj : ∃ i, ComplexShape.embeddingUpNat.f i = j
  · obtain ⟨i, hi⟩ := hj
    let e := E.mapIso (K.extendXIso ComplexShape.embeddingUpNat hi)
    exact complete_retract e.hom e.inv e.hom_inv_id x (h i)
  · have hz := E.map_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat j (not_exists.mp hj))
    apply isDerivedCompleteAt_of_isNilpotent
    exact ⟨1, End.ext (hz.eq_of_src _ _)⟩

private theorem complete_complex {C : Type (u+1)} [Category.{u} C]
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ) (x : A)
    (h : ∀ i c, IsDerivedCompleteAt ((K.X i).obj c) x) :
    IsDerivedCompleteAt K x := by
  have hi (i : ℤ) : IsIso ((oneSubSmulShift K x).f i) := by
    let E := HomologicalComplex.eval (C ⥤ ModuleCat.{u} A) (.up ℤ) i
    have : E.Linear A := ⟨fun {_ _} _ _ => rfl⟩
    exact (shift_iff E K x).mpr (diagram _ x (h i))
  exact HomologicalComplex.Hom.isIso_of_components _

-- Countable products of diagrams are exact, so localization preserves the
-- telescope witnessing completeness. The other test follows from the cone.
private theorem tests {C : Type (u+1)} [Category.{u} C]
    {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ} (f : K ⟶ L) (x : A)
    (h : ∀ i c, ExactMod x ((f.f i).app c))
    (hc : ∀ i c, IsDerivedCompleteAt ((L.X i).obj c) x) :
    CompletionTests x (DerivedCategory.Q.map f) := by
  apply CompletionTests.ofCone x (DerivedCategory.mappingCone_triangle_distinguished f)
  · rw [← DerivedCategory.Q.map_id, ← Functor.map_smul,
      DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact cone_diagram f x h
  · intro Z hz g
    have : HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{u} A) :=
      (AB4StarOfSize_shrink.{0, u} (ModuleCat.{u} A)).ofShape _
    let B := C ⥤ ModuleCat.{u} A
    have := Stacks.DerivedProducts.hasProductsOfShape_derivedCategory (A := B) (I := ℕ)
    have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := B) (I := ℕ)
    exact DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective
      (isDerivedCompleteAt_map DerivedCategory.Q L x (complete_complex L x hc))
      ((isIso_iff_coyoneda_map_bijective _).mp hz _) g

/-- Normalized cochains, extended by zero, carry a termwise comparison of
cosimplicial modules to a completion map in the derived category of diagrams. -/
theorem normalized_tests {C : Type (u+1)} [Category.{u} C]
    {M P : C ⥤ CosimplicialObject (ModuleCat.{u} A)} (g : M ⟶ P) (x : A)
    (h : ∀ c a, LevelComparison x ((g.app c).app a))
    (f : normalizedCochains M ⟶ normalizedCochains P)
    (hf : ∀ n c, (f.f n).app c = ModuleCat.ofHom
      (((g.app c).app (.mk n)).hom.restrict (normMap_mem (g.app c) n))) :
    CompletionTests x (DerivedCategory.Q.map (HomologicalComplex.extendMap f
      ComplexShape.embeddingUpNat)) := by
  apply tests
  · intro j c
    refine extend c f (fun n => ?_) j
    rw [hf]
    exact norm (g.app c) n x (h c (.mk n)).1
  · intro j c
    exact complete_extend c (normalizedCochains P) x
      (fun n => normalized (P.obj c) x n (h c (.mk n)).2) j

end
end Masullo.ADIV.SiteSectionsUncompleted.ChartCompletion
