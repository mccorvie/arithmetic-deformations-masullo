module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsLift_Etale
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Tilt
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Away

/-!
# Systems of `p`-power roots on pro-étale coverings

Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 §3 and Theorem 9.3; BMS §5. Let `X` be a locally
noetherian analytic space in which the nonzero natural numbers are invertible.

* `RootTower`: a tower of finite étale surjective maps in the étale site of `X` with functions `s n` such that
  `s (n + 1) ^ p = s n`, and a map from an étale space `V` to the lowest space such that `s 0` becomes a
  given integral function `φ`.
* `exists_rootTower`: every integral function `f` has, étale locally, such a tower for some `φ` congruent to
  `f` modulo `p`.
* `exists_pro_roots`: every integral function on a stage of a pro-étale object `U` is, on a pro-étale covering
  of `U`, congruent modulo `p` to an integral function with a compatible system of `p`-power roots.

The function `φ` is the pullback of a function `β` on a chart `B`. The element `β` is chosen to be a unit of
the ring of `B`, so that all the polynomials `Y ^ p - s n` are separable over the whole of `B`. In this way the
tower belongs to the étale site without a restriction to the open subsets where `f` or `f - 1` has absolute
value one.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.AdicSpace
open Masullo.Foundations.PrismaticSite.ProEtale Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open AnalyticCoker
variable {X : AdicSpace.{0}}

/-- The pullback of functions along a map in the étale site. -/
@[expose] def pull {P V : AnalyticEtale X} (a : P ⟶ V) :
    globalFunctions.obj (op ((AnalyticEtale.toAdic X).obj V)) →+*
      globalFunctions.obj (op ((AnalyticEtale.toAdic X).obj P)) :=
  (globalFunctions.map ((AnalyticEtale.toAdic X).map a).op).hom

theorem pull_comp {P V W : AnalyticEtale X} (a : P ⟶ V) (b : V ⟶ W)
    (x : globalFunctions.obj (op ((AnalyticEtale.toAdic X).obj W))) : pull (a ≫ b) x = pull a (pull b x) := by
  rw [pull, Functor.map_comp, op_comp, Functor.map_comp]
  rfl

theorem pull_val {P V : AnalyticEtale X} (a : P ⟶ V) (x : (analyticPlus X).obj (op V)) :
    pull a (val V x) = val P (((analyticPlus X).map a.op).hom x) := (val_map a x).symm

/-- A tower of finite étale coverings with a compatible system of `p`-power roots of a function which becomes
`φ` on `V`. -/
structure RootTower (hX : X.IsLocallyNoetherianAnalytic) (p : ℕ) {V : AnalyticEtale X}
    (φ : (analyticPlus X).obj (op V)) where
  /-- The tower. -/
  T : ℕᵒᵖ ⥤ AnalyticEtale X
  /-- The maps are finite étale and surjective. -/
  transition : ∀ n : ℕ, (analyticData X hX).transition (T.map (homOfLE n.le_succ).op)
  /-- The map to the lowest space. -/
  e : V ⟶ T.obj (op 0)
  /-- The roots. -/
  s : ∀ n : ℕ, globalFunctions.obj (op ((AnalyticEtale.toAdic X).obj (T.obj (op n))))
  /-- The roots are compatible. -/
  pow : ∀ n : ℕ, s (n + 1) ^ p = pull (T.map (homOfLE n.le_succ).op) (s n)
  /-- The value of the lowest function on `V`. -/
  start : pull e (s 0) = val V φ

section Levels
variable {B : TateChart.{0}}

theorem separant_isUnit {K : Type} [CommRing K] {q : ℕ} (hq : IsUnit (q : K)) {x : K} (hx : IsUnit x) :
    IsUnit (separant q 0 x) := by
  rw [separant, mul_zero, sub_zero]
  exact (hq.pow q).mul (hx.pow _)

/-- A level whose chosen element is a unit, together with the next level. -/
theorem Level.next_isUnit [IsStronglyNoetherian B.R] (L : Level B) {q : ℕ} (hq : 2 ≤ q)
    (h : IsUnit (separant q 0 L.x)) (hx : IsUnit L.x) : IsUnit (L.next hq 0 h).x := by
  have e := L.next_root hq 0 h
  rw [map_zero, zero_mul, sub_zero] at e
  exact (isUnit_pow_iff (by omega : q ≠ 0)).mp (e ▸ hx.map _)

/-- The levels of the Kummer tower. -/
@[expose] def kummerLevel [IsStronglyNoetherian B.R] {q : ℕ} (hq : 2 ≤ q) (hB : IsUnit (q : B.R)) (β : B.R)
    (hβ : IsUnit β) : ℕ → {L : Level B // IsUnit L.x}
  | 0 => ⟨.base β, hβ⟩
  | n + 1 =>
    have h : IsUnit (separant q 0 (kummerLevel hq hB β hβ n).val.x) :=
      separant_isUnit (by simpa only [map_natCast] using hB.map (kummerLevel hq hB β hβ n).val.i)
        (kummerLevel hq hB β hβ n).property
    ⟨(kummerLevel hq hB β hβ n).val.next hq 0 h, Level.next_isUnit _ hq h (kummerLevel hq hB β hβ n).property⟩

/-- Two successive levels of the Kummer tower. -/
theorem kummerLevel_succ [IsStronglyNoetherian B.R] {q : ℕ} (hq : 2 ≤ q) (hB : IsUnit (q : B.R)) (β : B.R)
    (hβ : IsUnit β) (n : ℕ) :
    ∃ (ρ : (kummerLevel hq hB β hβ n).val.K →+* (kummerLevel hq hB β hβ (n + 1)).val.K),
      ρ.comp (kummerLevel hq hB β hβ n).val.i = (kummerLevel hq hB β hβ (n + 1)).val.i ∧ ρ.FaithfullyFlat ∧
        (kummerLevel hq hB β hβ (n + 1)).val.x ^ q = ρ (kummerLevel hq hB β hβ n).val.x := by
  have h : IsUnit (separant q 0 (kummerLevel hq hB β hβ n).val.x) :=
    separant_isUnit (by simpa only [map_natCast] using hB.map (kummerLevel hq hB β hβ n).val.i)
      (kummerLevel hq hB β hβ n).property
  refine ⟨Level.step _ hq 0 h, Level.step_comp _ hq 0 h, Level.step_faithfullyFlat _ hq 0 h, ?_⟩
  have e := (kummerLevel hq hB β hβ n).val.next_root hq 0 h
  rw [map_zero, zero_mul, sub_zero] at e
  exact e

theorem Level.pull_value (w : B.space ⟶ X)
    (hw : ∀ (M : TateChart.{0}) (f : M.space ⟶ B.space), FiniteChart f → IsEtaleLocalDescription (f ≫ w))
    (L : Level B) {V : AnalyticEtale X} (a : V ⟶ L.space w hw) (m : L.K) :
    pull a (L.value (𝟙 _) m) = L.value ((AnalyticEtale.toAdic X).map a) m :=
  (L.value_comp _ (𝟙 _) m).symm.trans (congrArg (L.value · m) (Category.comp_id _))

/-- The Kummer tower of a unit on a chart gives a tower of roots for every function which is the pullback of
this unit. -/
theorem nonempty_rootTower (hX : X.IsLocallyNoetherianAnalytic) [IsStronglyNoetherian B.R] {q : ℕ} (hq : 2 ≤ q)
    (hB : IsUnit (q : B.R)) (w : B.space ⟶ X)
    (hw : ∀ (M : TateChart.{0}) (f : M.space ⟶ B.space), FiniteChart f → IsEtaleLocalDescription (f ≫ w))
    {β : B.R} (hβ : IsUnit β) {V : AnalyticEtale X} (r : (AnalyticEtale.toAdic X).obj V ⟶ B.space)
    (hr : r ≫ w = V.π) {φ : (analyticPlus X).obj (op V)} (hφ : chartEval B r β = val V φ) :
    Nonempty (RootTower hX q φ) := by
  let L (n : ℕ) : Level B := (kummerLevel hq hB β hβ n).val
  choose ρ h₁ h₂ h₃ using kummerLevel_succ hq hB β hβ
  let F (n : ℕ) : (L (n + 1)).space w hw ⟶ (L n).space w hw := Level.down w hw (ρ n) (h₁ n)
  let T : ℕᵒᵖ ⥤ AnalyticEtale X := Functor.ofOpSequence (X := fun n ↦ (L n).space w hw) F
  have hT (n : ℕ) : T.map (homOfLE n.le_succ).op = F n :=
    Functor.ofOpSequence_map_homOfLE_succ (X := fun n ↦ (L n).space w hw) F n
  refine ⟨T, fun n ↦ ?_, baseMap w hw β r hr, fun n ↦ (L n).value (𝟙 _) (L n).x, fun n ↦ ?_, ?_⟩
  · rw [hT]
    exact ⟨Level.downMap_finite (ρ n) (h₁ n), Level.downMap_surjective (ρ n) (h₁ n) (h₂ n)⟩
  · rw [hT]
    refine (map_pow ((L (n + 1)).value (𝟙 _)) _ q).symm.trans ?_
    refine (congrArg ((L (n + 1)).value (𝟙 _)) (h₃ n)).trans ((Level.value_down (ρ n) (h₁ n) (𝟙 _) _).trans ?_)
    refine Eq.trans ?_ ((L n).pull_value w hw (F n) _).symm
    exact congrArg ((L n).value · (L n).x) (Category.id_comp _)
  · refine ((Level.base β).pull_value w hw (baseMap w hw β r hr) β).trans ?_
    exact (value_baseMap w hw β r hr β).trans hφ

end Levels

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 §3 and Theorem 9.3. Étale locally an integral
function `f` is congruent modulo `p` to a function with a tower of `p`-power roots. -/
theorem exists_rootTower (hX : X.IsLocallyNoetherianAnalytic) {p : ℕ} (hp : 2 ≤ p)
    (hu : ∀ m : ℕ, m ≠ 0 → IsUnit (m : globalFunctions.obj (op X)))
    (W : AnalyticEtale X) (f : (analyticPlus X).obj (op W)) :
    ∃ R ∈ AnalyticEtale.topology X W, ∀ ⦃V : AnalyticEtale X⦄ (g : V ⟶ W), R g →
      ∃ (V' : AnalyticEtale X) (a : V ⟶ V') (g' : V' ⟶ W) (h : (analyticPlus X).obj (op V')), a ≫ g' = g ∧
        Nonempty (RootTower hX p (((analyticPlus X).map g'.op).hom f - (p : (analyticPlus X).obj (op V')) * h)) := by
  let R : Sieve W :=
    { arrows := fun V g ↦ ∃ (V' : AnalyticEtale X) (a : V ⟶ V') (g' : V' ⟶ W)
          (h : (analyticPlus X).obj (op V')), a ≫ g' = g ∧
        Nonempty (RootTower hX p (((analyticPlus X).map g'.op).hom f - (p : (analyticPlus X).obj (op V')) * h))
      downward_closed := by
        rintro V P g ⟨V', a, g', h, rfl, H⟩ b
        exact ⟨V', b ≫ a, g', h, Category.assoc _ _ _, H⟩ }
  refine ⟨R, (AnalyticEtale.mem_topology hX).mpr fun y ↦ ?_, fun _ _ h ↦ h⟩
  have hp₀ : p ≠ 0 := by omega
  obtain ⟨B, w, β, V, g, r, hB, hw, hy, hr, hs, h, hf⟩ :=
    exists_approximation hX hp₀ hu W f y (α := 1) isUnit_one 0 (k := 1) one_ne_zero
  rw [map_one, map_zero, one_mul, sub_zero, pow_one] at hs
  have hpB : IsUnit (p : B.R) := by
    have h := (hu p hp₀).map (chartPull B w)
    rwa [map_natCast] at h
  exact ⟨V, g, ⟨V, 𝟙 V, g, h, Category.id_comp g, nonempty_rootTower hX hp hpB w hw hs r hr hf⟩, hy⟩

section Pro
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C) (T : ℕᵒᵖ ⥤ C)

/-- The projection of the limit of a tower to one of its stages. -/
@[expose] def stageProjection
    (h : ∀ n, S.transition (T.map (homOfLE (Nat.le_succ n)).op)) (n : ℕ) :
    ofTower S T (sequence_transitions S T h) ⟶ (ν S).obj (T.obj (op n)) :=
  ObjectProperty.homMk ((towerCocone T).ι.app n).op

theorem stageProjection_zero
    (h : ∀ n, S.transition (T.map (homOfLE (Nat.le_succ n)).op)) : stageProjection S T h 0 = sequenceProjection S T h
        := rfl

theorem stageProjection_succ
    (h : ∀ n, S.transition (T.map (homOfLE (Nat.le_succ n)).op)) (n : ℕ) :
    stageProjection S T h (n + 1) ≫ (ν S).map (T.map (homOfLE n.le_succ).op) = stageProjection S T h n := by
  apply ObjectProperty.hom_ext
  exact congrArg Quiver.Hom.op ((towerCocone T).w (homOfLE n.le_succ))

end Pro

section Lift
variable [HasFiniteLimits (AnalyticEtale X)]

/-- The function `s n` is a root of order `p ^ n` of `s 0`. -/
theorem RootTower.pow_pow {hX : X.IsLocallyNoetherianAnalytic} {p : ℕ} {V : AnalyticEtale X}
    {φ : (analyticPlus X).obj (op V)} (Q : RootTower hX p φ) (n : ℕ) : Q.s n ^ p ^ n = pull
        (Q.T.map (homOfLE n.zero_le).op) (Q.s 0) := by
  induction n with
  | zero =>
    have e : Q.T.map (homOfLE (Nat.zero_le 0)).op = 𝟙 _ := Q.T.map_id _
    rw [pow_zero, pow_one, e, pull, CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  | succ n ih =>
    rw [pow_succ', pow_mul, Q.pow, ← map_pow, ih, ← pull_comp, ← Functor.map_comp]
    rfl

/-- The pullback of the tower to `V`. -/
@[expose] def RootTower.stage {hX : X.IsLocallyNoetherianAnalytic} {p : ℕ} {V : AnalyticEtale X}
    {φ : (analyticPlus X).obj (op V)} (Q : RootTower hX p φ) (n : ℕ) : AnalyticEtale X := pullback Q.e
        (Q.T.map (homOfLE n.zero_le).op)

/-- The projection of the pullback of the tower to `V`. -/
@[expose] def RootTower.stageFst {hX : X.IsLocallyNoetherianAnalytic} {p : ℕ} {V : AnalyticEtale X}
    {φ : (analyticPlus X).obj (op V)} (Q : RootTower hX p φ) (n : ℕ) : Q.stage n ⟶ V := pullback.fst _ _

/-- The projection of the pullback of the tower to the tower. -/
@[expose] def RootTower.stageSnd {hX : X.IsLocallyNoetherianAnalytic} {p : ℕ} {V : AnalyticEtale X}
    {φ : (analyticPlus X).obj (op V)} (Q : RootTower hX p φ) (n : ℕ) : Q.stage n ⟶ Q.T.obj (op n) := pullback.snd _ _

theorem RootTower.stage_isPullback {hX : X.IsLocallyNoetherianAnalytic} {p : ℕ} {V : AnalyticEtale X}
    {φ : (analyticPlus X).obj (op V)} (Q : RootTower hX p φ) (n : ℕ) :
    IsPullback (Q.stageFst n) (Q.stageSnd n) Q.e (Q.T.map (homOfLE n.zero_le).op) := IsPullback.of_hasPullback _ _

/-- The integral roots on the pullback of the tower. -/
theorem RootTower.exists_integral_root {hX : X.IsLocallyNoetherianAnalytic} {p : ℕ} {V : AnalyticEtale X}
    {φ : (analyticPlus X).obj (op V)} (Q : RootTower hX p φ) (hp : 2 ≤ p) (n : ℕ) :
    ∃ x : (analyticPlus X).obj (op (Q.stage n)), val _ x = pull (Q.stageSnd n) (Q.s n) := by
  have key (m : ℕ) (x : globalFunctions.obj (op ((AnalyticEtale.toAdic X).obj (Q.stage n))))
      (h : x ^ p ^ m ∈ ((AnalyticEtale.toAdic X).obj (Q.stage n)).obj.plusSubring ⊤) :
      x ∈ ((AnalyticEtale.toAdic X).obj (Q.stage n)).obj.plusSubring ⊤ := by
    induction m with
    | zero => rwa [pow_zero, pow_one] at h
    | succ m ih =>
      refine ih (plus_of_root (d := 0) hp (zero_mem _) ?_)
      rwa [zero_mul, sub_zero, ← pow_mul, ← pow_succ]
  refine exists_val (key n _ ?_)
  rw [← map_pow, Q.pow_pow, ← pull_comp, ← (Q.stage_isPullback n).w, pull_comp, Q.start, pull_val]
  exact val_mem _

/-- Compatible systems of integral roots on an object of the pro-étale site over the tower and over `V`. -/
theorem RootTower.exists_sections {hX : X.IsLocallyNoetherianAnalytic} {p : ℕ} {V : AnalyticEtale X}
    {φ : (analyticPlus X).obj (op V)} (Q : RootTower hX p φ) (hp : 2 ≤ p)
        {Z : (objects (analyticData X hX)).FullSubcategory} (j : Z ⟶ (ν (analyticData X hX)).obj V)
    (t : Z ⟶ ofTower (analyticData X hX) Q.T (sequence_transitions (analyticData X hX) Q.T Q.transition))
    (ht : t ≫ sequenceProjection (analyticData X hX) Q.T Q.transition = j ≫ (ν (analyticData X hX)).map Q.e) :
    ∃ σ : ℕ → (integralPresheaf (analyticData X hX) (analyticPlus X)).obj (op Z), (∀ n, σ (n + 1) ^ p = σ n) ∧
      σ 0 = (stageMap (analyticData X hX) (analyticPlus X) j).hom φ := by
  choose x hx using Q.exists_integral_root hp
  have hsq (n : ℕ) := (Q.stage_isPullback n).map (ν (analyticData X hX))
  have hproj (n : ℕ) : stageProjection (analyticData X hX) Q.T Q.transition n ≫ (ν (analyticData X hX)).map
      (Q.T.map (homOfLE n.zero_le).op) =
      sequenceProjection (analyticData X hX) Q.T Q.transition := by
    induction n with
    | zero =>
      have e : Q.T.map (homOfLE (Nat.zero_le 0)).op = 𝟙 _ := Q.T.map_id _
      rw [e, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    | succ n ih =>
      have e : Q.T.map (homOfLE (Nat.zero_le (n + 1))).op =
          Q.T.map (homOfLE n.le_succ).op ≫ Q.T.map (homOfLE n.zero_le).op := by
        rw [← Functor.map_comp]
        rfl
      rw [e, Functor.map_comp, ← Category.assoc, stageProjection_succ, ih]
  let k (n : ℕ) : Z ⟶ (ν (analyticData X hX)).obj (Q.stage n) := (hsq n).lift j
      (t ≫ stageProjection (analyticData X hX) Q.T Q.transition n)
    (by rw [Category.assoc, hproj, ht])
  have hk₁ (n : ℕ) : k n ≫ (ν (analyticData X hX)).map (Q.stageFst n) = j := (hsq n).lift_fst _ _ _
  have hk₂ (n : ℕ) : k n ≫ (ν (analyticData X hX)).map (Q.stageSnd n) = t ≫ stageProjection (analyticData X hX) Q.T
      Q.transition n :=
    (hsq n).lift_snd _ _ _
  refine ⟨fun n ↦ (stageMap (analyticData X hX) (analyticPlus X) (k n)).hom (x n), fun n ↦ ?_, ?_⟩
  · have e : Q.T.map (homOfLE (Nat.zero_le (n + 1))).op =
        Q.T.map (homOfLE n.le_succ).op ≫ Q.T.map (homOfLE n.zero_le).op := by
      rw [← Functor.map_comp]
      rfl
    have hδ : Q.stageFst (n + 1) ≫ Q.e =
        (Q.stageSnd (n + 1) ≫ Q.T.map (homOfLE n.le_succ).op) ≫ Q.T.map (homOfLE n.zero_le).op := by
      rw [Category.assoc, ← e, (Q.stage_isPullback (n + 1)).w]
    let δ : Q.stage (n + 1) ⟶ Q.stage n := (Q.stage_isPullback n).lift _ _ hδ
    have hδ₁ : δ ≫ Q.stageFst n = Q.stageFst (n + 1) := (Q.stage_isPullback n).lift_fst _ _ hδ
    have hδ₂ : δ ≫ Q.stageSnd n = Q.stageSnd (n + 1) ≫ Q.T.map (homOfLE n.le_succ).op :=
      (Q.stage_isPullback n).lift_snd _ _ hδ
    have h₁ : x (n + 1) ^ p = ((analyticPlus X).map δ.op).hom (x n) := by
      apply val_injective
      rw [map_pow, hx, ← map_pow, Q.pow, ← pull_val, hx, ← pull_comp, ← pull_comp, hδ₂]
    have h₂ : k (n + 1) ≫ (ν (analyticData X hX)).map δ = k n := by
      apply (hsq n).hom_ext
      · rw [Category.assoc, ← Functor.map_comp, hδ₁, hk₁, hk₁]
      · rw [Category.assoc, ← Functor.map_comp, hδ₂, Functor.map_comp, ← Category.assoc, hk₂, hk₂,
          Category.assoc, stageProjection_succ]
    rw [← map_pow, h₁]
    exact (stageMap_target_apply (analyticData X hX) (analyticPlus X) (k (n + 1)) δ (x n)).trans
      (congrArg (fun l ↦ (stageMap (analyticData X hX) (analyticPlus X) l).hom (x n)) h₂)
  · have h₁ : x 0 = ((analyticPlus X).map (Q.stageFst 0).op).hom φ := by
      apply val_injective
      have h := Q.pow_pow 0
      rw [pow_zero, pow_one] at h
      rw [hx, h, ← pull_comp, ← (Q.stage_isPullback 0).w, pull_comp, Q.start, pull_val]
    change (stageMap (analyticData X hX) (analyticPlus X) (k 0)).hom (x 0) = _
    rw [h₁, ← hk₁ 0]
    exact stageMap_target_apply (analyticData X hX) (analyticPlus X) (k 0) _ φ

/-- The sieve on an object of the pro-étale site given by a sieve on a stage. -/
theorem stage_cover {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    {U : (objects S).FullSubcategory} {W : C} (g : U ⟶ (ν S).obj W) {R : Sieve W}
    (hR : R ∈ EtaleSite S W) : ((R.functorPushforward (ν S)).pullback g) ∈ ProEtaleSite S U :=
  (ProEtaleSite S).pullback_stable g ((ν_coverPreserving S).cover_preserve hR)

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 §3 and Theorem 9.3; BMS §5. **Lifting of residues to
systems of `p`-power roots.** Let `U` be an object of the pro-étale site with a map to an étale space `W`, and
let `f` be an integral function on `W`. There is a pro-étale covering of `U` on which `f` is congruent modulo
`p` to an integral function `σ 0` with a compatible system `σ n` of `p`-power roots. -/
theorem exists_pro_roots (hX : X.IsLocallyNoetherianAnalytic) {p : ℕ} (hp : 2 ≤ p)
    (hu : ∀ m : ℕ, m ≠ 0 → IsUnit (m : globalFunctions.obj (op X)))
    {U : (objects (analyticData X hX)).FullSubcategory} {W : AnalyticEtale X}
    (i : U ⟶ (ν (analyticData X hX)).obj W) (f : (analyticPlus X).obj (op W)) :
    ∃ R ∈ ProEtaleSite (analyticData X hX) U, ∀ ⦃V : (objects (analyticData X hX)).FullSubcategory⦄ (g : V ⟶ U), R g →
      ∃ σ : ℕ → (integralPresheaf (analyticData X hX) (analyticPlus X)).obj (op V),
        (∀ n, σ (n + 1) ^ p = σ n) ∧
          (p : (integralPresheaf (analyticData X hX) (analyticPlus X)).obj (op V)) ∣
            σ 0 - (stageMap (analyticData X hX) (analyticPlus X) (g ≫ i)).hom f := by
  obtain ⟨R, hR, H⟩ := exists_rootTower hX hp hu W f
  rw [← analyticEtaleSite_eq X hX] at hR
  refine covering_trans ?_ (stage_cover (analyticData X hX) i hR) ?_
  · rintro V V' g k ⟨σ, h₁, h₂⟩
    refine ⟨fun n ↦ ((integralPresheaf _ _).map k.op).hom (σ n), fun n ↦ ?_, ?_⟩
    · rw [← map_pow, h₁]
    · have h := map_dvd ((integralPresheaf (analyticData X hX) (analyticPlus X)).map k.op).hom h₂
      rw [map_natCast, map_sub] at h
      refine h.trans (dvd_of_eq (congrArg (_ - ·) ?_))
      exact (stageMap_source_apply _ _ k (g ≫ i) f).trans (by rw [Category.assoc])
  · rintro V g ⟨Y, d, l, hd, hl⟩
    obtain ⟨V', a, g', h, rfl, ⟨Q⟩⟩ := H d hd
    let j : V ⟶ (ν (analyticData X hX)).obj V' := l ≫ (ν (analyticData X hX)).map a
    have hj : j ≫ (ν (analyticData X hX)).map g' = g ≫ i := by
      rw [hl, Category.assoc, ← Functor.map_comp]
    refine ⟨_, (ProEtaleSite (analyticData X hX)).pullback_stable (j ≫ (ν (analyticData X hX)).map Q.e)
      (sequence_cover (analyticData X hX) Q.T Q.transition), ?_⟩
    rintro Z k ⟨_, t, _, ⟨⟩, ht⟩
    obtain ⟨σ, h₁, h₂⟩ := Q.exists_sections hp (k ≫ j) t (ht.trans (Category.assoc _ _ _).symm)
    refine ⟨σ, h₁, -(stageMap (analyticData X hX) (analyticPlus X) (k ≫ j)).hom h, ?_⟩
    have e : (stageMap (analyticData X hX) (analyticPlus X) (k ≫ j)).hom (((analyticPlus X).map g'.op).hom f) =
        (stageMap (analyticData X hX) (analyticPlus X) ((k ≫ g) ≫ i)).hom f := by
      refine (stageMap_target_apply _ _ (k ≫ j) g' f).trans ?_
      rw [Category.assoc, hj, Category.assoc]
    rw [h₂, map_sub, map_mul, map_natCast, e]
    ring

end Lift
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots
