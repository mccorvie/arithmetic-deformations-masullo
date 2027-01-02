module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Frame

/-!
# The finite levels of the localized Čech powers

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5.1, pp. 44–46, and Proposition 9.14, pp. 77–80. Let
`F` be a very small frame of `E` and let `f` be an arbitrary element of `𝒪_C ⊗ E`. The Čech power
`cechObject c F f k` is presented by the powers of the finite levels of the localized tower. The
transition maps of this presentation are finite étale and surjective and its terms are affinoid.
The empty open is allowed.

* `powerMap_mem`: products of `k + 1` copies of a morphism.
* `cechTransitions`: the transition maps.
* `levelToOpen_finite`, `cechLevel_leg_finite`: the levels are finite étale over the open `|f| = 1`
  and over the localized levels of the tower.
* `cechLevel_affinoid`: the levels are affinoid.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber
open Analytification AnalyticSite AnalyticEtale ProEtale EnlargedKummer KummerTorus EtaleKummerTower
open AOmega.GlobalComparison LocalizedTower affineGeneric
open scoped TensorProduct NormedField Valued

section Powers

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C]
  (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
  {Y X : C} {f : Y ⟶ X}

/-- A morphism which is obtained from finitely many base changes of `f` at the same time. The first
leg gives an ordinary pullback and the other legs are pulled back from it. -/
private theorem simultaneous_mem (hf : P f) {k : ℕ} {T W : C} (u : T ⟶ W)
    (r : Fin (k+1) → (T ⟶ Y)) (s : Fin (k+1) → (W ⟶ X)) (comm : ∀ i, r i ≫ f = u ≫ s i)
    (ext : ∀ {D : C} {a b : D ⟶ T}, a ≫ u = b ≫ u → (∀ i, a ≫ r i = b ≫ r i) → a = b)
    (lift : ∀ {D : C} (a : D ⟶ W) (b : Fin (k+1) → (D ⟶ Y)),
      (∀ i, b i ≫ f = a ≫ s i) → ∃ l, l ≫ u = a ∧ ∀ i, l ≫ r i = b i) : P u := by
  induction k generalizing W with
  | zero =>
    have h₀ (i : Fin (0+1)) : i = 0 := Fin.ext (by omega)
    refine MorphismProperty.of_isPullback (g := f) (f := s 0) (f' := r 0)
      (IsPullback.mk' (comm 0) (fun _ _ _ h e => ext e fun i => by rwa [h₀ i]) ?_) hf
    intro D a b h
    obtain ⟨l, hl, hr⟩ := lift b (fun _ => a) fun i => by rw [h₀ i]; exact h
    exact ⟨l, hr 0, hl⟩
  | succ k ih =>
    let a := pullback.lift (r 0) u (comm 0)
    let d := pullback.snd f (s 0)
    have ha : a ≫ d = u := pullback.lift_snd _ _ _
    have ha' : a ≫ pullback.fst f (s 0) = r 0 := pullback.lift_fst _ _ _
    rw [← ha]
    refine P.comp_mem _ _ (ih a (fun i => r i.succ) (fun i => d ≫ s i.succ) ?_ ?_ ?_)
      (P.pullback_snd _ _ hf)
    · intro i
      rw [comm, ← Category.assoc, ha]
    · intro D v w h hr
      refine ext ?_ fun i => ?_
      · rw [← ha, ← Category.assoc, h, Category.assoc]
      · cases i using Fin.cases with
        | zero => rw [← ha', ← Category.assoc, h, Category.assoc]
        | succ i => exact hr i
    · intro D v w h
      obtain ⟨l, hl, hr⟩ := lift (v ≫ d) (Fin.cons (v ≫ pullback.fst f (s 0)) w) fun i => by
        cases i using Fin.cases with
        | zero => rw [Fin.cons_zero, Category.assoc, pullback.condition, Category.assoc]
        | succ i => rw [Fin.cons_succ, h, Category.assoc]
      refine ⟨l, pullback.hom_ext ?_ ?_, fun i => (hr i.succ).trans (Fin.cons_succ _ _ _)⟩
      · rw [Category.assoc, ha']
        exact hr 0
      · rw [Category.assoc, ha, hl]

/-- A multiplicative property of morphisms which is stable under base change passes from `f` to the
product of `k + 1` copies of `f`. -/
theorem powerMap_mem (hf : P f) {k : ℕ} {T W : C} {r : Fin (k+1) → (T ⟶ Y)}
    {s : Fin (k+1) → (W ⟶ X)} (hr : IsPower r) (hs : IsPower s) (u : T ⟶ W)
    (comm : ∀ i, r i ≫ f = u ≫ s i) : P u := by
  refine simultaneous_mem P hf u r s comm (fun _ h => hr.ext h) fun {D} a b h => ?_
  obtain ⟨l, hl, -⟩ := hr D b
  exact ⟨l, hs.ext fun i => by rw [Category.assoc, ← comm, ← Category.assoc, hl, h], hl⟩

/-- All powers of a subobject of a terminal object are the object itself. -/
theorem identity_power {U : C} (h : ∀ {W : C} (v w : W ⟶ U), v = w) (k : ℕ) :
    IsPower fun _ : Fin (k+1) => 𝟙 U := fun _ u => ⟨u 0, fun _ => h _ _, fun _ _ => h _ _⟩

end Powers

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj) (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj)

local notation "q" => (p : ℕ)
local notation "Xₐ" => affineGeneric c E
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Dₓ" => ProEtale.analyticData (affineGeneric c E) hX

/-- Finite limits in the étale site of the affine generic fibre. -/
local instance admissibleGeometryLimits : HasFiniteLimits (AnalyticEtale (affineGeneric c E)) :=
  AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5.1, pp. 44–46. The transition maps of the
presentation of a localized Čech power are finite étale and surjective. -/
theorem cechTransitions (k : ℕ) {i j : ℕᵒᵖ} (a : i ⟶ j) :
    (Dₓ).transition ((overPowers c F f k).W.F.map a) := by
  have := analyticTransitionChange Xₐ hX
  exact powerMap_mem (Dₓ).transition (sequence_transitions Dₓ _ (overTower_step c F f) a)
    ((overPowers c F f k).finitePower i) ((overPowers c F f k).finitePower j) _
      fun t => (((overPowers c F f k).leg t).naturality a).symm

/-- The localized levels are finite étale over the open `|f| = 1`. -/
theorem overProjection_finite (n : ℕ) : (Dₓ).finiteEtale (overProjection c F f n) := by
  have h : (Dₓ).finiteEtale ((AnalyticEtale.baseIsTerminal hX).from
      ((frameTower c F).obj (op n))) := by
    change AffinoidFiniteEtale ((AnalyticEtale.toAdic _).map _)
    have e := (Category.comp_id _).symm.trans (AnalyticEtale.w
      ((AnalyticEtale.baseIsTerminal hX).from ((frameTower c F).obj (op n))))
    exact e.symm ▸ affinoidFiniteEtale_of_chart (frameModel c F n).finiteπ
  exact MorphismProperty.of_isPullback (P := (Dₓ).finiteEtale) (towerSquare_over c F f n).flip h

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5.1. The finite levels of a localized Čech power
are finite étale over the open `|f| = 1`. -/
theorem levelToOpen_finite (k : ℕ) (i : ℕᵒᵖ) : (Dₓ).finiteEtale (levelToOpen c F f k i) := by
  have hm := openBase_mono c f
  have hu {W : AnalyticEtale Xₐ} (v w : W ⟶ openObject c f) : v = w :=
    (cancel_mono ((AnalyticEtale.baseIsTerminal hX).from (openObject c f))).mp
      ((AnalyticEtale.baseIsTerminal hX).hom_ext _ _)
  exact powerMap_mem (Dₓ).finiteEtale (overProjection_finite c F f i.unop)
    ((overPowers c F f k).finitePower i) (identity_power hu k) _ fun _ => hu _ _

/-- The finite levels of a localized Čech power are finite étale over the levels of the tower. -/
theorem cechLevel_leg_finite (k : ℕ) (i : ℕᵒᵖ) :
    (Dₓ).finiteEtale (((overPowers c F f k).leg 0).app i) := by
  have e := (AnalyticEtale.toAdic Xₐ).map_comp (((overPowers c F f k).leg 0).app i)
    (overProjection c F f i.unop)
  exact AffinoidFiniteEtale.of_comp (overProjection_finite c F f i.unop)
    ((congrArg AffinoidFiniteEtale e).mp (levelToOpen_finite c F f k i))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5.1. The finite levels of a localized Čech power
are affinoid. Their charts are finite étale over the strongly noetherian charts of the tower. -/
theorem cechLevel_affinoid (k : ℕ) (i : ℕᵒᵖ) : ∃ A : TateChart.{0},
    Nonempty (A.space ≅ (AnalyticEtale.toAdic _).obj ((overPowers c F f k).W.F.obj i)) := by
  have : IsStronglyNoetherian (localChart c F f i.unop).R := stage_noetherian c F f i.unop
  let a : (localChart c F f i.unop).space ⟶
      (AnalyticEtale.toAdic Xₐ).obj ((overTower c F f).obj i) := 𝟙 (localChart c F f i.unop).space
  have ha : IsIso a := inferInstanceAs (IsIso (𝟙 (localChart c F f i.unop).space))
  obtain ⟨B, _, u, hu, _⟩ := cechLevel_leg_finite c F f k i (localChart c F f i.unop)
    inferInstance a
  have : IsIso u := @IsPullback.isIso_snd_of_isIso _ _ _ _ _ _ _ _ _ _ hu ha
  exact ⟨B, ⟨asIso u⟩⟩

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
