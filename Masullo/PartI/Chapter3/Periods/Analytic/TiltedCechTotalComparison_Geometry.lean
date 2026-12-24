module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityAdmissible

/-!
# The geometric base and admissibility of the Kummer nerve

Paper: Complete I.3.5.3.1, p. 102, via BMS §5.1. The transition
calculation uses the same stages as the affinoid charts.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite Analytification
open scoped NormedField Valued TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Powers

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C]
  (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
  {X Y Z W : C}

private theorem one_iso {a : Fin 1 → (Z ⟶ X)} (h : IsPower a) : IsIso (a 0) := by
  obtain ⟨i, hi, _⟩ := h X (fun _ => 𝟙 X)
  refine ⟨i, h.ext fun j => ?_, hi 0⟩
  rw [Category.assoc, hi, Category.comp_id, Category.id_comp, show j = 0 from Fin.ext (by omega)]

private theorem tail_power (k : ℕ) (X : C) :
    ∃ (T : C) (r : Fin (k+1) → (T ⟶ X)), IsPower r := by
  let F := fun _ : Fin (k+1) => X
  refine ⟨∏ᶜ F, Pi.π F, fun W u => ⟨Pi.lift (f := F) u, fun i => Pi.lift_comp_π (f := F) u i, ?_⟩⟩
  intro v hv
  exact Pi.hom_ext _ _ (fun i => (hv i).trans (Pi.lift_comp_π (f := F) u i).symm)

private theorem prepend_pullback {k : ℕ} {T : C}
    {a : Fin (k+2) → (Z ⟶ X)} (ha : IsPower a)
    {r : Fin (k+1) → (T ⟶ X)} (hr : IsPower r)
    (v : Z ⟶ T) (hv : ∀ i, v ≫ r i = a i.succ)
    (f : X ⟶ Y) :
    IsPullback (a 0) (prod.lift (a 0 ≫ f) v) f (prod.fst : Y ⨯ T ⟶ Y) := by
  let e := prod.lift_fst (a 0 ≫ f) v
  let u (s : PullbackCone f (prod.fst : Y ⨯ T ⟶ Y)) : Fin (k+2) → (s.pt ⟶ X) :=
    Fin.cons s.fst (fun i => s.snd ≫ prod.snd ≫ r i)
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk e.symm
    (fun s => (ha s.pt (u s)).choose) (fun s => (ha s.pt (u s)).choose_spec.1 0) ?_ ?_)
  · intro s
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, ← Category.assoc, (ha s.pt (u s)).choose_spec.1]
      exact s.condition
    · rw [Category.assoc, prod.lift_snd]
      apply hr.ext
      intro i
      rw [Category.assoc, hv, (ha s.pt (u s)).choose_spec.1, Category.assoc]
      rfl
  · intro s m h₁ h₂
    apply (ha s.pt (u s)).choose_spec.2
    intro i
    cases i using Fin.cases with
    | zero => exact h₁
    | succ j =>
      rw [← hv, ← Category.assoc]
      have h := congrArg (· ≫ prod.snd) h₂
      rw [Category.assoc, prod.lift_snd] at h
      rw [h, Category.assoc]
      rfl

private theorem tail_pullback {k : ℕ} {T V : C}
    {b : Fin (k+2) → (W ⟶ Y)} (hb : IsPower b)
    {r : Fin (k+1) → (V ⟶ Y)} (hr : IsPower r)
    (w : W ⟶ V) (hw : ∀ i, w ≫ r i = b i.succ)
    (g : T ⟶ V) (d : Y ⨯ T ⟶ W)
    (h₀ : d ≫ b 0 = prod.fst) (hs : ∀ i, d ≫ b i.succ = prod.snd ≫ g ≫ r i) :
    IsPullback prod.snd d g w := by
  have e : prod.snd ≫ g = d ≫ w := by
    apply hr.ext
    intro i
    rw [Category.assoc, Category.assoc, hw, hs]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk e
    (fun s => prod.lift (s.snd ≫ b 0) s.fst) (fun _ => prod.lift_snd _ _) ?_ ?_)
  · intro s
    apply hb.ext
    intro i
    rw [Category.assoc]
    cases i using Fin.cases with
    | zero => rw [h₀, prod.lift_fst]
    | succ j =>
      rw [hs, prod.lift_snd_assoc, ← Category.assoc, s.condition, Category.assoc, hw]
  · intro s m h₁ h₂
    apply prod.hom_ext
    · rw [prod.lift_fst, ← h₂, Category.assoc, h₀]
    · rw [prod.lift_snd, h₁]

private theorem power_transition {k : ℕ}
    {a : Fin (k+1) → (Z ⟶ X)} (ha : IsPower a)
    {b : Fin (k+1) → (W ⟶ Y)} (hb : IsPower b)
    {f : X ⟶ Y} (hf : P f) (l : Z ⟶ W) (hl : ∀ i, l ≫ b i = a i ≫ f) :
    P l := by
  induction k generalizing Z W with
  | zero =>
    have := one_iso ha
    have := one_iso hb
    rw [← P.cancel_right_of_respectsIso l (b 0), hl]
    exact P.comp_mem _ _ (P.of_isIso _) hf
  | succ k ih =>
    obtain ⟨T, r, hr⟩ := tail_power k X
    obtain ⟨V, t, ht⟩ := tail_power k Y
    obtain ⟨v,hv,_⟩ := hr Z (fun i => a i.succ)
    obtain ⟨w,hw,_⟩ := ht W (fun i => b i.succ)
    obtain ⟨g,hg,_⟩ := ht T (fun i => r i ≫ f)
    have h₁ := MorphismProperty.of_isPullback (prepend_pullback ha hr v hv f) hf
    obtain ⟨d,hd,_⟩ := hb (Y ⨯ T)
      (Fin.cons prod.fst (fun i => prod.snd ≫ g ≫ t i))
    have h₀ : d ≫ b 0 = prod.fst := hd 0
    have hs : ∀ i, d ≫ b i.succ = prod.snd ≫ g ≫ t i := fun i => hd i.succ
    have h₂ := MorphismProperty.of_isPullback (tail_pullback hb ht w hw g d h₀ hs)
      (ih hr ht g hg)
    have e : l = prod.lift (a 0 ≫ f) v ≫ d := by
      apply hb.ext
      intro i
      rw [hl, Category.assoc]
      cases i using Fin.cases with
      | zero => rw [h₀, prod.lift_fst]
      | succ i => rw [hs, prod.lift_snd_assoc, hg, ← Category.assoc, hv]
    rw [e]
    exact P.comp_mem _ _ h₁ h₂

end Powers

section

private theorem chart_of_finite {X Y : AdicSpace.{0}} (A : TateChart.{0})
    [IsStronglyNoetherian A.R] (e : A.space ≅ X) (f : Y ⟶ X) (h : AffinoidFiniteEtale f) :
    ∃ B : TateChart.{0}, Nonempty (B.space ≅ Y) := by
  obtain ⟨B, _, u, hu, _⟩ := h A inferInstance e.hom
  have := hu.isIso_snd_of_isIso
  exact ⟨B, ⟨asIso u⟩⟩
end

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

/-- The projection to the ground field, via the bound-one chart of the algebraic
generic fibre of the model. -/
@[expose] def affineGenericBase (E : smoothZ.FullSubcategory) :
    affineGeneric c E ⟶ (ground c.C).space :=
  let D := Period.coordinates c E
  (D.iso.inv ≫ D.P.incl 0) ≫ D.P.projection

variable {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "Z" k:max => periodFibrePowers c F s k
local notation "O" => 𝒪[Cyclo.C c]

local instance nerveLimits : HasFiniteLimits (AnalyticEtale X) :=
  AnalyticEtale.finiteLimits hn

/-- At the level of Huber pairs the structural morphism on integral scalars
is precisely the one from level zero of the framed tower. -/
theorem affineGenericBase_coeff (x : O) :
    (Test.pull (B := Period.test c E) (C := ground c.C) (affineGenericBase c E)).toRingHom x.val =
      affineGeneric.coefficient c E (EnlargedKummer.formalEquiv c F (coeff c F x)) := by
  let D := Period.coordinates c E
  let R := 𝒪[c.C] ⊗[ℤ] E.obj
  have h := D.P.projection_apply (D.iso.inv ≫ D.P.incl 0) x.val
  rw [Presentation.functions_incl, ← D.M.scalar] at h
  refine h.trans ?_
  have hcoeff : EnlargedKummer.formalEquiv c F (coeff c F x) =
      affineGeneric.modelTensor c E (algebraMap O R x) := by
    rw [formalEquiv_eq, ← evaluate_coeff q 0 (coeff c F) (frameUnits c F) x, frame_evaluate]
    exact groundEquiv_coeff c F.d F.torus x
  rw [hcoeff]
  have he := congrArg (fun u => (Test.pull D.iso.inv).toRingHom u)
    (D.iso_apply (algebraMap O R x))
  refine he.symm.trans ?_
  have e := Test.pull_comp D.iso.inv D.iso.hom
  rw [Iso.inv_hom_id] at e
  have ee := (congrArg Pair.Hom.toRingHom e.symm).trans
    (Test.pull_id (Period.test c E))
  rw [Pair.Hom.toRingHom_comp] at ee
  exact DFunLike.congr_fun ee (affineGeneric.coefficient c E (affineGeneric.modelTensor c E (algebraMap O R x)))

/-- The maps of the simultaneous presentation are themselves finite étale
surjections, by changing a single vertex at a time. -/
theorem periodFibrePowers_transition (k : ℕ) {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (S).transition ((Z k).W.F.map f) := by
  have := analyticTransitionChange X hn
  exact power_transition (S).transition ((Z k).finitePower i) ((Z k).finitePower j)
    (sequence_transitions S _ (periodStep c F s) f) _
    (fun t => ((Z k).leg t).naturality f)

/-- Paper: BMS §5.1. The same presentation has affinoid stages and finite
étale surjective transitions. Its completed integral ring is perfectoid. -/
theorem periodFibrePowers_admissible (k : ℕ) :
    AdmissibleAffinoidPerfectoid hn q (Z k).Z := by
  refine ⟨⟨ℕᵒᵖ, inferInstance, inferInstance, (Z k).W, fun f =>
    periodFibrePowers_transition c F s k f, ?_⟩,
    (periodFibrePowers_affinoidPerfectoid c F s k).2⟩
  rintro ⟨n⟩
  let : IsStronglyNoetherian (affineChart c E).R :=
    inferInstanceAs (IsStronglyNoetherian (GenericRing q
      (CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E))))
  exact chart_of_finite (affineChart c E) (Iso.refl _) _ (periodPower_finite c F s k n)

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
