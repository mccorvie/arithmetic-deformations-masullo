module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite
public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Kummer
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Models
import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Powers_Imports

/-!
# Simultaneous presentations of actual self-fibre powers

Paper: Complete I.3.5.3.1, p. 102, via BMS §5. The recursion takes
pullbacks in the full subcategory of pro-étale objects. The ambient
pullbacks present the two projections on the original common index.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {C : Type 1} [Category.{0} C]

/-- A tower with its actual projection maps, indexed by the original sequence. -/
@[expose] def sequenceStages (V : ℕᵒᵖ ⥤ C) : Stages (Pro.ofDiagram V) ℕᵒᵖ where
  F := V
  π := (towerCocone V).op.π
  lim := (towerColimit V).op

/-- The constant presentation on the same index. -/
@[expose] def baseStages (X : C) : Stages ((constPro C).obj X) ℕᵒᵖ where
  F := (Functor.const _).obj X
  π := { app := fun _ => 𝟙 _
         naturality := by
           intro i j f
           change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ (constPro C).map (𝟙 X)
           rw [(constPro C).map_id X] }
  lim :=
    { lift := fun t => t.π.app (op 0)
      fac := by
        rintro t ⟨i⟩
        have e := t.w (homOfLE (Nat.zero_le i)).op
        change t.π.app (op i) ≫ (constPro C).map (𝟙 X) = t.π.app (op 0) at e
        erw [(constPro C).map_id X, Category.comp_id] at e
        exact (Category.comp_id _).trans e.symm
      uniq := fun t l h => (Category.comp_id l).symm.trans (h (op 0)) }

/-- Fibre powers numbered by simplicial degree, with the structure
arrow to the base. Each successor prepends one more copy of the cover. -/
@[expose] def IsFibrePower {D : Type*} [Category* D] {X Y : D} (f : Y ⟶ X) :
    ℕ → ∀ {Z : D}, (Z ⟶ X) → Prop
  | 0, _, g => ∃ i, IsIso i ∧ i ≫ f = g
  | k+1, Z, g => ∃ (W : D) (h : W ⟶ X) (a : Z ⟶ Y) (b : Z ⟶ W),
      IsFibrePower f k h ∧ IsPullback a b f h ∧ g = a ≫ f

private theorem onePower (Y : C) : IsPower (fun _ : Fin 1 => 𝟙 Y) := by
  intro W u
  refine ⟨u 0, fun i => (Category.comp_id _).trans (congrArg u (show (0 : Fin (0+1)) = i from Fin.ext (by omega))), ?_⟩
  exact fun v hv => (Category.comp_id v).symm.trans (hv 0)

private theorem prepend {X Y Z T : C} {k : ℕ} {f : Y ⟶ X} {g : Z ⟶ X}
    {a : T ⟶ Y} {b : T ⟶ Z} (h : IsPullback a b f g) (t : IsTerminal X)
    (p : Fin (k+1) → (Z ⟶ Y)) (hp : IsPower p) :
    IsPower (Fin.cons a (fun i => b ≫ p i) : Fin (k+2) → (T ⟶ Y)) := by
  intro W u
  obtain ⟨v,hv,_⟩ := hp W (fun i => u i.succ)
  let e := t.hom_ext (u 0 ≫ f) (v ≫ g)
  refine ⟨h.lift _ _ e, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact h.lift_fst _ _ _
    | succ i => rw [Fin.cons_succ, ← Category.assoc, h.lift_snd, hv]
  · intro l hl
    apply h.hom_ext
    · rw [h.lift_fst]
      exact hl 0
    · rw [h.lift_snd]
      apply hp.ext
      intro i
      rw [Category.assoc, hv]
      exact hl i.succ

variable [HasFiniteLimits C] (S : Data C) {X : C}
  {Y : (objects S).FullSubcategory} (f : Y ⟶ (ν S).obj X)
  (V : Stages Y.obj ℕᵒᵖ) (a : V.F ⟶ (baseStages X).F)

/-- Evaluation of the pro-extension on any simultaneous presentation,
including a presentation obtained by taking iterated pullbacks. -/
def integralOnStages (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) :
    (integralPresheaf S Γ).obj (op Y) ≅ colimit (V.F.rightOp ⋙ Γ) := by
  let t : Cocone (V.F.rightOp ⋙ Ind.yoneda) := coconeUnopOfCone (Cone.mk _ V.π)
  have ht : IsColimit t := isColimitCoconeUnopOfCone _ V.lim
  let c := (Pro.extend Γ.rightOp).mapCone t.op
  let e : (V.F.rightOp ⋙ Ind.yoneda).op ⋙ Pro.extend Γ.rightOp ≅ V.F ⋙ Γ.rightOp :=
    Functor.isoWhiskerLeft V.F (Pro.extendConst Γ.rightOp)
  have hc : IsLimit ((Cone.postcompose e.hom).obj c) :=
    (IsLimit.postcomposeHomEquiv e c).symm (Pro.isLimitOfPresentation Γ.rightOp
      (U := V.F.rightOp) ht)
  exact (isColimitCoconeUnopOfCone _ hc).coconePointUniqueUpToIso (colimit.isColimit _)

/-- Simultaneous product presentations, including all projection maps. -/
structure PowerPresentation (k : ℕ) where
  Z : (objects S).FullSubcategory
  g : Z ⟶ (ν S).obj X
  W : Stages Z.obj ℕᵒᵖ
  b : W.F ⟶ (baseStages X).F
  fibre : IsFibrePower f k g
  base : W.Represents (baseStages X) g.hom b
  stage (i : ℕᵒᵖ) : IsFibrePower (a.app i) k (b.app i)
  proj : Fin (k+1) → (Z ⟶ Y)
  leg : Fin (k+1) → (W.F ⟶ V.F)
  power : IsPower proj
  finitePower (i : ℕᵒᵖ) : IsPower (fun t => (leg t).app i)
  represents (t : Fin (k+1)) : W.Represents V (proj t).hom (leg t)

private def proTerminal (h : IsTerminal X) : IsTerminal ((ν S).obj X) := by
  have ht := h.isTerminalObj (constPro C) X
  exact IsTerminal.ofUniqueHom (fun Z => ObjectProperty.homMk (ht.from Z.obj))
    (fun _ _ => (objects S).ι.map_injective (ht.hom_ext _ _))

private theorem compRep {A B D : Pro C} {R : Stages A ℕᵒᵖ}
    {T : Stages B ℕᵒᵖ} {U : Stages D ℕᵒᵖ}
    {u : A ⟶ B} {v : B ⟶ D} {m : R.F ⟶ T.F} {n : T.F ⟶ U.F}
    (h : R.Represents T u m) (k : T.Represents U v n) :
    R.Represents U (u ≫ v) (m ≫ n) := by
  intro i
  rw [Category.assoc, k, ← Category.assoc, h, Category.assoc,
    NatTrans.comp_app, Functor.map_comp]

/-- Both the true pro-étale fibre powers and their finite stages satisfy
the product universal property. All projections are represented. -/
theorem simultaneousPowers (H : FibreProducts S) (hf : IsProEtale S f.hom)
    (ha : V.Represents (baseStages X) f.hom a) (ht : IsTerminal X) (k : ℕ) :
    Nonempty (PowerPresentation S f V a k) := by
  induction k with
  | zero =>
    refine ⟨⟨Y, f, V, a, ⟨𝟙 _, inferInstance, Category.id_comp _⟩, ha,
      fun i => ⟨𝟙 _, inferInstance, Category.id_comp _⟩, fun _ => 𝟙 _, fun _ => 𝟙 _,
      onePower _, fun i => onePower _, ?_⟩⟩
    intro t i
    change 𝟙 _ ≫ _ = _ ≫ (constPro _).map (𝟙 _)
    rw [Category.id_comp, (constPro C).map_id, Category.comp_id]
  | succ k ih =>
    obtain ⟨⟨Z,g,W,b,hg,hb,hW,p,l,hp,hl,hpl⟩⟩ := ih
    obtain ⟨T, r, t, hr, hs, sq⟩ := Stages.fibreStages ha hb
    have mem := H.closure.mem S (pullback.snd f.hom g.hom)
      ((IsProEtale S).pullback_snd f.hom g.hom hf) Z.property
    let D : (objects S).FullSubcategory := ⟨_, mem⟩
    let u : D ⟶ Y := ObjectProperty.homMk (pullback.fst f.hom g.hom)
    let v : D ⟶ Z := ObjectProperty.homMk (pullback.snd f.hom g.hom)
    have h : IsPullback u v f g :=
      IsPullback.of_map_of_faithful (objects S).ι (IsPullback.of_hasPullback f.hom g.hom)
    refine ⟨⟨D, u ≫ f, T, r ≫ a, ⟨Z, g, u, v, hg, h, rfl⟩, compRep hr ha,
      fun i => ⟨_, b.app i, r.app i, t.app i, hW i, sq i, rfl⟩,
      Fin.cons u (fun j => v ≫ p j), Fin.cons r (fun j => t ≫ l j),
      prepend h (proTerminal S ht) p hp, ?_, ?_⟩⟩
    · intro i
      have e : (fun j : Fin (k+2) => ((Fin.cons r (fun j => t ≫ l j) :
          Fin (k+2) → (T.F ⟶ V.F)) j).app i) =
          Fin.cons (α := fun _ => (T.F.obj i ⟶ V.F.obj i)) (r.app i) (fun j => t.app i ≫ (l j).app i) := by
        funext j
        cases j using Fin.cases <;> rfl
      rw [e]
      exact prepend (sq i) ht _ (hl i)
    · intro j
      cases j using Fin.cases with
      | zero => exact hr
      | succ j => exact compRep hs (hpl j)

end

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "V" => periodTower c F s
local notation "M" n:max => (periodModel c F s n)
local notation "D" n:max => FiniteModel.chart (M n)
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "Y" => op (periodObject c F s)

local instance powerLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn

/-- Finite structural projections to the affine generic fibre. -/
@[expose] def periodLegs : (V) ⟶ (baseStages (AnalyticEtale.base hn)).F where
  app _ := (AnalyticEtale.baseIsTerminal hn).from _
  naturality _ _ _ := (AnalyticEtale.baseIsTerminal hn).hom_ext _ _

theorem periodLegs_represents :
    (sequenceStages V).Represents (baseStages (AnalyticEtale.base hn))
      (periodCover c F s).hom (periodLegs c F s) := by
  intro i
  let t := (homOfLE (Nat.zero_le i.unop)).op
  have h := (Cone.mk _ (sequenceStages V).π).w t
  have e : (periodLegs c F s).app i = (V).map t ≫ periodBaseMap c F s :=
    (AnalyticEtale.baseIsTerminal hn).hom_ext _ _
  change (towerProjection V ≫ (constPro _).map (periodBaseMap c F s)) ≫ 𝟙 _ = _
  erw [Category.comp_id, e, Functor.map_comp, ← Category.assoc]
  exact congrArg (· ≫ (constPro _).map (periodBaseMap c F s)) h.symm

/-- Paper: Complete I.3.5.3.1, p. 102. Every self-fibre power in the
analytic pro-étale site is presented by the self-fibre powers of the
finite analytic levels, with their actual projections. -/
def periodFibrePowers (k : ℕ) :
    PowerPresentation S (periodCover c F s) (sequenceStages V) (periodLegs c F s) k :=
  (simultaneousPowers S (periodCover c F s) (sequenceStages V)
    (periodLegs c F s) (analyticFibreProducts X hn) (periodCover_isProEtale c F s)
    (periodLegs_represents c F s) (AnalyticEtale.baseIsTerminal hn) k).some

end Masullo.Foundations.PrismaticSite.AOmega
