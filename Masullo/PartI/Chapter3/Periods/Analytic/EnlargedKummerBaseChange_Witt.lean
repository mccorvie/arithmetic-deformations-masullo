module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Action
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Tower

/-!
# Changes of the actual Kummer Witt rings

Paper: Complete I.3.5.3.1–2, pp. 102–104. The map respects the
coefficient ring and the action, including non-injective relabellings.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open CategoryTheory Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Perfectoid TauCeti.Huber
open AOmega
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] {c : Cyclo p}

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Γ" k:max => gamma q k O

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [IsAdicComplete (span {(p.val : A)}) A] [IsAdicComplete (span {(p.val : B)}) B]
  [IsAdicComplete (span {(p.val : C)}) C]
  {b : 𝒪[c.C] →+* A} {b' : 𝒪[c.C] →+* B} {b'' : 𝒪[c.C] →+* C} {d e l : ℕ}
  {U : Fin d → Aˣ} {V : Fin e → Bˣ} {W : Fin l → Cˣ}

namespace Change

variable (f : Change c b b' U V) (g : Change c b' b'' V W)

local notation "D" => Completed c b U
local notation "D'" => Completed c b' V
local notation "D''" => Completed c b'' W
local notation "Ainf₀" => WittVector q (PreTilt O q)
local notation "J" => WittVector q (PreTilt D q)
local notation "J'" => WittVector q (PreTilt D' q)
local notation "H" => kummerRepresentation c b U
local notation "H'" => kummerRepresentation c b' V
local notation "H''" => kummerRepresentation c b'' W


include f in
theorem source_nonunit [h : Fact ¬IsUnit (p.val : Completed c b' V)] :
    Fact ¬IsUnit (p.val : D) :=
  ⟨fun hx => h.out (by simpa only [map_natCast] using hx.map f.completed)⟩

theorem overBase : f.completed.comp (towerBase c b U) = towerBase c b' V := by
  refine RingHom.ext fun x => ?_
  rw [RingHom.comp_apply, towerBase_eq c b U 0, towerBase_eq c b' V 0, completed_stage,
    atLevel_base, f.over]

variable [Fact ¬IsUnit (p.val : Completed c b U)] [Fact ¬IsUnit (p.val : Completed c b' V)]
  [Fact ¬IsUnit (p.val : Completed c b'' W)]

/-- Map of Kummer period rings. -/
@[expose] def witt : J →+* J' := periodMap q f.completed

theorem witt_scalars (a : Ainf₀) :
    f.witt (towerScalars c b U a) = towerScalars c b' V a := by
  rw [towerScalars_eq, towerScalars_eq, witt, ← RingHom.comp_apply, ← periodMap_comp, overBase]

theorem witt_action (t : Γ e) (x : J) :
    f.witt (wittAction c b U (project c f.index t) x) =
      wittAction c b' V t (f.witt x) := by
  have he : f.completed.comp (completedAction c b U (project c f.index t)).toAlgHom.toRingHom =
      (completedAction c b' V t).toAlgHom.toRingHom.comp f.completed :=
    RingHom.ext fun y => (completed_action f t y).symm
  have e := congrArg (periodMap q) he
  rw [periodMap_comp, periodMap_comp, ← wittAction_period, ← wittAction_period] at e
  exact DFunLike.congr_fun e x

theorem witt_id : (identity c b U).witt = RingHom.id _ := by
  have h : (identity c b U).completed = RingHom.id _ := RingHom.ext completed_id
  rw [witt, h, periodMap_id]

theorem witt_comp : (f.comp g).witt = g.witt.comp f.witt := by
  have h : (f.comp g).completed = g.completed.comp f.completed :=
    RingHom.ext (completed_comp f g)
  rw [witt, h, periodMap_comp]
  rfl

end Change
end Masullo.Foundations.PrismaticSite.EnlargedKummer
