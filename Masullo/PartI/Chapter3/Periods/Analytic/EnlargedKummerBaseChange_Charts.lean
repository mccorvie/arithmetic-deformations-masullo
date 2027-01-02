module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Action
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Morphisms

/-!
# Change of chart on the chosen period lists

Paper: Complete I.3.5.3.1–2, pp. 102–104. Use the image condition on all
the enlarged units. The common target list used to compare the two
q-site maps satisfies this condition automatically.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' E'' : smoothZ.FullSubcategory} (f : E ⟶ E') (g : E' ⟶ E'')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj) (H : VerySmallFrame E''.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
  (v : Set.Ici (H.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Qb" => QBase.period c
local notation "R" => qTarget Qb
local notation "A₀" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "B₀" => Stage(q, c, VerySmallFrame.d G, VerySmallFrame.torus G, 0)
local notation "C₀" => Stage(q, c, VerySmallFrame.d H, VerySmallFrame.torus H, 0)
local notation "b" => EnlargedKummer.coeff c F
local notation "b'" => EnlargedKummer.coeff c G
local notation "b''" => EnlargedKummer.coeff c H
local notation "U" => periodUnits c F s
local notation "V" => periodUnits c G t
local notation "W" => periodUnits c H v


/-- The actual change of formal base, in the two sets of coordinates. -/
def formalChange : A₀ →+* B₀ :=
  (EnlargedKummer.formalEquiv c G).symm.toRingHom.comp
    (((R).map f).hom.toRingHom.comp (EnlargedKummer.formalEquiv c F).toRingHom)

theorem formalChange_apply (x : A₀) :
    EnlargedKummer.formalEquiv c G (formalChange c f F G x) =
      ((R).map f).hom (EnlargedKummer.formalEquiv c F x) :=
  (EnlargedKummer.formalEquiv c G).apply_symm_apply _

theorem formalChange_coeff (x : O) : formalChange c f F G ((b) x) = (b') x := by
  have h {Y : smoothZ.FullSubcategory} (D : VerySmallFrame Y.obj) :
      EnlargedKummer.formalEquiv c D (coeff c D x) =
        algebraMap (Qb).V ((R).obj Y) x := by
    rw [formalEquiv_eq, ← evaluate_coeff q 0 (coeff c D) (frameUnits c D) x, frame_evaluate]
    exact groundEquiv_coeff c D.d D.torus x
  apply (EnlargedKummer.formalEquiv c G).injective
  rw [formalChange_apply, h F, h G]
  exact ((R).map f).hom.commutes x

/-- Containment of all entries in the chosen target list. -/
@[expose] def Carries : Prop :=
  ∀ i : Fin s.val.card, ∃ j : Fin t.val.card,
    ((R).map f).hom (s.val.equivFin.symm i).val.val = (t.val.equivFin.symm j).val.val

theorem carries_common : Carries c f F G s (common c f F G s t) := by
  intro i
  let u := s.val.equivFin.symm i
  let r := ((R).map f).hom.toRingHom
  let w : (common c f F G s t).val :=
    ⟨Units.map r.toMonoidHom u.val,
      common_image_mem c f F G t s u⟩
  exact ⟨(common c f F G s t).val.equivFin w,
    congrArg (fun z : (common c f F G s t).val => z.val.val)
      ((common c f F G s t).val.equivFin.symm_apply_apply w).symm⟩

/-- The Kummer tower map determined by the underlying map of smooth
integral algebras, in any two very small frames. -/
def chartChange (h : Carries c f F G s t) : Change c b b' U V where
  baseMap := formalChange c f F G
  over := formalChange_coeff c f F G
  index i := (h i).choose
  image i := by
    apply (EnlargedKummer.formalEquiv c G).injective
    rw [formalChange_apply, periodUnits_val, periodUnits_val]
    exact (h i).choose_spec

theorem chartChange_index (h : Carries c f F G s t) (i : Fin s.val.card) :
    ((R).map f).hom (s.val.equivFin.symm i).val.val =
      (t.val.equivFin.symm ((chartChange c f F G s t h).index i)).val.val :=
  (h i).choose_spec

theorem chartChange_over (h : Carries c f F G s t) :
    (chartChange c f F G s t h).baseMap = formalChange c f F G := (rfl)

/-- The condition used by integral evaluation on the q-site follows
from the one used by Kummer cochains. -/
theorem Carries.hasImages (h : Carries c f F G s t) : HasImages c f F G t := by
  apply hasImages_of_slots
  intro i
  obtain ⟨j, hj⟩ := h (integralSlot Qb F s i)
  refine ⟨j, hj.symm.trans ?_⟩
  exact congrArg ((R).map f).hom (integralSlot_val Qb F s i)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
