module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ChartCochains

/-!
# Changing the actual pointed Witt tests

Paper: Complete I.3.5.3.1–2, pp. 102–104. The pullback on Witt
coefficients carries the chosen roots and is a map of q-PD tests over
the underlying morphism of smooth rings.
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


local notation "pull" => NatTrans.mapElements (CategoryTheory.Functor.map (qPoints Qb) (Quiver.Hom.op f))
local notation "Mod₀" => CommAlgCat.carrier (CategoryTheory.Functor.obj R E)
local notation "Mod₁" => CommAlgCat.carrier (CategoryTheory.Functor.obj R E')
local notation "Cₛ" => Completed c b U
local notation "Cₜ" => Completed c b' V
local notation "Wₛ" => WittVector q (PreTilt Cₛ q)
local notation "Wₜ" => WittVector q (PreTilt Cₜ q)
local notation "Gₛ" => gamma q (Finset.card (Subtype.val s)) O
local notation "Gₜ" => gamma q (Finset.card (Subtype.val t)) O
local notation "P₀" => framePolynomial Qb F
local notation "Dₛ" => normalizedPoint c F s
local notation "Dₜ" => normalizedPoint c G t
local notation "vₜ" => RingHom.comp (modelToTower c G t)
  (AlgHom.toRingHom (CommAlgCat.Hom.hom (CategoryTheory.Functor.map R f)))

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t))]



local instance chartPerfectoid : IsIntegralPerfectoid q Cₛ :=
  bs_17_2_enlargedKummer_perfectoid_proved c F s

theorem change_teich (h : Carries c f F G s t) (i : Fin s.val.card) :
    ((chartChange c f F G s t h)).witt (normalizedTeich c b U i) = normalizedTeich c b' V (((chartChange c f F G s t h)).index i) := by
  rw [Change.witt, normalizedTeich, periodMap_teich, normalizedTeich]
  apply congrArg
  apply PreTilt.ext
  intro n
  rw [PreTilt.coeff_map, PreTilt.coeff_ofRoots, PreTilt.coeff_ofRoots, ModP.map_mk,
    normalizedRoot, normalizedRoot, Change.completed_stage, Change.atLevel_root]

theorem change_model (h : Carries c f F G s t) (z : Mod₀) :
    ((chartChange c f F G s t h)).completed (modelToTower c F s z) = modelToTower c G t (((R).map f).hom z) := by
  have eq : formalChange c f F G ((EnlargedKummer.formalEquiv c F).symm z) =
      (EnlargedKummer.formalEquiv c G).symm (((R).map f).hom z) := by
    apply (EnlargedKummer.formalEquiv c G).injective
    rw [formalChange_apply, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  simp only [modelToTower, RingHom.comp_apply, Change.completed_stage, Change.atLevel_base,
    chartChange_over, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, eq]

theorem change_scalar (x : O) :
    vₜ (algebraMap (Qb).V Mod₀ x) = modelScalars c G t x :=
  congrArg (modelToTower c G t) (((R).map f).hom.commutes x)

/-- The completed Kummer map as a morphism of pointed q-PD tests. -/
def changePoint (h : Carries c f F G s t) : Dₛ ⟶ (pull).obj Dₜ :=
  wittPointMap c (modelScalars c F s) (completedRegular c b U) (modelToTower c F s)
    (modelScalars c G t) (completedRegular c b' V) vₜ
    (fun _ => rfl) (change_scalar c f G t) ((chartChange c f F G s t h)).completed (change_model c f F G s t h)

theorem changePoint_apply (h : Carries c f F G s t) (x : Wₛ) :
    (changePoint c f F G s t h).hom.map.right.hom.toRingHom x = ((chartChange c f F G s t h)).witt x :=
  wittPointMap_apply c (modelScalars c F s) (completedRegular c b U) (modelToTower c F s)
    (modelScalars c G t) (completedRegular c b' V) vₜ
    (fun _ => rfl) (change_scalar c f G t) ((chartChange c f F G s t h)).completed (change_model c f F G s t h) x

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
