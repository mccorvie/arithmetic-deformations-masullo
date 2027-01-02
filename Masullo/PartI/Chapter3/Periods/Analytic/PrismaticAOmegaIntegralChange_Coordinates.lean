module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChange_Slots

/-!
# Changes carrying the integral coordinates

Paper: Complete I.3.5.3.1–2, pp. 102–104. A change of integral coordinates is sufficient to compare the polynomial envelopes before evaluating on enlarged Kummer towers.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Qb" => QBase.period c
local notation "R" => qTarget Qb
local notation "A₀" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "B₀" => Stage(q, c, VerySmallFrame.d G, VerySmallFrame.torus G, 0)
local notation "b" => EnlargedKummer.coeff c F
local notation "b'" => EnlargedKummer.coeff c G
local notation "U" => periodUnits c F s
local notation "V" => periodUnits c G t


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


local notation "P₁" => framePolynomial Qb G
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
open scoped Simplicial
variable {m n : SimplexCategory}

/-- Every source generator occurs among the target generators after base change.
The condition is fixed before choosing an enlargement of either Kummer tower. -/
@[expose] def PreservesGenerators : Prop :=
  ∀ j : Fin F.units.card, ∃ i : Fin G.units.card,
    (P₁).coord Qb E' i = ((R).map f).hom ((P₀).coord Qb E j)

theorem preservesGenerators_id : PreservesGenerators c (𝟙 E) F F := by
  intro i
  exact ⟨i, by rw [CategoryTheory.Functor.map_id]; rfl⟩

theorem preservesGenerators_of_units (h : ∀ u ∈ F.units,
    Units.map f.hom.hom.toMonoidHom u ∈ G.units) : PreservesGenerators c f F G := by
  intro j
  let u := F.units.equivFin.symm j
  let w : G.units := ⟨_, h u.val u.property⟩
  refine ⟨G.units.equivFin w, ?_⟩
  rw [framePolynomial_coord, framePolynomial_coord, Equiv.symm_apply_apply, integralInput_map]
  rfl

/-- The index of a chosen image generator. -/
@[expose] def targetIndex (h : PreservesGenerators c f F G) (j : Fin F.units.card) :
    Fin G.units.card := (h j).choose

theorem targetIndex_val (h : PreservesGenerators c f F G) (j : Fin F.units.card) :
    (P₁).coord Qb E' (targetIndex c f F G h j) =
      ((R).map f).hom ((P₀).coord Qb E j) :=
  (h j).choose_spec

theorem targetIndex_slot (h : PreservesGenerators c f F G) (v : HasImages c f F G t)
    (j : Fin F.units.card) :
    integralSlot Qb G t (targetIndex c f F G h j) = imageSlot c f F G t v j := by
  apply t.val.equivFin.symm.injective
  apply Subtype.ext
  apply Units.ext
  rw [integralSlot_val, targetIndex_val, imageSlot_val]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
