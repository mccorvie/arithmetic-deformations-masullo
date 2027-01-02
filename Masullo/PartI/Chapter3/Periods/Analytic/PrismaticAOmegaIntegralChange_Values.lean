module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChange_Envelopes

/-!
# Strict naturality of evaluation on the envelopes

Paper: Complete I.3.5.3.1–2, pp. 102–104. At every simplex, pulling the actual evaluation over the change of coordinates gives the evaluation after enlarging the list of units.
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

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
  [d' : SmallEnvelopes (.period c) E' (framePolynomial (.period c) G)]

local notation "N" => smallNerve Qb E P₀
local notation "N'" => smallNerve Qb E' P₁
local notation "T" => SmallEnvelopes.tests Qb E P₀
local notation "T'" => SmallEnvelopes.tests Qb E' P₁

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t))]
attribute [local instance] periodNerve_nonunit
local notation "Chg" h:max => chartChange c f F G s t h
local notation "Proj" h:max => project c (Change.index (Chg h))
local notation "src" => (d.env m)
local notation "tgt" => (d'.env m)

theorem change_smallWitt (i : PreservesGenerators c f F G) (h : Carries c f F G s t)
    (g : Fin (m.len+1) → Gₜ) :
    smallWitt c F s (d.env m) ((Proj h) ∘ g) ≫ changePoint c f F G s t h =
      (changeTests c f F G i).app m ≫ (pull).map (smallWitt c G t (d'.env m) g) := by
  rw [smallWitt_change c f F G s t h]
  symm
  apply muZero_natural
  intro a j
  refine (smallWitt_X c G t (d'.env m) g a (targetIndex c f F G i j)).trans ?_
  exact congrArg (fun r => (laurentLifts c G t (m := m) g).x a r)
    (targetIndex_slot c f F G t i (Carries.hasImages c f F G s t h) j)

theorem values_square (i : PreservesGenerators c f F G) (h : Carries c f F G s t)
    (x : (d.env m).test.obj.U.right.obj.carrier) (g : Fin m.len → Gₜ) :
    (Chg h).witt (continuousEvaluation c F s (d.env m) x ((Proj h) ∘ g)) =
      continuousEvaluation c G t (d'.env m)
        (((changeTests c f F G i).app m).hom.map.right.hom.toRingHom x) g := by
  have he : Fin.partialProd ((Proj h) ∘ g) = (Proj h) ∘ Fin.partialProd g :=
    funext fun j => (DirectComparison.Refinement.partial_project c (Chg h).index g j).symm
  refine (congrArg (Chg h).witt (continuousEvaluation_apply c F s (d.env m) x _)).trans ?_
  refine Eq.trans ?_ (continuousEvaluation_apply c G t (d'.env m) _ g).symm
  rw [he]
  refine (changePoint_apply c f F G s t h _).symm.trans ?_
  refine (Prism.Hom.comp_apply (changePoint c f F G s t h).hom.map.right.hom
    (smallWitt c F s (d.env m) ((Proj h) ∘ Fin.partialProd g)).hom.map.right.hom x).symm.trans ?_
  have e := change_smallWitt c f F G s t (m := m) i h (Fin.partialProd g)
  refine (congrArg (fun r => r.hom.map.right.hom.toRingHom x) e).trans ?_
  exact Prism.Hom.comp_apply (smallWitt c G t (d'.env m) (Fin.partialProd g)).hom.map.right.hom
    ((changeTests c f F G i).app m).hom.map.right.hom x

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
