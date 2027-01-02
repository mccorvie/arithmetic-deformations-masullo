module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChange_Enlargements

/-!
# A common integral frame for an arbitrary change of charts

Paper: Complete I.3.5.3.1–2, pp. 102–104. Use the original étale coordinates of the target chart and add the images of all source generators, before extending scalars or completing.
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

local notation "imageUnits" => VerySmallFrame.unitImage f.hom.hom F.units

/-- Keep the target's étale parameters. Add the images of the source generators
to its list of integral generators. -/
@[expose] def jointFrame : VerySmallFrame E'.obj where
  d := G.d
  x := G.x
  etale := G.etale
  units := G.units ∪ imageUnits
  coord_mem j := by
    obtain ⟨w, hw, e⟩ := G.coord_mem j
    exact ⟨w, Finset.mem_union_left _ hw, e⟩
  generate := top_unique (G.generate.ge.trans (Algebra.adjoin_mono
    (Set.image_mono (show (G.units : Set E'.objˣ) ⊆
      (↑(G.units ∪ imageUnits) : Set E'.objˣ) from fun _ h => Finset.mem_union_left _ h))))

theorem jointFrame_source :
    PreservesGenerators c f F (jointFrame f F G) :=
  preservesGenerators_of_units c f _ _ fun _ h =>
    Finset.mem_union_right _ (VerySmallFrame.unitImage_mem f.hom.hom h)

theorem jointFrame_target :
    PreservesGenerators c (𝟙 E') G (jointFrame f F G) := by
  apply preservesGenerators_of_units
  intro w hw
  change Units.map (RingHom.id _).toMonoidHom w ∈ G.units ∪ imageUnits
  exact Finset.mem_union_left _ hw

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
