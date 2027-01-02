module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens

/-!
# The augmentation of the localized Kummer towers

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. For a very small frame `F` of
`E` the localized pro-objects `overObjects c F` cover the opens `|f| = 1` of the affine generic fibre.
The augmentation is a map of diagrams on all principal formal opens, including the empty one.

* `overToOpen`, `overToOpen_mem`: the projection to the open `|f| = 1`, which is a covering.
* `overAugmentation`: the map of diagrams `overObjects c F ⟶ chosenProDiagram c E`.
* `overTwist_open`, `overObjectsTwist_augmentation`: invariance under the Kummer action.
* `towerSections`: the map from `principalSections` to the sections over `overObjects c F`.
* `localSections_objectTwist`: the equivariance of `localSections` for `localObjectTwist`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber TopologicalSpace
open DerivedCategory Stacks.DerivedFunctor Masullo.ADI.Scholze
open Analytification AnalyticSite AnalyticEtale ProEtale EnlargedKummer KummerTorus EtaleKummerTower
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower PrincipalOpens affineGeneric
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap O (O ⊗[ℤ] E.obj)
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E

section Open

/-- The projection of the localized pro-object to the open `|f| = 1`. -/
@[expose] def overToOpen (f : O ⊗[ℤ] E.obj) :
    overObject c F f ⟶ (ν_X _ (affineGeneric_isLocallyNoetherianAnalytic c E)).obj (openObject c f) :=
  towerAugment c (overTower c F f) (overTower_step c F f) (overProjection c F f 0)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The localized pro-object covers
the open `|f| = 1`, for every `f` in `𝒪_C ⊗ E`. -/
theorem overToOpen_mem (f : O ⊗[ℤ] E.obj) :
    Sieve.generate (Presieve.singleton (overToOpen c F f)) ∈
      ProEtale.analyticTopology (affineGeneric c E) hX ((ν_X _ hX).obj (openObject c f)) :=
  towerAugment_mem c _ _ _ (overProjection_surjective c F f 0)

/-- The projection to the open is invariant under the Kummer action. -/
theorem overTwist_open (f : O ⊗[ℤ] E.obj) (t : gamma q F.d O) :
    overTwist c F t ≫ overToOpen c F f = overToOpen c F f := proOpen_unique c _ _

/-- The projections to the opens commute with restriction from `D(f)` to `D(g)`. -/
theorem overRestrict_open {f g : O ⊗[ℤ] E.obj} (i : principalOpen ψ g ≤ principalOpen ψ f) :
    overRestrict c F i ≫ overToOpen c F f =
      overToOpen c F g ≫ (ν_X _ hX).map (openRestrict c i) := proOpen_unique c _ _

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The augmentation of the
localized pro-objects to the opens `|f| = 1`, on all principal formal opens. -/
@[expose] def overAugmentation : overObjects c F ⟶ chosenProDiagram c E :=
  chosenAugmentation c (overObjects c F) fun b => overToOpen c F (equation c b)

theorem overAugmentation_app (b) :
    (overAugmentation c F).app b = overToOpen c F (equation c b) := rfl

/-- The augmentation is invariant under the Kummer action on `overObjects`. -/
theorem overObjectsTwist_augmentation (t : gamma q F.d O) :
    overObjectsTwist c F t ≫ overAugmentation c F = overAugmentation c F :=
  NatTrans.ext (funext fun _ => proOpen_unique c _ _)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. Restriction of `principalSections` to the
localized pro-objects. The map points from `principalSections` to the sections over the tower. -/
@[expose] def towerSections :
    principalSections c (smoothModel c E) ⟶
      PrincipalOpens.diagramSections c (overObjects c F) :=
  sectionsAugmentation c (equation c) (equation_open c) (overObjects c F)
    fun b => overToOpen c F (equation c b)

end Open

section Twist

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The identification
`localSections` carries the action of `localObjectTwist` to the Kummer action on `LocalLimit`. -/
theorem localSections_objectTwist (f : O ⊗[ℤ] E.obj) (t : gamma q F.d O)
    (x : (completedColimit (ProEtale.analyticData (openFibre c f) (openFibre_noetherian c f))
      (analyticPlus (openFibre c f)) q).obj (op (localObject c F f))) :
    localSections c F f ((completedColimit
      (ProEtale.analyticData (openFibre c f) (openFibre_noetherian c f))
        (analyticPlus (openFibre c f)) q).map (localObjectTwist c F f t).op x) =
          localLimitAction c F.d F.torus f t (localSections c F f x) :=
  localSections_twist c F f t (localObjectTwist_hom c F f t) (localTowerTwist_app c F f t) x

end Twist

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
