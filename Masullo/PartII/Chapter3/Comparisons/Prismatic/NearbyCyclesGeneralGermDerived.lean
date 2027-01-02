module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGermKan
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralDerived
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicAffine
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicCocontinuous

/-!
# The analytic comparison via germs of affinoid neighbourhoods

Complete II.3.8.4.1, p. 211. The hypotheses here concern only
neighbourhoods and covers. Injective resolutions compute the specified
derived unit on every model satisfying this test.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite DerivedCategory

attribute [local instance] HasDerivedCategory.standard

open ArcTopology AdicConstants

universe u
variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {X : PadicFormalTarget P}
    {V : AsSmall.{u+1} (Over X)}

/-- The geometric condition on pro-objects for one formal model. -/
@[expose] def Charts (X : PadicFormalTarget P) (V : AsSmall.{u+1} (Over X)) : Prop :=
  Detects (adicModel X ⋙ AsSmall.up) (JAdic (eta X)) (nearbyArc X) V

theorem Charts.unit (d : Charts X V) (I : Sheaf (nearbyArc X) AddCommGrpCat.{u+1}) :
    IsIso (((genericAdj X).unit.app I.obj).app (op V)) := by
  let i : AdicEt (eta X) ⥤ AsSmall.{u+1} (Over X) := adicModel X ⋙ AsSmall.up
  let a := i.op.ranAdjunction AddCommGrpCat.{u+1}
  let b := sheafificationAdjunction (JAdic (eta X)) AddCommGrpCat.{u+1}
  have : IsIso (b.unit.app (i.op ⋙ I.obj)) := Detects.sheaf I d
  have h : IsIso (((i.op.ran).map (b.unit.app (i.op ⋙ I.obj))).app (op V)) := by
    infer_instance
  have hr : IsIso ((a.unit.app I.obj).app (op V)) := Detects.ran I d
  rw [genericAdj, Adjunction.comp_unit_app, NatTrans.comp_app]
  exact IsIso.comp_isIso' hr h

theorem Charts.generic (d : Charts X V) (M : (AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1}) :
    IsIso (((evaluation _ AddCommGrpCat.{u+1}).obj (op V)).mapDerivedCategory.map
      ((genericUnit X).app ((arcSections X).obj ((singleFunctor _ 0).obj M)))) := by
  let L := presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}
  let G := sheafToPresheaf (nearbyArc X) AddCommGrpCat.{u+1}
  let F := (evaluation _ AddCommGrpCat.{u+1}).obj (op V)
  have : EnoughInjectives (Sheaf (nearbyArc X) AddCommGrpCat.{u+1}) :=
    IsGrothendieckAbelian.enoughInjectives
  let I := InjectiveResolution.of (L.obj M)
  apply unit_congr (genericUnit X) _ (G.rightDerivedFunctor.mapIso
    ((L.mapDerivedCategorySingleFunctor 0).app M))
  exact derived_inclusion (genericAdj X) F G _ I
    (fun T h => Detects.injective_chart T d) (fun T _ => d.unit T)

/-- The comparison at the specified chart for every finite coefficient group. -/
theorem Charts.comparison (d : Charts X V) (m : ℕ) [NeZero m] :
    IsIso (((evaluation _ AddCommGrpCat.{u+1}).obj (op V)).mapDerivedCategory.map
      (genericComparison X m)) := by
  have := arcUnit_isIso X (generic_isCocontinuous X) m
  rw [genericComparison, CategoryTheory.Functor.map_comp, isIso_comp_right_iff]
  exact d.generic _

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
