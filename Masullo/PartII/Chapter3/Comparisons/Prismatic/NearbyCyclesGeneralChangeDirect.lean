module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeEt

/-!
# Derived direct image and chart restriction for a formal morphism
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

variable {X : PadicFormalTarget P} {Y : PadicFormalTarget Q}
    (g : (forgetBase a).obj Y ⟶ X)

open DerivedCategory NearbyCriterion NearbyCoverage
attribute [local instance] HasDerivedCategory.standard

/-- Restriction to the same models considered over the old base. -/
@[expose] def restriction :=
  (restrictPresheaf.{u+1} (modelsOver a g)).mapDerivedCategory

/-- Direct image along the formal morphism on the étale sites. On a chart,
evaluate the derived sections on the pulled back chart and sheafify. -/
@[expose] def push :=
  (sheafToPresheaf (JEt Y) AddCommGrpCat.{u+1}).rightDerivedFunctor ⋙
    (restrictPresheaf.{u+1} (etale a g)).mapDerivedCategory ⋙
      (presheafToSheaf (JEt X) AddCommGrpCat.{u+1}).mapDerivedCategory

/-- Restriction along the projection from the pullback of a chart. -/
@[expose] def chartRestriction :
    restrictPresheaf.{u+1} (formalModel X) ⟶ restrictPresheaf (modelsOver a g) ⋙
      restrictPresheaf (formalModel Y) ⋙ restrictPresheaf (etale a g) where
  app M := Functor.whiskerRight (NatTrans.op (projectCharts a g)) M
  naturality _ _ f := NatTrans.ext (funext fun V =>
    (f.naturality ((projectCharts a g).app V.unop).op).symm)

/-- Derived restriction to pulled-back formal étale charts before sheafification. -/
@[expose] def chartDerived :
    (restrictPresheaf.{u+1} (formalModel X)).mapDerivedCategory ⟶ restriction a g ⋙
      (restrictPresheaf (formalModel Y)).mapDerivedCategory ⋙
        (restrictPresheaf (etale a g)).mapDerivedCategory :=
  let T := restrictPresheaf.{u+1} (modelsOver a g)
  let B := restrictPresheaf.{u+1} (formalModel Y)
  let H := restrictPresheaf.{u+1} (etale a g)
  (chartRestriction a g).mapDerivedCategory ≫
    (Functor.mapDerivedCategoryCompIso T (B ⋙ H)).inv ≫
    Functor.whiskerLeft T.mapDerivedCategory (Functor.mapDerivedCategoryCompIso B H).inv

/-- Unit for pullback of formal étale charts, natural in complexes on models.
The second unit here takes sections in the formal étale topology. -/
@[expose] def exchange :
    (formalSheaf X).mapDerivedCategory ⟶
      restriction a g ⋙ (formalSheaf Y).mapDerivedCategory ⋙ push a g :=
  let B := restrictPresheaf.{u+1} (formalModel Y)
  let H := restrictPresheaf.{u+1} (etale a g)
  let L := presheafToSheaf (JEt X) AddCommGrpCat.{u+1}
  let M := presheafToSheaf (JEt Y) AddCommGrpCat.{u+1}
  let U := (sheafToPresheaf (JEt Y) AddCommGrpCat.{u+1}).rightDerivedFunctor
  let j := (derivedReflection (sheafificationAdjunction (JEt Y) AddCommGrpCat.{u+1})).unit
  (Functor.mapDerivedCategoryCompIso (restrictPresheaf (formalModel X)) L).inv ≫
    Functor.whiskerRight (chartDerived a g) L.mapDerivedCategory ≫
    Functor.whiskerLeft (restriction a g) (Functor.whiskerLeft B.mapDerivedCategory
      (Functor.whiskerRight j (H.mapDerivedCategory ⋙ L.mapDerivedCategory))) ≫
    Functor.whiskerLeft (restriction a g) (Functor.whiskerRight
      (Functor.mapDerivedCategoryCompIso B M).hom
        (U ⋙ H.mapDerivedCategory ⋙ L.mapDerivedCategory))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
