module

public import Masullo.Foundations.ChartSite.NormalizedLimit
public import Masullo.Foundations.PrismaticSite.QCrystallineDescent

/-!
# Restriction to cosimplicial tests

Paper: Complete I.3.5.3.1, p. 102. Use the cone argument of
`BMSAOmegaSite.LocalPeriodComparison` for arbitrary systems of tests
over the period base. No invertibility condition is imposed on the
maps of cosimplicial tests.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite Masullo.Foundations.ChartSite
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Restrictions

open DerivedCategory

variable {I J K : Type 1} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {D : Type 1} [CommRing D]

private def sectionsMap {M N : I ⥤ ModuleCat.{1} D} (g : M ⟶ N) :
    diagramSections M ⟶ diagramSections N :=
  lim.rightDerivedFunctorPlus.map (Plus.Q.map
    (ObjectProperty.homMk (X := inDegreeZero M) (Y := inDegreeZero N)
      ((CochainComplex.singleFunctor _ 0).map g)))

private theorem restriction_map (M : J ⥤ ModuleCat.{1} D) (F : I ⥤ J)
    {N : I ⥤ ModuleCat.{1} D} (g : F ⋙ M ⟶ N) :
    diagramRestriction M F ≫ sectionsMap g =
      transferZero lim lim ((Functor.whiskeringLeft _ _ _).obj F) (coneRestriction D F)
        (M := M) g := by
  let L := (Functor.whiskeringLeft I J (ModuleCat.{1} D)).obj F
  have h : singleMap L (M := M) (𝟙 _) ≫
      ObjectProperty.homMk (X := inDegreeZero (F ⋙ M)) (Y := inDegreeZero N)
        ((CochainComplex.singleFunctor _ 0).map g) = singleMap L (M := M) g := by
    apply ObjectProperty.hom_ext
    change (_ ≫ (CochainComplex.singleFunctor _ 0).map (𝟙 (L.obj M))) ≫
      (CochainComplex.singleFunctor _ 0).map g = _ ≫ (CochainComplex.singleFunctor _ 0).map g
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  unfold diagramRestriction transferZero sectionsMap
  erw [Category.assoc, ← CategoryTheory.Functor.map_comp, ← Plus.Q.map_comp, h]
  rfl

/-- A transformation between indexing functors carries the restricted
sections cone to the other restriction, even for noninvertible components. -/
private theorem restriction_change (M : J ⥤ ModuleCat.{1} D) {F G : I ⥤ J} (a : F ⟶ G) :
    diagramRestriction M F ≫ sectionsMap (Functor.whiskerRight a M) =
      diagramRestriction M G := by
  let L := Functor.whiskeringLeft I J (ModuleCat.{1} D)
  have h : coneRestriction D F ≫ Functor.whiskerRight (L.map a) lim =
      coneRestriction D G :=
    NatTrans.ext (funext fun N => (limit.map_pre' N a).symm)
  have e := transferZero_change lim lim (L.obj F) (L.obj G) (coneRestriction D F)
    (L.map a) (coneRestriction D G) h (M := M) (𝟙 _)
  rw [Category.comp_id] at e
  exact (restriction_map M F _).trans e

private theorem restriction_square (M : J ⥤ ModuleCat.{1} D)
    (F : I ⥤ J) (G : I ⥤ K) (H : K ⥤ J) (a : F ⟶ G ⋙ H) :
    diagramRestriction M H ≫ diagramRestriction (H ⋙ M) G =
      diagramRestriction M F ≫ sectionsMap (Functor.whiskerRight a M) :=
  (diagramRestriction_comp M G H).symm.trans (restriction_change M a).symm

end Restrictions


section Diagrams

variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p} [PeriodPair c]
  {E E' : smoothZ.FullSubcategory}
local notation "Qb" => QBase.period c
local notation "Tests" Y:max => Functor.Elements (CategoryTheory.Functor.obj (qPoints Qb) (op Y))
local notation "Pull" f:max => NatTrans.mapElements (CategoryTheory.Functor.map (qPoints Qb) (Quiver.Hom.op f))
local notation "π" Y:max => Functor.Elements.π (CategoryTheory.Functor.obj (qPoints Qb) (op Y)) ⋙
  QTest.forget Qb ⋙ underAlgebras (QBase.P (QBase.period c))

/-- The coefficient diagram of a cosimplicial family of pointed tests. -/
@[expose] def coefficients (K : SimplexCategory ⥤ Tests E) :
    SimplexCategory ⥤ CommAlgCat.{0} (QBase.period c).ring :=
  K ⋙ π E

private def index (K : SimplexCategory ⥤ Tests E) :
    AsSmall.{1} SimplexCategory ⥤ (QSite Qb E)ᵒᵖ :=
  AsSmall.down ⋙ K ⋙ AsSmall.up ⋙ (opOpEquivalence (AsSmall.{1} (Tests E))).inverse

/-- Paper: Complete I.3.5.3.1, p. 102. Restrict directly on the site,
independently of any choice of envelope or presentation. -/
def restrict (K : SimplexCategory ⥤ Tests E) :
    (qSections Qb).obj E ⟶ nerveTotal (coefficients K) :=
  (lowerSections (QBase.period c).ring).map (diagramRestriction (qO Qb E).obj (index K))

/-- Restricting an integral point along a morphism of smooth ℤ-algebras
commutes with passage to derived sections. -/
theorem restrict_natural (f : E ⟶ E') (K : SimplexCategory ⥤ Tests E)
    (L : SimplexCategory ⥤ Tests E') (a : K ⟶ L ⋙ Pull f) :
    (qSections Qb).map f ≫ restrict L =
      restrict K ≫ nerveTotalMap (Functor.whiskerRight a (π E)) := by
  let v : index K ⟶ index L ⋙ (onPoints ((qPoints Qb).map f.op)).op :=
    Functor.whiskerLeft AsSmall.down
      (Functor.whiskerRight a (AsSmall.up ⋙ (opOpEquivalence _).inverse))
  have h := congrArg (lowerSections (QBase.period c).ring).map
    (restriction_square (qO Qb E).obj (index K) (index L)
      (onPoints ((qPoints Qb).map f.op)).op v)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

/-- A map of cosimplicial tests, with no invertibility requirement,
carries the derived restriction cone to the new one. -/
theorem restrict_change {K L : SimplexCategory ⥤ Tests E} (a : K ⟶ L) :
    restrict K ≫ nerveTotalMap (Functor.whiskerRight a (π E)) = restrict L := by
  let v : index K ⟶ index L := Functor.whiskerLeft AsSmall.down
    (Functor.whiskerRight a (AsSmall.up ⋙ (opOpEquivalence _).inverse))
  have h := congrArg (lowerSections (QBase.period c).ring).map
    (restriction_change (qO Qb E).obj v)
  rw [Functor.map_comp] at h
  exact h

theorem restrict_small (t : QPresentation Qb E) [SmallEnvelopes Qb E t] :
    restrict (SmallEnvelopes.tests Qb E t) = smallRes Qb E t := by rfl

end Diagrams

section UnitCone

open DerivedCategory

private theorem restriction_unit_cone {I J : Type 1} [SmallCategory I] [SmallCategory J]
    {D : Type 1} [CommRing D] (M : J ⥤ ModuleCat.{1} D) (F : I ⥤ J)
    {T : ModuleCat.{1} D} (f : T ⟶ limit M) (g : T ⟶ limit (F ⋙ M))
    (hpre : f ≫ limit.pre M F = g) :
    (Plus.Q.map (ObjectProperty.homMk
        (X := inDegreeZero T)
        (Y := lim.mapCochainComplexPlus.obj (inDegreeZero M))
        ((CochainComplex.singleFunctor _ 0).map f ≫
          (HomologicalComplex.singleMapHomologicalComplex lim (.up ℤ) 0).inv.app M)) ≫
        lim.rightDerivedFunctorPlusUnit.app (inDegreeZero M)) ≫
      diagramRestriction M F =
    Plus.Q.map (ObjectProperty.homMk
        (X := inDegreeZero T)
        (Y := lim.mapCochainComplexPlus.obj (inDegreeZero (F ⋙ M)))
        ((CochainComplex.singleFunctor _ 0).map g ≫
          (HomologicalComplex.singleMapHomologicalComplex lim (.up ℤ) 0).inv.app (F ⋙ M))) ≫
      lim.rightDerivedFunctorPlusUnit.app (inDegreeZero (F ⋙ M)) := by
  let L := (Functor.whiskeringLeft I J (ModuleCat.{1} D)).obj F
  have ht := transfer_unit lim lim L (coneRestriction D F) (inDegreeZero M)
  have hnat := lim.rightDerivedFunctorPlusUnit.naturality
    (singleMap L (M := M) (N := F ⋙ M) (𝟙 _))
  dsimp only [Functor.comp_map] at hnat
  unfold diagramRestriction transferZero
  erw [Category.assoc, ← Category.assoc (lim.rightDerivedFunctorPlusUnit.app (inDegreeZero M)),
    ht, Category.assoc, ← hnat, ← Category.assoc, ← Category.assoc,
    ← Plus.Q.map_comp, ← Plus.Q.map_comp]
  congr 2
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.from_single_hom_ext
  have h1 : ((HomologicalComplex.singleMapHomologicalComplex lim (.up ℤ) 0).inv.app M).f 0 =
      𝟙 (limit M) := by
    simp [HomologicalComplex.singleMapHomologicalComplex]; rfl
  have h2 : ((HomologicalComplex.singleMapHomologicalComplex lim (.up ℤ) 0).inv.app
      (F ⋙ M)).f 0 = 𝟙 (limit (F ⋙ M)) := by
    simp [HomologicalComplex.singleMapHomologicalComplex]; rfl
  have h3 : ((coneRestriction D F).mapCochainComplexPlus.app (inDegreeZero M)).hom.f 0 =
      limit.pre M F := rfl
  have h4 : (lim.mapCochainComplexPlus.map (singleMap L (M := M) (N := F ⋙ M) (𝟙 _))).hom.f 0 =
      𝟙 (limit (F ⋙ M)) := by
    change lim.map (((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app M ≫
      (CochainComplex.singleFunctor _ 0).map (𝟙 (F ⋙ M))).f 0) = 𝟙 _
    simp [HomologicalComplex.singleMapHomologicalComplex]
    erw [CategoryTheory.Functor.map_id, HomologicalComplex.id_f]
    apply limit.hom_ext
    intro j
    simp only [limMap_π, NatTrans.id_app]
    rfl
  change ((((CochainComplex.singleFunctor _ 0).map f).f 0 ≫
      ((HomologicalComplex.singleMapHomologicalComplex lim (.up ℤ) 0).inv.app M).f 0) ≫
      ((coneRestriction D F).mapCochainComplexPlus.app (inDegreeZero M)).hom.f 0 ≫
      (lim.mapCochainComplexPlus.map (singleMap L (M := M) (N := F ⋙ M) (𝟙 _))).hom.f 0) =
    ((CochainComplex.singleFunctor _ 0).map g).f 0 ≫
      ((HomologicalComplex.singleMapHomologicalComplex lim (.up ℤ) 0).inv.app (F ⋙ M)).f 0
  erw [h1, h2, h3, h4, Category.comp_id, Category.comp_id, Category.comp_id]
  exact hpre

end UnitCone

section DiagramsUnitCone

variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p} [PeriodPair c]
  {E : smoothZ.FullSubcategory}
local notation "Qb" => QBase.period c
local notation "Tests" Y:max => Functor.Elements (CategoryTheory.Functor.obj (qPoints Qb) (op Y))

/-- Restricting the canonical derived-limit unit from a global site cone agrees with the
derived-limit unit of the restricted cosimplicial cone. -/
theorem restrict_unit_cone (K : SimplexCategory ⥤ Tests E)
    {T : ModuleCat.{1} (ULift.{1} (QBase.period c).ring)}
    (f : T ⟶ limit (qO Qb E).obj)
    (g : T ⟶ limit (NormalizedLimit.raised (levelModules (coefficients K))))
    (hfg : ∀ n : SimplexCategory,
      f ≫ limit.π (qO Qb E).obj
          ((opOpEquivalence (AsSmall.{1} (Tests E))).inverse.obj (AsSmall.up.obj (K.obj n))) =
        g ≫ limit.π (NormalizedLimit.raised (levelModules (coefficients K)))
          (AsSmall.up.obj n)) :
    (lowerSections (QBase.period c).ring).map
      (DerivedCategory.Plus.Q.map (ObjectProperty.homMk
        (X := inDegreeZero T)
        (Y := lim.mapCochainComplexPlus.obj (inDegreeZero (qO Qb E).obj))
        ((CochainComplex.singleFunctor _ 0).map f ≫
          (HomologicalComplex.singleMapHomologicalComplex lim (.up ℤ) 0).inv.app (qO Qb E).obj)) ≫
        lim.rightDerivedFunctorPlusUnit.app (inDegreeZero (qO Qb E).obj)) ≫
      restrict K =
    (lowerSections (QBase.period c).ring).map
      (DerivedCategory.Plus.Q.map (ObjectProperty.homMk
        (X := inDegreeZero T)
        (Y := lim.mapCochainComplexPlus.obj
          (inDegreeZero (NormalizedLimit.raised (levelModules (coefficients K)))))
        ((CochainComplex.singleFunctor _ 0).map g ≫
          (HomologicalComplex.singleMapHomologicalComplex lim (.up ℤ) 0).inv.app
            (NormalizedLimit.raised (levelModules (coefficients K))))) ≫
        lim.rightDerivedFunctorPlusUnit.app
          (inDegreeZero (NormalizedLimit.raised (levelModules (coefficients K))))) := by
  have hpre : f ≫ limit.pre (qO Qb E).obj (index K) = g := by
    refine limit.hom_ext fun j => ?_
    rw [Category.assoc, limit.pre_π]
    exact hfg (AsSmall.down.obj j)
  have h := congrArg (lowerSections (QBase.period c).ring).map
    (restriction_unit_cone (qO Qb E).obj (index K) f g hpre)
  erw [Functor.map_comp] at h
  exact h

end DiagramsUnitCone

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
