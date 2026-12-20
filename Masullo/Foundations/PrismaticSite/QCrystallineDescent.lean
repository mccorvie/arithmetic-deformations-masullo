module

public import Masullo.Foundations.PrismaticSite.QCrystallineSite

/-!
# From diagram limits to prismatic sheaf cohomology

Sheafification induces a comparison in this direction without descent
hypotheses. Its inverse will require the acyclicity of the structure
presheaf on bounded prisms (BS Corollary 3.12, p. 33).
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite
open scoped PowerSeries TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard

open DerivedCategory

section Comparison

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ E) (G : D ⥤ E) (L U : C ⥤ D) [F.Additive] [G.Additive] [L.Additive]
  [U.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] (t : F ⟶ L ⋙ G) (a : L ⟶ U)

private theorem singleMap_change {M : C} {N : D} (v : U.obj M ⟶ N) :
    a.mapCochainComplexPlus.app (inDegreeZero M) ≫ singleMap U v =
      singleMap L (a.app M ≫ v) := by
  apply ObjectProperty.hom_ext
  change (a.mapHomologicalComplex (.up ℤ)).app ((HomologicalComplex.single C (.up ℤ) 0).obj M) ≫
      (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).hom.app M ≫
        (HomologicalComplex.single D (.up ℤ) 0).map v =
    (HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app M ≫
      (HomologicalComplex.single D (.up ℤ) 0).map (a.app M ≫ v)
  rw [HomologicalComplex.natTransMapHomologicalComplex_app_single_obj,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc, CategoryTheory.Functor.map_comp]

private theorem transfer_change :
    transfer F G L t ≫ Functor.whiskerRight a.mapCochainComplexPlus
      (Plus.Q ⋙ G.rightDerivedFunctorPlus) =
    transfer F G U (t ≫ Functor.whiskerRight a G) := by
  apply transfer_ext
  intro K
  rw [NatTrans.comp_app, ← Category.assoc, transfer_unit, transfer_unit,
    Category.assoc, Functor.whiskerRight_app, ← G.rightDerivedFunctorPlusUnit.naturality,
    ← Category.assoc, Functor.comp_map, ← Plus.Q.map_comp, NatTrans.mapCochainComplexPlus_comp,
    NatTrans.comp_app]
  rfl

/-- The transfer does not depend on the choice of an isomorphic exact
restriction functor when the two sections cones and coefficient maps agree. -/
theorem transferZero_change (s : F ⟶ U ⋙ G) (h : t ≫ Functor.whiskerRight a G = s)
    {M : C} {N : D} (v : U.obj M ⟶ N) :
    transferZero F G L t (a.app M ≫ v) = transferZero F G U s v := by
  subst s
  unfold transferZero
  rw [← transfer_change, NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc,
    Functor.comp_map, ← G.rightDerivedFunctorPlus.map_comp, ← Plus.Q.map_comp,
    singleMap_change]

end Comparison

section Sheafification

variable {C : Type 1} [SmallCategory C] (J : GrothendieckTopology C)
  (A : Type 1) [CommRing A]

/-- Sheafify a cone of sections via the unit. -/
@[expose] def sheafCone :
    lim ⟶ presheafToSheaf J (ModuleCat.{1} A) ⋙ globalSections A J where
  app M := lim.map (toSheafify J M)
  naturality M N f := by
    change lim.map f ≫ lim.map (toSheafify J N) =
      lim.map (toSheafify J M) ≫ lim.map (sheafifyMap J f)
    rw [← lim.map_comp, ← lim.map_comp, toSheafify_naturality]

/-- Derived diagram sections map to the sections of the associated sheaf. -/
@[expose] def sheafComparison (M : Cᵒᵖ ⥤ ModuleCat.{1} A) :
    diagramSections M ⟶ (derivedGlobalSections A J).obj
      (Plus.Q.obj (inDegreeZero ((presheafToSheaf J _).obj M))) :=
  transferZero lim (globalSections A J) (presheafToSheaf J _) (sheafCone J A) (M := M) (𝟙 _)

end Sheafification

section Pointed

variable {C : Type 1} [Category.{0} C] {F G : C ⥤ Type}
  (J : GrothendieckTopology Cᵒᵖ) (A : Type 1) [CommRing A]
  (η : F ⟶ G)

/-- The two ways of restricting and sheafifying ordinary sections agree. -/
theorem sheafCone_natural :
    (coneRestriction A (onPoints η).op ≫ Functor.whiskerLeft
      ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj (onPoints η).op)
      (sheafCone (onElements F J) A)) ≫
      Functor.whiskerRight
        ((onPoints η).pushforwardContinuousSheafificationCompatibility (ModuleCat.{1} A)
          (onElements F J) (onElements G J)).hom (globalSections A (onElements F J)) =
    sheafCone (onElements G J) A ≫ Functor.whiskerLeft
      (presheafToSheaf (onElements G J) (ModuleCat.{1} A)) (restrictSections J A η) := by
  apply NatTrans.ext
  funext M
  let a := (onPoints η).pushforwardContinuousSheafificationCompatibility (ModuleCat.{1} A)
    (onElements F J) (onElements G J)
  change (limit.pre M (onPoints η).op ≫ lim.map (toSheafify (onElements F J)
    ((onPoints η).op ⋙ M))) ≫ lim.map (a.hom.app M).hom =
    lim.map (toSheafify (onElements G J) M) ≫
      limit.pre (sheafify (onElements G J) M) (onPoints η).op
  rw [Category.assoc, ← lim.map_comp]
  erw [(onPoints η).toSheafify_pullbackSheafificationCompatibility]
  refine limit.hom_ext fun j => ?_
  erw [Category.assoc, Category.assoc, limit.pre_π, lim_map, limMap_π, limit.pre_π_assoc,
    lim_map, limMap_π, Functor.whiskerLeft_app]
  rfl

/-- The comparison by sheafification is natural under change of point. -/
theorem sheafComparison_natural (M : C ⥤ ModuleCat.{1} A) :
    diagramRestriction ((forgetPoint G).leftOp ⋙ M) (onPoints η).op ≫
        sheafComparison (onElements F J) A ((forgetPoint F).leftOp ⋙ M) =
      sheafComparison (onElements G J) A ((forgetPoint G).leftOp ⋙ M) ≫
        pullSections J A η M := by
  let a := (onPoints η).pushforwardContinuousSheafificationCompatibility (ModuleCat.{1} A)
    (onElements F J) (onElements G J)
  let N := (forgetPoint G).leftOp ⋙ M
  let L := ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj (onPoints η).op)
  let V := restrictPoints J A η
  let SF := presheafToSheaf (onElements F J) (ModuleCat.{1} A)
  let SG := presheafToSheaf (onElements G J) (ModuleCat.{1} A)
  have h := transferZero_change lim (globalSections A (onElements F J)) (L ⋙ SF) (SG ⋙ V)
    _ a.hom _ (sheafCone_natural J A η) (M := N) (a.inv.app N)
  erw [a.hom_inv_id_app] at h
  have h₁ := transferZero_comp lim lim L (coneRestriction A (onPoints η).op)
    (globalSections A (onElements F J)) SF (sheafCone (onElements F J) A)
    (𝟙 (L.obj N)) (𝟙 (SF.obj (L.obj N)))
  have h₂ := transferZero_comp lim (globalSections A (onElements G J)) SG
    (sheafCone (onElements G J) A) (globalSections A (onElements F J)) V
    (restrictSections J A η) (𝟙 (SG.obj N)) (a.inv.app N)
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at h₁ h₂
  exact h₁.symm.trans (h.trans h₂)

end Pointed

/-- Derived limit over the prismatic tests, before sheafification. -/
@[expose] def prismaticDiagram {p : ℕ} [Fact p.Prime] (P : BP.{0} p) :
    (PadicFormalTarget P)ᵒᵖ ⥤ DerivedCategory (ModuleCat.{1} P.obj.carrier) :=
  let H : PadicFormalTarget P ⥤ Under P ⥤ Type :=
    { obj := points P
      map := pointMap
      map_id := pointMap_id
      map_comp := pointMap_comp }
  H.op ⋙ pointedSections (testModules P) ⋙ lowerSections P.obj.carrier

/-- The canonical comparison to the sheaf model of the ordinary site. -/
@[expose] def prismaticSheafification {p : ℕ} [Fact p.Prime] (P : BP.{0} p) :
    prismaticDiagram P ⟶ deltaFunctor P where
  app X := (lowerSections P.obj.carrier).map
    (sheafComparison (flatTopology P X.unop) _ (deltaPre P X.unop))
  naturality X Y f := by
    have h := sheafComparison_natural (testTopology P) _ (pointMap f.unop) (testModules P)
    exact ((lowerSections P.obj.carrier).map_comp _ _).symm.trans
      ((congrArg (fun v => (lowerSections P.obj.carrier).map v) h).trans
        ((lowerSections P.obj.carrier).map_comp _ _))

end Masullo.Foundations.PrismaticSite
