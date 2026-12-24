module

public import Masullo.Foundations.PrismaticSite.Basic
import Masullo.Foundations.PrismaticSite.QCrystallineDescent
import Masullo.Foundations.PrismaticSite.TestSections_Imports

/-!
# Universe-polymorphic diagram limits and prismatic sheafification

BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Corollary 3.12 (p. 33)
and Remark 4.3 (p. 37).

This module generalizes the diagram-limit sections and sheafification comparison
of `QCrystallineSite` / `QCrystallineDescent` from `BP.{0}` to arbitrary universe
`BP.{u}`, keeping the natural transformation to `deltaFunctor P`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite
open DerivedCategory

attribute [local instance] HasDerivedCategory.standard

universe u

section TestDiagram

variable {C D E : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory E]
  {A : Type (u + 1)} [CommRing A]

/-- The additive derived limit of a diagram in degree zero in universe `u + 1`. -/
@[expose] def testDiagramSections (M : C ⥤ ModuleCat.{u + 1} A) :
    Plus (ModuleCat.{u + 1} A) :=
  lim.rightDerivedFunctorPlus.obj (Plus.Q.obj (inDegreeZero M))

/-- Restrict the ordinary sections cone along `F`. -/
@[expose] def testConeRestriction (A : Type (u + 1)) [CommRing A] (F : C ⥤ D) :
    lim ⟶ (Functor.whiskeringLeft C D (ModuleCat.{u + 1} A)).obj F ⋙ lim where
  app M := limit.pre M F
  naturality M N f := by
    change lim.map f ≫ limit.pre N F = limit.pre M F ≫ limMap (Functor.whiskerLeft F f)
    refine limit.hom_ext fun j => ?_
    rw [Category.assoc, Category.assoc, limit.pre_π, limMap_π, limit.pre_π_assoc,
      lim_map, limMap_π, Functor.whiskerLeft_app]

/-- Restrict the derived sections cone by exact precomposition of diagrams. -/
@[expose] def testDiagramRestriction (M : D ⥤ ModuleCat.{u + 1} A) (F : C ⥤ D) :
    testDiagramSections M ⟶ testDiagramSections (F ⋙ M) :=
  transferZero lim lim ((Functor.whiskeringLeft _ _ _).obj F) (testConeRestriction A F)
    (M := M) (𝟙 _)

theorem testDiagramRestriction_id (M : C ⥤ ModuleCat.{u + 1} A) :
    testDiagramRestriction M (𝟭 C) = 𝟙 _ := by
  have h : testConeRestriction A (𝟭 C) = 𝟙 lim :=
    NatTrans.ext (funext fun N => (limit.pre_id N).trans (lim.map_id N))
  unfold testDiagramRestriction
  rw [h]
  exact transferZero_id _ _

theorem testDiagramRestriction_comp (M : E ⥤ ModuleCat.{u + 1} A) (F : C ⥤ D) (G : D ⥤ E) :
    testDiagramRestriction M (F ⋙ G) =
      testDiagramRestriction M G ≫ testDiagramRestriction (G ⋙ M) F := by
  let L := (Functor.whiskeringLeft D E (ModuleCat.{u + 1} A)).obj G
  let U := (Functor.whiskeringLeft C D (ModuleCat.{u + 1} A)).obj F
  have h : testConeRestriction A (F ⋙ G) =
      testConeRestriction A G ≫ Functor.whiskerLeft L (testConeRestriction A F) :=
    NatTrans.ext (funext fun N => (limit.pre_pre N G F).symm)
  have e := transferZero_comp lim lim L (testConeRestriction A G) lim U (testConeRestriction A F)
    (𝟙 (L.obj M)) (𝟙 (U.obj (L.obj M)))
  rw [U.map_id, Category.id_comp (𝟙 (U.obj (L.obj M)))] at e
  unfold testDiagramRestriction
  rw [h]
  exact e

/-- Derived sections of a coefficient diagram pulled back to pointed tests,
contravariant in the functor of points. -/
@[expose] def testPointedSections {K : Type (u + 1)} [Category.{u} K]
    (M : K ⥤ ModuleCat.{u + 1} A) :
    (K ⥤ Type u)ᵒᵖ ⥤ Plus (ModuleCat.{u + 1} A) where
  obj F := testDiagramSections ((forgetPoint F.unop).leftOp ⋙ M)
  map {F _} f := testDiagramRestriction ((forgetPoint F.unop).leftOp ⋙ M) (onPoints f.unop).op
  map_id F := testDiagramRestriction_id ((forgetPoint F.unop).leftOp ⋙ M)
  map_comp {F _ _} f g := testDiagramRestriction_comp ((forgetPoint F.unop).leftOp ⋙ M)
    (onPoints g.unop).op (onPoints f.unop).op

/-- Return to the original coefficient ring without shrinking modules. -/
@[expose] def testLowerSections (D : Type u) [CommRing D] :
    Plus (ModuleCat.{u + 1} (ULift.{u + 1} D)) ⥤ DerivedCategory (ModuleCat.{u + 1} D) :=
  Plus.ι ⋙ (ModuleCat.restrictScalars.{u + 1}
    (ULift.ringEquiv (R := D)).symm.toRingHom).mapDerivedCategory

end TestDiagram

section TestSheafification

variable {C : Type (u + 1)} [SmallCategory C] (J : GrothendieckTopology C)
  (A : Type (u + 1)) [CommRing A]

/-- Sheafify a cone of sections via the unit at universe `u + 1`. -/
@[expose] def testSheafCone :
    lim ⟶ presheafToSheaf J (ModuleCat.{u + 1} A) ⋙ globalSections A J where
  app M := lim.map (toSheafify J M)
  naturality M N f := by
    change lim.map f ≫ lim.map (toSheafify J N) =
      lim.map (toSheafify J M) ≫ lim.map (sheafifyMap J f)
    rw [← lim.map_comp, ← lim.map_comp, toSheafify_naturality]

/-- Derived diagram sections map to the sections of the associated sheaf. -/
@[expose] def testSheafComparison (M : Cᵒᵖ ⥤ ModuleCat.{u + 1} A) :
    testDiagramSections M ⟶ (derivedGlobalSections A J).obj
      (Plus.Q.obj (inDegreeZero ((presheafToSheaf J _).obj M))) :=
  transferZero lim (globalSections A J) (presheafToSheaf J _) (testSheafCone J A) (M := M) (𝟙 _)

end TestSheafification

section TestPointed

variable {C : Type (u + 1)} [Category.{u} C] {F G : C ⥤ Type u}
  (J : GrothendieckTopology Cᵒᵖ) (A : Type (u + 1)) [CommRing A]
  (η : F ⟶ G)

/-- The two ways of restricting and sheafifying ordinary sections agree. -/
theorem testSheafCone_natural :
    (testConeRestriction A (onPoints η).op ≫ Functor.whiskerLeft
      ((Functor.whiskeringLeft _ _ (ModuleCat.{u + 1} A)).obj (onPoints η).op)
      (testSheafCone (onElements F J) A)) ≫
      Functor.whiskerRight
        ((onPoints η).pushforwardContinuousSheafificationCompatibility (ModuleCat.{u + 1} A)
          (onElements F J) (onElements G J)).hom (globalSections A (onElements F J)) =
    testSheafCone (onElements G J) A ≫ Functor.whiskerLeft
      (presheafToSheaf (onElements G J) (ModuleCat.{u + 1} A)) (restrictSections J A η) := by
  apply NatTrans.ext
  funext M
  let a := (onPoints η).pushforwardContinuousSheafificationCompatibility (ModuleCat.{u + 1} A)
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
theorem testSheafComparison_natural (M : C ⥤ ModuleCat.{u + 1} A) :
    testDiagramRestriction ((forgetPoint G).leftOp ⋙ M) (onPoints η).op ≫
        testSheafComparison (onElements F J) A ((forgetPoint F).leftOp ⋙ M) =
      testSheafComparison (onElements G J) A ((forgetPoint G).leftOp ⋙ M) ≫
        pullSections J A η M := by
  let a := (onPoints η).pushforwardContinuousSheafificationCompatibility (ModuleCat.{u + 1} A)
    (onElements F J) (onElements G J)
  let N := (forgetPoint G).leftOp ⋙ M
  let L := ((Functor.whiskeringLeft _ _ (ModuleCat.{u + 1} A)).obj (onPoints η).op)
  let V := restrictPoints J A η
  let SF := presheafToSheaf (onElements F J) (ModuleCat.{u + 1} A)
  let SG := presheafToSheaf (onElements G J) (ModuleCat.{u + 1} A)
  have h := transferZero_change lim (globalSections A (onElements F J)) (L ⋙ SF) (SG ⋙ V)
    _ a.hom _ (testSheafCone_natural J A η) (M := N) (a.inv.app N)
  erw [a.hom_inv_id_app] at h
  have h₁ := transferZero_comp lim lim L (testConeRestriction A (onPoints η).op)
    (globalSections A (onElements F J)) SF (testSheafCone (onElements F J) A)
    (𝟙 (L.obj N)) (𝟙 (SF.obj (L.obj N)))
  have h₂ := transferZero_comp lim (globalSections A (onElements G J)) SG
    (testSheafCone (onElements G J) A) (globalSections A (onElements F J)) V
    (restrictSections J A η) (𝟙 (SG.obj N)) (a.inv.app N)
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at h₁ h₂
  exact h₁.symm.trans (h.trans h₂)

end TestPointed

/-- Derived limit over the prismatic tests in arbitrary universe `u`, before sheafification. -/
@[expose] def testDiagram {l : ℕ} [Fact l.Prime] (P : BP.{u} l) :
    (PadicFormalTarget P)ᵒᵖ ⥤ DerivedCategory (ModuleCat.{u + 1} P.obj.carrier) :=
  let H : PadicFormalTarget P ⥤ Under P ⥤ Type u :=
    { obj := points P
      map := pointMap
      map_id := pointMap_id
      map_comp := pointMap_comp }
  H.op ⋙ testPointedSections (testModules P) ⋙ testLowerSections P.obj.carrier

/-- The canonical natural comparison from derived diagram limits on pointed tests
to prismatic sheaf cohomology in arbitrary universe `u`. -/
@[expose] def testSheafification {l : ℕ} [Fact l.Prime] (P : BP.{u} l) :
    testDiagram P ⟶ deltaFunctor P where
  app X := (testLowerSections P.obj.carrier).map
    (testSheafComparison (flatTopology P X.unop) _ (deltaPre P X.unop))
  naturality X Y f := by
    have h := testSheafComparison_natural (testTopology P) _ (pointMap f.unop) (testModules P)
    exact ((testLowerSections P.obj.carrier).map_comp _ _).symm.trans
      ((congrArg (fun v => (testLowerSections P.obj.carrier).map v) h).trans
        ((testLowerSections P.obj.carrier).map_comp _ _))

section TestSheafComparison

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type (u + 1)} [SmallCategory C] (J : GrothendieckTopology C)
  (A : Type (u + 1)) [CommRing A]

/-- Forgetting a complex of injective sheaves preserves injectivity, and sheafifying
it again recovers the original complex. Thus both derived units and the cone map
in the transfer formula are invertible on this model. -/
private theorem testTransfer_isIso_of_injective
    (I : CochainComplex.Plus (Sheaf J (ModuleCat.{u + 1} A)))
    (hI : ∀ n, Injective (I.obj.X n)) :
    IsIso ((transfer lim (globalSections A J) (presheafToSheaf J _) (testSheafCone J A)).app
      ((sheafToPresheaf J _).mapCochainComplexPlus.obj I)) := by
  let L := presheafToSheaf J (ModuleCat.{u + 1} A)
  let U := sheafToPresheaf J (ModuleCat.{u + 1} A)
  let K := U.mapCochainComplexPlus.obj I
  let adj := sheafificationAdjunction J (ModuleCat.{u + 1} A)
  have hLim : IsIso (lim.rightDerivedFunctorPlusUnit.app K) :=
    acyclicUnit lim K fun n => by
      have : Injective (K.obj.X n) := adj.map_injective _ (hI n)
      exact lim.rightAcyclic_of_injective _
  have hGlob : IsIso ((globalSections A J).rightDerivedFunctorPlusUnit.app
      (L.mapCochainComplexPlus.obj K)) :=
    acyclicUnit (globalSections A J) _ fun n => by
      have : Injective ((L.mapCochainComplexPlus.obj K).obj.X n) :=
        Injective.of_iso (asIso (adj.counit.app (I.obj.X n))).symm (hI n)
      exact (globalSections A J).rightAcyclic_of_injective _
  have hCone : IsIso ((testSheafCone J A).mapCochainComplexPlus.app K) := by
    let ι := (CochainComplex.plus (ModuleCat.{u + 1} A)).ι
    have hcomp : ∀ n, IsIso ((ι.map ((testSheafCone J A).mapCochainComplexPlus.app K)).f n) := by
      intro n
      have : IsIso (toSheafify J (U.obj (I.obj.X n))) :=
        isIso_toSheafify J (I.obj.X n).property
      exact lim.map_isIso (toSheafify J (U.obj (I.obj.X n)))
    have : IsIso (ι.map ((testSheafCone J A).mapCochainComplexPlus.app K)) :=
      HomologicalComplex.Hom.isIso_of_components _
    exact isIso_of_reflects_iso _ ι
  rw [← isIso_comp_left_iff (lim.rightDerivedFunctorPlusUnit.app K), transfer_unit]
  infer_instance

/-- Acyclicity on every test makes the underlying injective resolution a resolution
of the presheaf. Naturality then transports the comparison along this quasi-isomorphism. -/
private theorem testSheafComparison_isIso_of_acyclic (M : Cᵒᵖ ⥤ ModuleCat.{u + 1} A)
    (hacyc : ∀ (I : CochainComplex.InjectiveResolution
        ((CochainComplex.singleFunctor _ 0).obj ((presheafToSheaf J _).obj M))) (V : Cᵒᵖ),
      QuasiIso
        ((CochainComplex.singleFunctor _ 0).map
            (((sheafificationAdjunction J _).unit.app M).app V) ≫
          ((sheafToPresheaf J _ ⋙
              (evaluation _ _).obj V).mapCochainComplexSingleFunctor 0).inv.app
            ((presheafToSheaf J _).obj M) ≫
          ((sheafToPresheaf J _ ⋙
              (evaluation _ _).obj V).mapHomologicalComplex (.up ℤ)).map I.ι)) :
    IsIso (testSheafComparison J A M) := by
  let L := presheafToSheaf J (ModuleCat.{u + 1} A)
  let U := sheafToPresheaf J (ModuleCat.{u + 1} A)
  let adj := sheafificationAdjunction J (ModuleCat.{u + 1} A)
  obtain ⟨I, -, -⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0
    ((CochainComplex.singleFunctor _ 0).obj (L.obj M))
  let IPlus : CochainComplex.Plus (Sheaf J (ModuleCat.{u + 1} A)) := ⟨I.cocomplex, I.boundedBelow⟩
  let K := U.mapCochainComplexPlus.obj IPlus
  let m : (CochainComplex.singleFunctor _ 0).obj M ⟶ K.obj :=
    (CochainComplex.singleFunctor _ 0).map (adj.unit.app M) ≫
      (U.mapCochainComplexSingleFunctor 0).inv.app (L.obj M) ≫
      (U.mapHomologicalComplex (.up ℤ)).map I.ι
  have hqi : QuasiIso m := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro V
    let E := (evaluation Cᵒᵖ (ModuleCat.{u + 1} A)).obj V
    have heval :
        (E.mapCochainComplexSingleFunctor 0).inv.app M ≫
          (E.mapHomologicalComplex (.up ℤ)).map m =
        (CochainComplex.singleFunctor _ 0).map ((adj.unit.app M).app V) ≫
          ((U ⋙ E).mapCochainComplexSingleFunctor 0).inv.app (L.obj M) ≫
          ((U ⋙ E).mapHomologicalComplex (.up ℤ)).map I.ι := by
      apply HomologicalComplex.from_single_hom_ext
      rfl
    rw [← quasiIso_iff_comp_left ((E.mapCochainComplexSingleFunctor 0).inv.app M), heval]
    exact hacyc I V
  let i : inDegreeZero M ⟶ K := ObjectProperty.homMk m
  have hi : IsIso (Plus.Q.map i) := Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) i hqi
  have := transfer_inverts (globalSections A J) L i hqi
  have hTr : IsIso ((transfer lim (globalSections A J) L (testSheafCone J A)).app
      (inDegreeZero M)) := by
    rw [← isIso_comp_right_iff _ ((L.mapCochainComplexPlus ⋙ Plus.Q ⋙
      (globalSections A J).rightDerivedFunctorPlus).map i), ← NatTrans.naturality]
    exact IsIso.comp_isIso' (lim.rightDerivedFunctorPlus.map_isIso (Plus.Q.map i))
      (testTransfer_isIso_of_injective J A IPlus I.injective)
  have hsingle : IsIso (singleMap L (𝟙 (L.obj M))) := by
    let ι := (CochainComplex.plus (Sheaf J (ModuleCat.{u + 1} A))).ι
    have : IsIso (ι.map (singleMap L (𝟙 (L.obj M)))) := by
      change IsIso ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app M ≫
        (CochainComplex.singleFunctor _ 0).map (𝟙 (L.obj M)))
      infer_instance
    exact isIso_of_reflects_iso _ ι
  exact IsIso.comp_isIso' hTr ((derivedGlobalSections A J).map_isIso
    (Plus.Q.map (singleMap L (𝟙 (L.obj M)))))

end TestSheafComparison

/-- Paper: BS Corollary 3.12, p. 33; Remark 4.3, p. 37. Sheafification from derived diagram
limits on pointed bounded-prism tests to prismatic sheaf cohomology is a natural isomorphism
in every universe `u`. -/
theorem testSections_iso {l : ℕ} [Fact l.Prime] (P : BP.{u} l) :
    IsIso (testSheafification P) := by
  have happ : ∀ X, IsIso ((testSheafification P).app X) := by
    intro X
    have := testSheafComparison_isIso_of_acyclic (flatTopology P X.unop)
      (ULift.{u + 1} P.obj.carrier) (deltaPre P X.unop) (bs_3_12_sheaf_and_acyclic P X.unop).2
    exact (testLowerSections P.obj.carrier).map_isIso
      (testSheafComparison (flatTopology P X.unop) _ (deltaPre P X.unop))
  exact NatIso.isIso_of_isIso_app _

end Masullo.Foundations.PrismaticSite
