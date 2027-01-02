module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_PrecisionRestriction
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Projections

/-!
# The projections of the comparison to the vertices

Complete, Lemma II.2.1.2.1, p. 159. The projection to one ring of the diagram is the comparison
`precisionComparison` followed by the derived projection `R lim M → M_i`. Naturality in the index,
the value on ordinary sections, the unit and the restriction square are proved for every index.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open Masullo.PartII.Chapter3.EtaleRestriction
open DerivedCategory.Plus (Q)
attribute [local instance] HasDerivedCategory.standard

universe u

/-! ### Derived projections to a vertex -/

section Vertex

variable {A : Type u} [CommRing A] {I : Type (u + 1)} [Category.{u} I] [EssentiallySmall.{u} I]

private theorem pcv_model {C C' : Type*} [Category* C] [Category* C'] (P : C ⥤ C')
    {X Y W Z V : C} {R : C'} (a : X ⟶ Y) (u : W ⟶ Y) (hu : IsIso u) (v : Y ⟶ Z) (q : W ⟶ Z)
    (e : V ⟶ Z) (l : X ⟶ V) (f : u ≫ v = q) (n : a ≫ v = l ≫ e)
    (q' : P.obj W ⟶ P.obj Z) (hq : P.map q = q') (e' : P.obj V ⟶ P.obj Z) (he : P.map e = e')
    (hi : IsIso e') (r : P.obj V ⟶ R) :
    P.map (a ≫ inv u) ≫ q' ≫ inv e' ≫ r = P.map l ≫ r := by
  subst hq he
  rw [← Category.assoc, ← Functor.map_comp, ← f, Category.assoc, IsIso.inv_hom_id_assoc, n,
    Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]

/-- The value at `i` of a diagram in degree zero, in the derived category. -/
@[expose] def valueSingle (M : I ⥤ ModuleCat.{u} A) (i : I) :
    DerivedCategory.Plus.ι.obj (Q.obj ((valueAt A I i).mapCochainComplexPlus.obj (ChartSite.inDegreeZero M))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (M.obj i) :=
  DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex (valueAt A I i)
    (.up ℤ) 0).hom.app M) ≫ (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app _

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The derived projection `R lim M → M_i`. It is the
value at `M[0]` of a natural transformation of derived functors. -/
@[expose] def derivedVertex (M : I ⥤ ModuleCat.{u} A) (i : I) :
    DerivedCategory.Plus.ι.obj ((ChartSite.derivedLimit A I).obj (Q.obj (ChartSite.inDegreeZero M))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (M.obj i) :=
  DerivedCategory.Plus.ι.map ((limitProjection A i).app (ChartSite.inDegreeZero M)) ≫ valueSingle M i

/-- The projection `modelVertex`, computed on the fixed injective resolution, is the canonical
derived projection. -/
theorem derivedVertex_model (M : I ⥤ ModuleCat.{u} A) (i : I) :
    DerivedCategory.Plus.ι.map (derivedByModel lim (ChartSite.inDegreeZero M)).hom ≫
        modelVertex M (toInjectiveModel (ChartSite.inDegreeZero M)).hom
          (exists_injectiveModel (ChartSite.inDegreeZero M)).choose_spec.choose_spec i =
      derivedVertex M i := by
  let K := ChartSite.inDegreeZero M
  let t := toInjectiveModel K
  let L := (lim : (I ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A)
  let E := valueAt A I i
  have hq : QuasiIso t.hom := (exists_injectiveModel K).choose_spec.choose_spec
  have hi : QuasiIso ((E.mapHomologicalComplex (.up ℤ)).map t.hom) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mp hq i
  exact pcv_model DerivedCategory.Plus.ι (L.rightDerivedFunctorPlus.map (Q.map t))
    (L.rightDerivedFunctorPlusUnit.app (injectiveModel K)) (isIso_unit_injectiveModel L K)
    ((limitProjection A i).app (injectiveModel K))
    (Q.map ((limitValue A i).mapCochainComplexPlus.app (injectiveModel K)))
    (Q.map (E.mapCochainComplexPlus.map t)) ((limitProjection A i).app K)
    (NatTrans.congr_app (limitProjection_fac A i) (injectiveModel K))
    ((limitProjection A i).naturality t)
    (DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (limitValue A i) (.up ℤ)).app
      (injectiveModel K).obj)) rfl
    (DerivedCategory.Q.map ((E.mapHomologicalComplex (.up ℤ)).map t.hom)) rfl
    inferInstance (valueSingle M i)

/-- The projections commute with the arrows of the diagram. -/
theorem derivedVertex_map (M : I ⥤ ModuleCat.{u} A) {i j : I} (g : i ⟶ j) :
    derivedVertex M i ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map (M.map g) = derivedVertex M j := by
  have h := modelVertex_map M (toInjectiveModel (ChartSite.inDegreeZero M)).hom
    (exists_injectiveModel (ChartSite.inDegreeZero M)).choose_spec.choose_spec g
  refine (congrArg (· ≫ _) (derivedVertex_model M i).symm).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (derivedVertex_model M j))

private theorem pcv_single {B E E' : Type*} [Category* B] [Category* E] [Category* E']
    [Abelian B] [Abelian E] [Abelian E'] (V : B ⥤ E) (T : E ⥤ E') [V.Additive] [T.Additive]
    {X : B} {Y : E} (e : V.obj X ⟶ Y)
    (z : (V.mapHomologicalComplex (.up ℤ)).obj ((HomologicalComplex.single B (.up ℤ) 0).obj X) ⟶
      (HomologicalComplex.single E (.up ℤ) 0).obj Y)
    (h : z.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom =
      V.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom ≫ e) :
    (T.mapHomologicalComplex (.up ℤ)).map z ≫
        (HomologicalComplex.singleMapHomologicalComplex T (.up ℤ) 0).hom.app Y =
      (HomologicalComplex.singleMapHomologicalComplex (V ⋙ T) (.up ℤ) 0).hom.app X ≫
        (HomologicalComplex.single E' (.up ℤ) 0).map (T.map e) := by
  apply HomologicalComplex.to_single_hom_ext
  have h' : T.map (z.f 0) ≫ T.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom =
        T.map (V.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom) ≫ T.map e :=
    (T.map_comp _ _).symm.trans ((congrArg T.map h).trans (T.map_comp _ _))
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans (Category.assoc _ _ _))

private theorem pcv_drop {C : Type*} [Category* C] {X Y Z V W : C} (a : X ⟶ Y) (b : Y ⟶ Z)
    (c : Z ⟶ V) (e : W ≅ V) : (a ≫ b ≫ c ≫ e.inv) ≫ e.hom = a ≫ b ≫ c := by
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem pcv_sections {C C' : Type*} [Category* C] [Category* C'] (P : C ⥤ C')
    {X Y Z X' V : C} {R R' : C'} {η : X ⟶ Y} {c : Y ⟶ Z} {ν : X ⟶ X'} {η' : X' ⟶ Z}
    {l : Z ⟶ V} {v : X' ⟶ V} (h : η ≫ c = ν ≫ η') (h' : η' ≫ l = v) (r : P.obj V ⟶ R)
    (r' : R ⟶ R') : P.map η ≫ P.map c ≫ P.map l ≫ r ≫ r' = (P.map ν ≫ P.map v ≫ r) ≫ r' := by
  rw [← h', ← Functor.map_comp_assoc, h, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]

variable {I' : Type (u + 1)} [Category.{u} I'] [EssentiallySmall.{u} I'] (U : I' ⥤ I)

private theorem pcv_value {M : I ⥤ ModuleCat.{u} A} {M' : I' ⥤ ModuleCat.{u} A}
    (m : (reindex A U).obj M ⟶ M') (i : I') :
    DerivedCategory.Plus.ι.map (Q.map ((valueAt A I' i).mapCochainComplexPlus.map
        (zeroMap (reindex A U) m))) ≫ valueSingle M' i =
      valueSingle M (U.obj i) ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map (m.app i) := by
  have h := congrArg DerivedCategory.Q.map (pcv_single (reindex A U) (valueAt A I' i) m _
    (zeroMap_zero (reindex A U) m))
  have n := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) 0).inv.naturality (m.app i)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((Functor.map_comp DerivedCategory.Q _ _).symm.trans
      (h.trans (Functor.map_comp DerivedCategory.Q _ _)))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n).trans (Category.assoc _ _ _).symm)

/-- The projections at the vertices of `I'` and `I` commute with the pullback of derived limits
along `U : I' ⥤ I`, followed by a map of diagrams. -/
theorem derivedVertex_pullback {M : I ⥤ ModuleCat.{u} A} {M' : I' ⥤ ModuleCat.{u} A}
    (m : (reindex A U).obj M ⟶ M') (i : I') :
    DerivedCategory.Plus.ι.map ((limitPullback A U).app (ChartSite.inDegreeZero M) ≫
        (ChartSite.derivedLimit A I').map (Q.map (zeroMap (reindex A U) m))) ≫
          derivedVertex M' i =
      derivedVertex M (U.obj i) ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map (m.app i) := by
  let K := ChartSite.inDegreeZero M
  let z := zeroMap (reindex A U) m
  have h₁ : (limitPullback A U).app K ≫ (limitProjection A i).app
      ((reindex A U).mapCochainComplexPlus.obj K) = (limitProjection A (U.obj i)).app K :=
    NatTrans.congr_app (limitPullback_projection A U i) K
  have h₂ : (ChartSite.derivedLimit A I').map (Q.map z) ≫
      (limitProjection A i).app (ChartSite.inDegreeZero M') =
        (limitProjection A i).app ((reindex A U).mapCochainComplexPlus.obj K) ≫
          Q.map ((valueAt A I' i).mapCochainComplexPlus.map z) :=
    (limitProjection A i).naturality z
  have h₃ : ((limitPullback A U).app K ≫ (ChartSite.derivedLimit A I').map (Q.map z)) ≫
      (limitProjection A i).app (ChartSite.inDegreeZero M') =
        (limitProjection A (U.obj i)).app K ≫
          Q.map ((valueAt A I' i).mapCochainComplexPlus.map z) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ valueSingle M' i)
    ((Functor.map_comp DerivedCategory.Plus.ι _ _).symm.trans
      ((congrArg DerivedCategory.Plus.ι.map h₃).trans
        (Functor.map_comp DerivedCategory.Plus.ι _ _)))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pcv_value U m i)).trans
    (Category.assoc _ _ _).symm)

end Vertex

/-! ### The projection family of the site -/

section Family

open AlgebraicGeometry
attribute [local instance 2000] ChartSite.instHasSheafifyModule

variable {A : Type u} [CommRing A] {I : Type (u + 1)} [Category.{u} I] [EssentiallySmall.{u} I]
  (D : I ⥤ CommAlgCat.{u} A)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The derived projections from the cohomology of the
site of charts to the rings of the diagram, all obtained from the one comparison
`precisionComparison` with the full diagram. -/
@[expose] def precisionProjection (i : I) :
    DerivedCategory.Plus.ι.obj (ChartSite.siteCohomology D) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj ((ChartSite.levelModules D).obj i) :=
  DerivedCategory.Plus.ι.map (precisionComparison D).hom ≫ derivedVertex (ChartSite.levelModules D) i

/-- The projections commute with every arrow of the full index category: substitutions,
simplicial operators and changes of the factorial order. -/
theorem precisionProjection_map {i j : I} (g : i ⟶ j) :
    precisionProjection D i ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
      ((ChartSite.levelModules D).map g) = precisionProjection D j :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (derivedVertex_map (ChartSite.levelModules D) g))

/-- The value at `i` of ordinary global sections of `O_fac[0]`, as a map of complexes. -/
@[expose] def sectionProjection (i : I) :
    ((ChartSite.globalSections A (ChartSite.EtaleChart.topology D)).mapCochainComplexPlus.obj
        (ChartSite.structureComplex D)).obj ⟶
      (HomologicalComplex.single (ModuleCat.{u} A) (.up ℤ) 0).obj
        ((ChartSite.levelModules D).obj i) :=
  (precisionSections D).hom ≫ (NatTrans.mapHomologicalComplex (limitValue A i) (.up ℤ)).app
      (ChartSite.inDegreeZero (ChartSite.levelModules D)).obj ≫
    (HomologicalComplex.singleMapHomologicalComplex (valueAt A I i) (.up ℤ) 0).hom.app
      (ChartSite.levelModules D)

/-- In degree zero `sectionProjection` is the value `sectionAt` of a global section. -/
theorem sectionProjection_zero (i : I) : (sectionProjection D i).f 0 ≫
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).hom = ChartSite.sectionAt D i := by
  let M := ChartSite.levelModules D
  let x := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom
  have h : (sectionProjection D i).f 0 = (precisionSections D).hom.f 0 ≫
      limit.π _ i ≫ x.app i ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (M.obj i)).inv := by
    refine congrArg (fun t => (precisionSections D).hom.f 0 ≫ limit.π _ i ≫ t) ?_
    exact HomologicalComplex.singleMapHomologicalComplex_hom_app_self _ _ _ _
  refine (congrArg (· ≫ _) h).trans ((pcv_drop _ _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) (limit.map_π x i).symm).trans (precisionSections_π D i)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. On ordinary global sections the projection is the
value of the section at `i`. -/
theorem precisionProjection_sections (i : I) :
    DerivedCategory.Plus.ι.map ((ChartSite.globalSections A
        (ChartSite.EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app
          (ChartSite.structureComplex D)) ≫ precisionProjection D i =
      DerivedCategory.Q.map (sectionProjection D i) ≫
        (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app _ := by
  have h := pcv_sections DerivedCategory.Plus.ι (precisionComparison_unit D)
    (NatTrans.congr_app (limitProjection_fac A i)
      (ChartSite.inDegreeZero (ChartSite.levelModules D)))
    (DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex (valueAt A I i)
      (.up ℤ) 0).hom.app (ChartSite.levelModules D)))
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app _)
  refine h.trans (congrArg (· ≫ _) ?_)
  exact ((Functor.map_comp DerivedCategory.Q _ _).trans (congrArg (_ ≫ ·)
    (Functor.map_comp DerivedCategory.Q _ _))).symm

variable {I' : Type (u + 1)} [Category.{u} I'] [EssentiallySmall.{u} I']
  {D} {D' : I' ⥤ CommAlgCat.{u} A} (U : I' ⥤ I) (α : U ⋙ D ≅ D')

attribute [local instance] reindexCharts_isContinuous reindexCharts_isCocontinuous

/-- Paper: Complete Lemma II.2.1.2.1, p. 159, with the restriction maps of Theorem II.3.7.1.2,
p. 202. The derived vertex square: restriction of the cohomology of the site commutes with the
projections at `U i` and `i`, for every index `i`. -/
theorem precisionProjection_reindex (i : I') :
    precisionProjection D (U.obj i) ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map ((levelsReindex U α).app i) =
      DerivedCategory.Plus.ι.map (derivedRestriction (reindexCharts U α)
        (ChartSite.EtaleChart.topology D) (ChartSite.EtaleChart.topology D')
          (Q.map (complexReindex U α))) ≫ precisionProjection D' i := by
  have h := congrArg DerivedCategory.Plus.ι.map (precisionComparison_reindex U α)
  have h' := (Functor.map_comp DerivedCategory.Plus.ι _ _).symm.trans
    (h.trans (Functor.map_comp DerivedCategory.Plus.ι _ _))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (derivedVertex_pullback U (levelsReindex U α) i).symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans (Category.assoc _ _ _))

end Family

/-! ### The unit -/

section Unit

attribute [local instance 2000] ChartSite.instHasSheafifyModule

variable {A : Type u} [CommRing A] {I : Type (u + 1)} [Category.{u} I] [EssentiallySmall.{u} I]
  (D : I ⥤ CommAlgCat.{u} A)

private theorem pcv_unit {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
    (F : B ⥤ E) [F.Additive] {X : B} {Y : E} (v : Y ⟶ F.obj X) :
    ((HomologicalComplex.single E (.up ℤ) 0).map v ≫
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app X).f 0 ≫
        F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom ≫ v := by
  rw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    HomologicalComplex.single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]
  exact congrArg (_ ≫ ·) (Category.comp_id v)

private theorem pcv_single_zero {E : Type*} [Category* E] [Abelian E] {X Y : E} (v : X ⟶ Y) :
    ((HomologicalComplex.single E (.up ℤ) 0).map v).f 0 ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom ≫ v := by
  rw [HomologicalComplex.single_map_f_self, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The unit class `A[0] → RΓ(O_fac)`, given
by the structure maps `A → Γ(W, O_W)`. -/
@[expose] def chartUnitClass : Q.obj (ChartSite.inDegreeZero (ModuleCat.of A A)) ⟶
    ChartSite.siteCohomology D :=
  sheafUnitClass (ChartSite.EtaleChart.topology D) (ChartSite.EtaleChart.structureSheaf D)
    (chartUnitFamily D) (chartUnitFamily_naturality D)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The projection at `i` carries the unit
class to the structure map `A → B_i`, so that `1 ↦ 1`. -/
theorem precisionProjection_unit (i : I) :
    DerivedCategory.Plus.ι.map (chartUnitClass D) ≫ precisionProjection D i =
      (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) 0).inv.app (ModuleCat.of A A) ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
          (ModuleCat.ofHom (Y := (ChartSite.levelModules D).obj i)
            (Algebra.linearMap A (D.obj i))) := by
  let u₁ := sheafUnitSections (ChartSite.EtaleChart.topology D)
    (ChartSite.EtaleChart.structureSheaf D) (chartUnitFamily D) (chartUnitFamily_naturality D)
  let c := sheafUnitComplex (ChartSite.EtaleChart.topology D)
    (ChartSite.EtaleChart.structureSheaf D) (chartUnitFamily D) (chartUnitFamily_naturality D)
  let a : ModuleCat.of A A ⟶ (ChartSite.levelModules D).obj i :=
    ModuleCat.ofHom (Algebra.linearMap A (D.obj i))
  have hu : u₁ ≫ limit.π (ChartSite.EtaleChart.structureSheaf D).obj
      (op (ChartSite.EtaleChart.whole D i)) ≫ ChartSite.EtaleChart.sectionsWhole D i = a := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (limit.lift_π _ _)).trans ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact RingHom.congr_fun (ChartSite.EtaleChart.scalars_whole D i) x
  have hc : c.hom ≫ sectionProjection D i =
      (HomologicalComplex.single (ModuleCat.{u} A) (.up ℤ) 0).map a := by
    apply HomologicalComplex.to_single_hom_ext
    refine (cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).hom).mp ?_
    have z : c.hom.f 0 ≫ (ChartSite.globalSections A (ChartSite.EtaleChart.topology D)).map
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0
          (ChartSite.EtaleChart.structureSheaf D)).hom =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of A A)).hom ≫ u₁ :=
      pcv_unit (ChartSite.globalSections A (ChartSite.EtaleChart.topology D)) u₁
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sectionProjection_zero D i)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) z).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hu).trans ?_)
    exact (pcv_single_zero a).symm
  have n := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) 0).inv.naturality a
  have h := precisionProjection_sections D i
  refine (congrArg (· ≫ _) (Functor.map_comp DerivedCategory.Plus.ι _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((Functor.map_comp DerivedCategory.Q c.hom (sectionProjection D i)).symm.trans
      (congrArg DerivedCategory.Q.map hc))).trans n)

end Unit

end Masullo.ADIV.PrimewiseComparisonUncompleted
