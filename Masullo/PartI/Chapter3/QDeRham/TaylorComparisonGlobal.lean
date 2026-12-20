module

public import Masullo.PartI.Chapter3.Relative.RelativeSheafBridge
public import Masullo.PartI.Chapter3.QDeRham.CompletedCrisPullback
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparisonSite
public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact
import Masullo.PartI.Chapter3.QDeRham.TaylorComparisonGlobal_Imports

/-!
# The Taylor comparison on smooth schemes

Complete, Theorem I.3.2.1.4, pp. 84–85. We work with the underlying complexes
over ℋ. The multiplicative assertion is a separate clause.

* The affine comparison uses the two joint sites and their actual restriction maps.
* The strict presheaf is the Taylor completion of the affine rule. In each degree it
  is built from evaluation functors by products, which preserve injective sheaves
  and commute with taking sections.
* We use `PairedSite.HabiroModel.sections` for the étale value of (I.2.3.1.3)
  and `(models M Y).zar.sections` for its Zariski value. Both are formed before
  Taylor completion. Restricting the completed étale model to affine opens gives
  the Zariski model of qΩ.
-/

public section
noncomputable section

namespace Masullo.Complete.CrystallineSite.TaylorGlobal

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.Foundations Masullo.Complete.Crystals Masullo.ADII.Hab.TaylorNatural
  Masullo.ADII.Site.ChartLabels Masullo.Complete.Globalisation Masullo.ADII.Scholze TaylorSite

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "resD" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)
local notation "Qp" => DerivedCategory.Plus.Q
local notation "ιD" => DerivedCategory.Plus.ι

section Derived

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  {Γ : C ⥤ E} {P : C ⥤ D} {Γ' : D ⥤ E} [Γ.Additive] [P.Additive] [Γ'.Additive]
  (α : Γ ⟶ P ⋙ Γ') [P.PreservesHomology]

private theorem tcg346_naturality {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    Γ.rightDerivedFunctorPlus.map ((Qp).map f) ≫ exactComparison α L =
      exactComparison α K ≫ Γ'.rightDerivedFunctorPlus.map
        ((Qp).map (P.mapCochainComplexPlus.map f)) := by
  have := ChartSite.isIso_rightDerivedUnit_of_exact P K
  have := ChartSite.isIso_rightDerivedUnit_of_exact P L
  have h := (derivedComparison α).naturality ((Qp).map f)
  have e := P.rightDerivedFunctorPlusUnit.naturality f
  dsimp only [Functor.comp_map] at h e
  unfold exactComparison
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  rw [← cancel_epi (P.rightDerivedFunctorPlusUnit.app K), ← Category.assoc, ← e,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.hom_inv_id_assoc]

private theorem tcg346_ext (β : ∀ K : CochainComplex.Plus C,
    Γ.rightDerivedFunctorPlus.obj ((Qp).obj K) ⟶
      Γ'.rightDerivedFunctorPlus.obj ((Qp).obj (P.mapCochainComplexPlus.obj K)))
    (hn : ∀ {K L : CochainComplex.Plus C} (f : K ⟶ L),
      Γ.rightDerivedFunctorPlus.map ((Qp).map f) ≫ β L =
        β K ≫ Γ'.rightDerivedFunctorPlus.map ((Qp).map (P.mapCochainComplexPlus.map f)))
    (hu : ∀ K, Γ.rightDerivedFunctorPlusUnit.app K ≫ β K =
      (Qp).map (α.mapCochainComplexPlus.app K) ≫
        Γ'.rightDerivedFunctorPlusUnit.app (P.mapCochainComplexPlus.obj K))
    (K : CochainComplex.Plus C) : exactComparison α K = β K := by
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism C).RightResolution K))
  let I := (InjectiveObject.ι C).mapCochainComplexPlus.obj r.X₁
  let i : K ⟶ I := r.w
  have hi : QuasiIso i.hom := r.hw
  have hi' : IsIso ((Qp).map (P.mapCochainComplexPlus.map i)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso D) _
      (show QuasiIso ((P.mapHomologicalComplex _).map i.hom) by infer_instance)
  have e : exactComparison α I = β I := by
    rw [← cancel_epi (Γ.rightDerivedFunctorPlusUnit.app I), exactComparison_unit, hu]
  rw [← cancel_mono (Γ'.rightDerivedFunctorPlus.map ((Qp).map (P.mapCochainComplexPlus.map i))),
    ← tcg346_naturality, ← hn, e]

private theorem tcg346_object [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (F : C) : objectComparison α F = PairedSite.derivedValue α (𝟙 (P.obj F)) := by
  have eq := tcg346_ext α (fun K => (PairedSite.derivedRestriction α).app ((Qp).obj K) ≫
      Γ'.rightDerivedFunctorPlus.map ((PairedSite.exactDerivedFac P).hom.app K))
    (by
      intro K L f
      have h := (PairedSite.derivedRestriction α).naturality ((Qp).map f)
      have e := (PairedSite.exactDerivedFac P).hom.naturality f
      dsimp only [Functor.comp_map] at h e
      rw [← Category.assoc, h, Category.assoc, Category.assoc, ← Functor.map_comp, e,
        Functor.map_comp])
    (by
      intro K
      rw [← Category.assoc, PairedSite.derivedRestriction_unit, Category.assoc,
        Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
      erw [Γ'.rightDerivedFunctorPlus.map_id, Category.comp_id])
    (ChartSite.inDegreeZero F)
  unfold objectComparison PairedSite.derivedValue PairedSite.restrictDegreeZero
  rw [eq, Category.assoc, ← Functor.map_comp, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]

variable {B : Type*} [Category* B] [Abelian B] [EnoughInjectives B]
  {R : D ⥤ B} {Γ'' : B ⥤ E} [R.Additive] [Γ''.Additive] [R.PreservesHomology]
  [(P ⋙ R).PreservesHomology]
  (β : Γ' ⟶ R ⋙ Γ'') (γ : Γ ⟶ (P ⋙ R) ⋙ Γ'')

private theorem tcg346_comp (h : ∀ F, γ.app F = α.app F ≫ β.app (P.obj F)) (F : C) :
    objectComparison γ F = objectComparison α F ≫ objectComparison β (P.obj F) := by
  have e := tcg346_ext γ (fun K => exactComparison α K ≫
      exactComparison β (P.mapCochainComplexPlus.obj K))
    (by
      intro K L f
      rw [← Category.assoc, tcg346_naturality, Category.assoc, tcg346_naturality, Category.assoc]
      rfl)
    (by
      intro K
      have hK : γ.mapCochainComplexPlus.app K =
          α.mapCochainComplexPlus.app K ≫
            β.mapCochainComplexPlus.app (P.mapCochainComplexPlus.obj K) := by
        apply ObjectProperty.hom_ext
        exact HomologicalComplex.hom_ext _ _ fun n => h (K.obj.X n)
      rw [← Category.assoc, exactComparison_unit, Category.assoc, exactComparison_unit,
        hK, Functor.map_comp, Category.assoc]
      rfl)
    (ChartSite.inDegreeZero F)
  unfold objectComparison
  rw [e, Category.assoc, Category.assoc, ← Category.assoc (Γ'.rightDerivedFunctorPlus.map _) (exactComparison β _),
    tcg346_naturality, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg Γ''.rightDerivedFunctorPlus.map
    (congrArg (Qp).map ?_)))
  apply ObjectProperty.hom_ext
  exact HomologicalComplex.hom_ext _ _ fun n => by
    change ((HomologicalComplex.singleMapHomologicalComplex (P ⋙ R) (.up ℤ) 0).hom.app F).f n =
      R.map (((HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).hom.app F).f n) ≫
        ((HomologicalComplex.singleMapHomologicalComplex R (.up ℤ) 0).hom.app (P.obj F)).f n
    by_cases hn : n = 0
    · subst n
      simp only [HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
        Functor.comp_map, Functor.map_comp, Category.assoc]
      rw [← Category.assoc (R.map (HomologicalComplex.singleObjXSelf _ _ (P.obj F)).inv),
        ← R.map_comp _ (HomologicalComplex.singleObjXSelf _ _ (P.obj F)).hom, Iso.inv_hom_id,
        R.map_id, Category.id_comp]
      rfl
    · simp only [HomologicalComplex.singleMapHomologicalComplex_hom_app_ne _ _ hn,
        comp_zero]

end Derived

section Restriction

variable {I I' I'' : Type} [SmallCategory I] [SmallCategory I'] [SmallCategory I'']
  (E : I ⥤ CommAlgCat.{0} Habiro) (u : I' ⥤ I) (v : I'' ⥤ I')

attribute [local instance] TaylorSite.restrictSheaf_preservesHomology

private theorem tcg346_restrict :
    TaylorSite.siteRestriction E u = restrictCohomology u E
      (𝟙 (ChartSite.EtaleChart.structureSheaf (u ⋙ E))) := by
  exact tcg346_object (CrystallineSite.sectionsRestriction u E)
    (ChartSite.EtaleChart.structureSheaf E)

private theorem tcg346_trans :
    TaylorSite.siteRestriction E (v ⋙ u) =
      TaylorSite.siteRestriction E u ≫ TaylorSite.siteRestriction (u ⋙ E) v := by
  have : (TaylorSite.restrictSheaf Habiro E u ⋙
      TaylorSite.restrictSheaf Habiro (u ⋙ E) v).PreservesHomology :=
    TaylorSite.restrictSheaf_preservesHomology Habiro E (v ⋙ u)
  refine tcg346_comp (TaylorSite.sectionsRestriction Habiro E u)
    (TaylorSite.sectionsRestriction Habiro (u ⋙ E) v)
    (TaylorSite.sectionsRestriction Habiro E (v ⋙ u)) ?_ (ChartSite.EtaleChart.structureSheaf E)
  intro F
  exact (limit.pre_pre F.obj (TaylorSite.reindexCharts E u).op
    (TaylorSite.reindexCharts (u ⋙ E) v).op).symm

private theorem tcg346_trans_heq (E' : I' ⥤ CommAlgCat.{0} Habiro)
    (h : u ⋙ E = E') (E'' : I'' ⥤ CommAlgCat.{0} Habiro) (k : v ⋙ E' = E'')
    (w : I'' ⥤ I) (hw : v ⋙ u = w)
    (a : ChartSite.siteCohomology E ⟶ ChartSite.siteCohomology E')
    (b : ChartSite.siteCohomology E' ⟶ ChartSite.siteCohomology E'')
    (c : ChartSite.siteCohomology E ⟶ ChartSite.siteCohomology E'')
    (ha : HEq a (siteRestriction E u)) (hb : HEq b (siteRestriction E' v))
    (hc : HEq c (siteRestriction E w)) : a ≫ b = c := by
  subst E'' E' w
  rw [eq_of_heq ha, eq_of_heq hb, eq_of_heq hc]
  exact (tcg346_trans E u v).symm

private theorem tcg346_label_heq (R : I ⥤ SmoothZ) :
    HEq (labelRestriction u R) (siteRestriction (chartAlgebras R) (towerReindex u R)) := by
  unfold labelRestriction
  exact HEq.rfl

private theorem tcg346_label_comp (R : I ⥤ SmoothZ) :
    labelRestriction u R ≫ labelRestriction v (u ⋙ R) = labelRestriction (v ⋙ u) R := by
  have hd (J K : Type) [SmallCategory J] [SmallCategory K] (p : J ⥤ K)
      (T : K ⥤ SmoothZ) : towerReindex p T ⋙ chartAlgebras T = chartAlgebras (p ⋙ T) :=
    PairedSite.towerReindex_chartAlgebras p T
  exact tcg346_trans_heq (chartAlgebras R) (towerReindex u R)
    (towerReindex v (u ⋙ R)) _ (hd _ _ u R) _ (hd _ _ v (u ⋙ R)) (towerReindex (v ⋙ u) R)
    rfl _ _ _ (tcg346_label_heq u R) (tcg346_label_heq v (u ⋙ R)) (tcg346_label_heq (v ⋙ u) R)

private theorem tcg346_triangle (R : I ⥤ SmoothZ) (S : I' ⥤ SmoothZ) (h : u ⋙ R = S)
    (w : I'' ⥤ I) (hw : v ⋙ u = w) :
    (labelRestriction u R ≫ eqToHom (congrArg (fun T => ChartSite.siteCohomology
      (chartAlgebras T)) h)) ≫ labelRestriction v S =
        labelRestriction w R ≫ eqToHom (congrArg (fun T => ChartSite.siteCohomology
          (chartAlgebras T)) (show w ⋙ R = v ⋙ S by rw [← hw, ← h]; rfl)) := by
  subst w S
  rw [eqToHom_refl, Category.comp_id, eqToHom_refl, Category.comp_id]
  exact tcg346_label_comp u v R

end Restriction

section Affine

open CrisPullback
variable {A B : SmoothZ} (f : A ⟶ B)

local notation "F₁" => ComposableArrows.mk₁
local notation "Pair(" f ")" => InducedCategory (Comma (F₁ f) (𝟭 SmoothZ))
  (chartObject (F₁ f))

private def tcg346_obj : Pair(f) → ChartPair f
  | ⟨⟨0, _⟩, U⟩ => (sourceCharts f).obj U
  | ⟨⟨1, _⟩, U⟩ => (targetCharts f).obj U

private theorem tcg346_ring (U : Pair(f)) :
    (pairRings f).obj (tcg346_obj f U) = (rings (F₁ f)).obj U := by
  obtain ⟨i, U⟩ := U
  match i with
  | 0 => rfl
  | 1 => rfl

private theorem tcg346_square {U V : Pair(f)} (g : U ⟶ V) :
    (pairObj f (tcg346_obj f U)).hom ≫ (eqToHom (tcg346_ring f U) ≫
      (rings (F₁ f)).map g ≫ eqToHom (tcg346_ring f V).symm) =
      (pairObj f (tcg346_obj f V)).hom := by
  obtain ⟨i, U⟩ := U
  obtain ⟨j, V⟩ := V
  have w := g.hom.w.symm
  match i, j with
  | 0, 0 =>
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact w.trans (Category.id_comp _)
  | 0, 1 =>
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact w
  | 1, 0 =>
    exact False.elim (absurd (leOfHom g.hom.left) (show ¬ (1 : Fin 2) ≤ 0 by decide))
  | 1, 1 =>
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.assoc f _ _).trans (congrArg (f ≫ ·) (w.trans (Category.id_comp _)))

private def tcg346_forget : Pair(f) ⥤ ChartPair f where
  obj := tcg346_obj f
  map {U V} g := InducedCategory.homMk (Under.homMk
    (eqToHom (tcg346_ring f U) ≫ (rings (F₁ f)).map g ≫ eqToHom (tcg346_ring f V).symm)
    (tcg346_square f g))
  map_id U := by
    apply InducedCategory.hom_ext
    apply Under.UnderMorphism.ext
    change eqToHom (tcg346_ring f U) ≫ (rings (F₁ f)).map (𝟙 U) ≫
      eqToHom (tcg346_ring f U).symm = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp {U V W} g k := by
    apply InducedCategory.hom_ext
    apply Under.UnderMorphism.ext
    change eqToHom (tcg346_ring f U) ≫ (rings (F₁ f)).map (g ≫ k) ≫
      eqToHom (tcg346_ring f W).symm = (eqToHom (tcg346_ring f U) ≫
      (rings (F₁ f)).map g ≫ eqToHom (tcg346_ring f V).symm) ≫ eqToHom (tcg346_ring f V) ≫
      (rings (F₁ f)).map k ≫ eqToHom (tcg346_ring f W).symm
    rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem tcg346_rings :
    tcg346_forget f ⋙ pairRings f = rings (F₁ f) :=
  CategoryTheory.Functor.ext (tcg346_ring f) (fun _ _ _ => by rfl)

private theorem tcg346_source :
    charts (F₁ f) 0 ⋙ tcg346_forget f = sourceCharts f := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun U V g => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply InducedCategory.hom_ext
  apply Under.UnderMorphism.ext
  change 𝟙 _ ≫ (affineRings A).map g ≫ 𝟙 _ = (affineRings A).map g
  rw [Category.id_comp, Category.comp_id]

private theorem tcg346_target :
    charts (F₁ f) 1 ⋙ tcg346_forget f = targetCharts f := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun U V g => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply InducedCategory.hom_ext
  apply Under.UnderMorphism.ext
  change 𝟙 _ ≫ (affineRings B).map g ≫ 𝟙 _ = (affineRings B).map g
  rw [Category.id_comp, Category.comp_id]

private theorem tcg346_end_cast {I J : Type} [SmallCategory I] [SmallCategory J]
    (E : I ⥤ CommAlgCat.{0} Habiro) (u : J ⥤ I) (E' : J ⥤ CommAlgCat.{0} Habiro)
    (h : u ⋙ E = E') :
    HEq (siteRestriction E u)
      (show ChartSite.siteCohomology E ⟶ ChartSite.siteCohomology E' from by
        rw [← h]
        exact restrictCohomology u E (𝟙 (ChartSite.EtaleChart.structureSheaf (u ⋙ E)))) := by
  subst E'
  exact heq_of_eq (tcg346_restrict E u)

private theorem tcg346_endpoint (F : Fin 2 ⥤ SmoothZ) (i : Fin 2) :
    labelRestriction (charts F i) (rings F) = restriction F i := by
  have e := tcg346_end_cast (chartAlgebras (rings F)) (indices F i) _ (indices_diagram F i)
  have q : towerReindex (charts F i) (rings F) = indices F i := by rfl
  have a := tcg346_label_heq (charts F i) (rings F)
  have b : HEq (siteRestriction (chartAlgebras (rings F)) (towerReindex (charts F i) (rings F)))
      (siteRestriction (chartAlgebras (rings F)) (indices F i)) :=
    by rw [q]; exact HEq.rfl
  exact eq_of_heq (a.trans (b.trans e))

private theorem tcg346_cancel {C : Type*} [Category* C] {P Q X Y : C}
    {s : P ⟶ X} [IsIso s] {t : P ⟶ Y} {u : Q ⟶ X} [IsIso u] {v : Q ⟶ Y}
    {k : P ⟶ Q} (a : k ≫ u = s) (b : k ≫ v = t) :
    inv s ≫ t = inv u ≫ v := by
  rw [← cancel_epi s, IsIso.hom_inv_id_assoc, ← a, ← b, Category.assoc, IsIso.hom_inv_id_assoc]

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. The two joint sites induce exactly the
same map. Forgetting which end an arrow lies over preserves the coordinate rings,
the chosen generators and the two inclusions, hence both restrictions. -/
theorem sitePullback_eq_crisPullbackUncompleted :
    sitePullback f = crisPullbackUncompleted f := by
  have a := tcg346_triangle (tcg346_forget f) (charts (F₁ f) 0) (pairRings f) _
    (tcg346_rings f) _ (tcg346_source f)
  have b := tcg346_triangle (tcg346_forget f) (charts (F₁ f) 1) (pairRings f) _
    (tcg346_rings f) _ (tcg346_target f)
  have a' := a.trans (Category.comp_id (sourceRestriction f))
  have b' := b.trans (Category.comp_id (targetRestriction f))
  rw [tcg346_endpoint] at a' b'
  exact @tcg346_cancel _ _ _ _ _ _ _ (sourceRestriction_isIso f) _ _
    (restriction_zero_isIso (F₁ f)) _ _ a' b'

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Restriction of scalars from Ŝ to ℋ
carries the uniquely specified pullback to the pullback on the completed site. -/
theorem completedPullback_restrict :
    (resD).map (completedPullback f) ≫ (ιD).map (completedCohomologyRestrict (affineScheme B)) =
      (ιD).map (completedCohomologyRestrict (affineScheme A)) ≫ crisPullback f := by
  have := completedCohomologyRestrict_isIso (affineScheme A)
  have hu := (completedSiteCohomology_isCompletion (affineScheme A)).2
  let R := derivedReduction (algebraMap (Polynomial ℤ) Habiro h)
  have hr : IsIso (R.map (completionTaylorMap (affineScheme A))) := by
    let r := (ιD).map (completedCohomologyRestrict (affineScheme A))
    have hi : IsIso (R.map r) := R.map_isIso ((ιD).map
      (completedCohomologyRestrict (affineScheme A)))
    have he := (R.map_comp (completionTaylorMap (affineScheme A)) r).symm.trans
      (congrArg R.map (completionTaylorMap_restrict (affineScheme A)))
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hi ((congrArg IsIso he).mpr hu)
  apply (bijective_precomp_of_taylor_reduction hr
    (completedSiteCohomology_isCompletion (affineScheme B)).1).injective
  dsimp only
  erw [← Category.assoc, completionTaylorMap_completedPullback, Category.assoc,
    completionTaylorMap_restrict, ← Category.assoc, completionTaylorMap_restrict,
    completionMap_crisPullback, sitePullback_eq_crisPullbackUncompleted]
  rfl

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. For **every** pair of witnesses
of `completedSiteCohomology_affine`, changing the uncompleted identification
changes the completed one by precisely the completion of that change. -/
theorem affineComparison_change (A : SmoothZ)
    (ε : (ιD).obj (cohomology (affineScheme A)) ≅ habiroCohomology.obj A)
    (φ : (ιD).obj (completedSiteCohomology (affineScheme A)) ≅ qOmega.obj A)
    (hφ : (ιD).map (completionMap (affineScheme A)) ≫ φ.hom =
      ε.hom ≫ taylorCompletionUnit.app (habiroCohomology.obj A)) :
    φ = completedCrisAffineIso A ≪≫ taylorCompletionFunctor.mapIso
      ((exists_crisPullback_comparison.choose A).symm ≪≫ ε) := by
  apply (completedSiteCohomology_iso (affineScheme A) _ ε).unique hφ
  let e := (exists_crisPullback_comparison.choose A).symm ≪≫ ε
  change _ ≫ (completedCrisAffineIso A).hom ≫ taylorCompletionFunctor.map e.hom = _
  have hn := taylorCompletionUnit.naturality e.hom
  dsimp only [Functor.id_map] at hn
  erw [← Category.assoc, completedCrisAffineIso_completion, Category.assoc, ← hn]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Iso.hom_inv_id_assoc _ _))

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Over ℋ, the chart-normalized
Ŝ-linear family of `qOmega_completedCohomology_natural` and
`completedCrisAffineIso` differ by a unique **natural** automorphism of qΩ.
This records the normalization, since the statement of
`completedSiteCohomology_affine` leaves the uncompleted identification free. -/
theorem comparison_normalization (N : NaturalComparison) :
    let Φ := (existsUnique_completedCohomology_iso_qOmegaSh N).exists.choose
    ∃! e : qOmega ≅ qOmega, ∀ A : SmoothZ,
      (ιD).map (completedCohomologyRestrict (affineScheme A)) ≫
        (completedCrisAffineIso A).hom ≫ e.hom.app A =
      (resD).map (Φ.hom.app A) ≫ qOmegaSh_restrict_iso.hom.app A := by
  intro Φ
  let a (A : SmoothZ) : (completedCohomologyFunctor ⋙ resD).obj A ≅ qOmega.obj A :=
    have := completedCohomologyRestrict_isIso (affineScheme A)
    (ιD).mapIso (asIso (completedCohomologyRestrict (affineScheme A))) ≪≫
      completedCrisAffineIso A
  have ha {A B : SmoothZ} (g : A ⟶ B) :
      (completedCohomologyFunctor ⋙ resD).map g ≫ (a B).hom = (a A).hom ≫ qOmega.map g := by
    change (resD).map (completedPullback g) ≫
        (ιD).map (completedCohomologyRestrict (affineScheme B)) ≫ (completedCrisAffineIso B).hom =
      ((ιD).map (completedCohomologyRestrict (affineScheme A)) ≫
        (completedCrisAffineIso A).hom) ≫ qOmega.map g
    erw [← Category.assoc, completedPullback_restrict, Category.assoc,
      completedCrisAffineIso_natural]
    exact (Category.assoc _ _ _).symm
  let α : completedCohomologyFunctor ⋙ resD ≅ qOmega := NatIso.ofComponents a ha
  let β : completedCohomologyFunctor ⋙ resD ≅ qOmega :=
    Functor.isoWhiskerRight Φ (resD) ≪≫ qOmegaSh_restrict_iso
  have pin (e : qOmega ≅ qOmega) :
      (∀ A : SmoothZ, (ιD).map (completedCohomologyRestrict (affineScheme A)) ≫
        (completedCrisAffineIso A).hom ≫ e.hom.app A =
        (resD).map (Φ.hom.app A) ≫ qOmegaSh_restrict_iso.hom.app A) ↔
      α.hom ≫ e.hom = β.hom := by
    constructor
    · intro h
      exact NatTrans.ext (funext fun A => (Category.assoc _ _ _).trans (h A))
    · intro h A
      exact (Category.assoc _ _ _).symm.trans (congrArg (fun t => t.app A) h)
  refine ⟨α.symm ≪≫ β, (pin _).mpr (α.hom_inv_id_assoc β.hom), ?_⟩
  intro e he
  exact Iso.ext ((α.eq_inv_comp).mpr ((pin e).mp he))

private theorem tcg346_whole (A : SmoothZ) :
    ∃ ℓ : Label (affineRings A), IsIso ((chartStructure A).app ℓ.chart) := by
  obtain ⟨L, hL⟩ := exists_label_isIso (X := affineScheme A) (ChartSite.AffineEtale.whole A.obj)
    (inferInstance : IsIso (𝟙 (Spec A.obj)))
  let g : Spec (labelChart L).left.unop ⟶ Spec A.obj := (labelChart L).hom
  have : IsIso g := hL
  let s := Spec.preimage (inv g)
  refine ⟨L, ⟨ObjectProperty.homMk s, ?_, ?_⟩⟩
  · apply ObjectProperty.hom_ext
    change Spec.preimage g ≫ Spec.preimage (inv g) = 𝟙 _
    rw [← Spec.preimage_comp, IsIso.inv_hom_id, Spec.preimage_id]
  · apply ObjectProperty.hom_ext
    change Spec.preimage (inv g) ≫ Spec.preimage g = 𝟙 _
    rw [← Spec.preimage_comp, IsIso.hom_inv_id, Spec.preimage_id]

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Over ℋ there is exactly
one family of comparisons with the prescribed values on every étale chart
and every generating set. It intertwines the printed pullbacks for all
homomorphisms of smooth ℤ-algebras. -/
theorem existsUnique_affineComparison (N : NaturalComparison) :
    ∃! ψ : ∀ A : SmoothZ, (ιD).obj (completedSiteCohomology (affineScheme A)) ≅ qOmega.obj A,
      (∀ (A : SmoothZ) (ℓ : Label (affineRings A)),
        (ιD).map (completionMap (affineScheme A)) ≫ (ψ A).hom ≫
            qOmega.map ((chartStructure A).app ℓ.chart) =
          N.chartValue A ℓ ≫ qOmegaShRestrictUnit.app ((affineRings A).obj ℓ.chart) ≫
            qOmegaSh_restrict_iso.hom.app ((affineRings A).obj ℓ.chart)) ∧
      ∀ {A B : SmoothZ} (g : A ⟶ B), crisPullback g ≫ (ψ B).hom = (ψ A).hom ≫ qOmega.map g := by
  let Φ := (existsUnique_completedCohomology_iso_qOmegaSh N).exists.choose
  obtain ⟨e, he, _⟩ := comparison_normalization N
  let ψ (A : SmoothZ) := completedCrisAffineIso A ≪≫ e.app A
  have hψ (A : SmoothZ) (ℓ : Label (affineRings A)) :
      (ιD).map (completionMap (affineScheme A)) ≫ (ψ A).hom ≫
          qOmega.map ((chartStructure A).app ℓ.chart) =
        N.chartValue A ℓ ≫ qOmegaShRestrictUnit.app ((affineRings A).obj ℓ.chart) ≫
          qOmegaSh_restrict_iso.hom.app ((affineRings A).obj ℓ.chart) := by
    let g := (chartStructure A).app ℓ.chart
    have hΦ := (existsUnique_completedCohomology_iso_qOmegaSh N).exists.choose_spec A ℓ
    have hn : (resD).map (qOmegaSh.map g) ≫ qOmegaSh_restrict_iso.hom.app _ =
        qOmegaSh_restrict_iso.hom.app A ≫ qOmega.map g := qOmegaSh_restrict_iso.hom.naturality g
    have he' : (ιD).map (completedCohomologyRestrict (affineScheme A)) ≫ (ψ A).hom =
        (resD).map (Φ.hom.app A) ≫ qOmegaSh_restrict_iso.hom.app A := he A
    erw [← completionTaylorMap_restrict, Category.assoc, ← Category.assoc _ (ψ A).hom, he',
      Category.assoc ((resD).map (Φ.hom.app A)), ← hn,
      ← Category.assoc ((resD).map (Φ.hom.app A)), ← (resD).map_comp,
      ← Category.assoc (completionTaylorMap (affineScheme A)), hΦ,
      Category.assoc (N.chartValue A ℓ)]
    rfl
  refine ⟨ψ, ⟨hψ, ?_⟩, ?_⟩
  · intro A B g
    change _ ≫ (completedCrisAffineIso B).hom ≫ e.hom.app B =
      ((completedCrisAffineIso A).hom ≫ e.hom.app A) ≫ _
    erw [← Category.assoc, completedCrisAffineIso_natural, Category.assoc, e.hom.naturality,
      Category.assoc]
  · rintro α ⟨ha, _⟩
    funext A
    apply Iso.ext
    obtain ⟨ℓ, hi⟩ := tcg346_whole A
    have hc := taylorCompletion_complete (isTaylorCompletion_obj (habiroCohomology.obj A))
      (algebraMap (Polynomial ℤ) Habiro h) (Ideal.mem_span_singleton_self _)
    apply (bijective_precomp_of_taylor_reduction
      (completedSiteCohomology_isCompletion (affineScheme A)).2 hc).injective
    apply (cancel_mono (qOmega.map ((chartStructure A).app ℓ.chart))).mp
    exact (Category.assoc _ _ _).trans (((ha A ℓ).trans (hψ A ℓ).symm).trans
      (Category.assoc _ _ _).symm)

end Affine

local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "Q" => DerivedCategory.Q
local notation "Tay" => (taylorCompletionComplex : Cx ⥤ Cx)

section Strict

/-- The strict Taylor comparison commutes with arbitrary cochain maps. -/
theorem taylorCompletionComplexIso_natural {K L : Cx} (f : K ⟶ L) :
    taylorCompletionFunctor.map ((Q).map f) ≫ (taylorCompletionComplexIso L).hom =
      (taylorCompletionComplexIso K).hom ≫ (Q).map ((Tay).map f) := by
  apply (taylorCompletionUnit_bijective ((Q).obj K) (taylorCompletionComplex_complete L)).injective
  have hn := taylorCompletionUnit.naturality ((Q).map f)
  change (Q).map f ≫ taylorCompletionUnit.app _ = taylorCompletionUnit.app _ ≫ _ at hn
  dsimp only
  rw [← Category.assoc, ← hn, Category.assoc, taylorCompletionComplexIso_unit,
    ← Category.assoc, taylorCompletionComplexIso_unit, ← (Q).map_comp, ← (Q).map_comp]
  exact congrArg (Q).map (taylorCompletionComplexUnit.naturality f)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. A presheaf of complexes on the
affine étale basis of any smooth scheme. All maps act on the two successive
Milnor complexes of the common nerve, before localization. -/
@[expose] def qOmegaEt (Y : SmSch) : Y.obj.AffineEtaleᵒᵖ ⥤ Cx := chartRule Y ⋙ Tay

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. The restriction of the same
presheaf to the basis of affine opens. -/
@[expose] def qOmegaZar (Y : SmSch) : (AffOpens Y)ᵒᵖ ⥤ Cx :=
  (openChart Y).op ⋙ qOmegaEt Y

/-- Paper: Complete Definition I.3.2.1.2, p. 84. On every affine étale chart
the strict presheaf represents the intrinsic complex, naturally in the chart.
Whiskering this isomorphism with the inclusion of opens gives the Zariski formula. -/
@[expose] def qOmegaEtIso (Y : SmSch) :
    Descent.chartRings Y ⋙ qOmega ≅ qOmegaEt Y ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerLeft (Descent.chartRings Y)
    (Functor.isoWhiskerRight Masullo.Complete.UncompletedCrystalline.strictIso
      taylorCompletionFunctor) ≪≫
  NatIso.ofComponents (fun U => taylorCompletionComplexIso ((chartRule Y).obj U))
    (fun g => taylorCompletionComplexIso_natural ((chartRule Y).map g))

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. On every affine étale chart,
completion of the unit of étale hypersheafification is a quasi-isomorphism. -/
theorem qOmegaEt_unit (Y : SmSch)
    (M : HyperModel (Scheme.AffineEtale.topology Y.obj) (chartRule Y))
    (U : Y.obj.AffineEtaleᵒᵖ) :
    QuasiIso ((Functor.whiskerRight M.unit Tay).app U) :=
  taylorCompletionComplex_map_quasiIso _ (affine_unit_reduction_h M U)

end Strict

section Milnor
open CochainComplex CountableMilnorTower
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "ev" => HomologicalComplex.eval ModH (ComplexShape.up ℤ)

private theorem tcg346_binary (Z U V : Cx ⥤ ModH)
    (e : ∀ K, Z.obj K ≅ U.obj K ⊞ V.obj K)
    (he : ∀ {K L} (f : K ⟶ L), Z.map f ≫ (e L).hom =
      (e K).hom ≫ biprod.map (U.map f) (V.map f)) :
    Nonempty (Z ≅ U ⊞ V) := by
  let a : Z ⟶ U := ⟨fun K => (e K).hom ≫ biprod.fst, fun _ _ f => by
    rw [← Category.assoc, he, Category.assoc, biprod.map_fst, Category.assoc]⟩
  let b : Z ⟶ V := ⟨fun K => (e K).hom ≫ biprod.snd, fun _ _ f => by
    rw [← Category.assoc, he, Category.assoc, biprod.map_snd, Category.assoc]⟩
  let t := biprod.lift a b
  have ht : IsIso t := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro K
    let d := ((evaluation Cx ModH).obj K).mapBiprod U V
    have h : t.app K ≫ d.hom = (e K).hom := by
      apply biprod.hom_ext
      · dsimp only [d]
        rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst]
        exact congrArg (fun m => m.app K) (biprod.lift_fst a b)
      · dsimp only [d]
        rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd]
        exact congrArg (fun m => m.app K) (biprod.lift_snd a b)
    rw [← isIso_comp_right_iff _ d.hom, h]
    infer_instance
  exact ⟨asIso t⟩

private theorem tcg346_prod (n : ℤ) :
    Nonempty (taylorConeTower ⋙ towerProduct ⋙ ev n ≅
      ∏ᶜ fun r : ℕ => taylorConeStage r ⋙ ev n) := by
  let T : ℕ → Cx ⥤ ModH := fun r => taylorConeStage r ⋙ ev n
  let Z : Cx ⥤ ModH := taylorConeTower ⋙ towerProduct ⋙ ev n
  let p (r : ℕ) : Z ⟶ T r :=
    { app K := (ev n).map (Pi.π (fun j : ℕ => (taylorConeTower.obj K).obj ⟨j⟩) r)
      naturality := fun K L f => by
        exact ((ev n).map_comp _ _).symm.trans ((congrArg (ev n).map
          (Pi.map_π (fun j : ℕ => (taylorConeTower.map f).app ⟨j⟩) r)).trans
          ((ev n).map_comp _ _)) }
  have ht : IsIso (Pi.lift p) := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro K
    let d := piObjIso T K
    let e := PreservesProduct.iso (ev n) (fun j : ℕ => (taylorConeTower.obj K).obj ⟨j⟩)
    have h : (Pi.lift p).app K ≫ d.hom = e.hom := by
      apply Pi.hom_ext
      intro r
      rw [Category.assoc, piObjIso_hom_comp_π]
      exact (congrArg (fun m => m.app K) (Pi.lift_comp_π p r)).trans
        (piComparison_comp_π (ev n) (fun j : ℕ => (taylorConeTower.obj K).obj ⟨j⟩) r).symm
    rw [← isIso_comp_right_iff _ d.hom, h]
    exact e.isIso_hom
  exact ⟨asIso (Pi.lift p)⟩

private theorem tcg346_stage (r : ℕ) (n : ℤ) :
    Nonempty (taylorConeStage r ⋙ ev n ≅ ev (n + 1) ⊞ ev n) := by
  let a (K : Cx) := (algebraMap (Polynomial ℤ) Habiro (h ^ r)) • 𝟙 K
  refine tcg346_binary _ _ _ (fun K =>
    HomologicalComplex.homotopyCofiber.XIsoBiprod (a K) n (n + 1) rfl) ?_
  intro K L f
  have h : a K ≫ f = f ≫ a L := by
    simp only [a, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  apply biprod.hom_ext
  · rw [Category.assoc, Category.assoc, biprod.map_fst, ← Category.assoc _ biprod.fst]
    exact mappingCone.map_f_fst_v _ _ _ _ h n
  · rw [Category.assoc, Category.assoc, biprod.map_snd, ← Category.assoc _ biprod.snd]
    have hs (K : Cx) (j : ℤ) (hj : n + 1 = j) :
        (mappingCone.snd (a K)).v n n (add_zero n) =
          (HomologicalComplex.homotopyCofiber.XIsoBiprod (a K) n j hj).hom ≫ biprod.snd := by
      obtain rfl := (ComplexShape.up ℤ).next_eq' (i := n) (j := j) hj
      unfold mappingCone.snd
      erw [HomComplex.Cochain.ofHoms_v]
      exact dite_eq_left (show (ComplexShape.up ℤ).Rel n ((ComplexShape.up ℤ).next n) from hj)
    have eq := mappingCone.map_f_snd_v _ _ _ _ h n
    erw [hs L _ rfl, hs K _ rfl] at eq
    exact eq

private theorem tcg346_products (P : (Cx ⥤ ModH) → Prop)
    (hi : ∀ {F G : Cx ⥤ ModH}, (F ≅ G) → P G → P F) (he : ∀ i, P (ev i))
    (hb : ∀ F G, P F → P G → P (F ⊞ G))
    (hp : ∀ F : ℕ → Cx ⥤ ModH, (∀ n, P (F n)) → P (∏ᶜ F)) (i : ℤ) :
    P (Tay ⋙ ev i) := by
  have h (n : ℤ) : P (taylorConeTower ⋙ towerProduct ⋙ ev n) := by
    obtain ⟨e⟩ := tcg346_prod n
    refine hi e (hp _ fun r => ?_)
    obtain ⟨d⟩ := tcg346_stage r n
    exact hi d (hb _ _ (he _) (he _))
  rw [taylorCompletionComplex_def]
  obtain ⟨e⟩ := tcg346_binary ((taylorConeTower ⋙ countableMilnorFunctor) ⋙ ev i)
    (taylorConeTower ⋙ towerProduct ⋙ ev i) (taylorConeTower ⋙ towerProduct ⋙ ev (i + -1))
    (fun K => milnorDegreeIso (taylorConeTower.obj K) i)
    (fun f => milnorDegreeIso_naturality (taylorConeTower.map f) i)
  exact hi e (hb _ _ (h _) (h _))

private theorem tcg346_lim {I : Type*} [Category.{0} I] (G : I ⥤ Cx)
    {J : Type} [SmallCategory J] (K : J ⥤ Cx ⥤ ModH)
    (hk : ∀ j, PreservesLimit G (K.obj j)) : PreservesLimit G (limit K) := by
  have := preservesLimit_of_evaluation K.flip G hk
  exact preservesLimit_of_natIso G (limitFlipIsoCompLim K.flip).symm

/-- Forming the strict Milnor complex commutes with limits over essentially
small diagrams, by the product description in each degree. -/
theorem completion_post {I : Type*} [Category.{0} I] [EssentiallySmall.{0} I]
    [HasLimitsOfShape I Cx] (G : I ⥤ Cx) : IsIso (limit.post G Tay) := by
  have : HasLimitsOfShape I ModH := hasLimitsOfShape_of_essentiallySmall.{0} _ _
  have hp (n : ℤ) : PreservesLimit G (Tay ⋙ ev n) := by
    refine tcg346_products (fun F => PreservesLimit G F) ?_ (fun _ => inferInstance) ?_ ?_ n
    · exact fun e h => preservesLimit_of_natIso G e.symm
    · intro A B ha hb
      have : PreservesLimit G (A ⨯ B) := by
        apply tcg346_lim G (pair A B)
        rintro ⟨j⟩
        cases j
        · exact ha
        · exact hb
      exact preservesLimit_of_natIso G (biprod.isoProd A B).symm
    · exact fun A ha => tcg346_lim G (Discrete.functor A) (fun j => ha j.as)
  have h (i : ℤ) : IsIso ((limit.post G Tay).f i) := by
    have he : IsIso (limit.post G (Tay ⋙ ev i)) := inferInstance
    rw [← limit.post_post] at he
    exact IsIso.of_isIso_comp_right ((ev i).map (limit.post G Tay)) (limit.post (G ⋙ Tay) (ev i))
  exact HomologicalComplex.Hom.isIso_of_components _

end Milnor

section Models
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "ev" => HomologicalComplex.eval ModH (ComplexShape.up ℤ)
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

variable {C : Type*} [Category.{0} C] [EssentiallySmall.{0} C]
  {J : GrothendieckTopology C} {F : Cᵒᵖ ⥤ Cx}

/-- In each degree the strict completed resolution is a product of terms of the
resolution. Products of injective sheaves are injective. -/
theorem completedTerms (M : HyperModel J F) (i : ℤ) :
    ∃ hs : Presheaf.IsSheaf J (termPresheaf (M.val ⋙ Tay) i),
      Injective (⟨_, hs⟩ : Sheaf J (ModuleCat.{0} Habiro)) := by
  let P (G : Cx ⥤ ModH) := ∃ A : Sheaf J ModH, Injective A ∧ Nonempty (A.obj ≅ M.val ⋙ G)
  let W := (Functor.whiskeringLeft _ _ ModH).obj M.val
  let S := sheafToPresheaf J ModH
  have h : P (Tay ⋙ ev i) := by
    refine tcg346_products P ?_ ?_ ?_ ?_ i
    · rintro A B e ⟨X, hX, ⟨d⟩⟩
      exact ⟨X, hX, ⟨d ≪≫ W.mapIso e.symm⟩⟩
    · exact fun n => ⟨⟨_, M.isSheaf n⟩, M.injective n, ⟨Iso.refl _⟩⟩
    · rintro A B ⟨X, hX, ⟨d⟩⟩ ⟨Y, hY, ⟨e⟩⟩
      exact ⟨X ⊞ Y, inferInstance, ⟨S.mapBiprod X Y ≪≫ biprod.mapIso d e ≪≫
        (W.mapBiprod A B).symm⟩⟩
    · intro A hA
      choose X hX e using hA
      let d (j : ℕ) : S.obj (X j) ≅ W.obj (A j) := Classical.choice (e j)
      exact ⟨∏ᶜ X, inferInstance, ⟨PreservesProduct.iso S X ≪≫
        Pi.mapIso d ≪≫ (PreservesProduct.iso W A).symm⟩⟩
  obtain ⟨X, hX, ⟨e⟩⟩ := h
  refine ⟨(Presheaf.isSheaf_of_iso_iff e).mp X.property, ?_⟩
  exact Injective.of_iso (ObjectProperty.isoMk _ e) hX

/-- A chartwise quasi-isomorphism from the strict Taylor presheaf to the
completion of an injective resolution gives its hypersheafification. -/
@[expose] def completedModel (M : HyperModel J F)
    (hu : ∀ U, QuasiIso ((Tay).map (M.unit.app U))) : HyperModel J (F ⋙ Tay) where
  val := M.val ⋙ Tay
  isSheaf n := (completedTerms M n).choose
  injective n := (completedTerms M n).choose_spec
  bounded := by
    obtain ⟨m, hm⟩ := M.bounded
    refine ⟨m - 1, fun n hn U => ?_⟩
    have : (M.val.obj U).IsStrictlyGE m :=
      (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi => hm i hi U
    exact (CochainComplex.isStrictlyGE_iff _ _).mp
      (taylorCompletionComplex_isStrictlyGE (M.val.obj U) m) n hn
  unit := Functor.whiskerRight M.unit Tay
  isLocal := by
    intro n
    have : IsIso (Functor.whiskerRight (Functor.whiskerRight M.unit Tay)
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} Habiro) (ComplexShape.up ℤ) n)) :=
      (NatTrans.isIso_iff_isIso_app _).2 fun U =>
        (quasiIsoAt_iff_isIso_homologyMap _ n).1 ((hu U).quasiIsoAt n)
    exact ObjectProperty.isLocal_of_isIso _ _

variable [HasLimitsOfShape Cᵒᵖ Cx]

/-- The comparison first identifies the derived completion of sections with
the strict Milnor complex and then takes its canonical map into the limit. -/
@[expose] def completionToSections (M : HyperModel J F) :
    taylorCompletionFunctor.obj M.sections ⟶ globalSections (M.val ⋙ Tay) :=
  (taylorCompletionComplexIso (limit M.val)).hom ≫ (Q).map (limit.post M.val Tay)

/-- The canonical comparison with sections of the strict Taylor complex is invertible. -/
theorem completionToSections_isIso (M : HyperModel J F) : IsIso (completionToSections M) := by
  have := completion_post M.val
  exact IsIso.comp_isIso' (inferInstanceAs (IsIso (taylorCompletionComplexIso (limit M.val)).hom))
    ((Q).map_isIso (limit.post M.val Tay))

end Models

section Etale

variable (N : PairedSite.NaturalComparison) (M : PairedSite.HabiroModel) (Y : SmSch)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The associated complex on the
small étale site, with the chartwise quasi-isomorphism supplied by reduction
modulo h and completion. -/
@[expose] def etaleOmega : HyperModel (Scheme.AffineEtale.topology Y.obj) (qOmegaEt Y) :=
  completedModel (M.model Y) (qOmegaEt_unit Y (M.model Y))

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. The second arrow of
(I.3.2.1.5), oriented from the derived limit of the reductions by all `h^s`
to the sections of the associated étale complex. -/
@[expose] def etaleCompletion :
    taylorCompletionFunctor.obj (M.sections Y) ⟶ (etaleOmega M Y).sections :=
  completionToSections (M.model Y)

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. The first comparison in
(I.3.2.1.5), via completion of the site-to-étale map over ℋ. -/
@[expose] def siteToOmega :
    (ιD).obj (completedSiteCohomology Y) ⟶ (etaleOmega M Y).sections :=
  (PairedSite.completedComparison N M Y).hom ≫ etaleCompletion M Y

/-- Paper: Complete Theorem I.3.2.1.4, p. 85, clause c2. The map from the
completed structure sheaf on the q-crystalline site to étale hypercohomology
of the intrinsic complex is an isomorphism. -/
theorem siteToOmega_isIso : IsIso (siteToOmega N M Y) := by
  exact IsIso.comp_isIso' (inferInstanceAs (IsIso (PairedSite.completedComparison N M Y).hom))
    (completionToSections_isIso (M.model Y))

/-- Paper: Complete Theorem I.3.2.1.4, p. 85, clause c3. The canonical map
from the derived inverse limit of the reductions of uncompleted étale
hypercohomology to étale hypercohomology of qΩ is an isomorphism. -/
theorem etaleCompletion_isIso : IsIso (etaleCompletion M Y) :=
  completionToSections_isIso (M.model Y)

end Etale

section Naturality

variable (N : PairedSite.NaturalComparison) (M : PairedSite.HabiroModel) {X Y : SmSch}
  (f : X ⟶ Y)

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. Pull back a family of completed
sections by the strict maps on pairs of charts. The canonical comparison
with completion of the limit is inverted only at the source. -/
@[expose] def omegaPullback :
    (etaleOmega M Y).sections ⟶ (etaleOmega M X).sections :=
  (Q).map (@inv _ _ _ _ (limit.post (M.model Y).val Tay) (completion_post (M.model Y).val) ≫
    (Tay).map (M.pullbackComplex f) ≫ limit.post (M.model X).val Tay)

/-- On any pair of charts over the morphism, pullback is the completed
substitution on that pair. -/
theorem omegaPullback_chart (p : PairedSite.ChartPairs f) :
    omegaPullback M f ≫ (Q).map (limit.π (etaleOmega M X).val ((PairedSite.pairSource f).obj p)) =
      (Q).map (limit.π (etaleOmega M Y).val ((PairedSite.pairTarget f).obj p)) ≫
        (Q).map ((Tay).map ((M.pull f).app p)) := by
  have : IsIso (limit.post (M.model Y).val Tay) := completion_post (M.model Y).val
  unfold omegaPullback
  erw [← (Q).map_comp, ← (Q).map_comp]
  apply congrArg (Q).map
  apply (cancel_epi (limit.post (M.model Y).val Tay)).mp
  erw [← Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc, limit.post_π,
    ← Category.assoc, limit.post_π, ← Functor.map_comp, ← Functor.map_comp,
    PairedSite.HabiroModel.pullbackComplex_π]

/-- The chart map in the pullback formula is the extension of the
strict substitution on the completed affine rule under the two units. -/
theorem omegaPullback_unit (p : PairedSite.ChartPairs f) :
    (etaleOmega M Y).unit.app ((PairedSite.pairTarget f).obj p) ≫
        (Tay).map ((M.pull f).app p) =
      (Tay).map (habiroCohomologyComplex.map ((PairedSite.pairRingMap f).app p)) ≫
        (etaleOmega M X).unit.app ((PairedSite.pairSource f).obj p) := by
  have e := congrArg (Tay).map (PairedSite.HabiroModel.unit_pull_app f M p)
  erw [(Tay).map_comp, (Tay).map_comp] at e
  exact e

/-- Paper: Complete Theorem I.3.2.1.4, p. 85, clause c4. Both named
comparisons commute with pullback along every morphism of smooth schemes. -/
theorem comparison_natural :
    (ιD).map (PairedSite.completedPullback f) ≫ siteToOmega N M X =
      siteToOmega N M Y ≫ omegaPullback M f ∧
    taylorCompletionFunctor.map (M.pullback f) ≫ etaleCompletion M X =
      etaleCompletion M Y ≫ omegaPullback M f := by
  have eq : taylorCompletionFunctor.map (M.pullback f) ≫ etaleCompletion M X =
      etaleCompletion M Y ≫ omegaPullback M f := by
    have : IsIso (limit.post (M.model Y).val Tay) := completion_post (M.model Y).val
    unfold etaleCompletion completionToSections omegaPullback PairedSite.HabiroModel.pullback
    erw [← Category.assoc, taylorCompletionComplexIso_natural, Category.assoc,
      Category.assoc, ← (Q).map_comp, ← (Q).map_comp, IsIso.hom_inv_id_assoc]
    rfl
  refine ⟨?_, eq⟩
  unfold siteToOmega
  erw [← Category.assoc, PairedSite.completedPullback_eq_completion, Category.assoc, eq]
  exact (Category.assoc _ _ _).symm

/-- Pullback on the hypercohomology of qΩ respects identities. -/
theorem omegaPullback_id (X : SmSch) : omegaPullback M (𝟙 X) = 𝟙 _ := by
  obtain ⟨N⟩ := PairedSite.nonempty_naturalComparison
  have := etaleCompletion_isIso M X
  apply (cancel_epi (etaleCompletion M X)).mp
  rw [← (comparison_natural N M (𝟙 X)).2, M.pullback_id, taylorCompletionFunctor.map_id,
    Category.id_comp, Category.comp_id]

/-- Pullback on the hypercohomology of qΩ respects composition. -/
theorem omegaPullback_comp {Z : SmSch} (g : Y ⟶ Z) :
    omegaPullback M (f ≫ g) = omegaPullback M g ≫ omegaPullback M f := by
  obtain ⟨N⟩ := PairedSite.nonempty_naturalComparison
  have := etaleCompletion_isIso M Z
  apply (cancel_epi (etaleCompletion M Z)).mp
  rw [← (comparison_natural N M (f ≫ g)).2, M.pullback_comp, taylorCompletionFunctor.map_comp,
    Category.assoc,
    (comparison_natural N M f).2, ← Category.assoc, (comparison_natural N M g).2, Category.assoc]

end Naturality

section ChangeOfTopology

open RelativeSheafBridge
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "flipC" => presheafComplex (ComplexShape.up ℤ)

/-- The direct image to affine opens preserves injectives. Pass through the
two dense bases to use the flat functor of opens into the small étale site. -/
theorem injective_restrict_affineOpens (Y : SmSch)
    (E : Sheaf (Scheme.AffineEtale.topology Y.obj) ModH) (hE : Injective E) :
    ∃ h : Presheaf.IsSheaf (zariski Y) ((openChart Y).op ⋙ E.obj),
      Injective (⟨_, h⟩ : Sheaf (zariski Y) ModH) := by
  let i : AffOpens Y ⥤ Y.obj.Opens :=
    { obj U := U.1
      map f := homOfLE (leOfHom f) }
  have ff : i.FullyFaithful := { preimage f := homOfLE (leOfHom f) }
  let := ff.full
  let := ff.faithful
  let : i.IsCoverDense (Opens.grothendieckTopology Y.obj) :=
    { is_cover := fun U x hx => by
        obtain ⟨V, hV, hxV, hVU⟩ := affine_isOpenBasis Y x U hx
        exact ⟨V, homOfLE hVU, ⟨⟨V, hV⟩, 𝟙 _, homOfLE hVU, Category.id_comp _⟩, hxV⟩ }
  have he : zariski Y = i.inducedTopology (Opens.grothendieckTopology Y.obj) := by
    ext U sieve
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
    constructor
    · intro h x hx
      obtain ⟨V, f, hf, hxV⟩ := h x hx
      exact ⟨V.1, i.map f, Sieve.image_mem_functorPushforward _ sieve hf, hxV⟩
    · intro h x hx
      obtain ⟨V, f, ⟨W, g, k, hk, rfl⟩, hxV⟩ := h x hx
      exact ⟨W, g, hk, (leOfHom k) hxV⟩
  let c : openChart Y ⋙ Scheme.AffineEtale.Spec Y.obj ≅ i ⋙ opensToEtale Y.obj :=
    NatIso.ofComponents (fun U =>
      { hom := MorphismProperty.Over.homMk U.2.isoSpec.inv (U.2.isoSpec_inv_ι) trivial
        inv := MorphismProperty.Over.homMk U.2.isoSpec.hom U.2.isoSpec_hom_fromSpec trivial
        hom_inv_id := by
          apply MorphismProperty.Comma.Hom.ext'
          apply Over.OverMorphism.ext
          exact U.2.isoSpec.inv_hom_id
        inv_hom_id := by
          apply MorphismProperty.Comma.Hom.ext'
          apply Over.OverMorphism.ext
          exact U.2.isoSpec.hom_inv_id }) (fun {_ V} _ =>
      @Subsingleton.elim _ (subsingleton_hom_opensToEtale _ (V : AffOpens Y).1) _ _)
  rw [he]
  let O := Opens.grothendieckTopology Y.obj
  let J := i.inducedTopology O
  let s := Scheme.AffineEtale.sheafEquiv Y.obj ModH
  let z := i.sheafInducedTopologyEquivOfIsCoverDense O ModH
  let u := opensToEtale Y.obj
  let P := u.sheafPushforwardContinuous ModH O Y.obj.smallEtaleTopology
  let L := Functor.sheafPullbackConstruction.sheafPullback u ModH O Y.obj.smallEtaleTopology
  let adj : L ⊣ P := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
  let : PreservesFiniteLimits (u.op.lan : (_ ⥤ ModH) ⥤ (_ ⥤ ModH)) :=
    Stacks.Topology.lan_preservesFiniteLimits_of_flat u (fun W => by
      have : IsFiltered (CostructuredArrow u.op W) :=
        IsFiltered.of_equivalence (structuredArrowOpEquivalence u (unop W))
      infer_instance)
  let : PreservesFiniteLimits L := by
    change PreservesFiniteLimits (sheafToPresheaf O ModH ⋙ u.op.lan ⋙
      presheafToSheaf Y.obj.smallEtaleTopology ModH)
    infer_instance
  let F := s.functor.obj E
  have hF := s.functor.injective_obj_of_injective hE
  have hP := adj.map_injective F hF
  have hZ := z.inverse.injective_obj_of_injective hP
  let e₁ : (Scheme.AffineEtale.Spec Y.obj).op ⋙ F.obj ≅ E.obj :=
    (sheafToPresheaf _ _).mapIso (s.unitIso.app E).symm
  let e₂ : (openChart Y).op ⋙ ((Scheme.AffineEtale.Spec Y.obj).op ⋙ F.obj) ≅
      (z.inverse.obj (P.obj F)).obj :=
    Functor.isoWhiskerRight (NatIso.op c).symm F.obj
  let e := e₂.symm ≪≫ Functor.isoWhiskerLeft (openChart Y).op e₁
  let h := (Presheaf.isSheaf_of_iso_iff (J := J) e).1 (z.inverse.obj (P.obj F)).property
  refine ⟨h, ?_⟩
  exact Injective.of_iso ((fullyFaithfulSheafToPresheaf J ModH).preimageIso
    (X := z.inverse.obj (P.obj F)) (Y := (⟨_, h⟩ : Sheaf J ModH)) e) hZ

variable {C : Type*} [Category.{0} C] {J : GrothendieckTopology C}
  [HasSheafify J ModH] {F G : Cᵒᵖ ⥤ Cx}

private theorem tcg346_local (f : F ⟶ G)
    (hf : QuasiIso (((presheafToSheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((flipC).map f))) : IsLocalQuasiIso J f := by
  intro n
  let e (T : Cᵒᵖ ⥤ Cx) : T ⋙ HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n ≅ ((flipC).obj T).homology n :=
    NatIso.ofComponents
      (fun U => (((flipC).obj T).sc n).mapHomologyIso ((evaluation _ ModH).obj U))
      (fun {X Y} f => by
        let short := ((flipC).obj T).sc n
        let t := (evaluation _ ModH).map f
        change ShortComplex.homologyMap (short.mapNatTrans t) ≫
          (short.mapHomologyIso ((evaluation _ ModH).obj Y)).hom =
          (short.mapHomologyIso ((evaluation _ ModH).obj X)).hom ≫ t.app short.homology
        rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id])
  rw [GrothendieckTopology.W_iff]
  let a := presheafToSheaf J ModH
  let H := HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n
  let φ := (HomologicalComplex.shortComplexFunctor (Cᵒᵖ ⥤ ModH) (ComplexShape.up ℤ) n).map
    ((flipC).map f)
  have hn : Functor.whiskerRight f H ≫ (e G).hom = (e F).hom ≫ ShortComplex.homologyMap φ := by
    apply NatTrans.ext
    funext U
    exact ShortComplex.mapHomologyIso_hom_naturality φ ((evaluation _ ModH).obj U)
  have hi : IsIso (ShortComplex.homologyMap (a.mapShortComplex.map φ)) :=
    (ShortComplex.quasiIso_iff _).mp ((quasiIsoAt_iff _ n).mp (hf.quasiIsoAt n))
  have : IsIso (a.map (ShortComplex.homologyMap φ)) := by
    rw [← isIso_comp_left_iff ((((flipC).obj F).sc n).mapHomologyIso a).hom,
      ← ShortComplex.mapHomologyIso_hom_naturality φ a]
    infer_instance
  have hg : IsIso (a.map (e G).hom) := a.map_isIso (e G).hom
  have hf : IsIso (a.map (e F).hom) := a.map_isIso (e F).hom
  change IsIso (a.map (Functor.whiskerRight f H))
  erw [← isIso_comp_right_iff (a.map (Functor.whiskerRight f H)) (a.map (e G).hom),
    ← a.map_comp, hn, a.map_comp]
  infer_instance

private theorem tcg346_diagramBound (A : Cᵒᵖ ⥤ Cx) (b : ℤ)
    (hA : ∀ n < b, ∀ U, IsZero ((A.obj U).X n)) : CochainComplex.IsStrictlyGE ((flipC).obj A) b := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  exact NatTrans.ext (funext fun U => (hA n hn U).eq_of_src _ _)

/-- Resolve a map to a bounded below complex of injective sheaves under
its source. The factorization is strict, including the prescribed target. -/
private theorem tcg346_factor [EnoughInjectives (Sheaf J ModH)] (g : F ⟶ G)
    (hF : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero ((F.obj U).X n))
    (hG : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero ((G.obj U).X n))
    (hs : ∀ n, Presheaf.IsSheaf J (termPresheaf G n))
    (hi : ∀ n, Injective (⟨_, hs n⟩ : Sheaf J ModH)) :
    ∃ (M : HyperModel J F) (p : M.val ⟶ G), M.unit ≫ p = g := by
  obtain ⟨bF, hF⟩ := hF
  obtain ⟨bG, hG⟩ := hG
  let b := min (bF - 1) bG
  let L := (presheafToSheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let R := (sheafToPresheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let A : L ⊣ R := (sheafificationAdjunction J ModH).mapHomologicalComplexAdjunction _
  let T : CochainComplex (Sheaf J ModH) ℤ :=
    { X := fun n => ⟨_, hs n⟩
      d := fun i j => ⟨((flipC).obj G).d i j⟩
      shape := fun i j h => Sheaf.hom_ext (((flipC).obj G).shape i j h)
      d_comp_d' := fun i j k _ _ => Sheaf.hom_ext (((flipC).obj G).d_comp_d i j k) }
  have h₁ := tcg346_diagramBound F (b + 1) fun n hn => hF n (by dsimp only [b] at hn; omega)
  have : CochainComplex.IsStrictlyGE (L.obj ((flipC).obj F)) (b + 1) :=
    (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
      (presheafToSheaf J ModH).map_isZero (CochainComplex.isZero_of_isStrictlyGE ((flipC).obj F) (b + 1) n hn)
  have : T.IsStrictlyGE b := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    rw [IsZero.iff_id_eq_zero]
    exact Sheaf.hom_ext (NatTrans.ext (funext fun U =>
      (hG n (lt_of_lt_of_le hn (min_le_right _ _)) U).eq_of_src _ _))
  let B := HomologicalComplex.complexOfFunctorsToFunctorToComplex
    (T := Cᵒᵖ) (V := ModH) (c := ComplexShape.up ℤ)
  let D := (flipC).obj F
  let g₀ : D ⟶ R.obj T := (flipC).map g
  obtain ⟨P, hP, i, p, _, hq, hp, he⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.cm5a ((A.homEquiv D T).symm g₀) b
  have hI (n : ℤ) : Injective (P.X n) := by
    have : Injective (T.X n) := hi n
    obtain ⟨I, hI, a, ha, ⟨σ⟩⟩ := (Abelian.epiWithInjectiveKernel_iff (p.f n)).mp (hp n)
    exact Injective.of_iso σ.isoBinaryBiproduct.symm inferInstance
  let u := A.homEquiv D P i
  have hu : L.map u ≫ A.counit.app P = i :=
    (A.homEquiv_counit D P u).symm.trans ((A.homEquiv D P).symm_apply_apply _)
  have : IsIso (A.counit.app P) := by
    refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
    exact inferInstanceAs (IsIso ((sheafificationAdjunction J ModH).counit.app (P.X n)))
  have hl : IsLocalQuasiIso J (B.map u) := by
    apply tcg346_local
    change QuasiIso (L.map u)
    rw [← quasiIso_iff_comp_right _ (A.counit.app P), hu]
    exact hq
  refine ⟨⟨(R.obj P).asFunctor, fun n => (P.X n).property, hI, ?_, B.map u, hl⟩,
    B.map (R.map p), ?_⟩
  · exact ⟨b, fun n hn U => ((evaluation _ ModH).obj U).map_isZero
      ((sheafToPresheaf J ModH).map_isZero (P.isZero_of_isStrictlyGE b n hn))⟩
  · have hh := congrArg (A.homEquiv D T) he
    rw [A.homEquiv_naturality_right, Equiv.apply_symm_apply] at hh
    exact congrArg B.map hh

variable (M : PairedSite.HabiroModel) (Y : SmSch)

/-- Paper: Complete §I.2.3.1, p. 63. Resolve the affine rule on the trivial
site, then on the affine open basis, keeping the specified étale resolution.
The two comparison maps are under the same affine rule. -/
theorem exists_threeValues_over :
    ∃ T : ThreeValues Y, T.et = M.model Y := by
  let E := M.model Y
  let J : GrothendieckTopology Y.obj.AffineEtale := ⊥
  let : IsGrothendieckAbelian.{0} (Sheaf J ModH) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall J ModH
  have hi (n : ℤ) : Injective (⟨_, Presheaf.isSheaf_bot (termPresheaf E.val n)⟩ :
      Sheaf J ModH) := by
    have hm : Injective (termPresheaf E.val n) :=
      (sheafificationAdjunction _ ModH).map_injective _ (E.injective n)
    exact (sheafBotEquivalence (C := Y.obj.AffineEtale) ModH).inverse.injective_obj_of_injective hm
  obtain ⟨S, p, hp⟩ := tcg346_factor E.unit (by
    refine ⟨-1, fun n hn U => ?_⟩
    let K := (totalComplex habiroData ((Descent.chartRings Y).obj U)).extend
      ComplexShape.embeddingUpNat
    have : (cyclotomicCompletionComplex.obj K).IsStrictlyGE (-1) := by
      simpa only [zero_sub] using cyclotomicCompletionComplex_isStrictlyGE K 0
    exact (cyclotomicCompletionComplex.obj K).isZero_of_isStrictlyGE (-1) n hn)
    E.bounded (fun _ => Presheaf.isSheaf_bot _) hi
  let v := (openChart Y).op
  have hE (n : ℤ) := injective_restrict_affineOpens Y ⟨_, E.isSheaf n⟩ (E.injective n)
  obtain ⟨s, hs⟩ := S.bounded
  obtain ⟨k, hk⟩ := E.bounded
  obtain ⟨Z, q, hq⟩ := tcg346_factor (Functor.whiskerLeft v p)
    ⟨s, fun n hn U => hs n hn (v.obj U)⟩ ⟨k, fun n hn U => hk n hn (v.obj U)⟩
    (fun n => (hE n).choose) (fun n => (hE n).choose_spec)
  let r := Functor.whiskerLeft v S.unit
  have hr : IsLocalQuasiIso (zariski Y) r := by
    intro n
    let D := HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n
    have : IsIso (Functor.whiskerRight S.unit D) :=
      (ObjectProperty.isLocal_iff_isIso _ _ (Presheaf.isSheaf_bot _)
        (Presheaf.isSheaf_bot _)).mp (S.isLocal n)
    have : IsIso (Functor.whiskerRight r D) :=
      inferInstanceAs (IsIso (Functor.whiskerLeft v (Functor.whiskerRight S.unit D)))
    exact ObjectProperty.isLocal_of_isIso _ _
  have hz : IsLocalQuasiIso (zariski Y) (r ≫ Z.unit) := by
    intro n
    exact (Functor.whiskerRight_comp r Z.unit (HomologicalComplex.homologyFunctor _ _ n)).symm ▸
      (zariski Y).W.comp_mem _ _ (hr n) (Z.isLocal n)
  let Z' : HyperModel (zariski Y) (openRule Y) := { Z with unit := r ≫ Z.unit, isLocal := hz }
  refine ⟨⟨S, Z', E, Z.unit, rfl, q, ?_⟩, rfl⟩
  change (r ≫ Z.unit) ≫ q = Functor.whiskerLeft v E.unit
  rw [Category.assoc, hq, ← hp, Functor.whiskerLeft_comp]

end ChangeOfTopology

section Zariski

variable (N : PairedSite.NaturalComparison) (M : PairedSite.HabiroModel) (Y : SmSch)

/-- Paper: Complete §I.2.3.1, p. 63. A simultaneous choice for (I.2.3.1.3).
Its Zariski value is the hypercohomology of the uncompleted affine rule. -/
@[expose] def models : ThreeValues Y := (exists_threeValues_over M Y).choose

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. The Zariski hypersheaf of
qΩ, computed by restricting the completed étale resolution to affine opens.
The unit is a quasi-isomorphism on each open by the étale chart formula. -/
@[expose] def zariskiOmega : HyperModel (zariski Y) (qOmegaZar Y) where
  val := (openChart Y).op ⋙ (etaleOmega M Y).val
  isSheaf n := (injective_restrict_affineOpens Y _ ((etaleOmega M Y).injective n)).choose
  injective n := (injective_restrict_affineOpens Y _ ((etaleOmega M Y).injective n)).choose_spec
  bounded := by
    obtain ⟨b, hb⟩ := (etaleOmega M Y).bounded
    exact ⟨b, fun n hn U => hb n hn ((openChart Y).op.obj U)⟩
  unit := Functor.whiskerLeft (openChart Y).op (etaleOmega M Y).unit
  isLocal := by
    intro n
    let t := Functor.whiskerRight
      (Functor.whiskerLeft (openChart Y).op (etaleOmega M Y).unit)
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} Habiro) (ComplexShape.up ℤ) n)
    have : IsIso t :=
      (NatTrans.isIso_iff_isIso_app _).2 fun U =>
        (quasiIsoAt_iff_isIso_homologyMap _ n).1
          ((qOmegaEt_unit Y (M.model Y) ((openChart Y).op.obj U)).quasiIsoAt n)
    exact ObjectProperty.isLocal_of_isIso _ t

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. Restricting sections of
the completed étale resolution to the open basis is an isomorphism. -/
theorem omegaRestrict_isIso :
    IsIso (sectionsRestrict (openChart Y) (etaleOmega M Y).val) := by
  let v := (openChart Y).op
  let G := (M.model Y).val
  have hr : IsIso ((Q).map (limit.pre G v)) := isIso_sectionsRestrict_et (M.model Y)
  have ht : IsIso ((Q).map ((Tay).map (limit.pre G v))) := by
    rw [← isIso_comp_left_iff (taylorCompletionComplexIso (limit G)).hom,
      ← taylorCompletionComplexIso_natural]
    infer_instance
  have h : IsIso ((Q).map (limit.post G Tay)) :=
    @Functor.map_isIso _ _ _ _ _ _ _ _ (completion_post G)
  have k : IsIso ((Q).map (limit.post (v ⋙ G) Tay)) :=
    @Functor.map_isIso _ _ _ _ _ _ _ _ (completion_post (v ⋙ G))
  change IsIso ((Q).map (limit.pre (G ⋙ Tay) v))
  erw [← isIso_comp_left_iff ((Q).map (limit.post G Tay)), ← Functor.map_comp,
    ← limit.pre_post, Functor.map_comp]
  exact IsIso.comp_isIso' ht k

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. The completion of the
Zariski-to-étale comparison in (I.2.3.1.3), including the identification of
its target with the chosen étale model. -/
@[expose] def completedChange :
    taylorCompletionFunctor.obj (models M Y).zar.sections ≅
      taylorCompletionFunctor.obj (M.sections Y) :=
  let T := models M Y
  have he : T.et = M.model Y := (exists_threeValues_over M Y).choose_spec
  @asIso _ _ _ _ _ (isIso_taylorCompletionFunctor_map
    (zariskiToEtale_reduction_h T)) ≪≫
    taylorCompletionFunctor.mapIso (eqToIso (congrArg (fun E => E.sections) he))

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. The first map with Zariski
hypercohomology is restriction to the affine opens. -/
@[expose] def siteToZariskiOmega :
    (ιD).obj (completedSiteCohomology Y) ⟶ (zariskiOmega M Y).sections :=
  siteToOmega N M Y ≫ sectionsRestrict (openChart Y) (etaleOmega M Y).val

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. Complete the map of
hypersheafifications under the affine rule, then restrict to affine opens. -/
@[expose] def zariskiCompletion :
    taylorCompletionFunctor.obj (models M Y).zar.sections ⟶ (zariskiOmega M Y).sections :=
  (completedChange M Y).hom ≫ etaleCompletion M Y ≫
    sectionsRestrict (openChart Y) (etaleOmega M Y).val

/-- Paper: Complete Theorem I.3.2.1.4, p. 85, clause c6. Zariski
hypercohomology can be used in both comparisons of (I.3.2.1.5). -/
theorem zariskiComparison :
    IsIso (siteToZariskiOmega N M Y) ∧ IsIso (zariskiCompletion M Y) := by
  have hr := omegaRestrict_isIso M Y
  exact ⟨IsIso.comp_isIso' (siteToOmega_isIso N M Y) hr,
    IsIso.comp_isIso' (inferInstanceAs (IsIso (completedChange M Y).hom))
      (IsIso.comp_isIso' (completionToSections_isIso (M.model Y)) hr)⟩

end Zariski

/-- Joint non-vacuity of both topologies and both comparison squares.
For the projection of the affine plane onto the line the map of completed
étale sections is nonzero. -/
theorem global_witness :
    ∃ (N : PairedSite.NaturalComparison) (M : PairedSite.HabiroModel)
      (A : SmoothZ) (_ : A.obj ≃+* Polynomial ℤ) (B : SmoothZ) (e : B.obj ≃+* Polynomial A.obj)
      (i : A ⟶ B), (∀ a : A.obj, e (i.hom a) = Polynomial.C a) ∧
      omegaPullback M (smoothSpec.map i.op) ≠ 0 ∧
      IsIso (siteToOmega N M (affineScheme A)) ∧
      IsIso (etaleCompletion M (affineScheme A)) ∧
      IsIso (siteToZariskiOmega N M (affineScheme A)) ∧
      IsIso (zariskiCompletion M (affineScheme A)) := by
  obtain ⟨A, a, B, e, i, hi, ⟨N⟩, ⟨M⟩, _, h⟩ := PairedSite.completedPullback_plane_witness
  refine ⟨N, M, A, a, B, e, i, hi, ?_, siteToOmega_isIso _ _ _,
    etaleCompletion_isIso _ _, zariskiComparison _ _ _⟩
  intro hz
  have he := (comparison_natural N M (smoothSpec.map i.op)).2
  erw [hz, comp_zero] at he
  have := etaleCompletion_isIso M (affineScheme B)
  exact h M ((cancel_mono (etaleCompletion M (affineScheme B))).mp
    (he.trans zero_comp.symm))

end Masullo.Complete.CrystallineSite.TaylorGlobal
