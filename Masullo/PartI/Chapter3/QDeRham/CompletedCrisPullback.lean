module

public import Masullo.PartI.Chapter2.CrystallineSite.ComparisonExact
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.Fibre
public import Masullo.PartI.Chapter3.QDeRham.CompletedCrisNaturality
public import Mathlib.CategoryTheory.ComposableArrows.Basic
import Masullo.PartI.Chapter1.TaylorModel.Presentations.IndependenceExact
import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact

/-!
# Affine pullback for the completed q-crystalline comparison

Complete, Part I, Theorem I.2.1.2.1 (pullbacks, p. 56) and Proposition I.3.2.1.3
(first equivalence, p. 84). For a ring map we put the charts at its two ends in one
category, with the maps of chart pairs of p. 56 as the arrows across the two ends.
The two inclusions give actual restrictions of sheaves and derived sections.
Restriction to the source algebra is invertible on structure sheaf cohomology.
This gives a pullback before making any choice of comparison with Habiro cohomology.
-/

public section
noncomputable section

namespace Masullo.Complete.CrystallineSite

open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.ADII.Hab.TaylorNatural Masullo.ADII.Site.ChartLabels
  Masullo.Complete.Crystals Masullo.Foundations

attribute [local instance] HasDerivedCategory.standard

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "X(" A ")" => smoothSpec.obj (op A)

namespace CrisPullback

variable (F : Fin 2 ⥤ SmoothZ)

/-- Paper: Complete Theorem I.2.1.2.1, p. 56 (pullbacks).
An affine étale chart at either end of the arrow, recorded by its structure
homomorphism. The comma category imposes the square over the base homomorphism. -/
@[expose] def chartObject (p : Σ i : Fin 2, SmallModel.{0} ((X(F.obj i)).obj.AffineEtaleᵒᵖ)) :
    Comma F (𝟭 SmoothZ) :=
  ⟨p.1, (etaleRings X(F.obj p.1)).obj p.2, ObjectProperty.homMk
    (Spec.preimage ((equivSmallModel.{0} ((X(F.obj p.1)).obj.AffineEtaleᵒᵖ)).inverse.obj
      p.2).unop.hom)⟩

local notation "Pairs" => InducedCategory (Comma F (𝟭 SmoothZ)) (chartObject F)

/-- Paper: Complete Theorem I.2.1.2.1, p. 56 (pullbacks).
Coordinate rings on the joint category of charts. A cross arrow has right component
the substitution homomorphism on coordinates, and left component the arrow `0 → 1`. -/
@[expose] def rings : Pairs ⥤ SmoothZ :=
  inducedFunctor (chartObject F) ⋙ Comma.snd F (𝟭 SmoothZ)

variable (i : Fin 2)

section
/-- Chart morphisms at a fixed end commute with the base homomorphism. -/
theorem chart_square {U V : SmallModel.{0} ((X(F.obj i)).obj.AffineEtaleᵒᵖ)} (g : U ⟶ V) :
    F.map (𝟙 i) ≫ (chartObject F ⟨i, V⟩).hom =
      (chartObject F ⟨i, U⟩).hom ≫ (etaleRings X(F.obj i)).map g := by
  rw [F.map_id]
  refine (Category.id_comp (chartObject F ⟨i, V⟩).hom).trans ?_
  let D := (equivSmallModel.{0} ((X(F.obj i)).obj.AffineEtaleᵒᵖ)).inverse
  let v := (D.map g).unop
  have hw : Spec.preimage (R := (F.obj i).obj) (D.obj V).unop.hom =
      Spec.preimage (R := (F.obj i).obj) (D.obj U).unop.hom ≫ v.left.unop := by
    apply Spec.map_injective
    erw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact (ChartSite.EtaleChart.affineEtale_w v).symm
  exact ObjectProperty.hom_ext _ hw
end

/-- Paper: Complete Theorem I.2.1.2.1, p. 56 (pullbacks).
The inclusion of all affine étale charts at one end, in the direction of ring maps. -/
@[expose] def charts : SmallModel.{0} ((X(F.obj i)).obj.AffineEtaleᵒᵖ) ⥤ Pairs where
  obj U := ⟨i, U⟩
  map g := InducedCategory.homMk
    ⟨𝟙 i, (etaleRings X(F.obj i)).map g, chart_square F i g⟩
  map_id U := InducedCategory.hom_ext
    (CommaMorphism.ext rfl ((etaleRings X(F.obj i)).map_id U))
  map_comp g k := InducedCategory.hom_ext
    (CommaMorphism.ext (Category.id_comp _).symm ((etaleRings X(F.obj i)).map_comp g k))

/-- Paper: Complete Theorem I.2.1.2.1, p. 56 (pullbacks).
Include all presentations at one end with their original finite generating sets.
Across the two ends `Arrow.labels` requires the target set to contain the images
of the source generators. -/
@[expose] def labels : Label (etaleRings X(F.obj i)) ⥤ Label (rings F) where
  obj L := ⟨(charts F i).obj L.chart, L.generators⟩
  map g := ⟨(charts F i).map g.base, g.labels⟩
  map_id L := Masullo.ADII.Site.ChartLabels.Arrow.ext ((charts F i).map_id L.chart)
  map_comp g k := Masullo.ADII.Site.ChartLabels.Arrow.ext ((charts F i).map_comp g.base k.base)

/-- Paper: Complete Theorem I.2.1.2.1, p. 56 (pullbacks).
Include the full diagram at one end, retaining both the simplex and the precision. -/
@[expose] def indices :
    (Label (etaleRings X(F.obj i)) × SimplexCategory) × ℕ+ᵒᵈ ⥤
      (Label (rings F) × SimplexCategory) × ℕ+ᵒᵈ :=
  ((labels F i).prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ)

/-- Each end is exactly the chart algebra diagram used to define its `CrisQ`. -/
theorem indices_diagram :
    indices F i ⋙ chartAlgebras (rings F) = diagram X(F.obj i) := by rfl

/-- Paper: Complete Theorem I.2.1.2.1, p. 56 (pullbacks).
The site inclusion at either end. Continuity and cocontinuity are those of `reindex`. -/
@[expose] def site : ChartSite.EtaleChart (diagram X(F.obj i)) ⥤
    ChartSite.EtaleChart (chartAlgebras (rings F)) := by
  rw [← indices_diagram F i]
  exact reindex (indices F i) (chartAlgebras (rings F))

/-- Paper: Complete Theorem I.2.1.2.1, p. 56 (pullbacks).
Restriction of derived sections along `site F i` with the identity on functions. -/
@[expose] def restriction :
    ChartSite.siteCohomology (chartAlgebras (rings F)) ⟶ cohomology X(F.obj i) := by
  unfold cohomology
  rw [← indices_diagram F i]
  exact restrictCohomology (indices F i) (chartAlgebras (rings F))
    (𝟙 (ChartSite.EtaleChart.structureSheaf (indices F i ⋙ chartAlgebras (rings F))))

section
open Limits ChartSite
local notation "M" => (ModuleCat Habiro : Type 1)
local notation "Q" => DerivedCategory.Plus.Q

variable {I I' : Type} [SmallCategory I] [SmallCategory I'] (u : I' ⥤ I)
  (E : I ⥤ CommAlgCat.{0} Habiro)

local notation "P" => restrictSheaf Habiro u E
local notation "G" => globalSections Habiro (EtaleChart.topology E)
local notation "H" => globalSections Habiro (EtaleChart.topology (u ⋙ E))
local notation "R" => derivedRestriction (A := Habiro) u E
local notation "e" => restrictDerivedFac (A := Habiro) u E
local notation "s" => sectionsRestriction (A := Habiro) u E

/- On a strictly commuting resolution square the defining equation of the derived
restriction gives precisely the computation required by RestrictionLift. -/
private theorem ccp349_computes {K L : CochainComplex.Plus (Sheaf (EtaleChart.topology E) M)}
    {Y Z : CochainComplex.Plus (Sheaf (EtaleChart.topology (u ⋙ E)) M)}
    (a : K ⟶ L) (b : Y ⟶ Z) (k : (P).mapCochainComplexPlus.obj K ⟶ Y)
    (l : (P).mapCochainComplexPlus.obj L ⟶ Z)
    (h : k ≫ b = (P).mapCochainComplexPlus.map a ≫ l)
    [IsIso ((G).rightDerivedFunctorPlus.map ((Q).map a))] :
    (G).rightDerivedFunctorPlusUnit.app L ≫ inv ((G).rightDerivedFunctorPlus.map ((Q).map a)) ≫
      ((R).app ((Q).obj K) ≫ (H).rightDerivedFunctorPlus.map ((e).hom.app K ≫ (Q).map k)) ≫
      (H).rightDerivedFunctorPlus.map ((Q).map b) =
    (Q).map ((s).mapCochainComplexPlus.app L ≫ (H).mapCochainComplexPlus.map l) ≫
      (H).rightDerivedFunctorPlusUnit.app Z := by
  have h₁ := (R).naturality ((Q).map a)
  have h₂ := (e).hom.naturality a
  have h₃ := (H).rightDerivedFunctorPlusUnit.naturality l
  dsimp only [Functor.comp_map] at h₁ h₂ h₃
  erw [Category.assoc ((R).app ((Q).obj K)), ← (H).rightDerivedFunctorPlus.map_comp,
    Category.assoc ((e).hom.app K), ← (Q).map_comp,
    h, (Q).map_comp, ← Category.assoc ((e).hom.app K), ← h₂,
    Category.assoc ((restrictDerived (A := Habiro) u E).map _),
    (H).rightDerivedFunctorPlus.map_comp, ← Category.assoc ((R).app _), ← h₁,
    Category.assoc ((G).rightDerivedFunctorPlus.map _),
    IsIso.inv_hom_id_assoc, ← Category.assoc, derivedRestriction_unit,
    Category.assoc, Category.assoc, ← (H).rightDerivedFunctorPlus.map_comp, Iso.inv_hom_id_app_assoc,
    (Q).map_comp, Category.assoc, h₃]

private theorem ccp349_single :
    let k := restrictDegreeZero (F := EtaleChart.structureSheaf E) u E
      (𝟙 (EtaleChart.structureSheaf (u ⋙ E)))
    IsIso k.hom ∧
      (k.hom.f 0).hom ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0
        (EtaleChart.structureSheaf (u ⋙ E))).hom.hom =
        Functor.whiskerLeft (reindex u E).op (HomologicalComplex.singleObjXSelf (.up ℤ) 0
          (EtaleChart.structureSheaf E)).hom.hom := by
  intro k
  have hk : IsIso k.hom := by
    dsimp only [k, restrictDegreeZero, ObjectProperty.homMk_hom]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact ((HomologicalComplex.singleMapHomologicalComplex (P) (.up ℤ) 0).app
      (EtaleChart.structureSheaf E)).isIso_hom
  refine ⟨hk, ?_⟩
  have h0 : k.hom.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0
      (EtaleChart.structureSheaf (u ⋙ E))).hom =
      (P).map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (EtaleChart.structureSheaf E)).hom := by
    dsimp only [k, restrictDegreeZero, ObjectProperty.homMk_hom]
    let m := (HomologicalComplex.singleMapHomologicalComplex (P) (.up ℤ) 0).hom.app
      (EtaleChart.structureSheaf E)
    erw [CategoryTheory.Functor.map_id, Category.comp_id m,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun f => f.hom) h0

/- Resolve the original sheaf and then its restriction. This way the lift uses the
actual restriction of sections, including its degree-zero identification. -/
private theorem ccp349_site :
    ∃ t : RestrictionLift (sheafToPresheaf (EtaleChart.topology E) M)
      (sheafToPresheaf (EtaleChart.topology (u ⋙ E)) M) (reindex u E).op
      (structureComplex E) (structureComplex (u ⋙ E)),
      t.pull = restrictCohomology (F := EtaleChart.structureSheaf E) u E
        (𝟙 (EtaleChart.structureSheaf (u ⋙ E))) ∧
      t.base 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0
        (EtaleChart.structureSheaf (u ⋙ E))).hom.hom =
        Functor.whiskerLeft (reindex u E).op (HomologicalComplex.singleObjXSelf (.up ℤ) 0
          (EtaleChart.structureSheaf E)).hom.hom := by
  let K := structureComplex E
  let Y := structureComplex (u ⋙ E)
  let k : (P).mapCochainComplexPlus.obj K ⟶ Y :=
    restrictDegreeZero (F := EtaleChart.structureSheaf E) u E
      (𝟙 (EtaleChart.structureSheaf (u ⋙ E)))
  have hk : IsIso k.hom := (ccp349_single u E).1
  have hz := (ccp349_single u E).2
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism _).RightResolution K))
  let L := (CochainComplex.Plus.localizerMorphism _).functor.obj r.X₁
  let a : K ⟶ L := r.w
  have ha : QuasiIso a.hom := r.hw
  obtain ⟨z⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism _).RightResolution ((P).mapCochainComplexPlus.obj L)))
  let Z := (CochainComplex.Plus.localizerMorphism _).functor.obj z.X₁
  let l : (P).mapCochainComplexPlus.obj L ⟶ Z := z.w
  have hl : QuasiIso l.hom := z.hw
  let b : Y ⟶ Z := ObjectProperty.homMk
    (inv k.hom ≫ ((P).mapHomologicalComplex _).map a.hom ≫ l.hom)
  have h : k ≫ b = (P).mapCochainComplexPlus.map a ≫ l :=
    ObjectProperty.hom_ext _ (IsIso.hom_inv_id_assoc k.hom _)
  have hi : IsIso ((Q).map a) := Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ ha
  refine ⟨{
    base := fun n => (k.hom.f n).hom
    base_chain := fun m n => congrArg (fun f => f.hom) (k.hom.comm m n).symm
    I := L, J := Z, i := a, j := b, qi := ha
    qj := by dsimp only [b, ObjectProperty.homMk_hom]; infer_instance
    injI := fun n => (r.X₁.obj.X n).property
    injJ := fun n => (z.X₁.obj.X n).property
    lift := fun n => (l.hom.f n).hom
    chain := fun m n => congrArg (fun f => f.hom) (l.hom.comm m n).symm
    square := fun n => congrArg (fun f => (f.hom.f n).hom) h.symm
    sections := (s).mapCochainComplexPlus.app L ≫ (H).mapCochainComplexPlus.map l
    projections := fun n t => (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (limit.map_π (l.hom.f n).hom t)).trans
        (limit.pre_π_assoc (L.obj.X n).obj (reindex u E).op t _))
    pull := restrictCohomology (F := EtaleChart.structureSheaf E) u E
      (𝟙 (EtaleChart.structureSheaf (u ⋙ E)))
    invertible := by exact (G).rightDerivedFunctorPlus.map_isIso _
    computes := ccp349_computes u E a b k l h }, rfl, hz⟩

end

section
open Limits ChartSite
local notation "M" => (ModuleCat Habiro : Type 1)
local notation "Q" => DerivedCategory.Plus.Q
local notation "Lim" C => (lim : (C ⥤ M) ⥤ M)
variable {C : Type} [SmallCategory C]

private theorem ccp349_sandwich {D : Type*} [Category* D] {X Y Z W : D}
    (p : X ⟶ Y) (s : Y ⟶ Z) (q : Z ⟶ W) (a : IsIso (p ≫ s)) (b : IsIso (s ≫ q)) :
    IsIso p := by
  have : Mono s := mono_of_mono s q
  refine ⟨s ≫ inv (p ≫ s), ?_, ?_⟩
  · rw [← Category.assoc, IsIso.hom_inv_id]
  · apply (cancel_mono s).mp
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem ccp349_at_nat {K L : CochainComplex.Plus (C ⥤ M)} (f : K ⟶ L) (c : C) :
    (derivedLimit Habiro C).map ((Q).map f) ≫ derivedLimitAt Habiro L c =
      derivedLimitAt Habiro K c ≫ (Q).map ((complexAt Habiro c).map f) := by
  rw [derivedLimitAt_def, derivedLimitAt_def]
  apply (cancel_mono (derivedEvaluationIso Habiro L c).hom).mp
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    derivedEvaluationIso_hom]
  have hn := ((evaluation C M).obj c).rightDerivedFunctorPlusUnit.naturality f
  dsimp only [Functor.comp_map] at hn
  erw [hn, Category.assoc, ← derivedEvaluationIso_hom, Iso.inv_hom_id_assoc]
  exact (limProjection Habiro c).rightDerivedFunctorPlus.naturality _

variable {T : C ⥤ C} (c : C) (β : (Functor.const C).obj c ⟶ T)

private def ccp349_cone : ((evaluation C M).obj c) ⟶ (Functor.whiskeringLeft C C M).obj T ⋙ lim where
  app Y := limit.lift (T ⋙ Y)
    { pt := Y.obj c
      π := { app := fun i => Y.map (β.app i)
             naturality := fun i j f => by
               have h : β.app j = β.app i ≫ T.map f :=
                 (Category.id_comp _).symm.trans (β.naturality f)
               dsimp only [Functor.const_obj_map, Functor.comp_map]
               erw [Category.id_comp, ← Y.map_comp, h] } }
  naturality X Y f := by
    refine limit.hom_ext fun i => ?_
    erw [Category.assoc, limit.lift_π, Category.assoc, limit.map_π, limit.lift_π_assoc]
    exact (f.naturality (β.app i)).symm

private theorem ccp349_cone_π (Y : C ⥤ M) (i : C) :
    (ccp349_cone c β).app Y ≫ limit.π (T ⋙ Y) i = Y.map (β.app i) := by
  dsimp only [ccp349_cone]
  rw [limit.lift_π]

/- The maps from the fixed chart give a cone on the enlarged diagram. After applying
the derived unit, composing this cone with evaluation in either order gives an isomorphism.
For one order use the pointwise quasi-isomorphism induced by α, for the other use α c = β c. -/
private theorem ccp349_contract (α : 𝟭 C ⟶ T) (h : α.app c = β.app c)
    (I : CochainComplex.Plus (C ⥤ M))
    (hi : IsIso ((Lim C).rightDerivedFunctorPlusUnit.app I))
    (ha : ∀ i, QuasiIso (I.obj.asFunctor.map (α.app i))) :
    IsIso ((Q).map ((limProjection Habiro c).mapCochainComplexPlus.app I)) := by
  let a : 𝟭 (C ⥤ M) ⟶ (Functor.whiskeringLeft C C M).obj T :=
    { app := fun X => Functor.whiskerRight α X
      naturality := fun _ _ f => NatTrans.ext (funext fun i => (f.naturality (α.app i)).symm) }
  let f : I ⟶ ((Functor.whiskeringLeft C C M).obj T).mapCochainComplexPlus.obj I :=
    a.mapCochainComplexPlus.app I
  let s := (ccp349_cone c β).mapCochainComplexPlus.app I
  let p := (limProjection Habiro c).mapCochainComplexPlus.app I
  let J := ((Functor.whiskeringLeft C C M).obj T).mapCochainComplexPlus.obj I
  have hf : QuasiIso f.hom := (HomologicalComplex.quasiIso_iff_evaluation _).mpr ha
  have hq : IsIso ((Q).map f) := Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hf
  have hp : p ≫ s = (Lim C).mapCochainComplexPlus.map f := by
    apply ObjectProperty.hom_ext
    refine HomologicalComplex.Hom.ext (funext fun n => limit.hom_ext fun i => ?_)
    let Y := I.obj.X n
    exact (Category.assoc (limit.π Y c) ((ccp349_cone c β).app Y) (limit.π (T ⋙ Y) i)).trans
      ((congrArg (limit.π Y c ≫ ·) (ccp349_cone_π c β Y i)).trans
        ((limit.w Y (β.app i)).trans ((limit.w Y (α.app i)).symm.trans
          (limit.map_π (f.hom.f n) i).symm)))
  refine ccp349_sandwich _ ((Q).map s ≫ (Lim C).rightDerivedFunctorPlusUnit.app J)
    (derivedLimitAt Habiro J c) ?_ ?_
  · erw [← Category.assoc, ← (Q).map_comp, hp]
    exact (congrArg IsIso ((Lim C).rightDerivedFunctorPlusUnit.naturality f)).mpr
      (IsIso.comp_isIso' hi ((derivedLimit Habiro C).map_isIso ((Q).map f)))
  · erw [Category.assoc, derivedLimitAt_unit, ← (Q).map_comp]
    refine Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ ?_
    have he : s ≫ (limProjection Habiro c).mapCochainComplexPlus.app J =
        (complexAt Habiro c).map f := by
      apply ObjectProperty.hom_ext
      refine HomologicalComplex.Hom.ext (funext fun n => ?_)
      exact (ccp349_cone_π c β (I.obj.X n) c).trans (congrArg (I.obj.X n).map h.symm)
    rw [he]
    exact ha c

end

section

private theorem ccp349_limit_unit {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [EnoughInjectives A] (T : A ⥤ B) [T.Additive] (K : CochainComplex.Plus A)
    (hK : ∀ n, Injective (K.obj.X n)) : IsIso (T.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨m, hm⟩ := K.property
  let L : CochainComplex (InjectiveObject A) ℤ :=
    HomologicalComplex.liftObjectProperty (isInjective A) K.obj hK
  have hL : L.IsStrictlyGE m :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff L (InjectiveObject.ι A) m).mp hm
  let J : CochainComplex.Plus (InjectiveObject A) := ⟨L, m, hL⟩
  exact inferInstanceAs (IsIso (T.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι A).mapCochainComplexPlus.obj J)))

end

section
open Limits ChartSite
local notation "M" => (ModuleCat Habiro : Type 1)
local notation "Q" => DerivedCategory.Plus.Q
local notation "Lim" C => (lim : (C ⥤ M) ⥤ M)
variable {C B : Type} [SmallCategory C] [SmallCategory B]
  {U : B ⥤ C} {K : CochainComplex.Plus (C ⥤ M)} {L : CochainComplex.Plus (B ⥤ M)}
  (t : RestrictionLift (𝟭 (C ⥤ M)) (𝟭 (B ⥤ M)) U K L)

private def ccp349_base (b : B) :
    (complexAt Habiro (U.obj b)).obj K ⟶ (complexAt Habiro b).obj L :=
  ObjectProperty.homMk
    { f := fun n => (t.base n).app b
      comm' := fun m n _ => congrArg (fun f => f.app b) (t.base_chain m n).symm }

/- A pullback on derived limits evaluates by the base map. Check the square on the
chosen injective resolutions, where the right derived unit is invertible. -/
private theorem ccp349_projection (b : B) :
    t.pull ≫ derivedLimitAt Habiro L b =
      derivedLimitAt Habiro K (U.obj b) ≫ (Q).map (ccp349_base t b) := by
  let f : (complexAt Habiro (U.obj b)).obj t.I ⟶ (complexAt Habiro b).obj t.J :=
    ObjectProperty.homMk
      { f := fun n => (t.lift n).app b
        comm' := fun m n _ => congrArg (fun g => g.app b) (t.chain m n).symm }
  have hs : (complexAt Habiro (U.obj b)).map t.i ≫ f =
      ccp349_base t b ≫ (complexAt Habiro b).map t.j :=
    ObjectProperty.hom_ext _ (HomologicalComplex.Hom.ext (funext fun n =>
      congrArg (fun g => g.app b) (t.square n)))
  have hp : t.sections ≫ (limProjection Habiro b).mapCochainComplexPlus.app t.J =
      (limProjection Habiro (U.obj b)).mapCochainComplexPlus.app t.I ≫ f :=
    ObjectProperty.hom_ext _ (HomologicalComplex.Hom.ext (funext fun n => t.projections n b))
  have hj : IsIso ((Q).map ((complexAt Habiro b).map t.j)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
      ((HomologicalComplex.quasiIso_iff_evaluation _).mp t.qj b)
  have hi : IsIso ((derivedLimit Habiro C).map ((Q).map t.i)) := t.invertible
  have hu := ccp349_limit_unit (Lim C) t.I t.injI
  apply (cancel_mono ((Q).map ((complexAt Habiro b).map t.j))).mp
  apply (cancel_epi (inv ((derivedLimit Habiro C).map ((Q).map t.i)))).mp
  apply (cancel_epi ((Lim C).rightDerivedFunctorPlusUnit.app t.I)).mp
  have hc := t.computes
  erw [Category.assoc t.pull, ← ccp349_at_nat, ← Category.assoc t.pull,
    ← Category.assoc (inv _), ← Category.assoc, hc, Category.assoc, derivedLimitAt_unit,
    ← (Q).map_comp, hp, (Q).map_comp, ← derivedLimitAt_unit, Category.assoc,
    Category.assoc (derivedLimitAt Habiro K _), ← (Q).map_comp, ← hs, (Q).map_comp,
    ← Category.assoc (derivedLimitAt Habiro K _), ← ccp349_at_nat, Category.assoc
      ((derivedLimit Habiro C).map _), IsIso.inv_hom_id_assoc]
  rfl

end

/- The Čech construction follows Foundations.ChartSite.NaturalComparison. The public
theorem presentationRestriction_of_iso specifies the maps on levels. Here we also
retain the degreewise isomorphisms of the underlying complexes and use a separate
site lift computing restriction on derived sections. -/
section
open Limits ChartSite
universe u v w w'
variable {A : Type u} [CommRing A]

section Lifts

variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  [EnoughInjectives B] [EnoughInjectives E]
  {S : Type w} {T : Type w'} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
  (P : B ⥤ S ⥤ ModuleCat.{u} A) (P' : E ⥤ T ⥤ ModuleCat.{u} A)
  [(P ⋙ lim).Additive] [(P' ⋙ lim).Additive] (v : T ⥤ S)
  (F : B ⥤ E) [F.Additive] [F.PreservesHomology]
  (η : P ⋙ (Functor.whiskeringLeft _ _ _).obj v ⟶ F ⋙ P')

private def ccp349_sections :
    P ⋙ lim ⟶ F ⋙ P' ⋙ lim where
  app X := limit.pre (P.obj X) v ≫ lim.map (η.app X)
  naturality X Y f := by
    have h : Functor.whiskerLeft v (P.map f) ≫ η.app Y =
        η.app X ≫ P'.map (F.map f) := η.naturality f
    dsimp only [Functor.comp_map]
    rw [Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp,
      ← Category.assoc, limit.map_pre, Category.assoc]

/-- Resolve the source first, then resolve its image under the exact functor.
The composite through that image resolves the target and gives a strictly commuting square. -/
private theorem ccp349_resolutions (K : CochainComplex.Plus B) (L : CochainComplex.Plus E)
    (k : (F.mapCochainComplexPlus.obj K).obj ≅ L.obj) :
    ∃ (I : CochainComplex.Plus (InjectiveObject B)) (J : CochainComplex.Plus (InjectiveObject E))
      (i : K ⟶ (InjectiveObject.ι B).mapCochainComplexPlus.obj I)
      (j : L ⟶ (InjectiveObject.ι E).mapCochainComplexPlus.obj J)
      (l : F.mapCochainComplexPlus.obj ((InjectiveObject.ι B).mapCochainComplexPlus.obj I) ⟶
        (InjectiveObject.ι E).mapCochainComplexPlus.obj J),
      QuasiIso i.hom ∧ QuasiIso j.hom ∧
        k.hom ≫ j.hom = (F.mapHomologicalComplex _).map i.hom ≫ l.hom := by
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism B).RightResolution K))
  let I := (InjectiveObject.ι B).mapCochainComplexPlus.obj r.X₁
  let i : K ⟶ I := r.w
  have hi : QuasiIso i.hom := r.hw
  obtain ⟨s⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism E).RightResolution (F.mapCochainComplexPlus.obj I)))
  let J := (InjectiveObject.ι E).mapCochainComplexPlus.obj s.X₁
  let l : F.mapCochainComplexPlus.obj I ⟶ J := s.w
  have hl : QuasiIso l.hom := s.hw
  let j : L ⟶ J := ObjectProperty.homMk
    (k.inv ≫ (F.mapHomologicalComplex _).map i.hom ≫ l.hom)
  have hj : QuasiIso j.hom := by
    dsimp only [j, ObjectProperty.homMk_hom]
    infer_instance
  exact ⟨r.X₁, s.X₁, i, j, l, hi, hj, k.hom_inv_id_assoc _⟩

/-- Pass from an isomorphism of complexes after reindexing to a restriction on resolutions. -/
private theorem ccp349_lift (K : CochainComplex.Plus B) (L : CochainComplex.Plus E)
    (k : (F.mapCochainComplexPlus.obj K).obj ≅ L.obj) :
    ∃ t : RestrictionLift P P' v K L, ∀ n, t.base n =
      η.app (K.obj.X n) ≫ P'.map (k.hom.f n) := by
  obtain ⟨R, S', i, j, l₀, hi, hj, h⟩ := ccp349_resolutions F K L k
  let I := (InjectiveObject.ι B).mapCochainComplexPlus.obj R
  let J := (InjectiveObject.ι E).mapCochainComplexPlus.obj S'
  let l : F.mapCochainComplexPlus.obj I ⟶ J := l₀
  have hi' : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ hi
  have hj' : IsIso (DerivedCategory.Plus.Q.map j) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso E) _ hj
  let a : (P ⋙ lim).mapCochainComplexPlus.obj I ⟶ (P' ⋙ lim).mapCochainComplexPlus.obj J :=
    (ccp349_sections P P' v F η).mapCochainComplexPlus.app I ≫
      (P' ⋙ lim).mapCochainComplexPlus.map l
  have nat {X Y : B} (f : X ⟶ Y) : Functor.whiskerLeft v (P.map f) ≫ η.app Y =
      η.app X ≫ P'.map (F.map f) := η.naturality f
  refine ⟨{
    base := fun n => η.app _ ≫ P'.map (k.hom.f n)
    base_chain := fun m n => ?_
    I := I, J := J, i := i, j := j, qi := hi, qj := hj
    injI := fun n => (R.obj.X n).property
    injJ := fun n => (S'.obj.X n).property
    lift := fun n => η.app _ ≫ P'.map (l.hom.f n)
    chain := fun m n => ?_
    square := fun n => ?_
    sections := a
    projections := fun n t => ?_
    pull := (P ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) ≫
      inv ((P ⋙ lim).rightDerivedFunctorPlusUnit.app I) ≫ DerivedCategory.Plus.Q.map a ≫
      (P' ⋙ lim).rightDerivedFunctorPlusUnit.app J ≫
      inv ((P' ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map j))
    invertible := inferInstance
    computes := by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc] }, fun _ => rfl⟩
  · rw [← Category.assoc, nat, Category.assoc, Category.assoc, ← P'.map_comp, ← P'.map_comp]
    exact congrArg (fun g => η.app _ ≫ P'.map g) (k.hom.comm m n).symm
  · rw [← Category.assoc, nat, Category.assoc, Category.assoc, ← P'.map_comp, ← P'.map_comp]
    exact congrArg (fun g => η.app _ ≫ P'.map g) (l.hom.comm m n).symm
  · rw [← Category.assoc, nat, Category.assoc, Category.assoc, ← P'.map_comp, ← P'.map_comp]
    exact congrArg (fun g => η.app _ ≫ P'.map g) (congrArg (fun g => g.f n) h.symm)
  · suffices ((limit.pre (P.obj (I.obj.X n)) v ≫ lim.map (η.app (I.obj.X n))) ≫
        lim.map (P'.map (l.hom.f n))) ≫ limit.π (P'.obj (J.obj.X n)) t =
        limit.π (P.obj (I.obj.X n)) (v.obj t) ≫
          (η.app (I.obj.X n) ≫ P'.map (l.hom.f n)).app t from this
    simp only [Category.assoc, limit.map_π, limit.map_π_assoc, limit.pre_π_assoc, NatTrans.comp_app]

end Lifts

section Reindex

private theorem ccp349_extend {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
    (F : B ⥤ E) [F.Additive] (K : CochainComplex B ℕ) (L : CochainComplex E ℕ)
    (p : ∀ n, F.obj (K.X n) ≅ L.X n)
    (hp : ∀ n, (p n).hom ≫ L.d n (n+1) = F.map (K.d n (n+1)) ≫ (p (n+1)).hom) :
    ∃ k : (F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat) ≅
        L.extend ComplexShape.embeddingUpNat,
      ∀ a : ℕ, k.hom.f a ≫ (L.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom =
        F.map (K.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom ≫ (p a).hom := by
  let e := ComplexShape.embeddingUpNat
  let t : ∀ n : ℤ, F.obj ((K.extend e).X n) ≅ (L.extend e).X n := fun n =>
    if h : 0 ≤ n then
      F.mapIso (K.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)) ≪≫ p n.toNat ≪≫
        (L.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)).symm
    else (F.map_isZero (K.isZero_extend_X e n (fun i => by
      simp only [e, ComplexShape.embeddingUpNat_f]; omega))).iso
        (L.isZero_extend_X e n (fun i => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))
  have ht (a : ℕ) : t a = F.mapIso (K.extendXIso e (i := a) rfl) ≪≫ p a ≪≫
      (L.extendXIso e (i := a) rfl).symm := by
    dsimp only [t]
    rw [dite_eq_left (Int.natCast_nonneg a)]
    rfl
  refine ⟨HomologicalComplex.Hom.isoOfComponents t ?_, ?_⟩
  · intro i j hij
    suffices (t i).hom ≫ (L.extend e).d i j =
        F.map ((K.extend e).d i j) ≫ (t j).hom from this
    by_cases h : 0 ≤ i
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨_, (Int.toNat_of_nonneg h).symm⟩
      have hj : j = ((n+1 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact Eq.symm hij
      erw [hj, ht, ht, K.extend_d_eq e (i := n) (j := n+1) rfl rfl,
        L.extend_d_eq e (i := n) (j := n+1) rfl rfl]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
        Category.assoc, Iso.inv_hom_id_assoc]
      rw [Iso.inv_hom_id_map_assoc, ← Category.assoc (p n).hom, hp, Category.assoc]
    · exact (F.map_isZero (K.isZero_extend_X e i
        (fun a => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))).eq_of_src _ _
  · intro a
    suffices (t a).hom ≫ (L.extendXIso e (i := a) rfl).hom =
        F.map (K.extendXIso e (i := a) rfl).hom ≫ (p a).hom from this
    rw [ht]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

variable {C C' : Type v} [Category.{u} C] [Category.{u} C']
  (U : C' ⥤ C) (M : C ⥤ CosimplicialObject (ModuleCat.{u} A))
  (N : C' ⥤ CosimplicialObject (ModuleCat.{u} A)) (β : U ⋙ M ≅ N)

private def ccp349_norm (n : ℕ) :
    U ⋙ (ChartSite.normalizedCochains M).X n ≅ (ChartSite.normalizedCochains N).X n :=
  NatIso.ofComponents (fun c =>
    { hom := ModuleCat.ofHom (((β.hom.app c).app (.mk n)).hom.restrict (normMap_mem _ n))
      inv := ModuleCat.ofHom (((β.inv.app c).app (.mk n)).hom.restrict (normMap_mem _ n))
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (congrArg (fun f => f.app (.mk n)) (β.hom_inv_id_app c)) x.val))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (congrArg (fun f => f.app (.mk n)) (β.inv_hom_id_app c)) x.val)) })
    (fun f => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
      (ConcreteCategory.congr_hom (congrArg (fun g => g.app (.mk n)) (β.hom.naturality f)) x.val)))

private theorem ccp349_norm_d (n : ℕ) :
    (ccp349_norm U M N β n).hom ≫ (ChartSite.normalizedCochains N).d n (n+1) =
      Functor.whiskerLeft U ((ChartSite.normalizedCochains M).d n (n+1)) ≫
        (ccp349_norm U M N β (n+1)).hom := by
  dsimp only [ChartSite.normalizedCochains, CochainComplex.of]
  rw [CochainComplex.of_d, CochainComplex.of_d]
  exact NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (normMap_cofaceSum (β.hom.app c) n x.val).symm))

end Reindex

section CechLift

variable {C C' : Type v} [Category.{u} C] [Category.{u} C']
  {D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
  {D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
  (U : C' ⥤ C) (α : (U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ) ⋙ D ≅ D')

private def ccp349_levels :
    (U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ) ⋙ levelModules D ≅ levelModules D' :=
  Functor.isoWhiskerRight α
    (forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ _ (ModuleCat.{u} A))

private def ccp349_curry {B E G H : Type*} [Category* B] [Category* E] [Category* G]
    [Category* H] (V : B ⥤ E) {P : E × G ⥤ H} {Q : B × G ⥤ H}
    (f : V.prod (𝟭 G) ⋙ P ≅ Q) : V ⋙ Functor.curry.obj P ≅ Functor.curry.obj Q :=
  NatIso.ofComponents (fun b => NatIso.ofComponents (fun g => f.app (b, g)) (by
    intro x y h
    have he : P.map (Prod.mkHom (V.map (𝟙 b)) h) ≫ f.hom.app (b,y) =
        f.hom.app (b,x) ≫ Q.map (Prod.mkHom (𝟙 b) h) :=
      f.hom.naturality (Prod.mkHom (𝟙 b) h)
    rw [V.map_id] at he
    exact he)) (fun h => NatTrans.ext (funext fun g => f.hom.naturality (Prod.mkHom h (𝟙 g))))

private def ccp349_completed : U ⋙ completedLevels D ≅ completedLevels D' :=
  ccp349_curry U (Functor.isoWhiskerRight
    (ccp349_curry (U.prod (𝟭 SimplexCategory)) (ccp349_levels U α)) lim)

variable [EssentiallySmall.{u} C] [EssentiallySmall.{u} C']

private theorem ccp349_cech :
    ∃ t : RestrictionLift (𝟭 (C ⥤ ModuleCat.{u} A)) (𝟭 (C' ⥤ ModuleCat.{u} A))
        U (cechDiagram D) (cechDiagram D'), (∀ n, IsIso (t.base n)) ∧ ∀ c (a : ℕ) r,
      (t.base a).app c ≫ projectDegree D' c a r =
        projectDegree D (U.obj c) a r ≫ (ccp349_levels U α).hom.app ((c, .mk a), r) := by
  let F := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj U
  let β := ccp349_completed U α
  let M := ChartSite.normalizedCochains (completedLevels D)
  let N := ChartSite.normalizedCochains (completedLevels D')
  obtain ⟨k, hk⟩ := ccp349_extend F M N (ccp349_norm U _ _ β) (ccp349_norm_d U _ _ β)
  obtain ⟨t, ht⟩ := ccp349_lift (𝟭 (C ⥤ ModuleCat.{u} A)) (𝟭 (C' ⥤ ModuleCat.{u} A))
    U F (𝟙 F) (cechDiagram D) (cechDiagram D') k
  refine ⟨t, fun n => ?_, fun c a r => ?_⟩
  · rw [ht]
    have hk' : IsIso (k.hom.f n) := (HomologicalComplex.Hom.isoApp k n).isIso_hom
    erw [Category.id_comp]
    exact hk'
  let x := M.extendXIso ComplexShape.embeddingUpNat (i := a) rfl
  let y := N.extendXIso ComplexShape.embeddingUpNat (i := a) rfl
  have ha : (t.base a).app c ≫ y.hom.app c =
      x.hom.app (U.obj c) ≫ (ccp349_norm U _ _ β a).hom.app c := by
    rw [ht]
    exact (Category.id_comp _).trans (congrArg (fun f => f.app c) (hk a))
  let l := (ccp349_curry (U.prod (𝟭 SimplexCategory)) (ccp349_levels U α)).hom.app (c, .mk a)
  let q : (M.X a).obj (U.obj c) ⟶ ((completedLevels D).obj (U.obj c)).obj (.mk a) :=
    ModuleCat.ofHom (Submodule.subtype _)
  let q' : (N.X a).obj c ⟶ ((completedLevels D').obj c).obj (.mk a) :=
    ModuleCat.ofHom (Submodule.subtype _)
  have hb : (ccp349_norm U _ _ β a).hom.app c ≫ q' = q ≫ lim.map l :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  let p := limit.π ((Functor.curry.obj (levelModules D)).obj (U.obj c, .mk a)) r
  let p' := limit.π ((Functor.curry.obj (levelModules D')).obj (c, .mk a)) r
  have hl : lim.map l ≫ p' = p ≫ (ccp349_levels U α).hom.app ((c, .mk a), r) :=
    limit.map_π l r
  suffices (t.base a).app c ≫ y.hom.app c ≫ q' ≫ p' =
      (x.hom.app (U.obj c) ≫ q ≫ p) ≫ (ccp349_levels U α).hom.app ((c, .mk a), r) from this
  erw [← Category.assoc, ha, Category.assoc, ← Category.assoc
    ((ccp349_norm U _ _ β a).hom.app c), hb, Category.assoc, hl, Category.assoc,
    Category.assoc]
  rfl

end CechLift
end

section
open Limits ChartSite
local notation "M" => (ModuleCat Habiro : Type 1)
local notation "Q" => DerivedCategory.Plus.Q
variable {C B : Type} [SmallCategory C] [SmallCategory B] (U : B ⥤ C)
  (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)

local notation "Idx" => Functor.prod (Functor.prod U (𝟭 SimplexCategory)) (𝟭 ℕ+ᵒᵈ)
local notation "D'" => Idx ⋙ D

private theorem ccp349_reindex :
    ∃ t : RestrictionLift (𝟭 (C ⥤ M)) (𝟭 (B ⥤ M)) U (cechDiagram D) (cechDiagram (D')),
      (∀ b, IsIso (ccp349_base t b).hom) ∧
      ∃ p : PresentationRestriction D (D'), p.cech.pull = t.pull ∧
        p.site.pull = restrictCohomology (F := EtaleChart.structureSheaf D) (Idx) D
          (𝟙 (EtaleChart.structureSheaf (D'))) := by
  obtain ⟨t, ht, hd⟩ := ccp349_cech (D := D) U (Iso.refl _)
  obtain ⟨s, hs, hz⟩ := ccp349_site (Idx) D
  refine ⟨t, fun b => ?_, {
    U := U
    V := reindex (Idx) D
    site := s
    cech := t
    w := fun i => 𝟙 _
    coherent := fun f => (Category.comp_id _).trans (Category.id_comp _).symm
    levels := fun _ => 𝟙 _
    agrees := fun i => ?_
    allDegrees := hd }, rfl, hs⟩
  · have hi : ∀ n, IsIso ((ccp349_base t b).hom.f n) := fun n =>
      @NatIso.isIso_app_of_isIso _ _ _ _ _ _ (t.base n) (ht n) b
    exact HomologicalComplex.Hom.isIso_of_components _
  · let W := op (EtaleChart.whole (D') i)
    have hw := congrArg (fun f => f.app W) hz
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hw
    refine (Category.comp_id _).trans ?_
    have hm := ((structureComplex D).obj.X 0).obj.map_id ((reindex (Idx) D).op.obj W)
    refine Eq.trans ?_ (congrArg (· ≫ _) hm.symm)
    refine Eq.trans ?_ (Category.id_comp _).symm
    exact ((Category.assoc _ _ (EtaleChart.sectionsWhole (D') i)).symm.trans
      (congrArg (· ≫ EtaleChart.sectionsWhole (D') i) hw)).symm

end

section
open Limits
variable {C : Type} [SmallCategory C] {R : C ⥤ SmoothZ}

/- Adjoin the images of the generators of the initial chart. Both the original
diagram and the constant diagram on L map to this enlargement, with equal maps at L. -/
private theorem ccp349_enlarge (L : Label R) (hL : IsInitial L.chart)
    (P : ∀ {x y : Label R}, (x ⟶ y) → Prop)
    (hp : ∀ (c : C) (V W : generatingSets (R.obj c).obj) (f : (⟨c, V⟩ : Label R) ⟶ ⟨c, W⟩),
      f.base = 𝟙 c → P f) :
    ∃ (T : Label R ⥤ Label R) (α : 𝟭 _ ⟶ T) (β : (Functor.const _).obj L ⟶ T),
      α.app L = β.app L ∧ ∀ x, P (α.app x) := by
  classical
  let u (x : Label R) := hL.to x.chart
  let G (x : Label R) := x.generators.val ∪ L.generators.val.image (R.map (u x)).hom
  let obj (x : Label R) : Label R := ⟨x.chart, G x, top_unique (x.generators.property.symm.trans_le
    (Algebra.adjoin_mono (show x.generators.val ⊆ G x from Finset.subset_union_left)))⟩
  have sub (x : Label R) : x.generators.val ⊆ (obj x).generators.val := Finset.subset_union_left
  have mem (x : Label R) (a) (ha : a ∈ L.generators.val) :
      (R.map (u x)).hom a ∈ (obj x).generators.val :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
  let map {x y : Label R} (f : x ⟶ y) : obj x ⟶ obj y := ⟨f.base, by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact sub y (f.labels _ ha)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have h : R.map (u y) = R.map (u x) ≫ R.map f.base :=
      (congrArg R.map (hL.hom_ext (u y) (u x ≫ f.base))).trans (R.map_comp _ _)
    have hm := mem y b hb
    rw [h] at hm
    exact hm⟩
  let T : Label R ⥤ Label R :=
    { obj := obj, map := map
      map_id := fun _ => Masullo.ADII.Site.ChartLabels.Arrow.ext rfl
      map_comp := fun _ _ => Masullo.ADII.Site.ChartLabels.Arrow.ext rfl }
  let α : 𝟭 _ ⟶ T :=
    { app := fun x => ⟨𝟙 x.chart, by erw [R.map_id]; exact fun _ ha => sub x ha⟩
      naturality := fun _ _ f => Masullo.ADII.Site.ChartLabels.Arrow.ext
        ((Category.comp_id f.base).trans (Category.id_comp _).symm) }
  let β : (Functor.const _).obj L ⟶ T :=
    { app := fun x => ⟨u x, mem x⟩
      naturality := fun _ _ _ => Masullo.ADII.Site.ChartLabels.Arrow.ext (hL.hom_ext _ _) }
  exact ⟨T, α, β,
    Masullo.ADII.Site.ChartLabels.Arrow.ext (hL.hom_ext _ _),
    fun x => hp x.chart x.generators (obj x).generators (α.app x) rfl⟩

end

section
open Limits ChartSite
private theorem ccp349_base_iso {R S : SmoothZ} (f : Spec S.obj ⟶ Spec R.obj) (hf : IsIso f) :
    IsIso (ObjectProperty.homMk (Spec.preimage f) : R ⟶ S) := by
  refine ⟨ObjectProperty.homMk (Spec.preimage (@inv _ _ _ _ f hf)), ?_, ?_⟩
  · apply ObjectProperty.hom_ext
    exact (Spec.preimage_comp (inv f) f).symm.trans
      ((congrArg Spec.preimage (IsIso.inv_hom_id f)).trans Spec.preimage_id)
  · apply ObjectProperty.hom_ext
    exact (Spec.preimage_comp f (inv f)).symm.trans
      ((congrArg Spec.preimage (IsIso.hom_inv_id f)).trans Spec.preimage_id)

/- The invertible structure map determines the right component of every arrow out
of a whole chart at zero. The left component is uniquely determined in Fin 2. -/
private theorem ccp349_initial (L : Label (etaleRings X(F.obj 0))) (hL : IsIso (labelChart L).hom) :
    Nonempty (IsInitial ((labels F 0).obj L).chart) := by
  let x := ((labels F 0).obj L).chart
  let u := (chartObject F x).hom
  have hu : IsIso u := ccp349_base_iso (R := F.obj 0) (S := (rings F).obj x) (labelChart L).hom hL
  let z (y : Pairs) : (chartObject F x).left ⟶ (chartObject F y).left :=
    homOfLE (Fin.zero_le _)
  let k (y : Pairs) := F.map (z y) ≫ (chartObject F y).hom
  refine ⟨IsInitial.ofUniqueHom (fun y => InducedCategory.homMk ⟨z y, inv u ≫ k y,
    (IsIso.hom_inv_id_assoc u (k y)).symm⟩) ?_⟩
  intro y f
  apply InducedCategory.hom_ext
  apply CommaMorphism.ext (Subsingleton.elim _ _)
  apply (cancel_epi u).mp
  exact f.hom.w.symm.trans ((congrArg (fun g => F.map g ≫ (chartObject F y).hom)
    (Subsingleton.elim f.hom.left (z y))).trans (IsIso.hom_inv_id_assoc u (k y)).symm)

end

section
open Limits ChartSite
local notation "M" => (ModuleCat Habiro : Type 1)
local notation "Q" => DerivedCategory.Plus.Q
variable {C B : Type} [SmallCategory C] [SmallCategory B]
  {U : B ⥤ C} {K : CochainComplex.Plus (C ⥤ M)} {L : CochainComplex.Plus (B ⥤ M)}

private theorem ccp349_map (t : RestrictionLift (𝟭 (C ⥤ M)) (𝟭 (B ⥤ M)) U K L)
    (ht : ∀ b, IsIso (ccp349_base t b).hom) {x y : B} (f : x ⟶ y)
    (hf : IsIso (DerivedCategory.Q.map (L.obj.asFunctor.map f))) :
    QuasiIso (K.obj.asFunctor.map (U.map f)) := by
  let e : U ⋙ K.obj.asFunctor ≅ L.obj.asFunctor :=
    NatIso.ofComponents (fun b => @asIso _ _ _ _ _ (ht b))
      (fun g => HomologicalComplex.Hom.ext (funext fun n => (t.base n).naturality g))
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    ((NatIso.isIso_map_iff (Functor.isoWhiskerRight e DerivedCategory.Q) f).mpr hf)

private theorem ccp349_eval (c : C) (T : C ⥤ C) (α : 𝟭 C ⟶ T)
    (β : (Functor.const C).obj c ⟶ T) (h : α.app c = β.app c)
    (ha : ∀ i, QuasiIso (K.obj.asFunctor.map (α.app i))) :
    IsIso (derivedLimitAt Habiro K c) := by
  obtain ⟨r⟩ := (inferInstance : Nonempty ((CochainComplex.Plus.localizerMorphism _).RightResolution K))
  let I := (InjectiveObject.ι (C ⥤ M)).mapCochainComplexPlus.obj r.X₁
  let f : K ⟶ I := r.w
  have hf : QuasiIso f.hom := r.hw
  have hq : IsIso ((Q).map f) := Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hf
  have hu : IsIso ((lim : (C ⥤ M) ⥤ M).rightDerivedFunctorPlusUnit.app I) :=
    ccp349_limit_unit _ _ (fun n => (r.X₁.obj.X n).property)
  let g := HomologicalComplex.complexOfFunctorsToFunctorToComplex.map f.hom
  have hg (x : C) : QuasiIso (g.app x) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mp hf x
  have hi (x : C) : QuasiIso (I.obj.asFunctor.map (α.app x)) := by
    have hn : K.obj.asFunctor.map (α.app x) ≫ g.app (T.obj x) =
        g.app x ≫ I.obj.asFunctor.map (α.app x) := g.naturality _
    have : QuasiIso (K.obj.asFunctor.map (α.app x)) := ha x
    erw [← quasiIso_iff_comp_left (g.app x), ← hn]
    exact quasiIso_comp _ _ (hφ := ha x) (hφ' := hg (T.obj x))
  have hp : IsIso (derivedLimitAt Habiro I c) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hu
      ((congrArg IsIso (derivedLimitAt_unit Habiro I c)).mpr (ccp349_contract c β α h I hu hi))
  have hc : IsIso ((Q).map ((complexAt Habiro c).map f)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ (hg c)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hc
    ((congrArg IsIso (ccp349_at_nat f c)).mp
      (IsIso.comp_isIso' ((derivedLimit Habiro C).map_isIso _) hp))

private theorem ccp349_pull (t : RestrictionLift (𝟭 (C ⥤ M)) (𝟭 (B ⥤ M)) U K L)
    (ht : ∀ b, IsIso (ccp349_base t b).hom) (b : B)
    (h : IsIso (derivedLimitAt Habiro K (U.obj b)))
    (h' : IsIso (DerivedCategory.Plus.ι.map (derivedLimitAt Habiro L b))) : IsIso t.pull := by
  have hb := isIso_of_reflects_iso (derivedLimitAt Habiro L b) DerivedCategory.Plus.ι
  have hi := ht b
  have hu : IsIso ((Q).map (ccp349_base t b)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
      (inferInstanceAs (QuasiIso (ccp349_base t b).hom))
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hb
    ((congrArg IsIso (ccp349_projection t b)).mpr (IsIso.comp_isIso' h hu))

end

section
open ChartSite
local notation "M" => (ModuleCat Habiro : Type 1)
variable {C B : Type} [SmallCategory C] [SmallCategory B] (U : B ⥤ C)
  (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
  (E : (B × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
local notation "Idx" => Functor.prod (Functor.prod U (𝟭 SimplexCategory)) (𝟭 ℕ+ᵒᵈ)

private def ccp349_siteMap (h : Idx ⋙ D = E) : siteCohomology D ⟶ siteCohomology E := by
  rw [← h]
  exact restrictCohomology (Idx) D (𝟙 (EtaleChart.structureSheaf (Idx ⋙ D)))

/- Transport the comparison using the given equality of diagrams. This keeps the
whole reindexing computation independent of the particular presentation of each end. -/
private theorem ccp349_compare (h : Idx ⋙ D = E) (hD : SurjectivePrecision D)
    (hE : SurjectivePrecision E) :
    ∃ t : RestrictionLift (𝟭 (C ⥤ M)) (𝟭 (B ⥤ M)) U (cechDiagram D) (cechDiagram E),
      (∀ b, IsIso (ccp349_base t b).hom) ∧ (IsIso t.pull → IsIso (ccp349_siteMap U D E h)) := by
  subst E
  obtain ⟨t, ht, p, hp, hs⟩ := ccp349_reindex U D
  refine ⟨t, ht, fun hi => ?_⟩
  obtain ⟨e, -, hn⟩ := comparison_natural.{0,0} Habiro
  have he := hn D _ hD hE p
  rw [hp] at he
  have hv : IsIso p.site.pull :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (e _ hE).isIso_hom
      ((congrArg IsIso he).mp (IsIso.comp_isIso' (e D hD).isIso_hom hi))
  exact (congrArg IsIso hs).mp hv

end

section
open Limits ChartSite Masullo.Complete.Globalisation
local notation "K" => cechDiagram (chartAlgebras (rings F))

/- Generator enlargement at either end is inverted by the natural chart
identification in Chapter 2. Transfer it along the component isomorphisms of the lift. -/
private theorem ccp349_vertical (c : Pairs) (V W : generatingSets ((rings F).obj c).obj)
    (f : (⟨c, V⟩ : Label (rings F)) ⟶ ⟨c, W⟩) (hf : f.base = 𝟙 c) :
    QuasiIso ((K).obj.asFunctor.map f) := by
  obtain ⟨i, x⟩ := c
  let R := etaleRings X(F.obj i)
  have h : ∀ a ∈ V.val, a ∈ W.val := by
    have hh := f.labels
    rw [hf, (rings F).map_id] at hh
    exact hh
  let g : (⟨x, V⟩ : Label R) ⟶ ⟨x, W⟩ := ⟨𝟙 x, by erw [R.map_id]; exact h⟩
  have he : f = (labels F i).map g :=
    Masullo.ADII.Site.ChartLabels.Arrow.ext (hf.trans ((charts F i).map_id x).symm)
  obtain ⟨t, ht, -⟩ := ccp349_compare (labels F i) (chartAlgebras (rings F))
    (diagram X(F.obj i)) (indices_diagram F i) (chartAlgebras_surjectivePrecision _)
    (chartAlgebras_surjectivePrecision (etaleRings X(F.obj i)))
  obtain ⟨_, _, _, κ, -, -, -, -⟩ := exists_chartProjection X(F.obj i)
  have hg : IsIso ((labelFunctor X(F.obj i)).map g) := by
    apply (NatIso.isIso_map_iff κ g).mpr
    let D := (equivSmallModel.{0} ((X(F.obj i)).obj.AffineEtaleᵒᵖ)).inverse
    exact (D ⋙ chartRule X(F.obj i) ⋙ DerivedCategory.Q).map_isIso (𝟙 x)
  exact (congrArg (fun u => QuasiIso ((K).obj.asFunctor.map u)) he).mpr
    (ccp349_map t ht g hg)

private theorem ccp349_eval_zero (L : Label (etaleRings X(F.obj 0))) (hL : IsIso (labelChart L).hom) :
    IsIso (derivedLimitAt Habiro (K) ((labels F 0).obj L)) := by
  obtain ⟨hi⟩ := ccp349_initial F L hL
  obtain ⟨T, α, β, h, ha⟩ := ccp349_enlarge ((labels F 0).obj L) hi
    (fun {_ _} f => QuasiIso ((K).obj.asFunctor.map f)) (ccp349_vertical F)
  exact ccp349_eval _ T α β h ha

end

/-- Paper: Complete Theorem I.2.1.2.1, p. 56 (pullbacks).
Reconstruction: restriction to the source end computes the cohomology of the
joint site for the structure sheaf. After the chart calculation and forgetting
generators, the whole chart at `0` is initial in the joint category. This assertion
concerns cohomology and does not require an equivalence of the two sites. -/
theorem restriction_zero_isIso : IsIso (restriction F 0) := by
  obtain ⟨L, hL⟩ := exists_label_isIso (X := X(F.obj 0)) (ChartSite.AffineEtale.whole (F.obj 0).obj)
    (inferInstance : IsIso (𝟙 (Spec (F.obj 0).obj)))
  obtain ⟨t, ht, h⟩ := ccp349_compare (labels F 0) (chartAlgebras (rings F))
    (diagram X(F.obj 0)) (indices_diagram F 0) (chartAlgebras_surjectivePrecision _)
    (chartAlgebras_surjectivePrecision (etaleRings X(F.obj 0)))
  exact h (ccp349_pull t ht L (ccp349_eval_zero F L hL) (labelProjection_isIso L hL))

end CrisPullback

open CrisPullback

variable {A B C : SmoothZ}

/-- Paper: Complete Theorem I.2.1.2.1, p. 56 (pullbacks).
Pullback on uncompleted cohomology along `Spec φ`. Extend to the joint diagram
by inverting restriction to the source, then restrict to the target. -/
@[expose] def crisPullbackUncompleted (φ : A ⟶ B) : cohomology X(A) ⟶ cohomology X(B) :=
  let F := ComposableArrows.mk₁ φ
  letI := restriction_zero_isIso F
  inv (restriction F 0) ≫ restriction F 1

namespace CrisPullback

section
open Limits Masullo.Complete.Globalisation
open PairedSite (levelCoordinate levelResidue stageValue towerAt chartStageMap chartNerveMap
  normalizedIncl chartNerveMap_natural NaturalComparison labelReindex)

local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "U₀" => (forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) ModH)
local notation "upNat" => ComplexShape.embeddingUpNat
local notation "AltH" => AlgebraicTopology.alternatingCofaceMapComplex ModH

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

/- The existential comparison in Chapter 2 does not specify its components across
different bases. Use the same computation here with the explicit chart stage of
PairedSite so the comparison can also be evaluated on the joint diagram. -/
-- Surjectivity uses the positive coordinates of the inverse of GHEquiv.
section StageIso

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R) (a : SimplexCategory)

private theorem ccp_stage_coord (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) (r : ℕ+) :
    Ideal.Quotient.factor (((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.H_three_le_G r.val)
      ((stageValue R ℓ a x).val (3 * r.val)) =
      limit.π ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a)) (OrderDual.toDual r) x := by
  let n := 3 * r.val
  have hr : r ≤ n.succPNat := by
    change r.val ≤ 3 * r.val + 1
    omega
  obtain ⟨y, hy⟩ := Index.res_surjective _ (levelCoordinate R ℓ a n x)
  have h := ConcreteCategory.congr_hom (limit.w ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a))
    (homOfLE hr : OrderDual.toDual n.succPNat ⟶ OrderDual.toDual r)) x
  refine Eq.trans ?_ h
  exact (congrArg (fun z => Ideal.Quotient.factor (((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.H_three_le_G r.val)
    (levelResidue R ℓ a n z)) hy.symm).trans
      ((Index.ringMap_precision ℓ a hr y).symm.trans
        (congrArg (Index.ringMap (X := ⟨⟨ℓ, r⟩, a⟩) (Y := towerAt R ℓ a n)
          ⟨⟨𝟙 ℓ, hr⟩, 𝟙 a⟩).hom hy))

private theorem ccp_stage_surj (z : ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.GSystem.limit) :
    ∃ x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a, stageValue R ℓ a x = ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.GHEquiv z := by
  let T := (Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a)
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget ModH) (limit.isLimit T))
  let B := ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional
  let s : (T ⋙ forget ModH).sections := by
    refine ⟨fun r => z.val (OrderDual.ofDual r).val, ?_⟩
    intro i j f
    have h : OrderDual.ofDual j ≤ OrderDual.ofDual i := leOfHom f
    refine Eq.trans ?_ (B.GSystem.compat z (show (OrderDual.ofDual j).val ≤
      (OrderDual.ofDual i).val from h))
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (z.val (OrderDual.ofDual i).val)
    exact (congrArg (Index.ringMap (X := ⟨⟨ℓ, OrderDual.ofDual j⟩, a⟩)
      (Y := ⟨⟨ℓ, OrderDual.ofDual i⟩, a⟩) ⟨⟨𝟙 ℓ, h⟩, 𝟙 a⟩).hom hy.symm).trans
        ((Index.ringMap_precision ℓ a h y).trans
          (congrArg (Ideal.Quotient.factor (B.GSystem.anti (show (OrderDual.ofDual j).val ≤ (OrderDual.ofDual i).val from h))) hy))
  refine ⟨e.symm s, Subtype.ext (funext fun n => ?_)⟩
  have h : levelCoordinate R ℓ a n (e.symm s) = z.val (n+1) :=
    congrArg (fun t => t.val (OrderDual.toDual n.succPNat)) (e.apply_symm_apply s)
  refine (congrArg (levelResidue R ℓ a n) h).trans ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (z.val (n+1))
  have hz := (congrArg (Ideal.Quotient.factor (B.GSystem.anti n.le_succ)) hy).trans
    (B.GSystem.compat z n.le_succ)
  exact (congrArg (levelResidue R ℓ a n) hy.symm).trans
    (congrArg (Ideal.quotientMap _ (RingHom.id _)
      (B.G_le_H n)) hz)

private theorem ccp_stage_iso : IsIso (chartStageMap R ℓ) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun b => (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · intro x y h
    refine Concrete.limit_ext ((Functor.curry.obj (ChartSite.levelModules
      (chartAlgebras R))).obj (ℓ, b)) x y fun r => ?_
    exact (ccp_stage_coord R ℓ b x (OrderDual.ofDual r)).symm.trans
      ((congrArg (fun z : ((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.HSystem.limit => Ideal.Quotient.factor
        (((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.H_three_le_G
          (OrderDual.ofDual r).val) (z.val (3 * (OrderDual.ofDual r).val)))
        (show stageValue R ℓ b x = stageValue R ℓ b y from h)).trans
          (ccp_stage_coord R ℓ b y (OrderDual.ofDual r)))
  · intro y
    obtain ⟨z, hz⟩ := ((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.GHEquiv.surjective y
    obtain ⟨x, hx⟩ := ccp_stage_surj R ℓ b z
    exact ⟨x, hx.trans hz⟩

end StageIso

-- Enumerating a generating set gives a list without repetitions. Its substitution
-- to the set of values is invertible even before totalization.
section Independence

local notation "S" => Polynomial ℤ
local notation "N" => Scholze.RelNormalization.functor Habiro
local notation "Tot" => ((N) ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q)
open scoped Classical

private theorem ccp_stage_presentationMap_ext {n m : ℕ} {T T' : Type} [CommRing T]
    [Algebra (Polynomial ℤ) T] [CommRing T'] [Algebra (Polynomial ℤ) T'] {D : ToricPresentation n T}
    {E : ToricPresentation m T'} {g g' : PresentationMap D.toAmbient D.J E.toAmbient E.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

private theorem ccp_stage_subst_inverse {n m : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (P : ToricPresentation n T) (Q : ToricPresentation m T)
    (v : Fin n → Fin m) (w : Fin m → Fin n)
    (hv : ∀ i, (AlgHom.id S T) (P.ε (MvPolynomial.X i)) = Q.ε (MvPolynomial.X (v i)))
    (hw : ∀ i, (AlgHom.id S T) (Q.ε (MvPolynomial.X i)) = P.ε (MvPolynomial.X (w i)))
    (h : ∀ i, w (v i) = i) :
    substitution habiroData P Q (AlgHom.id S T) v hv ≫
      substitution habiroData Q P (AlgHom.id S T) w hw = 𝟙 _ := by
  refine NatTrans.ext (funext fun a => ?_)
  obtain ⟨f, hf, ef, af⟩ := substitution_app habiroData P Q _ v hv a
  obtain ⟨g, hg, eg, ag⟩ := substitution_app habiroData Q P _ w hw a
  refine (congrArg₂ (· ≫ ·) af ag).trans ?_
  refine (habiroData.map_eq_comp f g _ hf hg (id_mem_J (P.blocks a.len)) ?_).symm.trans
    (habiroData.map_id _)
  apply ccp_stage_presentationMap_ext
  refine RingHom.ext fun x => ?_
  have hc : (g.comp f).toRingHom x = g.toRingHom (f.toRingHom x) := by
    change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x = _
    simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply]
  rw [hc, ef, eg]
  let u : Fin ((a.len+1)*n) → Fin ((a.len+1)*m) := fun t =>
    finProdFinEquiv ((finProdFinEquiv.symm t).1, v (finProdFinEquiv.symm t).2)
  let u' : Fin ((a.len+1)*m) → Fin ((a.len+1)*n) := fun t =>
    finProdFinEquiv ((finProdFinEquiv.symm t).1, w (finProdFinEquiv.symm t).2)
  have he : u' ∘ u = id := by
    funext t
    simp only [Function.comp_apply, u, u', Equiv.symm_apply_apply, h, Prod.mk.eta,
      Equiv.apply_symm_apply, id_eq]
  change TauCeti.PreLambdaHom.id _ x = MvPolynomial.rename u' (MvPolynomial.rename u x)
  rw [TauCeti.PreLambdaHom.coe_id, id_eq, MvPolynomial.rename_rename, he, MvPolynomial.rename_id_apply]

private theorem ccp_stage_subst_iso (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) (hi : Function.Injective V) :
    IsIso (listToValues A V hV) := by
  let W := listValues A V hV
  let v := listValueIndex A V hV
  have val (i : Fin n) : (W.val.equivFin.symm (v i)).val = V i :=
    congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)
  have bij : Function.Bijective v := by
    refine ⟨fun i j e => hi ((val i).symm.trans
      ((congrArg (fun k => (W.val.equivFin.symm k).val) e).trans (val j))), fun j => ?_⟩
    have hj : (W.val.equivFin.symm j).val ∈ Finset.univ.image V := by
      rw [← listValues_val A V hV]
      exact (W.val.equivFin.symm j).property
    obtain ⟨i, -, he⟩ := Finset.mem_image.mp hj
    exact ⟨i, W.val.equivFin.symm.injective (Subtype.ext ((val i).trans he))⟩
  let e := Equiv.ofBijective v bij
  let P := listPresentation A V hV
  let Q := stage A W
  have hv := listValueIndex_eval A V hV
  have hw (j) : (AlgHom.id S _) (Q.ε (MvPolynomial.X j)) = P.ε (MvPolynomial.X (e.symm j)) :=
    (congrArg (fun k => Q.ε (MvPolynomial.X k)) (e.apply_symm_apply j).symm).trans
      (hv (e.symm j)).symm
  exact ⟨substitution habiroData Q P (AlgHom.id S _) e.symm hw,
    ccp_stage_subst_inverse P Q v e.symm hv hw e.symm_apply_apply,
    ccp_stage_subst_inverse Q P e.symm v hw hv e.apply_symm_apply⟩

private theorem ccp_stage_independent (A : SmoothZ) (W : generatingSets A.obj) :
    IsIso ((Tot).map (Functor.whiskerRight (colimit.ι (stages habiroData A) W) U₀) ≫
      cyclotomicCompletionUnit.app ((Tot).obj (cosimplicialModule habiroData A)) ≫
      cyclotomicCompletionFunctor.map (normalizedCommonInclusion A)) := by
  let V : Fin W.val.card → A.obj := fun i => (W.val.equivFin.symm i).val
  have hr : Set.range V = (W.val : Set A.obj) := by
    ext x
    exact ⟨by rintro ⟨i, rfl⟩; exact (W.val.equivFin.symm i).property,
      fun hx => ⟨W.val.equivFin ⟨x, hx⟩, congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)⟩⟩
  have hV : Algebra.adjoin ℤ (Set.range V) = ⊤ := by rw [hr]; exact W.property
  have he : listValues A V hV = W := by
    refine Subtype.ext ?_
    rw [listValues_val]
    exact Finset.coe_injective (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hr])
  have hi := ccp_stage_subst_iso A V hV (Subtype.val_injective.comp W.val.equivFin.symm.injective)
  have h := isIso_listToHabiro A V hV
  rw [listToHabiro, Functor.whiskerRight_comp, Functor.map_comp] at h
  have hi' : IsIso ((Tot).map (Functor.whiskerRight (listToValues A V hV) U₀)) :=
    (Tot).map_isIso _
  have h' := (isIso_comp_left_iff ((Tot).map (Functor.whiskerRight (listToValues A V hV) U₀))
    (_ ≫ _)).mp ((congrArg IsIso (Category.assoc _ _ _)).mp h)
  rw [← he]
  exact h'

end Independence

section Normalization

open Scholze.RelNormalization

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R)

private def ccp_stage_term (M : CosimplicialObject ModH) (a : ℕ) :
    ModuleCat.of Habiro (ChartSite.cosimplicialNormSubmodule M a) ≅ (complex M).X a := by
  cases a <;> exact Iso.refl _

private theorem ccp_stage_term_spec (M : CosimplicialObject ModH) (a : ℕ) :
    (ccp_stage_term M a).hom ≫ (inclusion M).f a = normalizedIncl M a := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine (inclusion_apply M a ((ccp_stage_term M a).hom x)).trans ?_
  cases a <;> rfl

private theorem ccp_stage_norm_d (a : ℕ) :
    ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).d a
      (a + 1)).app ℓ ≫
      normalizedIncl _ (a + 1) =
    normalizedIncl _ a ≫
      ((AltH).obj ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ)).d a (a + 1) := by
  have h1 : ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).d a
      (a + 1)).app ℓ ≫ normalizedIncl _ (a + 1) = normalizedIncl _ a ≫
        ModuleCat.ofHom (ChartSite.cosimplicialCofaceSum
          ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ) a) := by
    dsimp only [ChartSite.normalizedCochains, CochainComplex.of]
    rw [CochainComplex.of_d]
    rfl
  have h2 : ((AltH).obj ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ)).d a (a + 1) =
      ModuleCat.ofHom (ChartSite.cosimplicialCofaceSum
          ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ) a) := by
    refine (CochainComplex.of_d _ (AlgebraicTopology.AlternatingCofaceMapComplex.objD
      ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ)) a).trans (ModuleCat.hom_ext ?_)
    simp only [ChartSite.cosimplicialCofaceSum, AlgebraicTopology.AlternatingCofaceMapComplex.objD,
      ModuleCat.hom_sum, ModuleCat.hom_zsmul, CosimplicialObject.δ, ModuleCat.hom_ofHom]
  exact h1.trans (congrArg (normalizedIncl _ a ≫ ·) h2.symm)

private theorem ccp_stage_norm_iso :
    let M := (ChartSite.completedLevels (chartAlgebras R)).obj ℓ
    let K := ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))
    ∃ k : ((ChartSite.complexAt Habiro ℓ).obj (ChartSite.cechDiagram (chartAlgebras R))).obj ≅
        (complex M).extend upNat, ∀ a : ℕ,
      k.hom.f a ≫ ((complex M).extendXIso upNat (i := a) rfl).hom =
        (K.extendXIso upNat (i := a) rfl).hom.app ℓ ≫ (ccp_stage_term M a).hom := by
  intro M K
  refine ccp349_extend ((evaluation _ ModH).obj ℓ) K (complex M) (ccp_stage_term M) ?_
  intro a
  have hm : Mono ((inclusion M).f (a+1)) := (ModuleCat.mono_iff_injective _).mpr
    (fun x y e => Subtype.ext ((inclusion_apply M _ x).symm.trans (e.trans (inclusion_apply M _ y))))
  apply (cancel_mono ((inclusion M).f (a+1))).mp
  erw [Category.assoc, Category.assoc, ← (inclusion M).comm, ← Category.assoc,
    ccp_stage_term_spec, ccp_stage_term_spec]
  exact (ccp_stage_norm_d R ℓ a).symm

private def ccp_stage_chartCochainMap :
    ((ChartSite.complexAt Habiro ℓ).obj (ChartSite.cechDiagram (chartAlgebras R))).obj ⟶
      ((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extend upNat :=
  (ccp_stage_norm_iso R ℓ).choose.hom ≫ HomologicalComplex.extendMap
    (Scholze.RelNormalization.map (chartNerveMap R ℓ) ≫
      inclusion (habiroNerve.obj (R.obj ℓ.chart))) upNat

private theorem ccp_stage_chartCochainMap_f (a : ℕ) :
    (ccp_stage_chartCochainMap R ℓ).f a ≫
        (((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extendXIso upNat (i := a) rfl).hom =
      ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).extendXIso
        upNat (i := a) rfl).hom.app ℓ ≫ normalizedIncl _ a ≫ (chartNerveMap R ℓ).app (.mk a) := by
  let M := (ChartSite.completedLevels (chartAlgebras R)).obj ℓ
  have h := (ccp_stage_norm_iso R ℓ).choose_spec a
  erw [ccp_stage_chartCochainMap, map_inclusion, HomologicalComplex.comp_f,
    HomologicalComplex.extendMap_f _ upNat (i := a) (i' := (a : ℤ)) rfl]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, HomologicalComplex.comp_f]
  erw [← Category.assoc, h, Category.assoc, ← Category.assoc (ccp_stage_term M a).hom,
    ccp_stage_term_spec]
  rfl

end Normalization

section Values

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ')

private theorem ccp_stage_cochain_natural_f (a : ℕ) :
    ((ChartSite.cechDiagram (chartAlgebras R)).obj.X a).map g ≫ (ccp_stage_chartCochainMap R ℓ').f a =
      (ccp_stage_chartCochainMap R ℓ).f a ≫ (HomologicalComplex.extendMap
        ((AltH).map (habiroNerve.map (R.map g.base))) upNat).f a := by
  let N := ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))
  let e (A : SmoothZ) := ((AltH).obj (habiroNerve.obj A)).extendXIso upNat (i := a) rfl
  have h1 := HomologicalComplex.extendMap_f ((AltH).map (habiroNerve.map (R.map g.base))) upNat
    (i := a) (i' := (a : ℤ)) rfl
  have h2 := congrArg (fun t => t.app (.mk a)) (chartNerveMap_natural R g)
  have h3 : (N.X a).map g ≫ normalizedIncl _ a = normalizedIncl _ a ≫
      ((ChartSite.completedLevels (chartAlgebras R)).map g).app (.mk a) := by rfl
  have h4 := (N.extendXIso upNat (i := a) rfl).hom.naturality g
  refine (cancel_mono (e (R.obj ℓ'.chart)).hom).mp ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ccp_stage_chartCochainMap_f R ℓ' a)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h4).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h3).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2))))).trans ?_)
  refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t ≫ _) h1).trans ?_))
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _)))))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ccp_stage_chartCochainMap_f R ℓ a)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

private theorem ccp_stage_cochain_natural :
    (ChartSite.cechDiagram (chartAlgebras R)).obj.asFunctor.map g ≫ ccp_stage_chartCochainMap R ℓ' =
      ccp_stage_chartCochainMap R ℓ ≫ HomologicalComplex.extendMap
        ((AltH).map (habiroNerve.map (R.map g.base))) upNat := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  by_cases hn : ∃ a : ℕ, (a : ℤ) = n
  · obtain ⟨a, rfl⟩ := hn
    exact ccp_stage_cochain_natural_f R g a
  · have h0 : IsZero (((ChartSite.normalizedCochains (ChartSite.completedLevels
        (chartAlgebras R))).extend upNat).X n) :=
      HomologicalComplex.isZero_extend_X _ _ n fun i hi => hn ⟨i, hi⟩
    exact (h0.obj ℓ).eq_of_src _ _

private def ccp_stage_unitMap :
    totalComplexFunctor habiroData ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH ⟶
      habiroCohomologyComplex :=
  Functor.whiskerLeft (totalComplexFunctor habiroData ⋙
    ComplexShape.embeddingUpNat.extendFunctor ModH) cyclotomicCompletionComplexUnit

/-- Paper: Complete Theorem I.2.1.2.1 (proof), p. 56 ("the natural map `C_V(A_U) → C_ℋ(A_U)`"). The
natural map from the complexes `C_V(A_U) = Tot(a ↦ lim_r B^a_{U,V,r})` over the pairs `(U, V)` to
the affine rule `C_ℋ(A_U)`: `ccp_stage_chartCochainMap` followed by the completion of the cochains of
`E^•(A_U)`. -/
private def ccp_stage_labelToRule : (ChartSite.cechDiagram (chartAlgebras R)).obj.asFunctor ⟶
    projection R ⋙ R ⋙ habiroCohomologyComplex where
  app ℓ := ccp_stage_chartCochainMap R ℓ ≫ ccp_stage_unitMap.app (R.obj ℓ.chart)
  naturality ℓ ℓ' g := by
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (ccp_stage_cochain_natural R g)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (ccp_stage_chartCochainMap R ℓ ≫ ·) (ccp_stage_unitMap.naturality (R.map g.base))

end Values

section LabelIso

local notation "Tot" => (Scholze.RelNormalization.functor Habiro ⋙
  ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q)
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q)

private theorem ccp_stage_strict (A : SmoothZ) (W : generatingSets A.obj) :
    IsIso ((Tot).map (Functor.whiskerRight (colimit.ι (stages habiroData A) W) U₀) ≫
      normalizedCommonInclusion A ≫ DerivedCategory.Q.map (ccp_stage_unitMap.app A)) := by
  obtain ⟨e, he⟩ := cyclotomicCompletionComplex_comparison.exists
  let K := ((totalComplexFunctor habiroData).obj A).extend upNat
  have hu : cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A) ≫ e.hom.app K =
      DerivedCategory.Q.map (ccp_stage_unitMap.app A) := congr_app he K
  have h := ccp_stage_independent A W
  erw [← normalizedCommonInclusion_unit A] at h
  erw [← hu, ← Category.assoc (normalizedCommonInclusion A), ← Category.assoc]
  exact IsIso.comp_isIso' h (inferInstanceAs (IsIso (e.hom.app K)))

private theorem ccp_stage_label_iso {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R) :
    IsIso (DerivedCategory.Q.map ((ccp_stage_labelToRule R).app ℓ)) := by
  let A := R.obj ℓ.chart
  let k := (ccp_stage_norm_iso R ℓ).choose
  let t := chartStageMap R ℓ
  let u := Functor.whiskerRight (colimit.ι (stages habiroData A) ℓ.generators) U₀
  let i := Scholze.RelNormalization.inclusion (cosimplicialModule habiroData A)
  have ht : IsIso t := ccp_stage_iso R ℓ
  have hh : IsIso (DerivedCategory.Q.map k.hom ≫ (Tot).map t ≫ (Tot).map u ≫
      (Qℕ).map i ≫ DerivedCategory.Q.map (ccp_stage_unitMap.app A)) :=
    IsIso.comp_isIso' (DerivedCategory.Q.map_isIso k.hom)
      (IsIso.comp_isIso' ((Tot).map_isIso t) (ccp_stage_strict A ℓ.generators))
  have he : (ccp_stage_labelToRule R).app ℓ =
      (k.hom ≫ ((upNat).extendFunctor ModH).map
        ((Scholze.RelNormalization.functor Habiro).map (t ≫ u) ≫ i)) ≫
          ccp_stage_unitMap.app A := by rfl
  erw [he, DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp]
  suffices IsIso ((DerivedCategory.Q.map k.hom ≫ (Qℕ).map
      ((Scholze.RelNormalization.functor Habiro).map (t ≫ u) ≫ i)) ≫
      DerivedCategory.Q.map (ccp_stage_unitMap.app A)) from this
  erw [Functor.map_comp (Qℕ)]
  suffices IsIso ((DerivedCategory.Q.map k.hom ≫ (Tot).map (t ≫ u) ≫ (Qℕ).map i) ≫
      DerivedCategory.Q.map (ccp_stage_unitMap.app A)) from this
  erw [Functor.map_comp (Tot), Category.assoc, Category.assoc, Category.assoc]
  exact hh

end LabelIso

open ChartSite
local notation "Strict" => (habiroCohomologyComplex ⋙ DerivedCategory.Q)
local notation "P₀" => DerivedCategory.Plus.ι

section
local notation "M₀" => (ModuleCat Habiro : Type 1)
local notation "L₀" C => (lim : (C ⥤ M₀) ⥤ M₀)
variable {C C' : Type} [SmallCategory C] [SmallCategory C']

/-- The projections of the derived limit are compatible with chart arrows. -/
private theorem ccp_π_arrow (K : CochainComplex.Plus (C ⥤ M₀)) {c c' : C} (g : c ⟶ c') :
    DerivedCategory.Plus.ι.map (derivedLimitAt Habiro K c) ≫ DerivedCategory.Q.map
      (K.obj.asFunctor.map g) = DerivedCategory.Plus.ι.map (derivedLimitAt Habiro K c') := by
  let u (L : CochainComplex.Plus (C ⥤ M₀)) :
      (complexAt Habiro c).obj L ⟶ (complexAt Habiro c').obj L :=
    ObjectProperty.homMk (L.obj.asFunctor.map g)
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism (C ⥤ M₀)).RightResolution K))
  let I := (InjectiveObject.ι (C ⥤ M₀)).mapCochainComplexPlus.obj r.X₁
  let i : K ⟶ I := r.w
  have h : IsIso (DerivedCategory.Plus.Q.map ((complexAt Habiro c').map i)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso M₀) _
      ((HomologicalComplex.quasiIso_iff_evaluation i.hom).mp r.hw c')
  suffices derivedLimitAt Habiro K c ≫ DerivedCategory.Plus.Q.map (u K) =
      derivedLimitAt Habiro K c' from
    (DerivedCategory.Plus.ι.map_comp _ _).symm.trans (congrArg DerivedCategory.Plus.ι.map this)
  have hn : u K ≫ (complexAt Habiro c').map i = (complexAt Habiro c).map i ≫ u I :=
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => (i.hom.f n).naturality g)
  apply (cancel_mono (DerivedCategory.Plus.Q.map ((complexAt Habiro c').map i))).mp
  erw [Category.assoc, ← Functor.map_comp, hn, Functor.map_comp, ← Category.assoc,
    ← ccp349_at_nat i c, ← ccp349_at_nat i c', Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  apply (cancel_epi ((L₀ C).rightDerivedFunctorPlusUnit.app I)).mp
  erw [← Category.assoc, derivedLimitAt_unit, derivedLimitAt_unit, ← Functor.map_comp]
  exact congrArg DerivedCategory.Plus.Q.map (ObjectProperty.hom_ext _
    (HomologicalComplex.hom_ext _ _ fun n => limit.w (I.obj.X n) g))

end

section
variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ')

private def ccp_value (N : NaturalComparison) (x : Label R) :
    (P₀).obj (siteCohomology (chartAlgebras R)) ⟶ (Strict).obj (R.obj x.chart) :=
  (P₀).map (N.iso (chartAlgebras R) (chartAlgebras_surjectivePrecision R)).hom ≫
    (P₀).map (derivedLimitAt Habiro (cechDiagram (chartAlgebras R)) x) ≫
      DerivedCategory.Q.map ((ccp_stage_labelToRule R).app x)

private theorem ccp_arrow (N : NaturalComparison) :
    ccp_value R N ℓ ≫ (Strict).map (R.map g.base) = ccp_value R N ℓ' := by
  have h := (DerivedCategory.Q.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Q.map ((ccp_stage_labelToRule R).naturality g)).trans
      (DerivedCategory.Q.map_comp _ _))
  have hp := ccp_π_arrow (cechDiagram (chartAlgebras R)) g
  dsimp only [ccp_value]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.assoc _ (DerivedCategory.Q.map ((ccp_stage_labelToRule R).app ℓ)) _).trans
    ((congrArg (_ ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hp)))

/-- For an arbitrary map of charts, enlarge the target label to contain the images of
the source generators. Naturality for the two labelled arrows then gives the formula. -/
private theorem ccp_base (N : NaturalComparison) (x y : Label R) (f : x.chart ⟶ y.chart) :
    ccp_value R N x ≫ (Strict).map (R.map f) = ccp_value R N y := by
  classical
  let V := y.generators.val ∪ x.generators.val.image (R.map f).hom
  let z : Label R := ⟨y.chart, ⟨V, top_unique (y.generators.property.symm.trans_le
    (Algebra.adjoin_mono (show y.generators.val ⊆ V from Finset.subset_union_left)))⟩⟩
  let u : x ⟶ z := ⟨f, fun a ha => Finset.mem_union_right _
    (Finset.mem_image_of_mem (R.map f).hom ha)⟩
  let v : y ⟶ z := ⟨𝟙 _, by rw [R.map_id]; exact fun a ha => Finset.mem_union_left _ ha⟩
  have h : ccp_value R N y ≫ (Strict).map (R.map (𝟙 y.chart)) = ccp_value R N z :=
    ccp_arrow R v N
  rw [R.map_id, (Strict).map_id, Category.comp_id] at h
  exact (ccp_arrow R u N).trans h.symm

end

/- Retain the finite-precision equations in addition to the derived restriction,
so we can identify its action on the maps to the common nerve. -/
section
local notation "Q" => DerivedCategory.Plus.Q
variable {C B : Type} [SmallCategory C] [SmallCategory B] (U : B ⥤ C)
  (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)

local notation "Idx" => Functor.prod (Functor.prod U (𝟭 SimplexCategory)) (𝟭 ℕ+ᵒᵈ)
local notation "D'" => Idx ⋙ D

private theorem ccp_projected (E : (B × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (h : Idx ⋙ D = E) (x : B) :
    ∃ (p : PresentationRestriction D E)
      (v : (complexAt Habiro (U.obj x)).obj (cechDiagram D) ⟶
        (complexAt Habiro x).obj (cechDiagram E)),
      p.site.pull = ccp349_siteMap U D E h ∧
      p.cech.pull ≫ derivedLimitAt Habiro (cechDiagram E) x =
        derivedLimitAt Habiro (cechDiagram D) (U.obj x) ≫ (Q).map v ∧
      ∀ (a : ℕ) r, HEq (v.hom.f a ≫ projectDegree E x a r) (projectDegree D (U.obj x) a r) := by
  subst E
  obtain ⟨t, -, hd⟩ := ccp349_cech (D := D) U (Iso.refl _)
  obtain ⟨s, hs, hz⟩ := ccp349_site (Idx) D
  refine ⟨{
    U := U
    V := reindex (Idx) D
    site := s
    cech := t
    w := fun i => 𝟙 _
    coherent := fun f => (Category.comp_id _).trans (Category.id_comp _).symm
    levels := fun _ => 𝟙 _
    agrees := fun i => ?_
    allDegrees := hd }, ccp349_base t x, hs, ccp349_projection t x, fun a r =>
      heq_of_eq ((hd x a r).trans (Category.comp_id _))⟩
  · let W := op (EtaleChart.whole (D') i)
    have hw := congrArg (fun f => f.app W) hz
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hw
    refine (Category.comp_id _).trans ?_
    have hm := ((structureComplex D).obj.X 0).obj.map_id ((reindex (Idx) D).op.obj W)
    refine Eq.trans ?_ (congrArg (· ≫ _) hm.symm)
    refine Eq.trans ?_ (Category.id_comp _).symm
    exact ((Category.assoc _ _ (EtaleChart.sectionsWhole (D') i)).symm.trans
      (congrArg (· ≫ EtaleChart.sectionsWhole (D') i) hw)).symm

end

section

variable {C C' : Type} [SmallCategory C] [SmallCategory C'] (φ : C' ⥤ C) (R : C ⥤ SmoothZ)
local notation "V₀" => labelReindex φ R
local notation "D₀" => chartAlgebras R
local notation "D₁" => chartAlgebras (φ ⋙ R)

/-- The finite-level projections determine the chart map, by taking the residue at each
positive precision and then passing to the colimit over generating sets. -/
private theorem ccp_component (x : Label (φ ⋙ R))
    (v : ((complexAt Habiro ((V₀).obj x)).obj (cechDiagram D₀)).obj ⟶
      ((complexAt Habiro x).obj (cechDiagram D₁)).obj)
    (hv : ∀ (a : ℕ) r, v.f a ≫ projectDegree D₁ x a r =
      projectDegree D₀ ((V₀).obj x) a r) :
    v ≫ ccp_stage_chartCochainMap (φ ⋙ R) x = ccp_stage_chartCochainMap R ((V₀).obj x) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  by_cases hn : ∃ a : ℕ, (a : ℤ) = n
  · obtain ⟨a, rfl⟩ := hn
    let e := ((AltH).obj (habiroNerve.obj ((φ ⋙ R).obj x.chart))).extendXIso upNat (i := a) rfl
    apply (cancel_mono e.hom).mp
    have h := (Category.assoc (v.f a) ((ccp_stage_chartCochainMap (φ ⋙ R) x).f a) e.hom).trans
      (congrArg (v.f a ≫ ·) (ccp_stage_chartCochainMap_f (φ ⋙ R) x a))
    refine h.trans (Eq.trans ?_ (ccp_stage_chartCochainMap_f R ((V₀).obj x) a).symm)
    let i := Functor.whiskerRight (colimit.ι (stages habiroData ((φ ⋙ R).obj x.chart)) x.generators)
      (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙ forget₂ _ (ModuleCat.{0} Habiro))
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    refine congrArg (fun z => i.app (.mk a) z) ?_
    refine Subtype.ext (funext fun m => ?_)
    exact congrArg (levelResidue (φ ⋙ R) x (.mk a) m)
      (ConcreteCategory.congr_hom (hv a (OrderDual.toDual m.succPNat)) w)
  · have h0 : IsZero (((ChartSite.normalizedCochains (completedLevels D₀)).extend upNat).X n) :=
      HomologicalComplex.isZero_extend_X _ _ n fun i hi => hn ⟨i, hi⟩
    exact (h0.obj ((V₀).obj x)).eq_of_src _ _

private theorem ccp_compose {C : Type*} [Category* C] {X₁ X₂ Y₁ Y₂ Z₁ Z₂ W₁ W₂ : C} {a : X₁ ⟶ X₂}
    {b₁ : X₁ ⟶ Y₁} {b₂ : X₂ ⟶ Y₂} {a' : Y₁ ⟶ Y₂} {c₁ : Y₁ ⟶ Z₁} {c₂ : Y₂ ⟶ Z₂} {a'' : Z₁ ⟶ Z₂}
    {d₁ : Z₁ ⟶ W₁} {d₂ : Z₂ ⟶ W₂} {a₃ : W₁ ⟶ W₂} (h1 : a ≫ b₂ = b₁ ≫ a') (h2 : a' ≫ c₂ = c₁ ≫ a'')
    (h3 : a'' ≫ d₂ = d₁ ≫ a₃) : a ≫ b₂ ≫ c₂ ≫ d₂ = (b₁ ≫ c₁ ≫ d₁) ≫ a₃ := by
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc a', h2, Category.assoc, h3]
  simp only [Category.assoc]

/-- Paste the natural comparison with the projected restriction square and a map out of
the cochains which is compatible with the finite-level projections. -/
private theorem ccp_paste (N : NaturalComparison) {I J : Type}
    [SmallCategory I] [SmallCategory J] (U : J ⥤ I)
    (D : (I × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (D' : (J × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (eq : (U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ) ⋙ D = D')
    (h : SurjectivePrecision D) (h' : SurjectivePrecision D')
    (x : J) (Z : CochainComplex ModH ℤ)
    (f : ((complexAt Habiro (U.obj x)).obj (cechDiagram D)).obj ⟶ Z)
    (g : ((complexAt Habiro x).obj (cechDiagram D')).obj ⟶ Z)
    (hg : ∀ v : ((complexAt Habiro (U.obj x)).obj (cechDiagram D)).obj ⟶
        ((complexAt Habiro x).obj (cechDiagram D')).obj,
      (∀ (a : ℕ) r, HEq (v.f a ≫ projectDegree D' x a r) (projectDegree D (U.obj x) a r)) →
        v ≫ g = f) :
    DerivedCategory.Plus.ι.map (ccp349_siteMap U D D' eq) ≫
        DerivedCategory.Plus.ι.map (N.iso D' h').hom ≫
        DerivedCategory.Plus.ι.map (derivedLimitAt Habiro (cechDiagram D') x) ≫
        DerivedCategory.Q.map g =
      DerivedCategory.Plus.ι.map (N.iso D h).hom ≫
        DerivedCategory.Plus.ι.map (derivedLimitAt Habiro (cechDiagram D) (U.obj x)) ≫
        DerivedCategory.Q.map f := by
  obtain ⟨t, v, hs, hp, hk⟩ := ccp_projected U D D' eq x
  have hn' : ccp349_siteMap U D D' eq ≫ (N.iso D' h').hom = (N.iso D h).hom ≫ t.cech.pull :=
    (congrArg (· ≫ _) hs.symm).trans (N.natural D D' h h' t).symm
  have he := hg v.hom hk
  have h1 := (DerivedCategory.Plus.ι.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Plus.ι.map hn').trans (DerivedCategory.Plus.ι.map_comp _ _))
  have h2 := (DerivedCategory.Plus.ι.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Plus.ι.map hp).trans (DerivedCategory.Plus.ι.map_comp _ _))
  have h3 := (DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map he)
  exact ccp_compose h1 h2 (h3.trans (Category.comp_id _).symm) |>.trans (Category.comp_id _)

private theorem ccp_restrict_value (N : NaturalComparison) (x : Label (φ ⋙ R)) :
    (P₀).map (ccp349_siteMap (V₀) D₀ D₁ (PairedSite.towerReindex_chartAlgebras φ R)) ≫
      ccp_value (φ ⋙ R) N x = ccp_value R N ((V₀).obj x) := by
  refine ccp_paste N (V₀) D₀ D₁ (PairedSite.towerReindex_chartAlgebras φ R)
    (chartAlgebras_surjectivePrecision R) (chartAlgebras_surjectivePrecision (φ ⋙ R)) x _
    ((ccp_stage_labelToRule R).app ((V₀).obj x)) ((ccp_stage_labelToRule (φ ⋙ R)).app x) ?_
  intro v hv
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (ccp_component φ R x v (fun a r => eq_of_heq (hv a r))))

/-- Transport only the ring diagram and the label inclusion. This avoids
reducing the derived limits of two presentations of the same diagram. -/
private theorem ccp_restrict_transport (N : NaturalComparison) (S : C' ⥤ SmoothZ)
    (hs : φ ⋙ R = S) (L : Label S ⥤ Label R) (hl : HEq L (labelReindex φ R))
    (h : (L.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ) ⋙ chartAlgebras R = chartAlgebras S)
    (x : Label S) :
    HEq ((P₀).map (ccp349_siteMap L (chartAlgebras R) (chartAlgebras S) h) ≫
      ccp_value S N x) (ccp_value R N (L.obj x)) := by
  subst S
  obtain rfl := eq_of_heq hl
  exact heq_of_eq (ccp_restrict_value φ R N x)

end

local notation "ER(" A ")" => etaleRings X(A)

private def ccp_struct (A : SmoothZ) (x : Label (ER(A))) : A ⟶ (ER(A)).obj x.chart :=
  ObjectProperty.homMk (Spec.preimage (labelChart x).hom)

private theorem ccp_whole (A : SmoothZ) :
    ∃ x : Label (ER(A)), IsIso (labelChart x).hom ∧ IsIso (ccp_struct A x) := by
  obtain ⟨x, h⟩ := exists_label_isIso (X := X(A)) (ChartSite.AffineEtale.whole A.obj)
    (inferInstance : IsIso (𝟙 (Spec A.obj)))
  exact ⟨x, h, ccp349_base_iso (R := A) (S := (ER(A)).obj x.chart) (labelChart x).hom h⟩

private theorem ccp_whole_arrow (A : SmoothZ) (x y : Label (ER(A)))
    (hx : IsIso (labelChart x).hom) :
    ∃ g : x.chart ⟶ y.chart, ccp_struct A x ≫ (ER(A)).map g = ccp_struct A y := by
  let E := (equivSmallModel.{0} ((X(A)).obj.AffineEtaleᵒᵖ)).inverse
  let f := (labelChart y).hom ≫ inv (labelChart x).hom
  let t : labelChart y ⟶ labelChart x := MorphismProperty.CostructuredArrow.homMk
    (Spec.preimage f).op trivial (by
      refine (congrArg (· ≫ (labelChart x).hom) (Spec.map_preimage f)).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg ((labelChart y).hom ≫ ·)
        (IsIso.inv_hom_id (labelChart x).hom)).trans (Category.comp_id _)))
  let g : x.chart ⟶ y.chart := E.preimage t.op
  refine ⟨g, ObjectProperty.hom_ext _ ?_⟩
  have hw : Spec.preimage (labelChart x).hom ≫ (E.map g).unop.left.unop =
      Spec.preimage (labelChart y).hom := by
    apply Spec.map_injective
    erw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact EtaleChart.affineEtale_w (E.map g).unop
  exact hw

private theorem ccp_affine (N : NaturalComparison) (A : SmoothZ) :
    ∃ e : DerivedCategory.Plus.ι.obj (cohomology X(A)) ≅ (Strict).obj A, ∀ y : Label (ER(A)),
      e.hom ≫ (Strict).map (ccp_struct A y) = ccp_value (ER(A)) N y := by
  obtain ⟨x, hx, hu⟩ := ccp_whole A
  have hv : IsIso (ccp_value (ER(A)) N x) :=
    IsIso.comp_isIso' ((P₀).map_isIso (N.iso (diagram X(A))
      (chartAlgebras_surjectivePrecision (ER(A)))).hom)
      (IsIso.comp_isIso' (labelProjection_isIso x hx) (ccp_stage_label_iso (ER(A)) x))
  let i := asIso ((Strict).map (ccp_struct A x))
  refine ⟨(@asIso _ _ _ _ (ccp_value (ER(A)) N x) hv) ≪≫ i.symm, fun y => ?_⟩
  obtain ⟨g, hg⟩ := ccp_whole_arrow A x y hx
  have h : i.inv ≫ (Strict).map (ccp_struct A y) = (Strict).map ((ER(A)).map g) :=
    (Iso.inv_comp_eq i).mpr ((congrArg (Strict).map hg.symm).trans ((Strict).map_comp _ _))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (ccp_base (ER(A)) N x y g))

/-- For the trivial topology the unit of a model is a quasi-isomorphism at every chart. -/
private theorem ccp_unit_isIso {C : Type*} [Category* C] {F : Cᵒᵖ ⥤ CochainComplex ModH ℤ}
    (M : HyperModel ⊥ F) (c : Cᵒᵖ) : IsIso (DerivedCategory.Q.map (M.unit.app c)) := by
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hs (P : Cᵒᵖ ⥤ ModH) : Presheaf.IsSheaf ⊥ P := Presheaf.isSheaf_bot P
  have hW := M.isLocal n
  obtain ⟨g, hg⟩ := (hW _ (hs _)).2 (𝟙 (homologyPresheaf F n))
  have hg' : g ≫ Functor.whiskerRight M.unit (HomologicalComplex.homologyFunctor _ _ n) =
      𝟙 (homologyPresheaf M.val n) := by
    refine (hW _ (hs _)).1 ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  exact ⟨g.app c, congrArg (fun t => t.app c) hg, congrArg (fun t => t.app c) hg'⟩

private def ccp_toWhole (A : SmoothZ) (U : (X(A)).obj.AffineEtale) : U ⟶ ChartSite.AffineEtale.whole A.obj :=
  MorphismProperty.CostructuredArrow.homMk (Spec.preimage U.hom).op trivial
    ((Category.comp_id _).trans (Spec.map_preimage _))

/-- Evaluate a model on a terminal chart. The opposite chart is initial, so
its projection computes the limit, compatibly with every other projection. -/
private theorem ccp_model {C : Type*} [Category* C]
    [HasLimitsOfShape Cᵒᵖ (CochainComplex ModH ℤ)] (G : Cᵒᵖ ⥤ CochainComplex ModH ℤ)
    (W : C) (t : ∀ U : C, U ⟶ W) (ht : IsTerminal W)
    {Z : DerivedCategory ModH} (e : Z ≅ DerivedCategory.Q.obj (G.obj (op W)))
    (M : HyperModel ⊥ G) :
    ∃ s : Z ≅ M.sections, ∀ U : C,
      (e.hom ≫ DerivedCategory.Q.map (G.map (t U).op)) ≫
        DerivedCategory.Q.map (M.unit.app (op U)) =
      s.hom ≫ DerivedCategory.Q.map (limit.π M.val (op U)) := by
  have hp := isIso_π_of_isInitial (initialOpOfTerminal ht) M.val
  let j := DerivedCategory.Q.mapIso (@asIso _ _ _ _ (limit.π M.val (op W)) hp)
  let k := @asIso _ _ _ _ (DerivedCategory.Q.map (M.unit.app (op W))) (ccp_unit_isIso M _)
  refine ⟨e ≪≫ k ≪≫ j.symm, fun U => ?_⟩
  have h : j.inv ≫ DerivedCategory.Q.map (limit.π M.val (op U)) =
      DerivedCategory.Q.map (M.val.map (t U).op) :=
    (Iso.inv_comp_eq j).mpr ((congrArg DerivedCategory.Q.map (limit.w M.val (t U).op).symm).trans
      (DerivedCategory.Q.map_comp _ _))
  have hn := (DerivedCategory.Q.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Q.map (M.unit.naturality (t U).op)).trans
      (DerivedCategory.Q.map_comp _ _))
  let π := DerivedCategory.Q.map (limit.π M.val (op U))
  have hu := hn.trans (congrArg (k.hom ≫ ·) h.symm)
  exact (Category.assoc e.hom _ _).trans
    ((congrArg (e.hom ≫ ·) (hu.trans (Category.assoc k.hom j.inv π).symm)).trans
      (Category.assoc e.hom (k.hom ≫ j.inv) π).symm)

private def ccp_terminal (A : SmoothZ) :
    IsTerminal (ChartSite.AffineEtale.whole A.obj) :=
  IsTerminal.ofUniqueHom (ccp_toWhole A) (by
    intro U g
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Quiver.Hom.unop_inj
    apply Spec.map_injective
    exact (Category.comp_id _).symm.trans ((EtaleChart.affineEtale_w g).trans
      (Spec.map_preimage U.hom).symm))

private theorem ccp_at_whole {C D : Type*} [Category* C] [Category* D]
    (G : Cᵒᵖ ⥤ D) (W : C) (t : ∀ U : C, U ⟶ W) (ht : IsTerminal W)
    {Z : D} (f : Z ⟶ G.obj (op W)) : f = f ≫ G.map (t W).op := by
  rw [ht.hom_ext (t W) (𝟙 W), op_id, G.map_id, Category.comp_id]

private theorem ccp_projection (N : NaturalComparison) (A : SmoothZ)
    (e : DerivedCategory.Plus.ι.obj (cohomology X(A)) ≅ (Strict).obj A)
    (he : ∀ y : Label (ER(A)), e.hom ≫ (Strict).map (ccp_struct A y) = ccp_value (ER(A)) N y) :
    ∃ c, IsChartProjection X(A) c ∧ e.hom = c (ChartSite.AffineEtale.whole A.obj) := by
  let p := forgetGenerators X(A)
  let k : (labelComplex X(A)).obj.asFunctor ⟶ p ⋙ chartRule X(A) := ccp_stage_labelToRule (ER(A))
  let κ : labelFunctor X(A) ≅ p ⋙ chartRule X(A) ⋙ DerivedCategory.Q :=
    @asIso _ _ _ _ (Functor.whiskerRight k DerivedCategory.Q)
      ((NatTrans.isIso_iff_isIso_app _).mpr (ccp_stage_label_iso (ER(A))))
  let h := chartAlgebras_surjectivePrecision (ER(A))
  obtain ⟨ν, hν, hu⟩ := N.unit (diagram X(A)) h
  let W : (X(A)).obj.AffineEtale := ChartSite.AffineEtale.whole A.obj
  let e' : (P₀).obj (cohomology X(A)) ≅ DerivedCategory.Q.obj ((chartRule X(A)).obj (op W)) := e
  refine ⟨fun U => e'.hom ≫ DerivedCategory.Q.map ((chartRule X(A)).map (ccp_toWhole A U).op),
    ⟨ν, N.iso (diagram X(A)) h, κ, hν, hu, he, ?_⟩, ?_⟩
  · exact ccp_model (chartRule X(A)) W (ccp_toWhole A) (ccp_terminal A) e'
  · exact ccp_at_whole (chartRule X(A) ⋙ DerivedCategory.Q) W (ccp_toWhole A)
      (ccp_terminal A) e'.hom

private theorem ccp_restriction_eq (F : Fin 2 ⥤ SmoothZ) (i : Fin 2) :
    restriction F i = ccp349_siteMap (labels F i) (chartAlgebras (rings F))
      (chartAlgebras (ER(F.obj i))) (indices_diagram F i) := by rfl

private theorem ccp_end (F : Fin 2 ⥤ SmoothZ) (i : Fin 2)
    (N : NaturalComparison) (x : Label (ER(F.obj i))) :
    (P₀).map (restriction F i) ≫ ccp_value (ER(F.obj i)) N x =
      ccp_value (rings F) N ((labels F i).obj x) := by
  have h := ccp_restrict_transport (charts F i) (rings F) N (ER(F.obj i)) rfl
    (labels F i) HEq.rfl (indices_diagram F i) x
  exact (congrArg (fun f => (P₀).map f ≫ ccp_value (ER(F.obj i)) N x)
    (ccp_restriction_eq F i)).trans (eq_of_heq h)

private theorem ccp_pair (F : Fin 2 ⥤ SmoothZ) (N : NaturalComparison)
    (x : Label (ER(F.obj 0))) (y : Label (ER(F.obj 1)))
    (u : (ER(F.obj 0)).obj x.chart ⟶ (ER(F.obj 1)).obj y.chart)
    (hu : F.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) ≫ ccp_struct (F.obj 1) y =
      ccp_struct (F.obj 0) x ≫ u) :
    (P₀).map (restriction F 1) ≫ ccp_value (ER(F.obj 1)) N y =
      (P₀).map (restriction F 0) ≫ ccp_value (ER(F.obj 0)) N x ≫ (Strict).map u := by
  let g : (charts F 0).obj x.chart ⟶ (charts F 1).obj y.chart :=
    InducedCategory.homMk ⟨homOfLE (show (0 : Fin 2) ≤ 1 by decide), u, hu⟩
  have h := ccp_base (rings F) N ((labels F 0).obj x) ((labels F 1).obj y) g
  exact (ccp_end F 1 N y).trans (h.symm.trans
    ((congrArg (· ≫ (Strict).map u) (ccp_end F 0 N x).symm).trans (Category.assoc _ _ _)))

/- Across the pair of whole charts the substitution has structure square
u₀ ≫ f = φ ≫ u₁. Both horizontal restrictions evaluate by the same comparison. -/
private theorem ccp_cross (N : NaturalComparison) {A B : SmoothZ} (φ : A ⟶ B)
    (x : Label (ER(A))) (y : Label (ER(B))) (hx : IsIso (ccp_struct A x)) :
    (P₀).map (crisPullbackUncompleted φ) ≫ ccp_value (ER(B)) N y =
      ccp_value (ER(A)) N x ≫ (Strict).map (inv (ccp_struct A x) ≫ φ ≫ ccp_struct B y) := by
  let F := ComposableArrows.mk₁ φ
  let u := inv (ccp_struct A x) ≫ φ ≫ ccp_struct B y
  have h := ccp_pair F N x y u
    (IsIso.hom_inv_id_assoc (ccp_struct A x) (φ ≫ ccp_struct B y)).symm
  have hi := restriction_zero_isIso F
  have hr : restriction F 0 ≫ crisPullbackUncompleted φ = restriction F 1 :=
    IsIso.hom_inv_id_assoc _ _
  have h4 := ((P₀).map_comp _ _).symm.trans (congrArg (P₀).map hr)
  apply (cancel_epi ((P₀).map (restriction F 0))).mp
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ccp_value (ER(B)) N y) h4).trans h)

private theorem ccp_natural (N : NaturalComparison)
    (e : ∀ A : SmoothZ, DerivedCategory.Plus.ι.obj (cohomology X(A)) ≅ (Strict).obj A)
    (he : ∀ A (y : Label (ER(A))), (e A).hom ≫ (Strict).map (ccp_struct A y) =
      ccp_value (ER(A)) N y) {A B : SmoothZ} (φ : A ⟶ B) :
    (P₀).map (crisPullbackUncompleted φ) ≫ (e B).hom = (e A).hom ≫ (Strict).map φ := by
  obtain ⟨x, -, hx⟩ := ccp_whole A
  obtain ⟨y, -, hy⟩ := ccp_whole B
  apply (cancel_mono ((Strict).map (ccp_struct B y))).mp
  erw [Category.assoc, he B y, ccp_cross N φ x y hx, ← he A x, Category.assoc, ← (Strict).map_comp,
    IsIso.hom_inv_id_assoc, (Strict).map_comp φ, Category.assoc]
  rfl

end

end CrisPullback

/-- Paper: Complete Theorem I.2.1.2.1, p. 56 (pullbacks).
A simultaneous choice of the uncompleted affine equivalences. Their composites
with the strict model comparison are the whole-chart values of the Chapter 2
comparison, and they intertwine the two restrictions above with the Habiro maps. -/
theorem exists_crisPullback_comparison :
    ∃ ε : ∀ A : SmoothZ, DerivedCategory.Plus.ι.obj (cohomology X(A)) ≅
        habiroCohomology.obj A,
      (∀ A : SmoothZ, ∃ c, IsChartProjection X(A) c ∧
        (ε A).hom ≫ Masullo.Complete.UncompletedCrystalline.strictIso.hom.app A =
          c (ChartSite.AffineEtale.whole A.obj)) ∧
      ∀ (A B : SmoothZ) (φ : A ⟶ B),
        DerivedCategory.Plus.ι.map (crisPullbackUncompleted φ) ≫ (ε B).hom =
          (ε A).hom ≫ habiroCohomology.map φ := by
  obtain ⟨N⟩ := PairedSite.nonempty_naturalComparison
  choose e he using ccp_affine N
  let i := Masullo.Complete.UncompletedCrystalline.strictIso
  refine ⟨fun A => e A ≪≫ (i.app A).symm, fun A => ?_, fun A B φ => ?_⟩
  · obtain ⟨c, hc, h⟩ := ccp_projection N A (e A) (he A)
    refine ⟨c, hc, ?_⟩
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (i.app A).inv_hom_id).trans
      ((Category.comp_id _).trans h))
  · simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv]
    rw [← Category.assoc, ccp_natural N e he φ, Category.assoc, i.inv.naturality,
      Category.assoc]

/-- Paper: Complete Theorem I.2.1.2.1, p. 56 (pullbacks).
Restriction along the identity gives the identity on uncompleted cohomology. -/
theorem crisPullbackUncompleted_id (A : SmoothZ) :
    crisPullbackUncompleted (𝟙 A) = 𝟙 _ := by
  obtain ⟨ε, -, hε⟩ := exists_crisPullback_comparison
  apply DerivedCategory.Plus.ι.map_injective
  apply (cancel_mono (ε A).hom).mp
  rw [hε, habiroCohomology.map_id, DerivedCategory.Plus.ι.map_id, Category.id_comp,
    Category.comp_id]

/-- Paper: Complete Theorem I.2.1.2.1, p. 56 (pullbacks).
The restrictions for two composable ring maps compose on uncompleted cohomology. -/
theorem crisPullbackUncompleted_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    crisPullbackUncompleted (φ ≫ ψ) =
      crisPullbackUncompleted φ ≫ crisPullbackUncompleted ψ := by
  obtain ⟨ε, -, hε⟩ := exists_crisPullback_comparison
  apply DerivedCategory.Plus.ι.map_injective
  apply (cancel_mono (ε C).hom).mp
  rw [hε, habiroCohomology.map_comp, DerivedCategory.Plus.ι.map_comp, Category.assoc,
    hε, ← Category.assoc, ← hε A B φ, Category.assoc]

/-- Paper: Complete Proposition I.3.2.1.3, p. 84 (first comparison, proof).
The pullback on completed site cohomology is uniquely determined under the maps
from uncompleted cohomology. This uses `completedSiteCohomology_isCompletion` at
both ends. -/
theorem existsUnique_crisPullback (φ : A ⟶ B) :
    ∃! f : DerivedCategory.Plus.ι.obj (completedSiteCohomology X(A)) ⟶
        DerivedCategory.Plus.ι.obj (completedSiteCohomology X(B)),
      DerivedCategory.Plus.ι.map (completionMap X(A)) ≫ f =
        DerivedCategory.Plus.ι.map (crisPullbackUncompleted φ) ≫
          DerivedCategory.Plus.ι.map (completionMap X(B)) := by
  have h := bijective_precomp_of_taylor_reduction
    (completedSiteCohomology_isCompletion X(A)).2 (completedSiteCohomology_isCompletion X(B)).1
  obtain ⟨f, hf⟩ := h.surjective (DerivedCategory.Plus.ι.map (crisPullbackUncompleted φ) ≫
    DerivedCategory.Plus.ι.map (completionMap X(B)))
  exact ⟨f, hf, fun g hg => h.injective (hg.trans hf.symm)⟩

/-- Paper: Complete Proposition I.3.2.1.3, p. 84.
The map on `RΓ(Cris_q(Spec A), Ô)` induced by `φ`, defined by completing the
restriction of sections on the chart pairs. As in `completedSiteCohomology_affine`,
we work in `D(ℋ)` on the underlying objects of the completed comparison. -/
@[expose] def crisPullback (φ : A ⟶ B) :
    DerivedCategory.Plus.ι.obj (completedSiteCohomology X(A)) ⟶
      DerivedCategory.Plus.ι.obj (completedSiteCohomology X(B)) :=
  (existsUnique_crisPullback φ).exists.choose

/-- Paper: Complete Proposition I.3.2.1.3, p. 84.
Compatibility with the map induced by `O → Ô`. -/
theorem completionMap_crisPullback (φ : A ⟶ B) :
    DerivedCategory.Plus.ι.map (completionMap X(A)) ≫ crisPullback φ =
      DerivedCategory.Plus.ι.map (crisPullbackUncompleted φ) ≫
        DerivedCategory.Plus.ι.map (completionMap X(B)) := by
  exact (existsUnique_crisPullback φ).exists.choose_spec

/-- Paper: Complete Proposition I.3.2.1.3, p. 84.
The pullback along the identity is the identity. -/
theorem crisPullback_id (A : SmoothZ) : crisPullback (𝟙 A) = 𝟙 _ := by
  refine (existsUnique_crisPullback (𝟙 A)).unique (completionMap_crisPullback _) ?_
  rw [crisPullbackUncompleted_id, DerivedCategory.Plus.ι.map_id, Category.id_comp,
    Category.comp_id]

/-- Paper: Complete Proposition I.3.2.1.3, p. 84.
Pullback is covariant in homomorphisms of smooth `ℤ`-algebras. -/
theorem crisPullback_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    crisPullback (φ ≫ ψ) = crisPullback φ ≫ crisPullback ψ := by
  refine (existsUnique_crisPullback (φ ≫ ψ)).unique (completionMap_crisPullback _) ?_
  rw [← Category.assoc, completionMap_crisPullback, Category.assoc, completionMap_crisPullback,
    crisPullbackUncompleted_comp, DerivedCategory.Plus.ι.map_comp, Category.assoc]

section

private theorem sw339_00_square {R S U V : CommRingCat.{0}} {φ : R ⟶ S} {u : U ⟶ V}
    {f : Spec U ⟶ Spec R} {g : Spec V ⟶ Spec S}
    (h : IsPullback (Spec.map u) g f (Spec.map φ)) :
    φ ≫ Spec.preimage g = Spec.preimage f ≫ u := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
  exact h.w.symm

private theorem sw339_00_baseChange (φ : A ⟶ B) (L : Label (etaleRings X(A))) :
    ∃ (M : Label (etaleRings X(B))) (u : (labelChart L).left.unop ⟶ (labelChart M).left.unop),
      IsPullback (Spec.map u) (labelChart M).hom (labelChart L).hom (Spec.map φ.hom) := by
  let f : A.obj ⟶ (labelChart L).left.unop := Spec.preimage (labelChart L).hom
  have hf : Spec.map f = (labelChart L).hom := Spec.map_preimage _
  have hp := isPullback_SpecMap_pushout f φ.hom
  rw [hf] at hp
  have he : Etale (Spec.map (Limits.pushout.inr f φ.hom)) :=
    MorphismProperty.of_isPullback (P := @Etale) hp (labelChart L).prop
  let W := @Scheme.AffineEtale.mk (Spec B.obj) (Limits.pushout f φ.hom)
    (Spec.map (Limits.pushout.inr f φ.hom)) he
  obtain ⟨M, ⟨e⟩⟩ := exists_label (X := X(B)) W
  let i : (labelChart M).left ≅ W.left :=
    ⟨e.hom.left, e.inv.left, congrArg (fun m : labelChart M ⟶ labelChart M => m.left) e.hom_inv_id,
      congrArg (fun m : W ⟶ W => m.left) e.inv_hom_id⟩
  refine ⟨M, Limits.pushout.inl f φ.hom ≫ e.hom.left.unop, ?_⟩
  refine hp.of_iso' (Scheme.Spec.mapIso i) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Spec.map_comp (Limits.pushout.inl f φ.hom) e.hom.left.unop).symm.trans
      (Category.comp_id _).symm
  · exact (ChartSite.EtaleChart.affineEtale_w e.hom).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

end

/-- Paper: Complete Theorem I.2.1.2.1, p. 56 (pullbacks).
Every source chart occurs in a pair over `Spec φ`. Take its affine étale base change
and enlarge a generating set by the images of the original generators. The arrow
in the joint diagram then acts by the corresponding substitutions in all degrees. -/
theorem crisPullback_chart (φ : A ⟶ B) (L : Label (etaleRings X(A))) :
    let F := ComposableArrows.mk₁ φ
    ∃ (M : Label (etaleRings X(B))) (g : (labels F 0).obj L ⟶ (labels F 1).obj M),
      IsPullback (Spec.map ((rings F).map g.base).hom) (labelChart M).hom
        (labelChart L).hom (Spec.map φ.hom) := by
  classical
  intro F
  obtain ⟨M, u, hu⟩ := sw339_00_baseChange φ L
  let G := M.generators.val ∪ L.generators.val.image u
  have hG : G ∈ generatingSets ((etaleRings X(B)).obj M.chart).obj :=
    top_unique (M.generators.property.symm.trans_le
      (Algebra.adjoin_mono (show M.generators.val ⊆ G from Finset.subset_union_left)))
  let N : Label (etaleRings X(B)) := ⟨M.chart, G, hG⟩
  let r : (etaleRings X(A)).obj L.chart ⟶ (etaleRings X(B)).obj M.chart :=
    ObjectProperty.homMk u
  have hw := sw339_00_square (R := A.obj) (S := B.obj) (φ := φ.hom) (u := u)
    (f := (labelChart L).hom) (g := (labelChart M).hom) hu
  let k : (charts F 0).obj L.chart ⟶ (charts F 1).obj N.chart :=
    InducedCategory.homMk ⟨homOfLE (show (0 : Fin 2) ≤ 1 by decide), r,
      ObjectProperty.hom_ext _ hw⟩
  exact ⟨N, ⟨k, fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem u hx)⟩, hu⟩

/-! ### Completing the affine comparison -/

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, equation (I.3.2.1.4), clause `c1`.
Choose the equivalence of `completedSiteCohomology_affine` by its unique extension
property for the simultaneous uncompleted comparisons. The objectwise existential
of `completedSiteCohomology_affine` alone does not specify a natural choice. -/
@[expose] def completedCrisAffineIso (A : SmoothZ) :
    DerivedCategory.Plus.ι.obj (completedSiteCohomology X(A)) ≅ qOmega.obj A :=
  (completedSiteCohomology_iso X(A) (habiroCohomology.obj A)
    (exists_crisPullback_comparison.choose A)).exists.choose

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, clause `c1`.
The defining compatibility of `completedSiteCohomology_affine` for this choice. -/
theorem completedCrisAffineIso_completion (A : SmoothZ) :
    DerivedCategory.Plus.ι.map (completionMap X(A)) ≫ (completedCrisAffineIso A).hom =
      (exists_crisPullback_comparison.choose A).hom ≫
        taylorCompletionUnit.app (habiroCohomology.obj A) := by
  exact (completedSiteCohomology_iso X(A) (habiroCohomology.obj A)
    (exists_crisPullback_comparison.choose A)).exists.choose_spec

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, clause `c2`
(`1:prop:hab-taylor`, `1:eq:taylor-cohomology`).
The first equivalence of (I.3.2.1.4) intertwines pullback on the completed site
with the intrinsic q-de Rham map for every homomorphism of smooth `ℤ`-algebras. -/
theorem completedCrisAffineIso_natural (φ : A ⟶ B) :
    crisPullback φ ≫ (completedCrisAffineIso B).hom =
      (completedCrisAffineIso A).hom ≫ qOmega.map φ := by
  have hc := taylorCompletion_complete (isTaylorCompletion_obj (habiroCohomology.obj B))
    (algebraMap (Polynomial ℤ) Habiro h) (Ideal.mem_span_singleton_self _)
  have hinj : Function.Injective (fun f : DerivedCategory.Plus.ι.obj
      (completedSiteCohomology X(A)) ⟶ qOmega.obj B =>
      DerivedCategory.Plus.ι.map (completionMap X(A)) ≫ f) :=
    (bijective_precomp_of_taylor_reduction (completedSiteCohomology_isCompletion X(A)).2
      hc).injective
  apply hinj
  simp only [← Category.assoc, completionMap_crisPullback, completedCrisAffineIso_completion]
  erw [Category.assoc, completedCrisAffineIso_completion, ← Category.assoc,
    exists_crisPullback_comparison.choose_spec.2 A B φ, Category.assoc, Category.assoc]
  exact congrArg ((exists_crisPullback_comparison.choose A).hom ≫ ·)
    (taylorCompletionUnit.naturality (habiroCohomology.map φ))

section CompletedScalars

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1) ⋙
  DerivedCategory.Q
local notation "resD" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)

/-- Paper: Complete Proposition I.3.2.1.3, p. 84 (proof, common representative).
The map in `D(Ŝ)` of the common normalized complexes, induced by substitution. -/
@[expose] def crisPullbackHat (φ : A ⟶ B) :
    (Affine.cochains ⋙ Qh).obj A ⟶ (Affine.cochains ⋙ Qh).obj B :=
  (Affine.cochains ⋙ Qh).map φ

/-- Paper: Complete Proposition I.3.2.1.3, p. 84 (proof, common representative).
In `D(Ŝ)` the pullback is represented by the normalized map on the common
completed presentations. Restricting this map along `ℋ → Ŝ` gives `crisPullback`
under the first comparison followed by the common representative comparison. -/
theorem crisPullback_completedScalars (φ : A ⟶ B) :
    let e := completedComparison ≪≫ restrictCochainsIso.symm
    crisPullback φ ≫ ((completedCrisAffineIso B) ≪≫ e.app B).hom =
      ((completedCrisAffineIso A) ≪≫ e.app A).hom ≫
        (resD).map (crisPullbackHat φ) := by
  intro e
  erw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, completedCrisAffineIso_natural,
    Category.assoc, Category.assoc]
  exact congrArg ((completedCrisAffineIso A).hom ≫ ·) (e.hom.naturality φ)

end CompletedScalars

section

private theorem sw339_00_preimage_ne_zero {R U : CommRingCat.{0}} (f : Spec U ⟶ Spec R)
    (hf : IsIso f) {x : R} (hx : x ≠ 0) : (Spec.preimage f).hom x ≠ 0 := by
  have hi : Spec.preimage f ≫ Spec.preimage (inv f) = 𝟙 R := by
    rw [← Spec.preimage_comp, IsIso.inv_hom_id, Spec.preimage_id]
  have he : (Spec.preimage (inv f)).hom ((Spec.preimage f).hom x) = x :=
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom hi) x
  intro h
  rw [h, map_zero] at he
  exact hx he.symm

private theorem sw339_00_kills {R S U V : CommRingCat.{0}} {φ : R ⟶ S} {u : U ⟶ V}
    {f : Spec U ⟶ Spec R} {g : Spec V ⟶ Spec S}
    (h : IsPullback (Spec.map u) g f (Spec.map φ)) {x : R} (hx : φ.hom x = 0) :
    u.hom ((Spec.preimage f).hom x) = 0 := by
  have he : u.hom ((Spec.preimage f).hom x) = (Spec.preimage g).hom (φ.hom x) :=
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (sw339_00_square h).symm) x
  rw [he, hx, map_zero]

end

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, clause `c2`.
Joint non-vacuity at evaluation at zero on the integral line. There is a pair of
whole charts in the joint site whose coordinate map kills a nonzero generator.
The same homomorphism occurs in the completed comparison square. -/
theorem crisPullback_line_witness :
    ∃ (A B : SmoothZ) (a : A.obj ≃+* Polynomial ℤ) (b : B.obj ≃+* ℤ) (φ : A ⟶ B),
      (∀ x, b (φ.hom.hom x) = Polynomial.eval 0 (a x)) ∧
      ¬ Function.Injective φ.hom.hom ∧
      (let F := ComposableArrows.mk₁ φ
       ∃ (L : Label (etaleRings X(A))) (M : Label (etaleRings X(B)))
         (g : (labels F 0).obj L ⟶ (labels F 1).obj M),
         IsIso (labelChart L).hom ∧ IsIso (labelChart M).hom ∧
         ∃ x ∈ L.generators.val, x ≠ 0 ∧ ((rings F).map g.base).hom.hom x = 0) ∧
      crisPullback φ ≫ (completedCrisAffineIso B).hom =
        (completedCrisAffineIso A).hom ≫ qOmega.map φ := by
  classical
  obtain ⟨A, B, a, b, φ, _, _, _, _, hφ, -⟩ := stage_line_witness
  let x := a.symm Polynomial.X
  have hx : x ≠ 0 := by
    intro h
    exact Polynomial.X_ne_zero (R := ℤ)
      ((a.apply_symm_apply Polynomial.X).symm.trans ((congrArg a h).trans (map_zero a)))
  have h0 : φ.hom.hom x = 0 := by
    apply b.injective
    rw [hφ, map_zero]
    simp only [x, a.apply_symm_apply, Polynomial.eval_X]
  refine ⟨A, B, a, b, φ, hφ, fun hi => hx (hi (h0.trans (map_zero φ.hom.hom).symm)), ?_,
    completedCrisAffineIso_natural φ⟩
  intro F
  obtain ⟨L, hL⟩ := exists_label_isIso (X := X(A)) (ChartSite.AffineEtale.whole A.obj)
    (inferInstance : IsIso (𝟙 (Spec A.obj)))
  let f : Spec (labelChart L).left.unop ⟶ Spec A.obj := (labelChart L).hom
  let y := (Spec.preimage f).hom x
  let G := insert y L.generators.val
  have hG : G ∈ generatingSets ((etaleRings X(A)).obj L.chart).obj :=
    top_unique (L.generators.property.symm.trans_le
      (Algebra.adjoin_mono (show L.generators.val ⊆ G from Finset.subset_insert _ _)))
  let N : Label (etaleRings X(A)) := ⟨L.chart, G, hG⟩
  obtain ⟨M, g, hg⟩ := crisPullback_chart φ N
  refine ⟨N, M, g, hL, hg.isIso_snd_of_isIso hL, y, Finset.mem_insert_self _ _,
    sw339_00_preimage_ne_zero f hL hx, ?_⟩
  exact sw339_00_kills (φ := φ.hom) (u := ((rings F).map g.base).hom)
    (f := f) (g := (labelChart M).hom) hg h0

end Masullo.Complete.CrystallineSite
