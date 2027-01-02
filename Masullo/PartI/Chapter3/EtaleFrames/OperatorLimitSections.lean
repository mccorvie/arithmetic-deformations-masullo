module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsSite_Sheafification
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalCoverPullbackCompatibility
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactCompositionQhComparison

/-!
# Cover sections and change of site

Paper: Complete I.3.5.3.1, pp. 102–103. Compare the section diagram used in
cover descent with the restriction of the derived presheaf. We work in the
derived category of diagrams on the receiving index category throughout.
The comparison of the two maps follows from the universal property of the
right derived functor applied to the composite with direct image.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta

open CategoryTheory Limits DerivedCategory Stacks.DerivedFunctor
open Stacks.Cohomology.SiteCohomologyPresheaf
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck

local notation "D" F:max => Functor.mapDerivedCategory F
local notation "H" F:max => Functor.mapHomotopyCategory F (ComplexShape.up ℤ)
local notation "T" F:max => totalRightDerived F
local notation "η" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
local notation "β" F:max => Iso.inv (Functor.mapDerivedCategoryFactorsh F)
local notation "μ" a:max => NatTrans.mapHomotopyCategory a (ComplexShape.up ℤ)
local notation "cmp" F:max G:max => Functor.mapDerivedCategoryCompIso F G

section Exact

variable {X Y Z : Type 2} [Category.{1} X] [Category.{1} Y] [Category.{1} Z]
    [Abelian X] [Abelian Y] [Abelian Z]

private theorem homotopyComp_id (F : X ⥤ Y) (G : Y ⥤ Z)
    [F.Additive] [G.Additive] (K : HomotopyCategory X (.up ℤ)) :
    (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app K = 𝟙 _ := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  exact (HomotopyCategory.quotient _ _).map_id _

variable (F : X ⥤ Y) (G : Y ⥤ Z) [F.Additive] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Apply an exact functor to a comparison map, keeping its source on the homotopy category. -/
private def step
    {K : HomotopyCategory Y (.up ℤ)} {M : DerivedCategory Y} (f : Qh.obj K ⟶ M) :
    Qh.obj ((H G).obj K) ⟶ (D G).obj M :=
  (β G).app K ≫ (D G).map f

private theorem step_map {K : HomotopyCategory Y (.up ℤ)} {M N : DerivedCategory Y}
    (f : Qh.obj K ⟶ M) (g : M ⟶ N) :
    step G f ≫ (D G).map g = step G (f ≫ g) := by
  rw [step, step, Category.assoc, Functor.map_comp]

private theorem step_Qh {K L : HomotopyCategory Y (.up ℤ)} {N : DerivedCategory Y}
    (f : K ⟶ L) (g : Qh.obj L ⟶ N) :
    step G (Qh.map f ≫ g) = Qh.map ((H G).map f) ≫ step G g := by
  rw [step, step, Functor.map_comp, ← Category.assoc]
  exact congrArg (· ≫ (D G).map g) ((β G).naturality f).symm |>.trans (Category.assoc _ _ _)

private theorem step_post [IsGrothendieckAbelian.{1} X] (K : HomotopyCategory X (.up ℤ)) :
    (η (F ⋙ G)).app K ≫ (coverPostExact F G).hom.app (Qh.obj K) =
      step G ((η F).app K) := by
  erw [← cancel_mono ((coverPostExact F G).inv.app (Qh.obj K)), Category.assoc,
    Iso.hom_inv_id_app, Category.comp_id, step, Category.assoc, coverPostExact_inv_unit_app,
    Iso.inv_hom_id_app_assoc, homotopyComp_id, CategoryTheory.Functor.map_id, Category.id_comp]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K : HomotopyCategory X (.up ℤ)} {M : DerivedCategory X}

private theorem step_comp (f : Qh.obj K ⟶ M) :
    step G (step F f) ≫ (cmp F G).hom.app M = step (F ⋙ G) f := by
  have hn : (D G).map ((D F).map f) ≫ (cmp F G).hom.app M =
      (cmp F G).hom.app (Qh.obj K) ≫ (D (F ⋙ G)).map f := (cmp F G).hom.naturality f
  erw [step, step, step, Functor.map_comp, Category.assoc, Category.assoc, hn, exactComp_eq,
    Stacks.DerivedFunctor.mapDerivedCategoryCompIso_hom_app_Qh, Category.assoc, Category.assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app_assoc]

private theorem step_forward (V : X ⥤ Z) [V.Additive] [PreservesFiniteLimits V]
    [PreservesFiniteColimits V] (a : F ⋙ G ⟶ V) (f : Qh.obj K ⟶ M) :
    step G (step F f) ≫ (forward F G V a).app M =
      Qh.map ((μ a).app K) ≫ step V f := by
  have hn : (D (F ⋙ G)).map f ≫ (derivedNatTrans _ _ a).app M =
      (derivedNatTrans _ _ a).app (Qh.obj K) ≫ (D V).map f :=
    (derivedNatTrans _ _ a).naturality f
  rw [forward, NatTrans.comp_app, ← Category.assoc, step_comp, step, step,
    Category.assoc, hn, derivedNatTrans_app_Qh, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app_assoc]

end Exact

section Determine

variable {X Y Z B : Type 2} [Category.{1} X] [Category.{1} Y] [Category.{1} Z] [Category.{1} B]
    [Abelian X] [Abelian Y] [Abelian Z] [Abelian B]
    [IsGrothendieckAbelian.{1} X] [IsGrothendieckAbelian.{1} Y]
    (F : X ⥤ Y) (G : Y ⥤ Z) (V : Z ⥤ B) [F.Additive] [G.Additive] [V.Additive]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V]

/-- An invertible derived composite lets us test a transformation after the two units. -/
private theorem determine [IsIso (derivedComposite F G _ (Iso.refl _))]
    {L : DerivedCategory X ⥤ DerivedCategory B} (a b : T F ⋙ T G ⋙ D V ⟶ L)
    (h : ∀ K : HomotopyCategory X (.up ℤ),
      step V ((η G).app ((H F).obj K) ≫ (T G).map ((η F).app K)) ≫ a.app (Qh.obj K) =
      step V ((η G).app ((H F).obj K) ≫ (T G).map ((η F).app K)) ≫ b.app (Qh.obj K)) :
    a = b := by
  let e : T (F ⋙ G) ⋙ D V ≅ T F ⋙ T G ⋙ D V :=
    Functor.isoWhiskerRight (asIso (derivedComposite F G _ (Iso.refl _))) (D V) ≪≫
      Functor.associator _ _ _
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap (F ⋙ G)) (D V)
  refine (cancel_epi e.hom).mp (Functor.rightDerived_ext _
    (totalRightDerivedCompUnit (homotopyMap (F ⋙ G)) (D V))
    (HomotopyCategory.quasiIso _ (.up ℤ)) _ _ _ ?_)
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, totalRightDerivedCompUnit_app,
    e, Iso.trans_hom, Functor.isoWhiskerRight_hom, asIso_hom, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, composite_unit, Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg (_ ≫ ·) ((cancel_epi ((β V).app ((H G).obj ((H F).obj K)))).mp
    (by simpa only [step, Category.assoc] using h K))

end Determine

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  (J : GrothendieckTopology C) (K : GrothendieckTopology B)
  (A : Type 1) [CommRing A] (φ : C ⥤ B) [φ.IsContinuous J K] [RepresentablyFlat φ]
  {I L : Type} [SmallCategory I] [SmallCategory L]
  (t : I ⥤ Cᵒᵖ) (v : L ⥤ Bᵒᵖ) (w : L ⥤ I) (θ : w ⋙ t ⋙ φ.op ⟶ v)
  {R : Type} [CommRing R] (ψ : R ≃+* A)

local notation "S" J:max => sheafToPresheaf J (ModuleCat A : Type 2)
local notation "P" t:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) t
local notation "W" w:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) w
local notation "E" i:max => Equivalence.functor (coverScalars (I := i) A ψ)
local notation "U" => Functor.sheafPushforwardContinuous φ (ModuleCat A : Type 2) J K

/-- Restricting scalars on a whole cover diagram is additive. -/
instance coverScalarsFunctorAdditive : (E I).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance sectionsPushAdditive : (U).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Derive the presheaf of sections
first, then restrict it to the diagram and change scalars along `ψ`. -/
@[expose] def coverSectionsIso :
    coverDerivedSections J A t ψ ≅ T (S J) ⋙ D (P t) ⋙ D (E I) :=
  coverPostExact (S J ⋙ P t) (E I) ≪≫
    Functor.isoWhiskerRight (coverPostExact (S J) (P t)) (D (E I)) ≪≫
    Functor.associator _ _ _

/-- Restrict the labels before changing the coefficient ring. -/
@[expose] def coverReindexIso :
    (D (P t) ⋙ D (E I)) ⋙ D (W w) ≅ D (P (w ⋙ t)) ⋙ D (E L) :=
  Functor.isoWhiskerRight (cmp (P t) (E I)) (D (W w)) ≪≫
    cmp (P t ⋙ E I) (W w) ≪≫ (cmp (P (w ⋙ t)) (E L)).symm

/-- On the receiving atlas the scalar restriction can be performed last. -/
@[expose] def coverSectionsReindexIso :
    coverDerivedSections J A t ψ ⋙ D (W w) ≅ sectionsOn A J (w ⋙ t) ⋙ D (E L) :=
  Functor.isoWhiskerRight (coverSectionsIso J A t ψ) (D (W w)) ≪≫
    Functor.isoWhiskerLeft (T (S J)) (coverReindexIso A t w ψ)

section Comparisons

private theorem coverSectionsIso_unit (X : HomotopyCategory (Sheaf J (ModuleCat.{1} A)) (.up ℤ)) :
    (η (coverSiteSections J A t ψ)).app X ≫ (coverSectionsIso J A t ψ).hom.app (Qh.obj X) =
      step (E I) (step (P t) ((η (S J)).app X)) := by
  change _ ≫ (coverPostExact (S J ⋙ P t) (E I)).hom.app (Qh.obj X) ≫
    (D (E I)).map ((coverPostExact (S J) (P t)).hom.app (Qh.obj X)) ≫ 𝟙 _ = _
  erw [Category.comp_id]
  erw [← Category.assoc, step_post (S J ⋙ P t) (E I), step_map, step_post]

private theorem coverReindexIso_unit {X : HomotopyCategory (Cᵒᵖ ⥤ ModuleCat.{1} A) (.up ℤ)}
    {Y : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A)} (f : Qh.obj X ⟶ Y) :
    step (W w) (step (E I) (step (P t) f)) ≫ (coverReindexIso A t w ψ).hom.app Y =
      step (E L) (step (P (w ⋙ t)) f) := by
  change _ ≫ (D (W w)).map ((cmp (P t) (E I)).hom.app Y) ≫
    (cmp (P t ⋙ E I) (W w)).hom.app Y ≫ (cmp (P (w ⋙ t)) (E L)).inv.app Y = _
  erw [← Category.assoc, step_map, step_comp, ← Category.assoc, step_comp,
    ← cancel_mono ((cmp (P (w ⋙ t)) (E L)).hom.app Y), Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id, step_comp]
  rfl

private theorem sectionsReindex_unit
    (X : HomotopyCategory (Sheaf K (ModuleCat.{1} A)) (.up ℤ)) :
    (η (S J)).app ((H U).obj X) ≫ (T (S J)).map ((η U).app X) ≫
        (sectionsReindex J K A φ).hom.app (Qh.obj X) =
      step (P φ.op) ((η (S K)).app X) := by
  have := inverseImageLex J K A φ
  let a := φ.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have := a.isLeftAdjoint
  have := a.left_adjoint_additive
  have := derivedComposite_isIso U (S J) (S K ⋙ P φ.op) (Iso.refl _) fun I _ =>
    CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _ a I
  rw [sectionsReindex_eq]
  refine (exactReindex_unit U (S J) (S K) (P φ.op) (Iso.refl _) X).trans ?_
  have hi : (Functor.mapHomotopyCategoryCompIso (Iso.refl (S K ⋙ P φ.op))
      (.up ℤ)).inv.app X = 𝟙 _ := by
    obtain ⟨X, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    exact (HomotopyCategory.quotient _ _).map_id _
  erw [hi, Category.id_comp, Qh.map_id, Category.id_comp]
  rfl

private theorem coverPush_unit (X : HomotopyCategory (Sheaf K (ModuleCat.{1} A)) (.up ℤ)) :
    step (W w) ((η (coverSiteSections J A t ψ)).app ((H U).obj X) ≫
        (coverDerivedSections J A t ψ).map ((η U).app X)) ≫
      (coverPushMap J K A φ t v w θ ψ).app (Qh.obj X) =
    Qh.map ((H (E L)).map ((μ ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).map θ)).app
      ((H (S K)).obj X))) ≫ (η (coverSiteSections K A v ψ)).app X := by
  erw [step, Category.assoc]
  refine (coverPushMap_unit_app J K A φ t v w θ ψ X).trans ?_
  erw [homotopyComp_id U (coverSiteSections J A t ψ),
    homotopyComp_id (U ⋙ coverSiteSections J A t ψ) (W w),
    CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  obtain ⟨X, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  rfl

private theorem coverSectionsReindexIso_unit
    (X : HomotopyCategory (Sheaf J (ModuleCat.{1} A)) (.up ℤ)) :
    step (W w) ((η (coverSiteSections J A t ψ)).app X) ≫
        (coverSectionsReindexIso J A t w ψ).hom.app (Qh.obj X) =
      step (E L) (step (P (w ⋙ t)) ((η (S J)).app X)) := by
  change _ ≫ (D (W w)).map ((coverSectionsIso J A t ψ).hom.app (Qh.obj X)) ≫
    (coverReindexIso A t w ψ).hom.app ((T (S J)).obj (Qh.obj X)) = _
  erw [← Category.assoc, step_map, coverSectionsIso_unit, coverReindexIso_unit]

private theorem reindex_push_unit
    (X : HomotopyCategory (Sheaf K (ModuleCat.{1} A)) (.up ℤ)) :
    step (W w) ((η (coverSiteSections J A t ψ)).app ((H U).obj X) ≫
        (coverDerivedSections J A t ψ).map ((η U).app X)) ≫
      (coverSectionsReindexIso J A t w ψ).hom.app ((derivedPush J K A φ).obj (Qh.obj X)) ≫
      (D (E L)).map ((D (P (w ⋙ t))).map ((sectionsReindex J K A φ).hom.app (Qh.obj X)) ≫
        (moveOpen A φ (w ⋙ t) v θ).app ((T (S K)).obj (Qh.obj X))) =
    Qh.map ((H (E L)).map ((μ ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).map θ)).app
      ((H (S K)).obj X))) ≫ step (E L) (step (P v) ((η (S K)).app X)) := by
  have hn := (coverSectionsReindexIso J A t w ψ).hom.naturality ((η U).app X)
  dsimp only [Functor.comp_map, sectionsOn] at hn
  erw [← step_map, Category.assoc, reassoc_of% hn,
    ← Category.assoc, coverSectionsReindexIso_unit J A t w ψ ((H U).obj X),
    ← Functor.map_comp, step_map, ← Functor.map_comp_assoc, ← Category.assoc, step_map,
    sectionsReindex_unit]
  unfold moveOpen
  erw [step_forward (P φ.op) (P (w ⋙ t)) (P v)
    ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).map θ) ((η (S K)).app X)]
  exact step_Qh _ _ _

end Comparisons

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Under the diagram comparisons, the
cover map is reindexing of the derived presheaf followed by the map of opens
and restriction of scalars. The equality holds in the derived category of
the entire receiving diagram. -/
theorem coverPushMap_comparison (N : DerivedCategory (Sheaf K (ModuleCat.{1} A))) :
    (coverPushMap J K A φ t v w θ ψ).app N ≫ (coverSectionsIso K A v ψ).hom.app N =
      (coverSectionsReindexIso J A t w ψ).hom.app ((derivedPush J K A φ).obj N) ≫
        (D (E L)).map ((D (P (w ⋙ t))).map ((sectionsReindex J K A φ).hom.app N) ≫
          (moveOpen A φ (w ⋙ t) v θ).app ((T (S K)).obj N)) := by
  let a : derivedPush J K A φ ⋙ coverDerivedSections J A t ψ ⋙ D (W w) ⟶
      sectionsOn A K v ⋙ D (E L) :=
    coverPushMap J K A φ t v w θ ψ ≫ (coverSectionsIso K A v ψ).hom
  let b : derivedPush J K A φ ⋙ coverDerivedSections J A t ψ ⋙ D (W w) ⟶
      sectionsOn A K v ⋙ D (E L) :=
    Functor.whiskerLeft (derivedPush J K A φ) (coverSectionsReindexIso J A t w ψ).hom ≫
      Functor.whiskerRight
        (Functor.whiskerRight (sectionsReindex J K A φ).hom (D (P (w ⋙ t))) ≫
          Functor.whiskerLeft (T (S K)) (moveOpen A φ (w ⋙ t) v θ)) (D (E L))
  have := coverPushComposite_isIso J K A φ t ψ
  refine NatTrans.congr_app (determine U (coverSiteSections J A t ψ) (W w) a b ?_) N
  intro X
  dsimp only [a, b, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  erw [← Category.assoc, coverPush_unit J K A φ t v w θ ψ X, Category.assoc, coverSectionsIso_unit,
    reindex_push_unit J K A φ t v w θ ψ X]
  rfl

/-- Paper: Complete I.3.5.3.1, pp. 102–103. For a coefficient map into a direct
image, rewrite the morphism inside the receiving derived limit in
`coverDescent_sectionsMap` using `sectionsAcross` on the reindexed opens. -/
theorem coverPushMap_sectionsAcross
    {M : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {N : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
    (f : M ⟶ (derivedPush J K A φ).obj N) :
    (D (W w)).map ((coverDerivedSections J A t ψ).map f) ≫
        (coverPushMap J K A φ t v w θ ψ).app N =
      (coverSectionsReindexIso J A t w ψ).hom.app M ≫
        (D (E L)).map (sectionsAcross J K φ (w ⋙ t) v θ f) ≫
          (coverSectionsIso K A v ψ).inv.app N := by
  have hn := (coverSectionsReindexIso J A t w ψ).hom.naturality f
  dsimp only [Functor.comp_map, sectionsOn] at hn
  erw [← Category.assoc ((coverSectionsReindexIso J A t w ψ).hom.app M)]
  refine (Iso.eq_comp_inv ((coverSectionsIso K A v ψ).app N)).mpr ?_
  erw [Category.assoc, coverPushMap_comparison, reassoc_of% hn, ← Functor.map_comp]
  unfold sectionsAcross across
  simp only [Functor.map_comp, Category.assoc]
  rfl

/-- Paper: Complete I.3.5.3.1, pp. 102–103. After descent, take the derived
limit of the map of sections across the two sites on the receiving atlas. -/
theorem coverDescent_sectionsAcross
    (hlanJ : PreservesFiniteLimits (t.lan : (I ⥤ ModuleCat.{1} A) ⥤ (Cᵒᵖ ⥤ ModuleCat.{1} A)))
    (hlimJ : ∀ F : Sheaf J (ModuleCat.{1} A), IsIso (limit.pre F.obj t))
    (hlanK : PreservesFiniteLimits (v.lan : (L ⥤ ModuleCat.{1} A) ⥤ (Bᵒᵖ ⥤ ModuleCat.{1} A)))
    (hlimK : ∀ F : Sheaf K (ModuleCat.{1} A), IsIso (limit.pre F.obj v))
    {M : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {N : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
    (f : M ⟶ (derivedPush J K A φ).obj N) :
    (D (ModuleCat.restrictScalars.{1} ψ.toRingHom)).map (PullbackFinal.sectionsMap J K A φ f) ≫
        (coverDescent K A v ψ hlanK hlimK).hom.app N =
      (coverDescent J A t ψ hlanJ hlimJ).hom.app M ≫
        (coverDerivedLimitPull R w).app ((coverDerivedSections J A t ψ).obj M) ≫
        (coverDerivedLimit L R).map ((coverSectionsReindexIso J A t w ψ).hom.app M ≫
          (D (E L)).map (sectionsAcross J K φ (w ⋙ t) v θ f) ≫
          (coverSectionsIso K A v ψ).inv.app N) := by
  rw [coverDescent_sectionsMap J K A φ t v w θ ψ hlanJ hlimJ hlanK hlimK f,
    coverPushMap_sectionsAcross]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
