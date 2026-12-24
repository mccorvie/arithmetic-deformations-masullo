module

public import Masullo.PartI.Chapter2.Globalisation.PrimePowerComparisons
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Comparison
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Base

/-!
# Relative presentations and the completed polynomial base

Replace each toric coefficient by the limit of the F quotients.
The simplex maps are the F substitutions. For the generator diagram and
the colimit use the isomorphic-object construction and verify the map
on every stage. Normalize this new nerve before either completion.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADII.Scholze.RelativeNerve
open PrimePower
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}

/-- Paper: Complete I.3.5.4.1, p. 106. Replace each coefficient
of a relative stage by the factorial limit on F. -/
@[expose] def relativeStageF (V : generators F E) : SimplexCategory ⥤ CommAlgCat.{0} Habiro :=
  (RelativeNerve.stage F V).copyObj (fun a => envelopeF (toric F V a))
    (fun a => @asIso _ _ _ _ _ (isIso_envelopeComparison (toric F V a)))

/-- The actual multiplication comparison on the finite diagrams. -/
@[expose] def relativeStageChange (V : generators F E) :
    RelativeNerve.stage F V ≅ relativeStageF F V :=
  (RelativeNerve.stage F V).isoCopyObj _
    (fun a => @asIso _ _ _ _ _ (isIso_envelopeComparison (toric F V a)))

/-- On simplices the map is the F substitution of polynomial blocks. -/
theorem relativeStageF_map (V : generators F E) (θ : a ⟶ b) :
    (relativeStageF F V).map θ = envelopeFMap (U := toric F V a) (V := toric F V b)
      (RelativeNerve.substitution F (𝟙 E) V V (fun _ h => h) θ).toPresentationMap := by
  apply (cancel_epi ((relativeStageChange F V).hom.app a)).mp
  exact ((relativeStageChange F V).hom.naturality θ).symm.trans
    (envelopeComparison_natural (U := toric F V a) (V := toric F V b)
      (RelativeNerve.substitution F (𝟙 E) V V (fun _ h => h) θ).toPresentationMap)

/-- The F diagram in the generator set. -/
@[expose] def relativeStagesF (E : (smoothAlgebras R).FullSubcategory) :=
  (RelativeNerve.stages F E).copyObj (relativeStageF F) (relativeStageChange F)

@[expose] def relativeStagesChange (E : (smoothAlgebras R).FullSubcategory) :
    RelativeNerve.stages F E ≅ relativeStagesF F E :=
  (RelativeNerve.stages F E).isoCopyObj _ (relativeStageChange F)

/-- Inclusions of generating sets use the native F coefficient maps. -/
theorem relativeStagesF_map {V W : generators F E} (i : V ⟶ W) (a : SimplexCategory) :
    ((relativeStagesF F E).map i).app a =
      envelopeFMap (U := toric F V a) (V := toric F W a) (RelativeNerve.substitution F (𝟙 E) V W (fun _ h => leOfHom i h) (𝟙 a)).toPresentationMap := by
  apply (cancel_epi ((relativeStageChange F V).hom.app a)).mp
  exact (NatTrans.congr_app ((relativeStagesChange F E).hom.naturality i) a).symm.trans
    (envelopeComparison_natural (U := toric F V a) (V := toric F W a)
      (RelativeNerve.substitution F (𝟙 E) V W (fun _ h => leOfHom i h) (𝟙 a)).toPresentationMap)

/-- Multiplication from the B colimit to the F colimit. -/
@[expose] def relativeColimitChange (E : (smoothAlgebras R).FullSubcategory) :
    nerve F E ≅ colimit (relativeStagesF F E) :=
  colim.mapIso (relativeStagesChange F E)

/-- The relative F diagram of cosimplicial algebras. -/
@[expose] def relativeNerveF :=
  (nerveFunctor F).copyObj (fun E => colimit (relativeStagesF F E)) (relativeColimitChange F)

@[expose] def relativeNerveChange : nerveFunctor F ≅ relativeNerveF F :=
  (nerveFunctor F).isoCopyObj _ (relativeColimitChange F)

theorem relative_inclusion (V : generators F E) :
    inclusion F V ≫ (relativeColimitChange F E).hom =
      (relativeStageChange F V).hom ≫ colimit.ι (relativeStagesF F E) V :=
  ι_colimMap (relativeStagesChange F E).hom V

/-- Paper: Complete I.3.5.4.1, p. 106. A pullback on relative F
cochains is induced by F substitution on every admissible target list. -/
theorem relativeNerveF_substitution (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (a : SimplexCategory) :
    (colimit.ι (relativeStagesF F E) V).app a ≫ ((relativeNerveF F).map f).app a =
      envelopeFMap (U := toric F V a) (V := toric F W a) (RelativeNerve.substitution F f V W hw (𝟙 a)).toPresentationMap ≫
        (colimit.ι (relativeStagesF F E') W).app a := by
  have w : (relativeColimitChange F E).hom ≫ (relativeNerveF F).map f =
      nerveMap F f ≫ (relativeColimitChange F E').hom :=
    ((relativeNerveChange F).hom.naturality f).symm
  have u : (relativeStageChange F V).hom ≫ colimit.ι (relativeStagesF F E) V ≫
      (relativeNerveF F).map f =
        RelativeNerve.stageMap F f V W hw ≫ (relativeStageChange F W).hom ≫
          colimit.ι (relativeStagesF F E') W := by
    erw [← Category.assoc, ← relative_inclusion, Category.assoc, w, ← Category.assoc,
      inclusion_nerveMap F f V W hw, Category.assoc, relative_inclusion]
    rfl
  apply (cancel_epi ((relativeStageChange F V).hom.app a)).mp
  exact (NatTrans.congr_app u a).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (colimit.ι (relativeStagesF F E') W).app a)
      (envelopeComparison_natural (U := toric F V a) (V := toric F W a) (RelativeNerve.substitution F f V W hw (𝟙 a)).toPresentationMap)).trans
        (Category.assoc _ _ _)))

local notation "norm" => (Functor.obj (Functor.whiskeringRight SimplexCategory _ _) Taylor.underlying ⋙
  RelativeTotal.normalization Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro) ⋙
    DerivedCategory.Q)

/-- The derived relative total on F. -/
@[expose] def relativeTotalF := relativeNerveF F ⋙ norm

/-- Change of the actual normalized complexes. -/
@[expose] def relativeTotalChange : RelativeTotal.total F ≅ relativeTotalF F :=
  Functor.isoWhiskerRight (relativeNerveChange F) norm

/-- Paper: Complete I.3.5.5.1, p. 107. Compare direct Taylor completion
with Taylor completion after cyclotomic completion on the F diagram. -/
@[expose] def relativeTaylorF :
    relativeTotalF F ⋙ taylorCompletionFunctor ≅
      relativeTotalF F ⋙ cyclotomicCompletionFunctor ⋙ taylorCompletionFunctor :=
  Functor.isoWhiskerLeft (relativeTotalF F)
    (@asIso _ _ _ _ _ isIso_taylorCompletion_cyclotomicUnit)

theorem relativeTaylorF_change (E : (smoothAlgebras R).FullSubcategory) :
    taylorCompletionFunctor.map ((relativeTotalChange F).hom.app E) ≫
      (relativeTaylorF F).hom.app E =
    (RelativeTotal.comparison F).hom.app E ≫
      taylorCompletionFunctor.map (cyclotomicCompletionFunctor.map
        ((relativeTotalChange F).hom.app E)) := by
  rw [RelativeTotal.comparison_app]
  exact (Functor.whiskerRight cyclotomicCompletionUnit taylorCompletionFunctor).naturality
    ((relativeTotalChange F).hom.app E)

section RelativeOperators

open Masullo.ADII.Affine


@[expose] def relativePartialF (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) : ((colimit (relativeStagesF F E)).obj a) →ₗ[Habiro] ((colimit (relativeStagesF F E)).obj a) :=
  (((relativeColimitChange F E).app a).hom.hom.toLinearMap.comp (nervePartial F E a i)).comp ((relativeColimitChange F E).app a).inv.hom.toLinearMap

theorem relativePartialF_change (i : Fin d) (x : (nerve F E).obj a) :
    relativePartialF F E a i (((relativeColimitChange F E).app a).hom x) = ((relativeColimitChange F E).app a).hom (nervePartial F E a i x) := by
  exact congrArg (fun z => ((relativeColimitChange F E).app a).hom (nervePartial F E a i z))
    (ConcreteCategory.congr_hom ((relativeColimitChange F E).app a).hom_inv_id x)

theorem relative_fraction (V : generators F E) (a : SimplexCategory)
    (x : (toric F V a).toAmbient.Bf (toric F V a).J) :
    (colimit.ι (relativeStagesF F E) V).app a (toEnvelopeF (toric F V a) (toF (toric F V a) x)) =
      ((relativeColimitChange F E).app a).hom ((inclusion F V).app a ((toric F V a).toHabiroEnvelope x)) := by
  rw [← envelopeComparison_apply]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (relative_inclusion F V).symm a) _

/-- Paper: Complete I.3.5.5.2, p. 107. On every finite F fraction the
operator really acts by the localized Jackson derivative in the base block. -/
theorem relativePartialF_fraction (V : generators F E) (a : SimplexCategory) (i : Fin d)
    (z : (toric F V a).toAmbient.primePowerAlgebra (toric F V a).J) :
    relativePartialF F E a i ((colimit.ι (relativeStagesF F E) V).app a (toEnvelopeF (toric F V a) z)) =
      (colimit.ι (relativeStagesF F E) V).app a
        (toEnvelopeF (toric F V a) (partialF (toric F V a) (indices F V a (.inl i)) z)) := by
  obtain ⟨x, rfl⟩ := (toF_bijective (toric F V a)).surjective z
  rw [relative_fraction, relativePartialF_change, nervePartial_inclusion, stagePartial,
    envelopePartial_of, ← toF_fractionPartial, relative_fraction]

/-- The F base map uses the common completed polynomial block. -/
@[expose] def relativeBaseF (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :=
  ((relativeColimitChange F E).app a).hom.hom.toRingHom.comp (nerveBase F E a)

theorem relativeBaseF_partial (i : Fin d) (r : (baseSystem d).limit) :
    relativePartialF F E a i (relativeBaseF F E a r) =
      relativeBaseF F E a (completedPartial i r) := by
  exact (relativePartialF_change F i (nerveBase F E a r)).trans
    (congrArg ((relativeColimitChange F E).app a).hom (nerveBase_partial F E a i r))

theorem relativeBaseF_leibniz (i : Fin d) (r : (baseSystem d).limit) (x : ((colimit (relativeStagesF F E)).obj a)) :
    relativePartialF F E a i (relativeBaseF F E a r * x) =
      relativeBaseF F E a (completedPartial i r) * x +
        relativeBaseF F E a (completedShift i r) * relativePartialF F E a i x := by
  obtain ⟨y, rfl⟩ := (CommAlgCat.algEquivOfIso ((relativeColimitChange F E).app a)).surjective x
  change relativePartialF F E a i (((relativeColimitChange F E).app a).hom.hom (nerveBase F E a r) * ((relativeColimitChange F E).app a).hom.hom y) =
    ((relativeColimitChange F E).app a).hom.hom (nerveBase F E a (completedPartial i r)) * ((relativeColimitChange F E).app a).hom.hom y +
      ((relativeColimitChange F E).app a).hom.hom (nerveBase F E a (completedShift i r)) * relativePartialF F E a i (((relativeColimitChange F E).app a).hom y)
  erw [← map_mul, relativePartialF_change, relativePartialF_change, nerveBase_leibniz]
  exact (map_add ((relativeColimitChange F E).app a).hom.hom _ _).trans (congrArg₂ (· + ·) (map_mul ((relativeColimitChange F E).app a).hom.hom _ _)
    (map_mul ((relativeColimitChange F E).app a).hom.hom _ _))

end RelativeOperators
end Masullo.Complete.Globalisation
