module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Diagrams
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Replacement_Imports

/-!
# Resolving a coherent family of subdiagrams

The derived limit over the common indexing category can be computed by
resolving the family as a whole. Evaluation at a parameter preserves
injectives because its left adjoint is built from exact direct sums.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.PointResolution

open CategoryTheory Limits Opposite DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {I : Type} [SmallCategory I] {J : Type 1} [SmallCategory J]
  {A : Type 1} [CommRing A]
local notation "M" => (ModuleCat A : Type 2)

section Evaluation
variable {B : Type*} [Category* B] [Abelian B]

private theorem eval_injective [HasCoproducts.{0} B] [AB4OfSize.{0} B] (i : I) :
    ((evaluation I B).obj i).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint B i).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    have (j : I) : Mono (((evaluationLeftAdjoint B i).map f).app j) := by
      let D := Discrete (i ⟶ j)
      let g := (Functor.const D).map f
      have : Mono g := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := B)).map g))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight B i)

private def evaluate (K : CochainComplex.Plus (I ⥤ B)) :
    I ⥤ CochainComplex.Plus B where
  obj i := ((evaluation I B).obj i).mapCochainComplexPlus.obj K
  map f := ((evaluation I B).map f).mapCochainComplexPlus.app K
  map_id i := by
    apply ObjectProperty.hom_ext
    ext n : 1
    exact (K.obj.X n).map_id i
  map_comp f g := by
    apply ObjectProperty.hom_ext
    ext n : 1
    exact (K.obj.X n).map_comp f g

variable (X : I ⥤ CochainComplex.Plus B)

private def evaluateMap {K : CochainComplex.Plus (I ⥤ B)}
    (w : collectQ.obj (X ⋙ CochainComplex.Plus.ι _) ⟶ K.obj) : X ⟶ evaluate K where
  app i := ObjectProperty.homMk ((((evaluation I B).obj i).mapHomologicalComplex (.up ℤ)).map w)
  naturality i j f := by
    apply ObjectProperty.hom_ext
    ext n : 1
    exact (w.f n).naturality f

private theorem existsReplacement [HasCoproducts.{0} B] [AB4OfSize.{0} B]
    [EnoughInjectives (I ⥤ B)] (h : ∀ i, (X.obj i).obj.IsStrictlyGE 0) :
    ∃ (T : I ⥤ CochainComplex.Plus B) (w : X ⟶ T), (∀ i, QuasiIso (w.app i).hom) ∧
      (∀ i n, Injective ((T.obj i).obj.X n)) := by
  let K := collectQ.obj (X ⋙ CochainComplex.Plus.ι _)
  have : K.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
    (Functor.isZero_iff _).mpr fun i =>
      (CochainComplex.isStrictlyGE_iff _ _).mp (h i) n hn
  obtain ⟨R, _, _⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 K
  let T : CochainComplex.Plus (I ⥤ B) := ⟨R.cocomplex, R.boundedBelow⟩
  refine ⟨evaluate T, evaluateMap X (K := T) R.ι,
    (HomologicalComplex.quasiIso_iff_evaluation R.ι).mp R.quasiIso, fun i n => ?_⟩
  have := eval_injective (B := B) i
  exact ((evaluation I B).obj i).injective_obj_of_injective (R.injective n)

end Evaluation

private theorem enough : EnoughInjectives (I ⥤ J ⥤ M) := by
  let e := (AsSmall.equiv : I ≌ AsSmall.{1} I).congrLeft (E := J ⥤ M)
  exact EnoughInjectives.of_equivalence (e.trans (Functor.currying : _ ≌
    (AsSmall.{1} I × J ⥤ M))).functor

/-- A single replacement for a family of complexes indexed by a common category.
At every parameter the replacement computes the derived limit. -/
theorem replaceFamily (X : I ⥤ CochainComplex.Plus (J ⥤ M))
    (h : ∀ i, (X.obj i).obj.IsStrictlyGE 0) :
    ∃ (T : I ⥤ CochainComplex.Plus (J ⥤ M)) (w : X ⟶ T), (∀ i, QuasiIso (w.app i).hom) ∧
      (∀ i n, Injective ((T.obj i).obj.X n)) := by
  have := enough (I := I) (J := J) (A := A)
  have : AB4OfSize.{0} (J ⥤ M) := AB4OfSize_shrink.{0,1} _
  exact existsReplacement (B := J ⥤ M) X h


section Substitution

open Masullo.Foundations.ChartSite

variable {K : Type 1} [Category.{0} K] (N : K ⥤ ModuleCat.{1} A)

/-- Evaluate the original resolution on a diagram of unpointed tests. -/
@[expose] def evaluateOn : (J ⥤ AsSmall.{1} K) ⥤ CochainComplex.Plus (J ⥤ M) where
  obj U := ((Functor.whiskeringLeft _ _ M).obj U).mapCochainComplexPlus.obj (model N)
  map a := ((Functor.whiskeringLeft _ _ M).map a).mapCochainComplexPlus.app (model N)
  map_id U := by
    apply ObjectProperty.hom_ext
    ext n : 1
    apply NatTrans.ext
    funext j
    exact ((model N).obj.X n).map_id (U.obj j)
  map_comp {U V W} f g := by
    apply ObjectProperty.hom_ext
    ext n : 1
    apply NatTrans.ext
    funext j
    exact ((model N).obj.X n).map_comp (f.app j) (g.app j)

theorem evaluateOn_nonnegative (U : J ⥤ AsSmall.{1} K) :
    ((evaluateOn N).obj U).obj.IsStrictlyGE 0 :=
  (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
    ((Functor.whiskeringLeft _ _ M).obj U).map_isZero
      ((CochainComplex.isStrictlyGE_iff _ _).mp (model_nonnegative N) n hn)

/-- The square for a transformation of pointed indexing diagrams is
strict on the underlying single resolution. -/
theorem submap_square {F G : K ⥤ Type} (f : G ⟶ F)
    {U : J ⥤ (AsSmall.{1} F.Elements)ᵒᵖᵒᵖ} {V : J ⥤ (AsSmall.{1} G.Elements)ᵒᵖᵒᵖ}
    (a : U ⟶ V ⋙ (onPoints f).op) :
    (sections N).map f.op ≫ submap G N V =
      submap F N U ≫ lim.mapCochainComplexPlus.map
        ((evaluateOn N).map (Functor.whiskerRight a (projection F))) := by
  apply ObjectProperty.hom_ext
  ext n : 1
  exact (limit.pre_pre ((restrict F N).obj.X n) (onPoints f).op V).trans
    (limit.map_pre' ((restrict F N).obj.X n) a)

end Substitution

end Masullo.Foundations.PrismaticSite.PointResolution
