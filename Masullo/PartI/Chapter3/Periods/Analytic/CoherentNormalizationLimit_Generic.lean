module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Diagrams
public import Mathlib.Algebra.Homology.Functor
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationLimit_Generic_Imports

/-!
# Generic inputs for the coherent normalization limit

Complete Theorem I.3.5.3.1, p. 102. Four elementary facts used to lift the
comparison of normalized cochains with the derived limit over Δ to diagrams.
Alternating cofaces commute with additive functors. Extension by zero of a
complex of functors is computed objectwise. Evaluation of a diagram of
cosimplicial objects preserves injectives. Bounded below complexes of
injectives compute the right derived functor.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.CoherentLimit

open CategoryTheory Limits DerivedCategory HomologicalComplex AlgebraicTopology
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

section Alternating
variable {B E : Type*} [Category* B] [Category* E] [Preadditive B] [Preadditive E]
  (F : B ⥤ E) [F.Additive]

/-- An additive functor carries the alternating coface sum to that of the composite. -/
theorem objD_map (X : SimplexCategory ⥤ B) (n : ℕ) :
    F.map (AlternatingCofaceMapComplex.objD X n) =
      AlternatingCofaceMapComplex.objD (X ⋙ F) n := by
  simp only [AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
  rfl

/-- The differential of the alternating coface complex. -/
theorem alternating_d (X : SimplexCategory ⥤ B) (n : ℕ) :
    ((alternatingCofaceMapComplex B).obj X).d n (n+1) = AlternatingCofaceMapComplex.objD X n :=
  CochainComplex.of_d (fun k => X.obj ⦋k⦌) _ n

/-- Applying an additive functor to alternating cochains, termwise. -/
@[expose] def changeAltIso (X : SimplexCategory ⥤ B) :
    (F.mapHomologicalComplex (.up ℕ)).obj ((alternatingCofaceMapComplex B).obj X) ≅
      (alternatingCofaceMapComplex E).obj (X ⋙ F) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro n m h
    obtain rfl : n + 1 = m := h
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact (alternating_d _ _).trans ((congrArg F.map (alternating_d X n)).trans (objD_map F X n)).symm)

end Alternating

section Extend
variable {T : Type*} [Category* T] {C : Type*} [Category* C] [Abelian C]

local notation "emb" => ComplexShape.embeddingUpNat

/-- Extension by zero is natural in the additive functor. -/
theorem extend_naturality {B E : Type*} [Category* B] [Category* E] [Abelian B]
    [Abelian E] {F G : B ⥤ E} [F.Additive] [G.Additive] (t : F ⟶ G)
    (K : CochainComplex B ℕ) :
    (NatTrans.mapHomologicalComplex t _).app (K.extend emb) ≫ (G.mapExtendIso K emb).hom =
      (F.mapExtendIso K emb).hom ≫
        extendMap ((NatTrans.mapHomologicalComplex t (.up ℕ)).app K) emb := by
  apply HomologicalComplex.hom_ext
  rintro (n | n)
  · apply (cancel_mono (((G.mapHomologicalComplex (.up ℕ)).obj K).extendXIso emb
      (i := n) rfl).hom).mp
    erw [comp_f, comp_f, Category.assoc, G.mapExtendIso_hom_f_comp_extendXIso K emb (i := n) rfl,
      Category.assoc, extendMap_f_comp_extendXIso _ emb (i := n) rfl,
      ← Category.assoc, F.mapExtendIso_hom_f_comp_extendXIso K emb (i := n) rfl]
    exact (t.naturality (K.extendXIso emb (i := n) rfl).hom).symm
  · exact (F.map_isZero (K.isZero_extend_X emb (.negSucc n)
      (fun i => by simp only [ComplexShape.embeddingUpNat_f]; omega))).eq_of_src _ _

/-- Extension by zero of a nonnegative complex of functors, read objectwise. -/
@[expose] def asFunctorExtendIso (K : CochainComplex (T ⥤ C) ℕ) :
    (K.extend emb).asFunctor ≅ K.asFunctor ⋙ (emb).extendFunctor C :=
  NatIso.ofComponents (fun t => ((evaluation T C).obj t).mapExtendIso K emb)
    (fun g => extend_naturality ((evaluation T C).map g) K)

/-- Collecting the objectwise extensions recovers the extension in the functor category. -/
@[expose] def collectExtendIso (K : CochainComplex (T ⥤ C) ℕ) :
    K.extend emb ≅ collectQ.obj (K.asFunctor ⋙ (emb).extendFunctor C) :=
  collectQ.mapIso (asFunctorExtendIso K)

end Extend

section Injective
variable {D : Type*} [Category* D] {I : Type} [SmallCategory I]
  {B : Type*} [Category* B] [Abelian B] [HasCoproducts.{0} B] [AB4OfSize.{0} B]

/-- Evaluating a diagram of `D`-indexed objects at a parameter keeps injectives.
The left adjoint is assembled from exact direct sums. -/
theorem whiskerEvaluation_injective (i : I) :
    ((Functor.whiskeringRight D (I ⥤ B) B).obj ((evaluation I B).obj i)).PreservesInjectiveObjects := by
  have h₀ : (evaluationLeftAdjoint B i).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    have (j : I) : Mono (((evaluationLeftAdjoint B i).map f).app j) := by
      let g := (Functor.const (Discrete (i ⟶ j))).map f
      have : Mono g := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := Discrete (i ⟶ j)) (C := B)).map g))
    exact NatTrans.mono_of_mono_app _
  have h₁ : ((Functor.whiskeringRight D B (I ⥤ B)).obj
      (evaluationLeftAdjoint B i)).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    have (d : D) : Mono (f.app d) := (NatTrans.mono_iff_mono_app f).mp hf d
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((evaluationAdjunctionRight B i).whiskerRight D)

end Injective

section Unit
variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E] [EnoughInjectives B]
  (F : B ⥤ E) [F.Additive]

/-- On a bounded below complex of injectives the unit of the right derived
functor is invertible. -/
theorem unit_isIso_of_injective (K : CochainComplex.Plus B) (hK : ∀ n, Injective (K.obj.X n)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  let L : CochainComplex (InjectiveObject B) ℤ :=
    HomologicalComplex.liftObjectProperty _ K.obj hK
  obtain ⟨n, hn⟩ := K.property
  have hL : L.IsStrictlyGE n := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact hn
  exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι B).mapCochainComplexPlus.obj ⟨L, n, hL⟩)))

end Unit

section Limits
variable {J K C : Type*} [Category* J] [Category* K] [Category* C] [HasLimitsOfShape J C]

/-- The objectwise computation of limits in a functor category is natural. -/
theorem limit_eval_natural {F G : J ⥤ K ⥤ C} (g : F ⟶ G) (k : K) :
    (lim.map g).app k ≫ (limitObjIsoLimitCompEvaluation G k).hom =
      (limitObjIsoLimitCompEvaluation F k).hom ≫
        lim.map (Functor.whiskerRight g ((evaluation K C).obj k)) := by
  refine limit.hom_ext fun j => ?_
  have e := congrArg (fun t => t.app k) (limMap_π g j)
  simp only [NatTrans.comp_app] at e
  simp only [Category.assoc, limitObjIsoLimitCompEvaluation_hom_π, lim_map, limMap_π,
    Functor.whiskerRight_app, evaluation_obj_map, limitObjIsoLimitCompEvaluation_hom_π_assoc]
  exact e

variable [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  [(lim : (J ⥤ K ⥤ C) ⥤ (K ⥤ C)).PreservesZeroMorphisms]
  [(lim : (J ⥤ C) ⥤ C).PreservesZeroMorphisms]

/-- Limits of a complex of diagrams of functors, evaluated at a parameter. -/
@[expose] def limEvalIso (L : HomologicalComplex (J ⥤ K ⥤ C) c) (k : K) :
    (((evaluation K C).obj k).mapHomologicalComplex c).obj ((lim.mapHomologicalComplex c).obj L) ≅
      (lim.mapHomologicalComplex c).obj
        ((((Functor.whiskeringRight J _ C).obj ((evaluation K C).obj k)).mapHomologicalComplex
          c).obj L) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => limitObjIsoLimitCompEvaluation (L.X n) k)
    (fun n m _ => (limit_eval_natural (L.d n m) k).symm)

/-- The evaluation comparison is natural in the complex. -/
theorem limEvalIso_natural {L L' : HomologicalComplex (J ⥤ K ⥤ C) c} (g : L ⟶ L') (k : K) :
    (((evaluation K C).obj k).mapHomologicalComplex c).map ((lim.mapHomologicalComplex c).map g) ≫
        (limEvalIso L' k).hom =
      (limEvalIso L k).hom ≫ (lim.mapHomologicalComplex c).map
        ((((Functor.whiskeringRight J _ C).obj ((evaluation K C).obj k)).mapHomologicalComplex
          c).map g) := by
  ext n : 1
  exact limit_eval_natural (g.f n) k

end Limits

end Masullo.Foundations.PrismaticSite.CoherentLimit
