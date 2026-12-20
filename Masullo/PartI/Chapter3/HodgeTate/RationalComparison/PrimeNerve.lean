module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TaylorNerve.Completion
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.FirstPoint
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import StacksFrontier.Homology.ExtendScalars.Flat
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! Complete I.3.1.3.1. The canonical comparison from the original Habiro
nerve to each of the enlarged nerves, before and after specialization. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.Original

open CategoryTheory Limits _root_.Masullo.ADII.Affine TaylorNerve AlgebraicTopology

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
variable (ν : Enlargement) {A B : SmoothZ}

section Finite

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']

private theorem presentation_ext {U : ToricPresentation e R} {V : ToricPresentation k R'}
    {f g : PresentationMap U.toAmbient U.J V.toAmbient V.J}
    (hfg : f.toRingHom = g.toRingHom) : f = g := by
  cases f with
  | mk f _ _ =>
    cases g with
    | mk g _ _ =>
      have he : f = g := TauCeti.PreLambdaHom.ext (RingHom.congr_fun hfg)
      subst g
      rfl

/-- The original and enlarged coface maps use the same polynomial substitutions. -/
@[expose] def finiteArrow (U : ToricPresentation e R) :
    cech habiroData U ⟶ cech (enlargedData ν) U where
  app a := includeEnvelope (U.blocks a.len) ν
  naturality _ _ f := includeEnvelope_natural ν (blockPresentationMap U f.toOrderHom)
    (blockPresentationMap_J U _)

private theorem stage_square (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    stageMap habiroData f V W hw ≫ finiteArrow ν (stage B W) =
      finiteArrow ν (stage A V) ≫ stageMap (enlargedData ν) f V W hw := by
  apply NatTrans.ext
  funext a
  let v := labelMap f V W hw
  obtain ⟨g, hgJ, hg, eg⟩ := substitution_app (enlargedData ν) (stage A V) (stage B W) _ v
    (stage_eval_labelMap f V W hw) a
  obtain ⟨p, hpJ, hp, ep⟩ := substitution_app habiroData (stage A V) (stage B W) _ v
    (stage_eval_labelMap f V W hw) a
  have he : p = g := presentation_ext (hp.trans hg.symm)
  subst p
  rw [NatTrans.comp_app, NatTrans.comp_app]
  unfold stageMap
  rw [ep, eg]
  exact includeEnvelope_natural ν g hgJ

end Finite

/-- The maps of finite nerves are compatible with enlarging the generating set. -/
def stagesArrow (A : SmoothZ) : stages habiroData A ⟶ stages (enlargedData ν) A where
  app V := finiteArrow ν (stage A V)
  naturality V W i := stage_square ν (𝟙 A) V W (fun _ hx => leOfHom i hx)

private theorem paste {C : Type*} [Category* C]
    {X Y X' Y' P Q P' Q' : C}
    {i : X ⟶ P} {j : Y ⟶ Q} {i' : X' ⟶ P'} {j' : Y' ⟶ Q'}
    {f : P ⟶ Q} {g : P' ⟶ Q'} {u : X ⟶ Y} {v : X' ⟶ Y'}
    {s : X ⟶ X'} {t : Y ⟶ Y'} {a : P ⟶ P'} {b : Q ⟶ Q'}
    (hi : i ≫ f = u ≫ j) (hi' : i' ≫ g = v ≫ j')
    (ha : i ≫ a = s ≫ i') (hb : j ≫ b = t ≫ j') (hs : u ≫ t = s ≫ v) :
    i ≫ f ≫ b = i ≫ a ≫ g := by
  rw [← Category.assoc, hi, Category.assoc, hb, ← Category.assoc, hs,
    Category.assoc, ← hi', ← Category.assoc, ← ha, Category.assoc]

/-- Paper: Complete, Theorem I.3.1.3.1, p. 76. The canonical map before specializing,
natural even for substitutions identifying several generators. -/
def commonArrow : commonFunctor habiroData ⟶ commonFunctor (enlargedData ν) where
  app A := colimMap (stagesArrow ν A)
  naturality A B f := by
    apply colimit.hom_ext
    intro V
    obtain ⟨W, hw⟩ := exists_targetStage f V
    exact paste (ι_commonMap habiroData f V W hw)
      (ι_commonMap (enlargedData ν) f V W hw) (ι_colimMap (stagesArrow ν A) V)
      (ι_colimMap (stagesArrow ν B) W) (stage_square ν f V W hw)

private theorem image {C D J : Type*} [Category* C] [Category* D] [Category* J]
    {F H : J ⥤ C} [HasColimit F] [HasColimit H] (G : C ⥤ D) (f : F ⟶ H)
    (P : IsColimit (G.mapCocone (colimit.cocone F)))
    (Q : IsColimit (G.mapCocone (colimit.cocone H)))
    (hf : ∀ j, IsIso (G.map (f.app j))) :
    IsIso (G.map (colimMap f)) := by
  have hiso : IsIso (Functor.whiskerRight f G) := by
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro j
    exact hf j
  let e : F ⋙ G ≅ H ⋙ G := asIso (Functor.whiskerRight f G)
  have he : G.map (colimMap f) = (P.coconePointsIsoOfNatIso Q e).hom := by
    apply P.hom_ext
    intro j
    refine Eq.trans ?_ (P.comp_coconePointsIsoOfNatIso_hom Q e j).symm
    change G.map (colimit.ι F j) ≫ G.map (colimMap f) =
      G.map (f.app j) ≫ G.map (colimit.ι H j)
    rw [← G.map_comp, ι_colimMap, G.map_comp]
  rw [he]
  infer_instance

local notation "U₀" =>
  (forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
    forget₂ (AlgCat Habiro) (ModuleCat Habiro))
local notation "alt" => (alternatingCofaceMapComplex (ModuleCat Habiro))
local notation "U₁" => (Functor.obj (Functor.whiskeringRight SimplexCategory _ _) U₀)
local notation "kₘ[" m "]" => CyclotomicField m ℚ

private def specialized (m : ℕ) [NeZero m] :
    (SimplexCategory ⥤ CommAlgCat.{0} Habiro) ⥤ SimplexCategory ⥤ ModuleCat.{0} kₘ[m] :=
  U₁ ⋙ (CosimplicialObject.whiskering _ _).obj (ModuleCat.extendScalars (zetaHom m))

private def primary_colimit (m : ℕ) [NeZero m]
    {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Habiro)) :
    IsColimit ((specialized m).mapCocone (colimit.cocone F)) := by
  apply evaluationJointlyReflectsColimits
  intro a
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj a
  have h : IsColimit ((U₀).mapCocone (ev.mapCocone (colimit.cocone F))) := by
    apply isColimitOfReflects (forget (ModuleCat.{0} Habiro))
    exact isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
      (isColimitOfPreserves ev (colimit.isColimit F))
  exact isColimitOfPreserves (ModuleCat.extendScalars (zetaHom m)) h

/-- The alternating complex of the original common envelope diagram. -/
@[expose] def ordinary :
    SmoothZ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  commonFunctor habiroData ⋙ U₁ ⋙ alt

/-- The cochain map induced by inclusion of fractions. -/
def comparison : ordinary ⟶ FirstPoint.nerve ν :=
  Functor.whiskerRight (commonArrow ν) (U₁ ⋙ alt)

private theorem specialize_common (m : ℕ) [NeZero m]
    (hc : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R),
      IsIso ((ModuleCat.extendScalars (zetaHom m)).map ((U₀).map (includeEnvelope U ν))))
    (A : SmoothZ) : IsIso ((specialized m).map ((commonArrow ν).app A)) := by
  let := generatingSets_filtered A
  refine image (specialized m) (stagesArrow ν A)
    (primary_colimit m _) (primary_colimit m _) ?_
  intro V
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro a
  exact hc ((stage A V).blocks a.len)

private theorem iso_transport {C D : Type*} [Category* C] [Category* D]
    {F H : C ⥤ D} (e : F ≅ H) {A B : C} (f : A ⟶ B)
    (hf : IsIso (H.map f)) : IsIso (F.map f) := by
  have eq : F.map f = e.hom.app A ≫ H.map f ≫ e.inv.app B := by
    rw [← Category.assoc, ← e.hom.naturality, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [eq]
  infer_instance

/-- Paper: Complete, Theorem I.3.1.3.1, p. 76. A coefficient isomorphism on all toric
presentations remains an isomorphism on the actual alternating cochains of the
filtered colimit, with the original maps on labels. -/
theorem comparison_fibre_of_coefficients (m : ℕ) [NeZero m]
    (hc : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R),
      IsIso ((ModuleCat.extendScalars (zetaHom m)).map ((U₀).map (includeEnvelope U ν))))
    (A : SmoothZ) :
    IsIso (((ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℕ)).map
      ((comparison ν).app A)) := by
  let G := ModuleCat.extendScalars (zetaHom m)
  let H := alternatingCofaceMapComplex (ModuleCat.{0} kₘ[m])
  have := specialize_common ν m hc A
  exact iso_transport
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso G)
    ((U₁).map ((commonArrow ν).app A)) (H.map_isIso ((specialized m).map ((commonArrow ν).app A)))

local notation "upN" => ComplexShape.embeddingUpNat

/-- The canonical arrow as a transformation of integer-indexed nerve complexes. -/
@[expose] def extended :
    ordinary ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⟶ NaturalEta.nerve ν :=
  Functor.whiskerRight (comparison ν) (ComplexShape.embeddingUpNat.extendFunctor _)

private theorem arrow_iso {C : Type*} [Category* C] {A B P Q : C}
    (f : A ⟶ B) (g : P ⟶ Q) (e : P ≅ A) (d : Q ≅ B)
    (h : f ≫ d.inv = e.inv ≫ g) (hg : IsIso g) : IsIso f := by
  have hf : f = e.inv ≫ g ≫ d.hom := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hf]
  infer_instance

/-- The same isomorphism on the extended complexes used to compute derived
fibres and Bockstein maps. -/
theorem extended_fibre_of_coefficients (m : ℕ) [NeZero m]
    (hc : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R),
      IsIso ((ModuleCat.extendScalars (zetaHom m)).map ((U₀).map (includeEnvelope U ν))))
    (A : SmoothZ) :
    IsIso (((ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((extended ν).app A)) := by
  let G := ModuleCat.extendScalars (zetaHom m)
  have := comparison_fibre_of_coefficients ν m hc A
  exact arrow_iso _ _ (HomologicalComplex.mapHomologicalComplexExtendIso G (ordinary.obj A) upN)
    (HomologicalComplex.mapHomologicalComplexExtendIso G ((FirstPoint.nerve ν).obj A) upN)
    (HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality G _
      ((comparison ν).app A) upN)
    ((ComplexShape.embeddingUpNat.extendFunctor _).map_isIso
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map ((comparison ν).app A)))

section

/-- On each generating set, the map of the stages is the finite nerve inclusion. -/
theorem stagesArrow_app (A : SmoothZ) (V : generatingSets A.obj) :
    (stagesArrow ν A).app V = finiteArrow ν (stage A V) := by
  rfl

/-- In each simplex the stage comparison is the inclusion of the completed envelopes. -/
theorem stagesArrow_app_app (A : SmoothZ) (V : generatingSets A.obj) (a : SimplexCategory) :
    ((stagesArrow ν A).app V).app a = includeEnvelope ((stage A V).blocks a.len) ν := by
  rfl

/-- The alternating cochain map is induced by the colimit of the finite nerve inclusions. -/
theorem comparison_app (A : SmoothZ) :
    (comparison ν).app A = (alt).map ((U₁).map (colimMap (stagesArrow ν A))) := by
  rfl

end

end Masullo.ADII.Hab.Original
