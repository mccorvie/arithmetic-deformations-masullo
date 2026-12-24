module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Category.Grp.Colimits

/-!
# The presheaf in the proof of Scholze's Lemma 3.16

Paper: Scholze1, Lemma 3.16, p. 27. The left Kan extension defining
inverse image before sheafification is the filtered colimit on every
admissible presentation. We use the finality of an ind-presentation.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow

open CategoryTheory CategoryTheory.Limits Opposite ProEtale

section

variable {B D : Type*} [Category* B] [Category* D] {L L' : B ⥤ D}

private def changeSource (e : L ≅ L') (X : D) :
    CostructuredArrow L X ≌ CostructuredArrow L' X :=
  CostructuredArrow.map₂Iso (S := L) (U := L') (F := .refl) (G := .refl)
    e.inv e.hom (by ext; simp) (by ext; simp) (𝟙 X) (𝟙 X) (by simp) (by simp)

end

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)

section

local notation "D" => ObjectProperty.FullSubcategory (objects S)

private def includeStages : Dᵒᵖ ⥤ Cᵒᵖᵒᵖ ⥤ Type :=
  (objects S).ι.op ⋙ unopUnop (Ind Cᵒᵖ) ⋙ Ind.inclusion Cᵒᵖ

private instance includeStagesFull : (includeStages S).Full := by
  let H : (Pro C)ᵒᵖ ⥤ Ind Cᵒᵖ := unopUnop (Ind Cᵒᵖ)
  have : H.Full := inferInstanceAs (unopUnop (Ind Cᵒᵖ)).Full
  exact inferInstanceAs ((objects S).ι.op ⋙ H ⋙ Ind.inclusion Cᵒᵖ).Full

private instance includeStagesFaithful : (includeStages S).Faithful := by
  let H : (Pro C)ᵒᵖ ⥤ Ind Cᵒᵖ := unopUnop (Ind Cᵒᵖ)
  have : H.Faithful := inferInstanceAs (unopUnop (Ind Cᵒᵖ)).Faithful
  exact inferInstanceAs ((objects S).ι.op ⋙ H ⋙ Ind.inclusion Cᵒᵖ).Faithful

private def stageEquiv (X : Dᵒᵖ) :
    CostructuredArrow (ν S).op X ≌ CostructuredArrow yoneda ((includeStages S).obj X) :=
  (CostructuredArrow.post (ν S).op (includeStages S) X).asEquivalence.trans
    (changeSource (L := (ν S).op ⋙ includeStages S) Ind.yonedaCompInclusion _)

end

/-- The presheaf on pro-objects prior to sheafification. -/
@[expose] def stagePresheaf (F : Sheaf (EtaleSite S) AddCommGrpCat.{1}) :
    (objects S).FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{1} :=
  (ν S).op.lan.obj F.obj

/-- Paper: Scholze1, Lemma 3.16, p. 27. Evaluation on a presentation computes
the filtered colimit of the values of F, without any countability restriction. -/
def stagePresheafOnTower (F : Sheaf (EtaleSite S) AddCommGrpCat.{1})
    {I : Type} [SmallCategory I] [IsCofiltered I] (V : I ⥤ C)
    (h : ∀ {i j} (f : i ⟶ j), S.transition (V.map f)) :
    (stagePresheaf S F).obj (op (ofTower S V h)) ≅ colimit (V.op ⋙ F.obj) := by
  let X := op (ofTower S V h)
  let T := (includeStages S).obj X
  let e : colimit (V.op ⋙ yoneda) ≅ T := (Pro.stagesIso V).symm
  let P : IndObjectPresentation T :=
    (IndObjectPresentation.ofCocone (F := V.op) (colimit.cocone _)
      (colimit.isColimit _)).extend e.hom
  let H := CostructuredArrow.proj yoneda T ⋙ F.obj
  have : HasColimit (P.toCostructuredArrow ⋙ H) :=
    inferInstanceAs (HasColimit (V.op ⋙ F.obj))
  have : HasColimit H := Functor.Final.hasColimit_of_comp P.toCostructuredArrow
  exact (ν S).op.leftKanExtensionObjIsoColimit F.obj X ≪≫
    Functor.Final.colimitIso (stageEquiv S X).functor H ≪≫
    ((Functor.Final.isColimitWhiskerEquiv P.toCostructuredArrow _).symm
      (colimit.isColimit H)).coconePointUniqueUpToIso (colimit.isColimit (V.op ⋙ F.obj))

/-- The unit is invertible on every constant pro-object before sheafification. -/
def stagePresheafOnConstants (F : Sheaf (EtaleSite S) AddCommGrpCat.{1}) :
    F.obj ≅ (ν S).op ⋙ stagePresheaf S F :=
  NatIso.ofComponents (fun X =>
    let α := (ν S).op.lanUnit.app F.obj
    have : IsIso (α.app X) :=
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit (ν S).op F.obj
        ((ν S).op.obj X)).isIso_hom_app
    @asIso _ _ _ _ (α.app X) this) (fun f => ((ν S).op.lanUnit.app F.obj).naturality f)

/-- The inverse image of an abelian sheaf is the sheafification of the
presheaf computed by the filtered colimit. -/
def inverseImageIsoSheafify (F : Sheaf (EtaleSite S) AddCommGrpCat.{1}) :
    (inverseImage S).obj F ≅ (presheafToSheaf _ _).obj (stagePresheaf S F) :=
  (Adjunction.leftAdjointUniq (adjunction S)
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (ν S) _ _ _)).app F

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
