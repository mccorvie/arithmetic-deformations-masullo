module

public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.Topology.Category.TopCat.Limits.Basic
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Pro_Imports

/-!
# Inverse systems for the analytic pro-étale site

Paper: Theorem I.3.5.3.1, p. 102 (background to BMS Definition 9.1).
We use the pro-category of BMS §5.2, with indexing categories small in the
hom universe. Realization uses the category of *all* maps to constants.
The finality theorem for ind-presentations computes this large limit on any
small presentation, so maps of spaces do not depend on representatives.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits Opposite

universe v u u' w

variable (C : Type u) [Category.{v} C]

/-- The dual of Mathlib's ind-completion of the opposite category. -/
@[expose] def Pro := (Ind Cᵒᵖ)ᵒᵖ

instance Pro.category : Category.{v} (Pro C) := inferInstanceAs (Category (Ind Cᵒᵖ)ᵒᵖ)

instance Pro.cofilteredLimits : HasCofilteredLimits (Pro C) :=
  inferInstanceAs (HasCofilteredLimits (Ind Cᵒᵖ)ᵒᵖ)

instance Pro.limits [HasFiniteLimits C] : HasLimits (Pro C) :=
  inferInstanceAs (HasLimits (Ind Cᵒᵖ)ᵒᵖ)

instance Pro.finiteLimits [HasFiniteLimits C] : HasFiniteLimits (Pro C) :=
  inferInstanceAs (HasFiniteLimits (Ind Cᵒᵖ)ᵒᵖ)

/-- The constant pro-object functor. -/
@[expose] def constPro : C ⥤ Pro C := Ind.yoneda.rightOp

/-- Constants embed fully faithfully. -/
def constProFullyFaithful : (constPro C).FullyFaithful :=
  Ind.yoneda.fullyFaithful.rightOp

instance constProFull : (constPro C).Full := (constProFullyFaithful C).full
instance constProFaithful : (constPro C).Faithful := (constProFullyFaithful C).faithful

instance constProLex : PreservesFiniteLimits (constPro C) :=
  preservesFiniteLimits_rightOp Ind.yoneda

namespace Pro

variable {C} {I J : Type v} [SmallCategory I] [IsCofiltered I]
  [SmallCategory J] [IsCofiltered J]

/-- The formal inverse limit of a small cofiltered diagram. -/
@[expose] def ofDiagram (U : I ⥤ C) : Pro C :=
  op ((Ind.lim Iᵒᵖ).obj U.op)

/-- The formal inverse limit is the categorical limit of constants. -/
def ofDiagramIso (U : I ⥤ C) : ofDiagram U ≅ limit (U ⋙ constPro C) :=
  (limitRightOpIsoOpColimit (U.op ⋙ Ind.yoneda)).symm

/-- Every pro-object has a small cofiltered presentation. -/
theorem exists_presentation (X : Pro C) :
    ∃ (K : Type v) (_ : SmallCategory K) (_ : IsCofiltered K) (U : K ⥤ C),
      Nonempty (X ≅ ofDiagram U) := by
  let A := (unop X : Ind Cᵒᵖ)
  exact ⟨A.presentation.Iᵒᵖ, inferInstance, inferInstance, A.presentation.F.leftOp,
    ⟨A.colimitPresentationCompYoneda.op ≪≫
      (Functor.Final.colimitIso (unopUnop A.presentation.I)
        (A.presentation.F ⋙ Ind.yoneda)).op⟩⟩

/-- The covariant functor on the double opposite represented by a pro-object. -/
@[expose] def stages (X : Pro C) : Cᵒᵖᵒᵖ ⥤ Type v :=
  (Ind.inclusion Cᵒᵖ).obj (unop X)

/-- Computing the functor of stages on a given diagram. -/
def stagesIso (U : I ⥤ C) : stages (ofDiagram U) ≅ colimit (U.op ⋙ yoneda) :=
  Ind.limCompInclusion.app U.op

section

private def stagesHom (X : Ind Cᵒᵖ) :
    Ind.yoneda.rightOp ⋙ yoneda.obj X ≅ opOp C ⋙ (Ind.inclusion Cᵒᵖ).obj X :=
  NatIso.ofComponents (fun T =>
    ((Ind.inclusion.fullyFaithful.homEquiv.trans
      ((Ind.yonedaCompInclusion.app (op T)).homCongr (Iso.refl _))).trans
      yonedaEquiv).toIso) (by
        intro T S f
        ext g
        change yonedaEquiv ((Ind.yonedaCompInclusion.inv.app (op S)) ≫
          (Ind.inclusion _).map (Ind.yoneda.map f.op ≫ g)) =
          ((Ind.inclusion _).obj X).map f.op.op
            (yonedaEquiv (Ind.yonedaCompInclusion.inv.app (op T) ≫
              (Ind.inclusion _).map g))
        rw [yonedaEquiv_naturality, Functor.map_comp, ← Category.assoc,
          ← Category.assoc, Ind.yonedaCompInclusion.inv.naturality]
        rfl)

end

/-- The usual limit-colimit formula. The inner colimit is computed pointwise. -/
def homEquiv (U : I ⥤ C) (V : J ⥤ C) :
    (ofDiagram U ⟶ ofDiagram V) ≃
      limit (V ⋙ opOp C ⋙ colimit (U.op ⋙ yoneda)) :=
  (opEquiv (ofDiagram U) (ofDiagram V)).trans
    ((colimitHomIsoLimitYoneda' (V.op ⋙ Ind.yoneda) ((Ind.lim _).obj U.op)) ≪≫
      HasLimit.isoOfNatIso (Functor.isoWhiskerLeft V (stagesHom _ ≪≫
        Functor.isoWhiskerLeft (opOp C) (stagesIso U)))).toEquiv

/-- At a target stage the inner colimit consists of maps in the original category. -/
def stageIso (U : I ⥤ C) (T : C) :
    (colimit (U.op ⋙ yoneda)).obj (op (op T)) ≅ colimit (U.op ⋙ yoneda.obj T) :=
  colimitObjIsoColimitCompEvaluation _ _ ≪≫
    HasColimit.isoOfNatIso (NatIso.ofComponents (fun _ => (opEquiv _ _).toIso)
      (by intros; rfl))

section Realization

variable {D : Type u'} [Category.{w} D] [HasCofilteredLimitsOfSize.{v,v} D] (F : C ⥤ D)

/-- The universal diagram over all maps from a pro-object to constants. -/
@[expose] def diagram (X : Pro C) :
    (CostructuredArrow yoneda (stages X))ᵒᵖ ⥤ D :=
  (CostructuredArrow.proj yoneda (stages X)).leftOp ⋙ F

instance hasLimitDiagram (X : Pro C) : HasLimit (diagram F X) :=
  Functor.Initial.hasLimit_of_comp (unop X : Ind Cᵒᵖ).presentation.toCostructuredArrow.op

/-- Contravariance in the representing ind-object. -/
@[expose] def reindex {X Y : Pro C} (f : X ⟶ Y) :
    (CostructuredArrow yoneda (stages Y))ᵒᵖ ⥤
      (CostructuredArrow yoneda (stages X))ᵒᵖ :=
  (CostructuredArrow.map ((Ind.inclusion Cᵒᵖ).map f.unop)).op

/-- Universal map induced by reindexing. -/
@[expose] def extensionMap {X Y : Pro C} (f : X ⟶ Y) :
    limit (diagram F X) ⟶ limit (diagram F Y) :=
  limit.lift (diagram F Y) ((limit.cone (diagram F X)).whisker (reindex f))

section

private theorem extensionMap_π {X Y : Pro C} (f : X ⟶ Y)
    (a : (CostructuredArrow yoneda (stages Y))ᵒᵖ) :
    extensionMap F f ≫ limit.π (diagram F Y) a =
    limit.π (diagram F X) ((reindex f).obj a) :=
  limit.lift_π (F := diagram F Y) _ _

private theorem projection_id (X : Pro C) (a : (CostructuredArrow yoneda (stages X))ᵒᵖ) :
    limit.π (diagram F X) ((reindex (𝟙 X)).obj a) = limit.π (diagram F X) a := by
  let p : (yoneda.obj a.unop.left ⟶ stages X) →
      (limit (diagram F X) ⟶ F.obj a.unop.left.unop) := fun t =>
    limit.π (diagram F X) (op (CostructuredArrow.mk t))
  apply congrArg p (a₁ := a.unop.hom ≫ (Ind.inclusion _).map (𝟙 (unop X))) (a₂ := a.unop.hom)
  erw [(Ind.inclusion Cᵒᵖ).map_id, Category.comp_id]

private theorem projection_comp {X Y Z : Pro C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : (CostructuredArrow yoneda (stages Z))ᵒᵖ) :
    limit.π (diagram F X) ((reindex (f ≫ g)).obj a) =
    limit.π (diagram F X) ((reindex f).obj ((reindex g).obj a)) := by
  let p : (yoneda.obj a.unop.left ⟶ stages X) →
      (limit (diagram F X) ⟶ F.obj a.unop.left.unop) := fun t =>
    limit.π (diagram F X) (op (CostructuredArrow.mk t))
  apply congrArg p (a₁ := a.unop.hom ≫ (Ind.inclusion _).map (g.unop ≫ f.unop))
    (a₂ := (a.unop.hom ≫ (Ind.inclusion _).map g.unop) ≫ (Ind.inclusion _).map f.unop)
  rw [Functor.map_comp]
  exact (Category.assoc _ _ _).symm

end

/-- Extend a functor to pro-objects by actual inverse limits in the target. -/
@[expose] def extend : Pro C ⥤ D where
  obj X := limit (diagram F X)
  map f := extensionMap F f
  map_id X := by
    apply limit.hom_ext
    intro a
    rw [extensionMap_π, Category.id_comp]
    exact projection_id F X a
  map_comp f g := by
    apply limit.hom_ext
    intro a
    rw [Category.assoc, extensionMap_π, extensionMap_π]
    exact (projection_comp F f g a).trans (extensionMap_π F f _).symm

/-- The projection formula on all stages also determines the action on morphisms. -/
theorem extend_map_π {X Y : Pro C} (f : X ⟶ Y)
    (a : (CostructuredArrow yoneda (stages Y))ᵒᵖ) :
    (extend F).map f ≫ limit.π (diagram F Y) a =
    limit.π (diagram F X) ((reindex f).obj a) :=
  extensionMap_π F f a

/-- A cofiltered presentation computes the extension by a small inverse limit. -/
def extendIso (U : I ⥤ C) : (extend F).obj (ofDiagram U) ≅ limit (U ⋙ F) := by
  let P : IndObjectPresentation (stages (ofDiagram U)) :=
    (IndObjectPresentation.ofCocone (F := U.op) (colimit.cocone _)
      (colimit.isColimit _)).extend (stagesIso U).inv
  let Q := P.toCostructuredArrow.op
  exact (Functor.Initial.limitIso Q (diagram F (ofDiagram U))).symm ≪≫
    Functor.Initial.limitIso (unopUnop I) (U ⋙ F)



/-- Component of the comparison on constants. -/
@[expose] def atConstant (T : C) : (extend F).obj ((constPro C).obj T) ⟶ F.obj T :=
  limit.π (diagram F ((constPro C).obj T))
    (op (CostructuredArrow.mk (Ind.yonedaCompInclusion.inv.app (op T))))

instance isoAtConstant (T : C) : IsIso (atConstant F T) := by
  apply IsLimit.isIso_π_app_of_isInitial (limit.isLimit (diagram F ((constPro C).obj T)))
    (op (CostructuredArrow.mk (Ind.yonedaCompInclusion.inv.app (op T))))
  exact IsTerminal.op _ (CostructuredArrow.mkIdTerminal (S := yoneda) (Y := op T))

/-- Extending and then restricting to constants recovers the original functor. -/
@[expose] def extendConst : constPro C ⋙ extend F ≅ F :=
  NatIso.ofComponents (fun T => asIso (atConstant F T)) (by
    intro T S f
    let a : CostructuredArrow yoneda (stages ((constPro C).obj T)) :=
      CostructuredArrow.mk (Ind.yonedaCompInclusion.inv.app (op T))
    let b : CostructuredArrow yoneda (stages ((constPro C).obj S)) :=
      CostructuredArrow.mk (Ind.yonedaCompInclusion.inv.app (op S))
    let g : ((reindex ((constPro C).map f)).obj (op b)).unop ⟶ a :=
      CostructuredArrow.homMk f.op (Ind.yonedaCompInclusion.inv.naturality f.op)
    exact (extend_map_π F ((constPro C).map f) (op b)).trans
      (limit.w (diagram F ((constPro C).obj T)) g.op).symm)

end Realization

variable {E : Type u'} [Category.{v} E]

/-- Functoriality of pro-objects. No exactness assumption on the functor is necessary. -/
@[expose] def map (F : C ⥤ E) : Pro C ⥤ Pro E := extend (F ⋙ constPro E)

/-- The pro-functor commutes with the constant embeddings. -/
def mapConst (F : C ⥤ E) : constPro C ⋙ map F ≅ F ⋙ constPro E :=
  extendConst (F ⋙ constPro E)

/-- The comparison with a constant diagram is the specified constant-stage projection. -/
theorem mapConst_hom_app (F : C ⥤ E) (V : C) :
    (mapConst F).hom.app V = atConstant (F ⋙ constPro E) V := by rfl

/-- Applying the functor to the stages computes its extension. -/
def mapIso (F : C ⥤ E) (U : I ⥤ C) :
    (map F).obj (ofDiagram U) ≅ ofDiagram (U ⋙ F) :=
  extendIso (F ⋙ constPro E) U ≪≫ (ofDiagramIso (U ⋙ F)).symm

/-- The underlying space functor of BMS §5.2. -/
@[expose] def space (T : C ⥤ TopCat.{v}) : Pro C ⥤ TopCat.{v} := extend T

/-- Realization is the topological inverse limit, for any presentation. -/
def spaceIso (T : C ⥤ TopCat.{v}) (U : I ⥤ C) :
    (space T).obj (ofDiagram U) ≅ limit (U ⋙ T) :=
  extendIso T U

end Pro

end Masullo.Foundations.PrismaticSite.ProEtale
