module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Lex
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Morphisms

/-!
# Computing maps on a presentation

A map to each stage is represented by a map in the original category.
After realization, all representatives give the same projection from
the inverse limit. In particular this applies to the underlying spaces
of BMS §5.2.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits Opposite

universe v u u' w

namespace Pro

variable {C : Type u} [Category.{v} C] {I J : Type v} [SmallCategory I]
    [IsCofiltered I] [SmallCategory J] [IsCofiltered J]
    (U : I ⥤ C) (V : J ⥤ C)

/-- Projection to a given constant stage. -/
@[expose] def π (i : I) : ofDiagram U ⟶ (constPro C).obj (U.obj i) :=
  (colimit.ι (U.op ⋙ Ind.yoneda) (op i)).op

/-- Existence of a representative in each component of the limit-colimit formula. -/
theorem stage_factor (f : ofDiagram U ⟶ ofDiagram V) (j : J) :
    ∃ (i : I) (d : U.obj i ⟶ V.obj j), f ≫ π V j = π U i ≫ (constPro C).map d := by
  obtain ⟨i, a, ha⟩ := Tower.factor (colimit.isColimit (U.op ⋙ Ind.yoneda))
    (A := op (V.obj j)) (f ≫ π V j).unop
  obtain ⟨d, rfl⟩ := Ind.yoneda.map_surjective a
  exact ⟨i.unop, d.unop, congrArg Quiver.Hom.op ha.symm⟩

variable {D : Type u'} [Category.{w} D] [HasCofilteredLimitsOfSize.{v,v} D] (F : C ⥤ D)

/-- The realized system with explicit projections. -/
@[expose] def stageCone : Cone (U ⋙ F) :=
  (Cone.postcompose (Functor.isoWhiskerLeft U (extendConst F)).hom).obj
    (((extend F).mapCone (colimit.cocone (U.op ⋙ Ind.yoneda)).op).whisker (opOp I))

/-- The explicit projections exhibit the realized pro-object as the inverse limit. -/
def stageLimit : IsLimit (stageCone U F) :=
  (IsLimit.postcomposeHomEquiv (Functor.isoWhiskerLeft U (extendConst F)) _).symm
    ((Functor.Initial.isLimitWhiskerEquiv (opOp I) _).symm
      (isLimitOfPresentation F (U := U.op) (colimit.isColimit _)))

/-- Compute one projection of the realized arrow using any representative. -/
theorem stage_map (f : ofDiagram U ⟶ ofDiagram V) {j : J} {i : I}
    (d : U.obj i ⟶ V.obj j) (h : f ≫ π V j = π U i ≫ (constPro C).map d) :
    (extend F).map f ≫ (stageCone V F).π.app j = (stageCone U F).π.app i ≫ F.map d := by
  change (extend F).map f ≫ (extend F).map (π V j) ≫ (extendConst F).hom.app _ =
    ((extend F).map (π U i) ≫ (extendConst F).hom.app _) ≫ F.map d
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc,
    Category.assoc, ← (extendConst F).hom.naturality d]
  rfl

/-- Two choices of source stage for the same target projection agree on the limit. -/
theorem stage_independent (f : ofDiagram U ⟶ ofDiagram V) {j : J} {i k : I}
    (d : U.obj i ⟶ V.obj j) (e : U.obj k ⟶ V.obj j)
    (hd : f ≫ π V j = π U i ≫ (constPro C).map d)
    (he : f ≫ π V j = π U k ≫ (constPro C).map e) :
    (stageCone U F).π.app i ≫ F.map d = (stageCone U F).π.app k ≫ F.map e :=
  (stage_map U V F f d hd).symm.trans (stage_map U V F f e he)

end Pro

end Masullo.Foundations.PrismaticSite.ProEtale
