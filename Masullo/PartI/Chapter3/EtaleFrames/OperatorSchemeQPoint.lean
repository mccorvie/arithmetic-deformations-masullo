module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeSource
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeDivided

/-!
# Projection of the q-crystalline augmentation

Paper: Complete I.3.5.3.2, pp. 103–104. Compute the q-crystalline restriction on an ordered
tuple. Evaluation retains the comparison isomorphism for the two exact restriction functors.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory DerivedCategory PointwiseEta
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {I J : Type} [SmallCategory I] [SmallCategory J]

section

variable {V : Type 2} [Category.{1} V] [Abelian V] (k : J ⥤ I)
local notation "W" t:max => Functor.obj (Functor.whiskeringLeft _ _ V) t
local notation "ev" i:max => Functor.obj (CategoryTheory.evaluation _ V) i
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "cmp" i:max => Functor.mapDerivedCategoryCompIso (W k) (ev i)
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F

theorem eval_comp (i : J) (X : CochainComplex (I ⥤ V) ℤ) :
    (cmp i).hom.app (Q.obj X) ≫ (φ (ev (k.obj i))).hom.app X =
    (D (ev i)).map ((φ (W k)).hom.app X) ≫ (φ (ev i)).hom.app
      (((W k).mapHomologicalComplex (.up ℤ)).obj X) := by
  have h : (Functor.mapHomologicalComplexCompIso
      (Iso.refl (W k ⋙ ev i)) (.up ℤ)).hom.app X = 𝟙 _ := by
    exact HomologicalComplex.hom_ext _ _ fun _ => rfl
  erw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, h, Q.map_id, Category.id_comp,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

theorem eval_strict {T : I ⥤ CochainComplex V ℤ} {X : J ⥤ CochainComplex V ℤ}
    (a : k ⋙ T ⟶ X) (i : J) :
    (D (ev i)).map (strictArrow k a) ≫ (collectQEval X i).hom =
      (cmp i).hom.app (Q.obj (collectQ.obj T)) ≫
        (collectQEval T (k.obj i)).hom ≫ Q.map (a.app i) := by
  erw [strictArrow, Functor.map_comp, Category.assoc, Evaluates.strict a i,
    ← Category.assoc ((cmp i).hom.app _), eval_comp k i, Category.assoc]
  rfl

end

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "F" => qLowerComplex (QBase.period c)
local notation "Qb" => Atlas.underlying ⋙ qLowerComplex (QBase.period c)
local notation "KF" => AtlasOpens.kummerOnFactors c
local notation "W" t:max => Functor.obj (Functor.whiskeringLeft _ _ N) t
local notation "base" s:max => Q.obj (collectQ.obj (s ⋙ Qb))
local notation "ev" i:max => Functor.obj (CategoryTheory.evaluation _ N) i
local notation "der" t:max => Functor.mapDerivedCategory t

theorem qToRows_point (s : I ⥤ Atlas) (i : (Functor.Elements (labels s))ᵒᵖ) :
    (der (ev i)).map (qToRows c s) ≫ (collectQEval (incidence s ⋙ KF) i).hom =
    (Functor.mapDerivedCategoryCompIso (W (outer s)) (ev i)).hom.app (base s) ≫
      (collectQEval (s ⋙ Qb) ((outer s).obj i)).hom ≫ Q.map ((F).map ((tupleBase s).app i)) ≫
        (pointKummer c).hom.app ((incidence s).obj i) := by
  erw [qToRows, Functor.map_comp, Category.assoc, qKummer_evaluates c (incidence s) i,
    ← Category.assoc, qToPieces, eval_strict, Category.assoc, Category.assoc (collectQEval _ _).hom]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
