module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeCriterion

/-!
# Computing the fibre test using a retraction onto supports

Paper: Complete I.3.5.3.2, p. 104. Repetitions in the tuple diagram
are immaterial for the derived limit of a complex coming from supports.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.Complete.EInfinity CechLimit CechLimit.Restriction
open AtlasOpens hiding pull
attribute [local instance] HasDerivedCategory.standard

variable {I : Type} [PartialOrder I] (s : I ⥤ Atlas) (R : Type) [CommRing R] (i : I)
local notation "F" => (Functor.Elements
  (TupleSupport.labels (Cover.ι (Atlas.cover (Functor.obj s i)))))ᵒᵖ
local notation "N" => (ModuleCat R : Type 2)
local notation "E" => Functor.obj (CategoryTheory.evaluation I N) i
local notation "H" L:max => Functor.mapHomologicalComplex L (ComplexShape.up ℤ)

variable {X : CochainComplex (I ⥤ ModuleCat.{1} R) ℤ}
  {Y : CochainComplex ((Functor.Elements (labels s))ᵒᵖ ⥤ ModuleCat.{1} R) ℤ}
  (f : (along R (outer s)).obj X ⟶ Y) {J : Type} [SmallCategory J]

/-- Reduction to a K-injective complex on a retract, with the required
compatibility checked on the ordinary projections in each degree. -/
theorem limit_of_retraction (w : F ⥤ J) (r : Retraction w) (T : CochainComplex (J ⥤ N) ℤ)
    [T.IsKInjective] (b : (along R (fibre s i)).obj Y ≅ (along R w).obj T)
    (g : (H E).obj X ⟶ (ordinary R J).obj T) [IsIso g]
    (h : ∀ (n : ℤ) (x : F), (f.f n).app ((fibre s i).obj x) ≫ (b.hom.f n).app x =
      g.f n ≫ limit.π (T.X n) (w.obj x)) :
    IsIso (toFibreLimit s R i f) := by
  have e : fibreCone s R i f ≫ (ordinary R F).map b.hom = g ≫ Restriction.restrict R w T := by
    apply HomologicalComplex.hom_ext
    intro n
    apply limit.hom_ext
    intro x
    change (coneAt s R i (f.f n) ≫ lim.map (b.hom.f n)) ≫ _ =
      (g.f n ≫ limit.pre (T.X n) w) ≫ _
    erw [Category.assoc, limMap_π, ← Category.assoc, coneAt_π, Category.assoc, limit.pre_π]
    exact h n x
  have a : toFibreLimit s R i f ≫ (total R F).map b.hom =
      (localize R).map g ≫ unit R T ≫ Restriction.pull R w T := by
    unfold toFibreLimit
    erw [Category.assoc, unit_natural, ← Functor.map_comp_assoc, e, Functor.map_comp,
      Category.assoc, unit_pull]
  have hb : IsIso ((total R F).map b.hom) := ((total R F).mapIso b).isIso_hom
  rw [← isIso_comp_right_iff _ ((total R F).map b.hom), a]
  exact IsIso.comp_isIso' ((localize R).map_isIso g)
    (IsIso.comp_isIso' (unit_inv R T) (pull_inv R r T))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
