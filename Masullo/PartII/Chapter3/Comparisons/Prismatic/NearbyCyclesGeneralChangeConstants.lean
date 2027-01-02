module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeLift
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeDirect

/-!
# Change of formal target for arc sections of constants
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

variable {X : PadicFormalTarget P} {Y : PadicFormalTarget Q}
    (g : (forgetBase a).obj Y ⟶ X)

open DerivedCategory NearbyCriterion NearbyCoverage AdicConstants
attribute [local instance] HasDerivedCategory.standard

local notation "T" => restriction a g

/-- Constant complexes restrict canonically across every change of models. -/
@[expose] def constantChange (m : ℕ) :
    (T).obj (modelCoefficients X m) ≅ modelCoefficients Y m :=
  ((restrictPresheaf (modelsOver a g)).mapDerivedCategorySingleFunctor 0).app
    ((modelConstant P X).obj (AddCommGrpCat.of (ZMod m)))

theorem constantChange_step (r : ℕ+) :
    (T).map (modelConstantStep P X r) ≫ (constantChange a g (p ^ r.val)).hom =
      (constantChange a g (p ^ (r+1).val)).hom ≫ modelConstantStep Q Y r := by
  rw [modelConstantStep_eq, modelConstantStep_eq]
  exact ((restrictPresheaf (modelsOver a g)).mapDerivedCategorySingleFunctor 0).hom.naturality
    ((modelConstant P X).map (AddCommGrpCat.ofHom (reduction p r)))

/-- The canonical restriction of punctured arc sections of constants.
The map is characterized by its effect on the original constant complex. -/
@[expose] def arcPull (m : ℕ) :
    (T).obj ((arcSections X).obj (modelCoefficients X m)) ⟶
      (arcSections Y).obj (modelCoefficients Y m) :=
  lift Y ((T).map ((arcUnit X).app (modelCoefficients X m)))
    (arc_local a g _ (arc_localization X _))
    ((constantChange a g m).hom ≫ (arcUnit Y).app (modelCoefficients Y m))

@[reassoc] theorem arcPull_one (m : ℕ) :
    (T).map ((arcUnit X).app (modelCoefficients X m)) ≫ arcPull a g m =
      (constantChange a g m).hom ≫ (arcUnit Y).app (modelCoefficients Y m) :=
  lift_spec Y _ (arc_local a g _ (arc_localization X _)) _

theorem arcPull_unique (m : ℕ)
    (l : (T).obj ((arcSections X).obj (modelCoefficients X m)) ⟶
      (arcSections Y).obj (modelCoefficients Y m))
    (h : (T).map ((arcUnit X).app (modelCoefficients X m)) ≫ l =
      (constantChange a g m).hom ≫ (arcUnit Y).app (modelCoefficients Y m)) :
    l = arcPull a g m :=
  lift_unique Y _ (arc_local a g _ (arc_localization X _)) _ _ h

theorem arcPull_step (r : ℕ+) :
    (T).map ((arcSections X).map (modelConstantStep P X r)) ≫ arcPull a g (p ^ r.val) =
      arcPull a g (p ^ (r+1).val) ≫ (arcSections Y).map (modelConstantStep Q Y r) := by
  have h (Z : PadicFormalTarget P) :
      modelConstantStep P Z r ≫ (arcUnit Z).app (modelCoefficients Z (p ^ r.val)) =
        (arcUnit Z).app (modelCoefficients Z (p ^ (r+1).val)) ≫
          (arcSections Z).map (modelConstantStep P Z r) := (arcUnit Z).naturality _
  apply arc_ext Y _ (arc_local a g _ (arc_localization X (modelCoefficients X (p ^ (r+1).val))))
  erw [← assoc, ← Functor.map_comp, ← h X, Functor.map_comp, assoc, arcPull_one,
    arcPull_one_assoc, ← assoc, constantChange_step, assoc]
  exact congrArg ((constantChange a g (p ^ (r+1).val)).hom ≫ ·)
    ((arcUnit Y).naturality (modelConstantStep Q Y r))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
