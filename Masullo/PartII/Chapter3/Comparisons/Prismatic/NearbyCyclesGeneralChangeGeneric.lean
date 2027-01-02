module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeAnalytic

/-!
# Pullback from the analytic adjunction and its uniqueness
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

local notation "L" => Functor.mapDerivedCategory (analyticPull Y)
local notation "G" => Functor.rightDerivedFunctor (genericSections Y)

section Adjunction

variable {C E : Type*} [Category* C] [Category* E] {U : C ⥤ E} {V : E ⥤ C}
    (j : U ⊣ V) {b c d : C} (f : b ⟶ c)

@[expose] def pullUnit (h : IsIso (U.map f)) (x : b ⟶ d) : c ⟶ V.obj (U.obj d) :=
  (j.homEquiv _ _) (inv (I := h) (U.map f) ≫ U.map x)

theorem pullUnit_spec (h : IsIso (U.map f)) (x : b ⟶ d) :
    f ≫ pullUnit j f h x = x ≫ j.unit.app d := by
  unfold pullUnit
  rw [← j.homEquiv_naturality_left, IsIso.hom_inv_id_assoc, j.homEquiv_unit]
  exact (j.unit.naturality x).symm

theorem pullUnit_unique (h : IsIso (U.map f)) (x : b ⟶ d) (l : c ⟶ V.obj (U.obj d))
    (hl : f ≫ l = x ≫ j.unit.app d) : l = pullUnit j f h x := by
  have e := congrArg (j.homEquiv b (U.obj d)).symm
    (hl.trans (pullUnit_spec j f h x).symm)
  rw [j.homEquiv_naturality_left_symm, j.homEquiv_naturality_left_symm] at e
  exact (j.homEquiv c _).symm.injective ((cancel_epi (U.map f)).mp e)

end Adjunction

variable (m : ℕ) [NeZero m]

/-- Pullback to the adic generic fibre via the analytic adjunction.
Only the unit for the source complex and the restriction of the constant
presheaf are used in the analytic pullback. -/
@[expose] def genericPull :
    (T).obj ((arcSections X).obj (modelCoefficients X m)) ⟶
      (G).obj ((L).obj (modelCoefficients Y m)) :=
  pullUnit (derivedReflection (genericAdj Y)) _ (analytic_restriction a g m)
    (constantChange a g m).hom

theorem genericPull_one :
    (T).map ((arcUnit X).app (modelCoefficients X m)) ≫ genericPull a g m =
      (constantChange a g m).hom ≫ (genericUnit Y).app (modelCoefficients Y m) :=
  pullUnit_spec (derivedReflection (genericAdj Y)) _ (analytic_restriction a g m) _

theorem genericPull_unique
    (l : (T).obj ((arcSections X).obj (modelCoefficients X m)) ⟶
      (G).obj ((L).obj (modelCoefficients Y m)))
    (h : (T).map ((arcUnit X).app (modelCoefficients X m)) ≫ l =
      (constantChange a g m).hom ≫ (genericUnit Y).app (modelCoefficients Y m)) :
    l = genericPull a g m :=
  pullUnit_unique (derivedReflection (genericAdj Y)) _ (analytic_restriction a g m) _ l h

/-- Restricting on the analytic side agrees with first restricting arc
sections of constants and then taking the generic comparison. -/
theorem genericPull_arc :
    arcPull a g m ≫ genericComparison Y m = genericPull a g m := by
  apply genericPull_unique
  rw [arcPull_one_assoc, genericComparison_unit]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
