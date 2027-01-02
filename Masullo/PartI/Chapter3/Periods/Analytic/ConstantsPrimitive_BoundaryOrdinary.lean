module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_BoundaryFamily

/-!
# Long exact sequences on the ordinary coefficient objects

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use naturality of the degree-zero comparison to transport the
connecting maps and their exactness to ordinary cohomology.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits DerivedCategory.Plus ConstantsArrow
attribute [local instance] HasDerivedCategory.standard Functor.commShiftRightDerivedFunctorPlus
  Functor.isTriangulated_rightDerivedFunctorPlus
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives C]
    {R : Type 1} [CommRing R] (G : C ⥤ ModuleCat.{1} R) [G.Additive]


open CategoryTheory.Pretriangulated Stacks.DerivedIndexing

local notation "I" => DerivedCategory.Plus.singleFunctor C 0

variable {X Y : C} (a : ℕ → (X ⟶ Y)) (b t w : ℕ → (Y ⟶ Y))

local notation "J(" i ")" => (I ⋙ groups G (i))


theorem ordinary_boundary (hz : ∀ n, a n ≫ b n = 0)
    (he : ∀ n, (ShortComplex.mk (a n) (b n) (hz n)).ShortExact)
    (ha : ∀ n m, a n ≫ w m = a (n + m))
    (hb : ∀ n m, b n ≫ t m = w m ≫ b (n + m)) :
    integralBoundary (X := fun i => ↥((ordinaryGroups G i).obj X))
      (Y := fun i => ↥((ordinaryGroups G i).obj Y))
      (fun i n => (ordinaryGroups G i).map (a n)) (fun i n => (ordinaryGroups G i).map (b n))
      (fun i m => (ordinaryGroups G i).map (t m)) := by
  refine integralBoundary.of_equiv
    (fun i => ((singleGroupsIso G i).app X).toLinearEquiv.toAddEquiv)
    (fun i => ((singleGroupsIso G i).app Y).toLinearEquiv.toAddEquiv)
    ?_ ?_ ?_ (single_boundary G a b t w hz he ha hb)
  · exact fun i n x => ConcreteCategory.congr_hom ((singleGroupsIso G i).hom.naturality (a n)) x
  · exact fun i n y => ConcreteCategory.congr_hom ((singleGroupsIso G i).hom.naturality (b n)) y
  · exact fun i m y => ConcreteCategory.congr_hom ((singleGroupsIso G i).hom.naturality (t m)) y

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
