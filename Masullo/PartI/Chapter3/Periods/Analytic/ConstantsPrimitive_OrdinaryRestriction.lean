module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinaryGroups
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TransferExact
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ScalarSquare

/-!
# The ordinary map with restricted target

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Before transposing by the scalar adjunction, the ordinary comparison
is natural for commuting squares and preserves isomorphisms when
the change of coefficients is exact.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits ConstantsArrow DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D : Type 2} [Category.{1} C] [Category.{1} D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [EnoughInjectives D]
    {R A : Type 1} [CommRing R] [CommRing A] (f : R →+* A)
    (P : D ⥤ C) [P.Additive]
    (G : C ⥤ ModuleCat.{1} R) [G.Additive] (H : D ⥤ ModuleCat.{1} A) [H.Additive]

local notation "W" => (ModuleCat.restrictScalars f : (ModuleCat A : Type 2) ⥤ (ModuleCat R : Type 2))
local notation "L(" i ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i
local notation "T(" i ")" => DerivedCategory.homologyFunctor (ModuleCat A : Type 2) i


variable (e : P ⋙ G ≅ H ⋙ ModuleCat.restrictScalars.{1} f)

/-- The ordinary comparison on cohomology, as a linear map over the
smaller coefficient ring. -/
@[expose] def ordinaryMap (h : AcyclicImage P G) {X : C} {Y : D} (a : X ⟶ P.obj Y) (i : ℤ) :
    (ordinaryGroups G i).obj X ⟶ (W).obj ((ordinaryGroups H i).obj Y) :=
  (L(i)).map (ι.map (scalarArrow P G H W e.hom h a)) ≫
    ((W).mapDerivedCategoryHomologyIso i).hom.app _

theorem ordinaryMap_iso (h : AcyclicImage P G) [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {X : C} {Y : D} (a : X ⟶ P.obj Y) [IsIso a] (i : ℤ) :
    IsIso (ordinaryMap f P G H e h a i) := by
  have := scalarArrow_exact P G H W e h a
  unfold ordinaryMap
  exact IsIso.comp_isIso' ((L(i)).map_isIso (ι.map (scalarArrow P G H W e.hom h a)))
    (inferInstanceAs (IsIso (((W).mapDerivedCategoryHomologyIso i).app
      (ι.obj ((derivedSections H).obj Y))).hom))

theorem ordinaryMap_square (h : AcyclicImage P G) {X X' : C} {Y Y' : D} (a : X ⟶ P.obj Y)
    (b : X' ⟶ P.obj Y') (u : X ⟶ X') (v : Y ⟶ Y')
    (w : u ≫ b = a ≫ P.map v) (i : ℤ) :
    (ordinaryGroups G i).map u ≫ ordinaryMap f P G H e h b i =
      ordinaryMap f P G H e h a i ≫ (W).map ((ordinaryGroups H i).map v) := by
  have t := congrArg (fun z => (L(i)).map (ι.map z))
    (scalarArrow_square P G H W e.hom h a b u v w)
  simp only [Functor.map_comp] at t
  have hn := ((W).mapDerivedCategoryHomologyIso i).hom.naturality
    (ι.map ((derivedSections H).map v))
  simp only [Functor.comp_map] at hn
  unfold ordinaryMap
  erw [← Category.assoc, t, Category.assoc, Category.assoc, ← hn]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
