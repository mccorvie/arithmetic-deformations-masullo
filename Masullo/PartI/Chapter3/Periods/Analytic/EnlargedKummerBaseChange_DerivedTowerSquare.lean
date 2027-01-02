module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_DegreeZeroSquare

/-!
# Transport along the inclusion of a tower

Paper: Complete I.3.5.3.1, p. 102. Push the unit along the morphism of complexes supplying the completion tower.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex FixedCech
open ConstantsArrow ConstantsAssembly FormalLeg.PushComposition ProperPullback
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {M N P D : Type 2} [Category.{1} M] [Category.{1} N]
  [Category.{1} P] [Category.{1} D] [Abelian M] [Abelian N] [Abelian P] [Abelian D]

local notation "cc" => ComplexShape.up ℤ
local notation "z" X:max => inDegreeZero X
local notation "mc" F:max => CategoryTheory.Functor.mapCochainComplexPlus F
local notation "s" X:max => CochainComplex.singleFunctor X 0
local notation "sg" F:max => HomologicalComplex.singleMapHomologicalComplex F cc 0
local notation "Δ₀" A:max => (Functor.const ℕᵒᵖ : A ⥤ ℕᵒᵖ ⥤ A)
local notation "t" A:max => (ℕᵒᵖ ⥤ A)

open DerivedCategory.Plus
local notation "q" X:max => HomotopyCategory.Plus.quotient X
local notation "θ" X:max => DerivedCategory.Plus.quotientCompQhIso X
local notation "η" F:max => CategoryTheory.Functor.rightDerivedFunctorPlusUnit F
local notation "ηh" F:max => CategoryTheory.Functor.rightDerivedFunctorPlusUnith F
local notation "δ" F:max => CategoryTheory.Functor.mapDerivedCategoryPlus F
local notation "r" F:max => CategoryTheory.Functor.rightDerivedFunctorPlus F
local notation "fac" F:max => CategoryTheory.Functor.mapDerivedCategoryPlusFactorsh F
local notation "hp" F:max => CategoryTheory.Functor.mapHomotopyCategoryPlus F

variable [EnoughInjectives N] [EnoughInjectives D] [EnoughInjectives M] [EnoughInjectives P]
  (F : M ⥤ N) (G : P ⥤ D) (U : M ⥤ P) (V : N ⥤ D)
  [F.Additive] [G.Additive] [U.Additive] [V.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V] (e : F ⋙ V ⟶ U ⋙ G)

  {A : N} {B : M} {A' : D} {B' : P}
  (a : A ⟶ F.obj B) (b : A' ⟶ G.obj B') (u : U.obj B ⟶ B') (v : V.obj A ⟶ A')

theorem zero_derived_square (h : V.map a ≫ e.app B ≫ G.map u = v ≫ b) :
    (δ V).map (Q.map (ConstantsAssembly.singleMap F (X := A) (Y := B) a) ≫ (η F).app ((z M).obj B)) ≫
      (boundedSquareModel F G U V e).app (Q.obj ((z M).obj B)) ≫
      (r G).map (plusFactor U ((z M).obj B) ≫ Q.map (zeroChange U u)) =
    plusFactor V ((z N).obj A) ≫ Q.map (zeroChange V v) ≫
      Q.map (ConstantsAssembly.singleMap G (X := A') (Y := B') b) ≫ (η G).app ((z P).obj B') := by
  rw [(δ V).map_comp, (r G).map_comp, Category.assoc, ← Category.assoc
    ((boundedSquareModel F G U V e).app _), ← Category.assoc ((δ V).map ((η F).app _)),
    square_complex]
  erw [Category.assoc, Category.assoc, ← (η G).naturality (zeroChange U u)]
  erw [← Category.assoc, plusFactor_natural, Category.assoc, ← Q.map_comp_assoc,
    ← Q.map_comp_assoc, Category.assoc, single_zero_square F G U V e a b u v h, Q.map_comp,
    Category.assoc]

theorem derived_tower_square (h : V.map a ≫ e.app B ≫ G.map u = v ≫ b)
    {L : CochainComplex.Plus M} {L' : CochainComplex.Plus P}
    (i : (z M).obj B ⟶ L) (j : (z P).obj B' ⟶ L') (m : (mc U).obj L ⟶ L')
    (ht : (mc U).map i ≫ m = zeroChange U u ≫ j) :
    (δ V).map ((Q.map (ConstantsAssembly.singleMap F (X := A) (Y := B) a) ≫ (η F).app ((z M).obj B)) ≫ (r F).map (Q.map i)) ≫
      (boundedSquareModel F G U V e).app (Q.obj L) ≫ (r G).map (plusFactor U L ≫ Q.map m) =
    plusFactor V ((z N).obj A) ≫ Q.map (zeroChange V v) ≫
      (Q.map (ConstantsAssembly.singleMap G (X := A') (Y := B') b) ≫ (η G).app ((z P).obj B')) ≫ (r G).map (Q.map j) := by
  have hn : (δ V).map ((r F).map (Q.map i)) ≫ (boundedSquareModel F G U V e).app (Q.obj L) =
      (boundedSquareModel F G U V e).app (Q.obj ((z M).obj B)) ≫ (r G).map ((δ U).map (Q.map i)) :=
    (boundedSquareModel F G U V e).naturality _
  rw [(δ V).map_comp, Category.assoc, ← Category.assoc ((δ V).map ((r F).map _)), hn,
    Category.assoc, ← (r G).map_comp, ← Category.assoc ((δ U).map _),
    plusFactor_natural, Category.assoc, ← Q.map_comp, ht, Q.map_comp, ← Category.assoc
      (plusFactor U _), (r G).map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc ((boundedSquareModel F G U V e).app _), ← Category.assoc,
    zero_derived_square F G U V e a b u v h]
  simp only [Category.assoc]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
