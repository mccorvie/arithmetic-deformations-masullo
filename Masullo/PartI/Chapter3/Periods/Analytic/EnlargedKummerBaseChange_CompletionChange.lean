module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_DerivedTowerSquare

/-!
# The unit of derived completion under exact change

Paper: Complete I.3.5.3.1, p. 102. Compare degree zero to the actual Koszul completion tower.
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

attribute [local instance] levelLex levelRex

local instance limitAdditive {A : Type 2} [Category.{1} A] [Abelian A]
    [HasLimitsOfShape ℕᵒᵖ A] : (lim : (ℕᵒᵖ ⥤ A) ⥤ A).Additive :=
  Functor.additive_of_preserves_binary_products _

variable [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N]
  [EnoughInjectives (ℕᵒᵖ ⥤ M)] [EnoughInjectives (ℕᵒᵖ ⥤ N)]
  [EnoughInjectives M] [EnoughInjectives N]
  (F : M ⥤ N) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (p : ℕ) {X : M} {Y : N} (a : F.obj X ⟶ Y)

local notation "lm" A:max => (lim : (ℕᵒᵖ ⥤ A) ⥤ A)
local notation "Rlim" A:max => CategoryTheory.Functor.rightDerivedFunctorPlus (lm A)

/-- Bounded below model for the map into the derived completion. -/
@[expose] def plusUnit (X : M) :
    Q.obj ((z M).obj X) ⟶ (Rlim M).obj (Q.obj (pKoszulTower p X)) :=
  Q.map ((z M).map (constLimAdj.unit.app X)) ≫
    (toDerivedPush (lm M)).app ((Δ₀ M).obj X) ≫
    (Rlim M).map (Q.map (toKoszul p X))

/-- The comparison before forgetting boundedness. -/
@[expose] def plusChange :
    (δ F).obj ((Rlim M).obj (Q.obj (pKoszulTower p X))) ⟶
      (Rlim N).obj (Q.obj (pKoszulTower p Y)) :=
  (boundedSquareModel lim lim (levelwise F) F (towerComparisonModel F)).app
    (Q.obj (pKoszulTower p X)) ≫
      (Rlim N).map (plusFactor (levelwise F) (pKoszulTower p X) ≫
        Q.map (mapPKoszulTower F p a))

theorem plusChange_unit :
    (δ F).map (plusUnit p X) ≫ plusChange F p a =
      plusFactor F ((z M).obj X) ≫ Q.map (zeroChange F a) ≫ plusUnit p Y := by
  unfold plusUnit plusChange
  erw [← Category.assoc (Q.map ((z M).map (constLimAdj.unit.app X))),
    single_to_unit (lm M) (B := (Δ₀ M).obj X) (constLimAdj.unit.app X),
    ← Category.assoc (Q.map ((z N).map (constLimAdj.unit.app Y))),
    single_to_unit (lm N) (B := (Δ₀ N).obj Y) (constLimAdj.unit.app Y)]
  exact derived_tower_square (lm M) (lm N) (levelwise F) F (towerComparisonModel F)
    (constLimAdj.unit.app X) (constLimAdj.unit.app Y) (constantChange F a) a
    (constant_unit_square F a) (toKoszul p X) (toKoszul p Y) (mapPKoszulTower F p a)
    (tower_unit F a p)

theorem koszul_change_plus :
    koszulCompletionChange F p a = ι.map (plusChange F p a) := by
  rw [koszulCompletionChange_eq]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
