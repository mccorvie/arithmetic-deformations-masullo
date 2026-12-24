module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Limits
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Transfer

/-!
# The adjoint of the compatible maps from finite constants
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

open DerivedCategory.Plus CochainComplex.DerivedExtensionScalars
attribute [local instance] enoughSheaves enoughTowers enoughModuleTowers levelLex levelRex

section

variable {R A : Type 1} [CommRing R] [CommRing A] (f : R →+* A)

/-- Derived extension and exact restriction on unbounded categories. -/
def extendAdj :
    (totalDerivedExtensionScalars.{1,1,1} f).functor ⊣ ((ModuleCat.restrictScalars.{1} f)).mapDerivedCategory :=
  @derivedExtensionScalarsAdjunction.{1,1,1} R A _ _ f _ _
    (totalDerivedExtensionScalars.{1,1,1} f).functor
    (totalDerivedExtensionScalars.{1,1,1} f).comparison
    (totalDerivedExtensionScalars.{1,1,1} f).isLeftDerived

variable
    {X X' : DerivedCategory.Plus (ℕᵒᵖ ⥤ ModuleCat.{1} R)}
    {Y Y' : DerivedCategory.Plus (ℕᵒᵖ ⥤ ModuleCat.{1} A)}

/-- Take the adjoint only after forming the limit of the maps into
the restriction of scalars. -/
@[expose] def adjointLimit (hf : f.Flat) (a : X ⟶ (levelwise (ModuleCat.restrictScalars.{1} f)).mapDerivedCategoryPlus.obj Y) :
    (totalDerivedExtensionScalars.{1,1,1} f).functor.obj (ι.obj ((RlimModules R).obj X)) ⟶
      ι.obj ((RlimModules A).obj Y) :=
  ((extendAdj f).homEquiv _ _).symm
    (ι.map ((RlimModules R).map a ≫ (restrictLimit f hf).hom.app Y))

theorem adjointLimit_naturality (hf : f.Flat)
    (a : X ⟶ (levelwise (ModuleCat.restrictScalars.{1} f)).mapDerivedCategoryPlus.obj Y)
    (b : X' ⟶ (levelwise (ModuleCat.restrictScalars.{1} f)).mapDerivedCategoryPlus.obj Y')
    (u : X ⟶ X') (v : Y ⟶ Y')
    (w : u ≫ b = a ≫ (levelwise (ModuleCat.restrictScalars.{1} f)).mapDerivedCategoryPlus.map v) :
    (totalDerivedExtensionScalars.{1,1,1} f).functor.map (ι.map ((RlimModules R).map u)) ≫
        adjointLimit f hf b =
      adjointLimit f hf a ≫ ι.map ((RlimModules A).map v) := by
  apply (extendAdj f).homEquiv_naturality_right_square
  change _ = _ ≫ ι.map (((ModuleCat.restrictScalars.{1} f)).mapDerivedCategoryPlus.map ((RlimModules A).map v))
  erw [← ι.map_comp, ← ι.map_comp, ← Category.assoc, ← Functor.map_comp, w,
    (RlimModules R).map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun z => ι.map ((RlimModules R).map a ≫ z)) ((restrictLimit f hf).hom.naturality v)

end

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    {R A : Type 1} [CommRing R] [CommRing A] (f : R →+* A)

/-- Direct image to the étale site combined with scalar restriction. -/
@[expose] def push :
    Sheaf (ProEtaleSite S) (ModuleCat.{1} A) ⥤ Sheaf (EtaleSite S) (ModuleCat.{1} R) :=
  directImage S A ⋙ sheafCompose (EtaleSite S) (ModuleCat.restrictScalars f)

instance pushAdd : (push S f).Additive := ⟨by intros; rfl⟩

theorem pushInj (hf : f.Flat) : (levelwise (push S f)).PreservesInjectiveObjects := by
  have := restrictInj f (EtaleSite S) hf
  exact inferInstanceAs ((levelwise (directImage S A)) ⋙
    levelwise (sheafCompose (EtaleSite S) (ModuleCat.restrictScalars f))).PreservesInjectiveObjects

end

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (p : ℕ) [Fact p.Prime] (F : Sheaf (ProEtaleSite S) CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V) {A : Type 1} [CommRing A]
    (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶
      (wittSheaf p F).obj) (f : ULift.{1} ℤ_[p] →+* A)

local notation "R" => (ULift ℤ_[p] : Type 1)
local notation "U" => op (Functor.obj (ν S) (⊤_ C))
local notation "P" => push S f

/-- The adjoint on the étale site of the restricted finite sections. -/
@[expose] def restrictedFinite (k : ℕ) :
    (constantSheaf (EtaleSite S) (ModuleCat.{1} R)).obj (via (modPower p k)) ⟶
      (P).obj (periodTrunc p F a b k) :=
  ((constantSheafAdj (EtaleSite S) (ModuleCat.{1} R) (terminalIsTerminal (C := C))).homEquiv _ _).symm
    (restrictedSections p F a b f k U)

theorem restrictedFinite_reduce (k : ℕ) :
    (constantSheaf (EtaleSite S) (ModuleCat.{1} R)).map (reduce p k) ≫
      restrictedFinite S p F a b f k =
    restrictedFinite S p F a b f (k+1) ≫ (P).map (periodTruncation p F a b k) :=
  (constantSheafAdj (EtaleSite S) (ModuleCat.{1} R)
    (terminalIsTerminal (C := C))).homEquiv_naturality_right_square
    (Y := (P).obj (periodTrunc p F a b (k+1))) (Y' := (P).obj (periodTrunc p F a b k))
    (reduce p k) (restrictedSections p F a b f k U)
    (restrictedSections p F a b f (k+1) U) ((P).map (periodTruncation p F a b k))
    (ConcreteCategory.hom_ext _ _ fun x => (finiteScalar_reduce p k (a U) x).symm)

/-- The constants as one morphism of towers over the p-adic integers. -/
@[expose] def restrictedTower :
    constantTower S p ⟶ (levelwise P).obj (periodTower S p F a b) :=
  NatTrans.ofOpSequence (fun k => restrictedFinite S p F a b f k) (by
    intro k
    change (constantTower S p).map _ ≫ _ = _ ≫
      (P).map ((periodTower S p F a b).map (homOfLE (k.le_add_right 1)).op)
    simp only [constantTower, periodTower, Functor.ofOpSequence_map_homOfLE_succ]
    exact restrictedFinite_reduce S p F a b f k)

local notation "G" => levelwise (global S R)
local notation "H" => levelwise (directImage S A ⋙ global S A)

/-- Paper: BMS Theorem 5.7, p. 47. The compatible maps of derived sections
before passing to the derived limit. -/
@[expose] def sectionsArrow (hf : f.Flat) :
    (derivedSections G).obj (constantTower S p) ⟶
      (levelwise (ModuleCat.restrictScalars.{1} f)).mapDerivedCategoryPlus.obj
        ((derivedSections H).obj (periodTower S p F a b)) := by
  have := pushInj S f hf
  exact scalarArrow (levelwise P) G H (levelwise (ModuleCat.restrictScalars f))
    (𝟙 _) (acyclicImage_inj _ _) (restrictedTower S p F a b f)

end

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
