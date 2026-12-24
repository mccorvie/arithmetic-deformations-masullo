module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Naturality

/-!
# Pass the square of coefficient diagrams to the limit and take adjoints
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
    {X X' : DerivedCategory.Plus (ℕᵒᵖ ⥤ ModuleCat.{1} R)}
    {Y Y' : DerivedCategory.Plus (ℕᵒᵖ ⥤ ModuleCat.{1} A)}

/-- Apply the adjoint construction to an entire square at once. -/
@[expose] def adjointSquare (hf : f.Flat)
    (a : X ⟶ (levelwise (ModuleCat.restrictScalars.{1} f)).mapDerivedCategoryPlus.obj Y)
    (b : X' ⟶ (levelwise (ModuleCat.restrictScalars.{1} f)).mapDerivedCategoryPlus.obj Y')
    (u : X ⟶ X') (v : Y ⟶ Y')
    (w : u ≫ b = a ≫ (levelwise (ModuleCat.restrictScalars f)).mapDerivedCategoryPlus.map v) :
    { g : ι.obj ((RlimModules A).obj Y) ⟶ ι.obj ((RlimModules A).obj Y') //
      (totalDerivedExtensionScalars.{1,1,1} f).functor.map (ι.map ((RlimModules R).map u)) ≫
        adjointLimit f hf b = adjointLimit f hf a ≫ g } :=
  ⟨ι.map ((RlimModules A).map v), adjointLimit_naturality f hf a b u v w⟩

end

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [HasFiniteLimits C] [HasFiniteLimits D] (S : Data C) (T : Data D)
    (u : C ⥤ D) [u.IsContinuous (EtaleSite S) (EtaleSite T)]
    (v : (objects S).FullSubcategory ⥤ (objects T).FullSubcategory)
    [v.IsContinuous (ProEtaleSite S) (ProEtaleSite T)]
    (β : ν S ⋙ v ≅ u ⋙ ν T)

variable (p : ℕ) [Fact p.Prime] {A : Type 1} [CommRing A]
  (F : Sheaf (ProEtaleSite S) CommRingCat.{1}) (F' : Sheaf (ProEtaleSite T) CommRingCat.{1})
  (a : ∀ X, ZMod p →+* F.obj.obj X) (a' : ∀ X, ZMod p →+* F'.obj.obj X)
  (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶ (wittSheaf p F).obj)
  (b' : (Functor.const (objects T).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶ (wittSheaf p F').obj)
  (α : F.obj ⟶ v.op ⋙ F'.obj)

variable (t : (⊤_ D) ⟶ u.obj (⊤_ C))
    [Stacks.Sites.PreservesCoveringPullbacks (ProEtaleSite S) v] [Module.Flat ℤ A]
    [RepresentablyFlat u] (f : ULift.{1} ℤ_[p] →+* A)

/-- The map on the Witt side together with the square for derived
extension after the limit. Keeping the square together allows one
specialization of all the change-of-site functors. -/
@[expose] def limitSquare (hf : f.Flat) (h : Compatible S T v p F F' b b' α) :=
  adjointSquare f hf (sectionsArrow S p F a b f hf)
    (sectionsArrow T p F' a' b' f hf) (etalePull S T u p t)
    (wittPull S T u v β p F F' a a' b b' α t h)
    (sectionsNaturality S T u v β p F F' a a' b b' α t f hf h)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
