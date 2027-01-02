module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementResolved

/-!
# Refinement of Čech complexes and their augmentation

Paper: Complete I.3.5.3.1, p. 102. The derived map from the Čech complex to sections
respects all maps of the cosimplicial diagrams of test objects.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite ProEtale AnalyticSite
open HomologicalComplex ComplexShape AlgebraicTopology FixedCech
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] FixedCech.frameSheafify FixedCech.frameGrothendieck

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  {D D' : CosimplicialObject Cᵒᵖ} (R : Type 1) [CommRing R] (τ : D ⟶ D')

/-- The map on Čech complexes induced by a refinement. -/
@[expose] def refineCech : cech J D R ⟶ cech J D' R :=
  Functor.whiskerLeft (sheafToPresheaf J (ModuleCat.{1} R))
    (Functor.whiskerRight ((Functor.whiskeringLeft _ _ _).map τ)
      (alternatingCofaceMapComplex (ModuleCat.{1} R)))

theorem refineCech_f (M : Sheaf J (ModuleCat.{1} R)) (n : ℕ) :
    ((refineCech J R τ).app M).f n = M.obj.map (τ.app ⦋n⦌) := rfl

theorem refineCech_aug [HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} R)] :
    augmentation J D R ≫ refineCech J R τ = augmentation J D' R := by
  apply NatTrans.ext
  funext M
  apply from_single_hom_ext
  rw [NatTrans.comp_app, comp_f, refineCech_f]
  dsimp only [augmentation]
  erw [mkHomFromSingle_f, mkHomFromSingle_f, Category.assoc, limit.w]

theorem refineCech_derived {U U' : C}
    (π : ∀ n : ℕ, Fin (n+1) → ((D.obj ⦋n⦌).unop ⟶ U))
    (π' : ∀ n : ℕ, Fin (n+1) → ((D'.obj ⦋n⦌).unop ⟶ U'))
    (h : ∀ n, IsPower (π n)) (hd : faces D π)
    (hu : J.CoversTop (fun _ : Unit => U))
    (h' : ∀ n, IsPower (π' n)) (hd' : faces D' π')
    (hu' : J.CoversTop (fun _ : Unit => U')) (M : Sheaf J (ModuleCat.{1} R)) :
    DerivedCategory.Q.map (extendMap ((refineCech J R τ).app M) embeddingUpNat) ≫
        fromCech D' π' J R h' hd' hu' M = fromCech D π J R h hd hu M := by
  have : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} R) := hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} R) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  let Γ := sheafToPresheaf J (ModuleCat.{1} R) ⋙ lim
  let ext := embeddingUpNat.extendFunctor (ModuleCat.{1} R)
  let ε (E : CosimplicialObject Cᵒᵖ) := (Functor.isoWhiskerLeft Γ (cechSingleExtend _)).inv ≫
    Functor.whiskerRight (augmentation J E R) ext
  have hτ : ε D ≫ Functor.whiskerRight (refineCech J R τ) ext = ε D' := by
    dsimp only [ε]
    rw [Category.assoc, ← Functor.whiskerRight_comp, refineCech_aug]
  unfold fromCech
  erw [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  exact derived_natural _ _ Γ (ε D) (ε D') _ _ _ M hτ

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
