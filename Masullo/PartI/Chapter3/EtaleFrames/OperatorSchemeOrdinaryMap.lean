module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeOrdinary

/-!
# The ordinary Čech total and its specified derived map

Paper: Complete I.3.5.3.1, pp. 102–103. Compute the ordinary Čech map on an injective
representative by the totalization map and the unit of derived global sections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows.Ordinary

open CategoryTheory CategoryTheory.Limits Opposite DerivedCech Simplicial AlgebraicTopology
open ComplexShape HomologicalComplex

local notation "Ch" B:max => CochainComplex B ℤ
local notation "sing" B:max => HomologicalComplex.single B (up ℤ) 0
attribute [local instance 10000] ProperPullback.directSheafify

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  (N : SimplicialObject C) (A : Type 1) [CommRing A]

local notation "V" => (ModuleCat A : Type 2)
local notation "S" => Sheaf J V

open FixedCech DirectComparison.Refinement Stacks.DerivedFunctor
open DerivedCategory (Q)
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard frameGrothendieck

local instance ordinaryLimits : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) :=
  hasLimitsOfShape_of_essentiallySmall.{1} _ _

local instance ordinaryAdditive : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
  Functor.additive_of_preserves_binary_products _

local notation "Γ" => (sheafToPresheaf J V ⋙ lim)

private theorem transport {B D : Type*} [Category* B] [Category* D]
    {F G : B ⥤ D} (e : F ≅ G) {X Y : B} {Z T : D} (a : Z ⟶ G.obj X)
    (g : X ⟶ Y) (b : G.obj Y ⟶ T) :
    (a ≫ (e.symm.app X).hom) ≫ F.map g ≫ e.hom.app Y ≫ b = a ≫ G.map g ≫ b := by
  rw [Category.assoc, ← Category.assoc (F.map g), e.hom.naturality,
    Category.assoc]
  exact congrArg (a ≫ ·) (Iso.inv_hom_id_app_assoc e X _)

variable {U : C} (π : (n : ℕ) → Fin (n + 1) → ((N.rightOp.obj ⦋n⦌).unop ⟶ U))

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Compute the actual map from Čech
cochains after passing to an injective representative of its target. -/
theorem fromCech_total
    (h : ∀ n, IsPower (π n)) (hd : faces N.rightOp π) (hu : J.CoversTop (fun _ : Unit => U))
    (M : Sheaf J V) {K : Ch S} [K.IsKInjective] [∀ n, Injective (K.X n)]
    (g : (sing S).obj M ⟶ K) :
    fromCech N.rightOp π J A h hd hu M ≫
      (RΓ J A).map ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app M ≫ Q.map g) ≫
      (eqToIso (RΓ_def J A)).hom.app _ ≫
      (injectiveComputation (Γ) K).inv ≫
      Q.map (rowArrow (rows J N A) (Γ) (rowUnit J N A) K ≫ (totalIso N K).hom) =
    Q.map (edge ((evaluateSingle N M.obj).hom ≫ (evaluate N A).map (presheafLift g))) := by
  unfold fromCech
  erw [transport, ← entry_nerve N g, Q.map_comp,
    Q.map_comp (DirectComparison.Refinement.entry (rows J N A) M K g) (totalIso N K).hom,
    ← Category.assoc _ _ (Q.map (totalIso N K).hom),
    ← Category.assoc _ _ (Q.map (totalIso N K).hom),
    ← Category.assoc _ _ (Q.map (totalIso N K).hom)]
  refine congrArg (· ≫ Q.map (totalIso N K).hom) ?_
  apply derivedComparison_entry

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows.Ordinary
