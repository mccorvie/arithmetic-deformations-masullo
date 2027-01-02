module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Change
import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_Completion_Adj
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Products

/-!
# Transport of completion across an equivalence of module sheaves

We take the adjoint of the given coefficient map, perform completion
and transpose back using the derived adjunction from the definition.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech.Rigid

open CategoryTheory CategoryTheory.Limits Opposite ProperPullback

attribute [local instance] HasDerivedCategory.standard

section

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}
  (a : F ⊣ G) {X : C} {Y : D}

private theorem iso_transpose [F.IsEquivalence] (f : F.obj X ⟶ Y) (hf : IsIso f) :
    IsIso (a.homEquiv X Y f) := by
  rw [Adjunction.homEquiv_apply]
  infer_instance

private theorem iso_reverse [G.IsEquivalence] (f : X ⟶ G.obj Y) (hf : IsIso f) :
    IsIso ((a.homEquiv X Y).symm f) := by
  rw [Adjunction.homEquiv_symm_apply]
  infer_instance

end

section

variable {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
  [IsGrothendieckAbelian.{1} D] [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape ℕᵒᵖ D]
  [EnoughInjectives (ℕᵒᵖ ⥤ C)] [EnoughInjectives (ℕᵒᵖ ⥤ D)]
  (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem adjoint_change (adj : F ⊣ G) [G.IsEquivalence] (p : ℕ)
    {X : C} {Y : D} (f : X ⟶ G.obj Y) (hf : IsIso f) :
    IsIso ((exactLeftAdjunctionModel F G adj).homEquiv _ _
      (koszulCompletionChange F p ((adj.homEquiv _ _).symm f))) := by
  have := adj.isEquivalence_left_of_isEquivalence_right
  have := Stacks.Injectives.mapDerivedCategory_isEquivalence F
  have := iso_reverse adj f hf
  exact iso_transpose _ _ (koszulCompletionChange_isIso F p _)

end

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (J : GrothendieckTopology C)
    (K : GrothendieckTopology B) (A : Type 1) [CommRing A]
    (u : C ⥤ B) [u.IsContinuous J K]

local instance sheafGroth : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} A)

local instance towerInj : EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) := by
  let : HasProducts.{0} (Sheaf J (ModuleCat.{1} A)) := has_smallest_products_of_hasProducts
  exact Masullo.ADIV.CoefficientReduction.enoughDiagrams

/-- For an equivalence on sheaves, the specified pushforward comparison for
derived p-completion preserves isomorphisms on the coefficients. -/
theorem koszulCompletionPush_isIso (p : ℕ)
    [PreservesFiniteLimits (u.sheafPullback (ModuleCat.{1} A) J K)]
    [(u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).IsEquivalence]
    {M : Sheaf J (ModuleCat.{1} A)} {N : Sheaf K (ModuleCat.{1} A)}
    (a : M ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj N) [IsIso a] :
    IsIso (koszulCompletionPush J K A u p a) := by
  let adj := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have := adj.isLeftAdjoint
  have := adj.left_adjoint_additive
  rw [koszulCompletionPush_eq]
  exact adjoint_change _ _ adj p a inferInstance
