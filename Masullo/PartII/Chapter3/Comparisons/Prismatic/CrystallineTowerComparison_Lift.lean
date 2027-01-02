module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_Semilinear
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Diagram
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Diagrams of modules in the next universe

Complete, Theorem II.3.8.2.1, pp. 208–209.

Sections of sheaves of modules on the small crystalline site lie in the module universe `u+1`. The
ordinary PD quotients lie in the universe `u`. The functor `towerLift` puts a tower of diagrams of
`V`-modules in the next universe. It is exact and preserves injective diagrams, for every small
index category. It therefore carries resolutions of towers to resolutions. The functor `largeLimit`
is the limit over the index category after this lift (`largeLimitLift`).
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

universe w u

section Injectives

variable {J : Type w} [Category* J] {E A : Type*} [Category* E] [Abelian E]
  [Category* A] [Abelian A] [∀ a b : J, HasProductsOfShape (a ⟶ b) E]
  [∀ a b : J, HasProductsOfShape (a ⟶ b) A]

private theorem induced_injective (j : J) (X : E) [Injective X] :
    Injective ((evaluationRightAdjoint E j).obj X) :=
  Injective.injective_of_adjoint (evaluationAdjunctionLeft E j) X

section Functor

variable (F : E ⥤ A) [F.PreservesInjectiveObjects]
  [∀ a b : J, PreservesLimitsOfShape (Discrete (a ⟶ b)) F]

private theorem induced_image (j : J) (X : E) [Injective X] :
    Injective ((evaluationRightAdjoint E j).obj X ⋙ F) := by
  let e : (evaluationRightAdjoint E j).obj X ⋙ F ≅ (evaluationRightAdjoint A j).obj (F.obj X) :=
    NatIso.ofComponents (fun t => PreservesProduct.iso F (fun _ : t ⟶ j => X)) (fun {s t} a => by
      have h : F.map (Pi.lift fun g : t ⟶ j => Pi.π (fun _ : s ⟶ j => X) (a ≫ g)) ≫
          piComparison F (fun _ : t ⟶ j => X) = piComparison F (fun _ : s ⟶ j => X) ≫
            Pi.lift (fun g : t ⟶ j => Pi.π (fun _ : s ⟶ j => F.obj X) (a ≫ g)) := by
        refine Pi.hom_ext _ _ fun h => ?_
        rw [Category.assoc, Category.assoc, piComparison_comp_π, ← F.map_comp, Pi.lift_comp_π,
          Pi.lift_comp_π, piComparison_comp_π]
      exact h)
  have : Injective (F.obj X) := F.injective_obj X
  exact Injective.of_iso e.symm (induced_injective j (F.obj X))

variable [EnoughInjectives E] [HasProductsOfShape J E] [HasProductsOfShape J A]
  [PreservesLimitsOfShape (Discrete J) F]

private def hullFamily (T : J ⥤ E) (j : J) : J ⥤ E :=
  (evaluationRightAdjoint E j).obj (Injective.under (T.obj j))

private def toHull (T : J ⥤ E) : T ⟶ ∏ᶜ hullFamily T :=
  Pi.lift fun j => (evaluationAdjunctionLeft E j).homEquiv _ _ (Injective.ι (T.obj j))

private theorem toHull_mono (T : J ⥤ E) : Mono (toHull T) := by
  have (j : J) : Mono ((toHull T).app j) := by
    let a := evaluationAdjunctionLeft E j
    have h : (toHull T).app j ≫ (Pi.π (hullFamily T) j).app j ≫ a.counit.app _ =
        Injective.ι (T.obj j) := by
      have e : toHull T ≫ Pi.π (hullFamily T) j = a.homEquiv _ _ (Injective.ι (T.obj j)) :=
        Pi.lift_comp_π _ _
      have e' := congrArg (fun t => (t.app j) ≫ a.counit.app _) e
      refine (Category.assoc _ _ _).symm.trans (e'.trans ?_)
      exact (a.homEquiv_counit _ _ _).symm.trans ((a.homEquiv _ _).symm_apply_apply _)
    exact mono_of_mono_fac h
  exact NatTrans.mono_of_mono_app _

/-- A functor which preserves injective objects and the products indexed by `J` and by its sets of
arrows preserves injective `J`-diagrams. The category `J` need not be thin. -/
theorem diagram_preservesInjective :
    ((Functor.whiskeringRight J E A).obj F).PreservesInjectiveObjects where
  injective_obj {T} hT := by
    have := toHull_mono T
    let L := (Functor.whiskeringRight J E A).obj F
    let r : Retract T (∏ᶜ hullFamily T) :=
      { i := toHull T, r := Injective.factorThru (𝟙 T) (toHull T),
        retract := Injective.comp_factorThru _ _ }
    have (j : J) : Injective (L.obj (hullFamily T j)) :=
      induced_image F j (Injective.under (T.obj j))
    have h : Injective (L.obj (∏ᶜ hullFamily T)) :=
      Injective.of_iso (PreservesProduct.iso L _).symm inferInstance
    exact (r.map L).injective

end Functor

end Injectives

section Modules

variable (C : Type u) [SmallCategory C] (V : Type u) [CommRing V]

/-- Modules in the next universe have all limits of the size of `C`. -/
theorem largeModules_limits : HasLimitsOfSize.{u, u} (ModuleCat.{u+1} V) :=
  letI : HasLimitsOfSize.{u+1, u+1} (ModuleCat.{u+1} V) := ModuleCat.hasLimits
  hasLimitsOfSizeShrink.{u, u, u+1, u+1} (ModuleCat.{u+1} V)

attribute [local instance] largeModules_limits

/-- A diagram of `V`-modules in the next module universe. -/
@[expose] def diagramLift : (C ⥤ ModuleCat.{u} V) ⥤ C ⥤ ModuleCat.{u+1} V :=
  (Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} V)

/-- A tower of diagrams of `V`-modules in the next module universe. -/
@[expose] def towerLift : (ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V) ⥤ ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u+1} V :=
  (Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagramLift C V)

/-- The lift of diagrams is additive. -/
instance diagramLift_additive : (diagramLift C V).Additive where
  map_add := NatTrans.ext (funext fun _ => (ModuleCat.uliftFunctor.{u+1,u} V).map_add)

/-- The lift of towers is additive. -/
instance towerLift_additive : (towerLift C V).Additive where
  map_add := NatTrans.ext (funext fun _ => (diagramLift C V).map_add)

/-- The lift of diagrams preserves small limits. -/
instance diagramLift_limits : PreservesLimitsOfSize.{u, u} (diagramLift C V) :=
  inferInstanceAs (PreservesLimitsOfSize.{u, u}
    ((Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} V)))

/-- The lift of diagrams preserves finite limits. -/
instance diagramLift_finiteLimits : PreservesFiniteLimits (diagramLift C V) :=
  ⟨fun J _ _ => inferInstanceAs (PreservesLimitsOfShape J
    ((Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} V)))⟩

/-- The lift of diagrams preserves finite colimits. -/
instance diagramLift_finiteColimits : PreservesFiniteColimits (diagramLift C V) :=
  ⟨fun J _ _ => inferInstanceAs (PreservesColimitsOfShape J
    ((Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} V)))⟩

/-- The lift of towers preserves finite limits. -/
instance towerLift_finiteLimits : PreservesFiniteLimits (towerLift C V) :=
  ⟨fun J _ _ => inferInstanceAs (PreservesLimitsOfShape J
    ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagramLift C V)))⟩

/-- The lift of towers preserves finite colimits. -/
instance towerLift_finiteColimits : PreservesFiniteColimits (towerLift C V) :=
  ⟨fun J _ _ => inferInstanceAs (PreservesColimitsOfShape J
    ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagramLift C V)))⟩

/-- The lift of diagrams preserves injective diagrams. -/
instance diagramLift_injective : (diagramLift C V).PreservesInjectiveObjects :=
  letI : (ModuleCat.uliftFunctor.{u+1,u} V).PreservesInjectiveObjects :=
    ⟨fun {M} _ => ModuleCat.ulift_injective_of_injective.{u,u,u+1} V (M := M)⟩
  diagram_preservesInjective (ModuleCat.uliftFunctor.{u+1,u} V)

/-- The lift of towers preserves injective towers. -/
instance towerLift_injective : (towerLift C V).PreservesInjectiveObjects :=
  letI : EnoughInjectives (C ⥤ ModuleCat.{u} V) :=
    Interpolation.HodgeTateSpectral.diagram_injectives C V
  letI : HasProductsOfShape ℕᵒᵖ (C ⥤ ModuleCat.{u} V) :=
    hasLimitsOfShape_of_equivalence (Discrete.equivalence equivToOpposite)
  letI : HasLimitsOfSize.{0, 0} (ModuleCat.{u+1} V) :=
    hasLimitsOfSizeShrink.{0, 0, u, u} (ModuleCat.{u+1} V)
  letI : HasProductsOfShape ℕ (ModuleCat.{u+1} V) :=
    HasLimitsOfSize.has_limits_of_shape.{0, 0} (Discrete ℕ)
  letI : HasProductsOfShape ℕ (C ⥤ ModuleCat.{u+1} V) := functorCategoryHasLimitsOfShape
  letI : HasProductsOfShape ℕᵒᵖ (C ⥤ ModuleCat.{u+1} V) :=
    hasLimitsOfShape_of_equivalence (Discrete.equivalence equivToOpposite)
  letI (a b : ℕᵒᵖ) : HasProductsOfShape (a ⟶ b) (C ⥤ ModuleCat.{u+1} V) :=
    letI : HasProductsOfShape (a ⟶ b) (ModuleCat.{u+1} V) :=
      HasLimitsOfSize.has_limits_of_shape.{0, 0} (Discrete (a ⟶ b))
    functorCategoryHasLimitsOfShape
  letI : PreservesLimitsOfSize.{0, 0} (diagramLift C V) :=
    preservesLimitsOfSize_shrink.{0, u, 0, u} _
  letI : PreservesLimitsOfShape (Discrete ℕᵒᵖ) (diagramLift C V) :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence equivToOpposite) _
  diagram_preservesInjective (diagramLift C V)

/-- The functor `largeLimit` is the limit over `C` of the lifted diagram. -/
@[expose] def largeLimitLift : diagramLift C V ⋙ lim ≅ largeLimit C V :=
  (preservesLimitNatIso (ModuleCat.uliftFunctor.{u+1,u} V)).symm

/-- The same identification on all levels of a tower. -/
@[expose] def towerLimitLift :
    towerLift C V ⋙ (Functor.whiskeringRight ℕᵒᵖ _ _).obj lim ≅
      (Functor.whiskeringRight ℕᵒᵖ _ _).obj (largeLimit C V) :=
  (Functor.whiskeringRight ℕᵒᵖ _ _).mapIso (largeLimitLift C V)

end Modules

end Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation
