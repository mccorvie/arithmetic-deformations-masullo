module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicCocontinuous
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_DirectImage

/-!
# The generic descent condition on finite constants

Complete, Theorem II.3.8.4.1, p. 211. The arc unit on finite constants
becomes invertible on analytic charts. Its inverse there induces a unique
comparison from arc sections to generic sections under the constants.
After the fixed point calculation on the arc site, the generic descent
condition for the nearby cycles map concerns just this comparison.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory ArcTopology
attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P)

section Reflection

private theorem genericSections_fullyFaithful :
    (genericSections X).Full ∧ (genericSections X).Faithful := by
  have := (adicModel_up_fullyFaithful X).1
  have := (adicModel_up_fullyFaithful X).2
  let L := (adicModel X ⋙ AsSmall.up.{u, u+1, u+1}).op
  have h := (L.ranAdjunction AddCommGrpCat.{u+1}).fullyFaithfulROfIsIsoCounit
  have := h.full
  have := h.faithful
  unfold genericSections
  exact ⟨inferInstance, inferInstance⟩

private theorem map_unit {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
    {L : B ⥤ D} {U : D ⥤ B} [L.Additive] [U.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [TauCeti.HasKInjectiveResolutions D] [U.Full] [U.Faithful]
    (a : L ⊣ U) (K : DerivedCategory B) :
    IsIso (L.mapDerivedCategory.map ((derivedReflection a).unit.app K)) := by
  let b := derivedReflection a
  let F := L.mapDerivedCategory
  have : IsIso (b.counit.app (F.obj K)) := derivedReflection_counit a _
  have : IsIso (F.map (b.unit.app K) ≫ b.counit.app (F.obj K)) := by
    rw [show F.map (b.unit.app K) ≫ b.counit.app (F.obj K) = 𝟙 _ from b.left_triangle_components K]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (b.counit.app (F.obj K))

private theorem comparison_unit {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (G : D ⥤ C) (η : 𝟭 C ⟶ F ⋙ G) {A B : C} (f : A ⟶ B)
    [IsIso (F.map f)] : f ≫ η.app B ≫ G.map (inv (F.map f)) = η.app A := by
  have h : f ≫ η.app B = η.app A ≫ G.map (F.map f) := η.naturality f
  rw [← Category.assoc, h, Category.assoc, ← G.map_comp, IsIso.hom_inv_id,
    G.map_id]
  exact Category.comp_id _

private theorem comparison_iso {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (G : D ⥤ C) (L : C ⥤ E) (η : 𝟭 C ⟶ F ⋙ G) {A B : C} (f : A ⟶ B)
    [IsIso (F.map f)] :
    IsIso (L.map (η.app B ≫ G.map (inv (F.map f)))) ↔ IsIso (L.map (η.app B)) := by
  rw [L.map_comp]
  exact isIso_comp_right_iff _ _

end Reflection

/-- Analytic pullback inverts the generic unit on every complex of models. -/
theorem analyticPull_genericUnit_isIso
    (K : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1})) :
    IsIso ((analyticPull X).mapDerivedCategory.map ((genericUnit X).app K)) := by
  have := (genericSections_fullyFaithful X).1
  have := (genericSections_fullyFaithful X).2
  exact map_unit (genericAdj X) K

section Coefficients

variable (m : ℕ) [NeZero m]

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The map on formal models
from punctured arc sections to derived generic sections of finite constants. -/
@[expose] def genericComparison :
    (arcSections X).obj (modelCoefficients X m) ⟶
      (genericSections X).rightDerivedFunctor.obj
        ((analyticPull X).mapDerivedCategory.obj (modelCoefficients X m)) :=
  (genericUnit X).app ((arcSections X).obj (modelCoefficients X m)) ≫
    (genericSections X).rightDerivedFunctor.map
      (inv (I := arcUnit_isIso X (generic_isCocontinuous X) m)
        ((analyticPull X).mapDerivedCategory.map ((arcUnit X).app (modelCoefficients X m))))

/-- The comparison carries the constant section to the generic constant section. -/
theorem genericComparison_unit :
    (arcUnit X).app (modelCoefficients X m) ≫ genericComparison X m =
      (genericUnit X).app (modelCoefficients X m) := by
  have : IsIso ((analyticPull X).mapDerivedCategory.map ((arcUnit X).app
      (modelCoefficients X m))) := arcUnit_isIso X (generic_isCocontinuous X) m
  exact comparison_unit (analyticPull X).mapDerivedCategory (genericSections X).rightDerivedFunctor
    (genericUnit X) ((arcUnit X).app (modelCoefficients X m))

/-- The comparison is already an isomorphism after analytic pullback. -/
theorem analyticPull_genericComparison_isIso :
    IsIso ((analyticPull X).mapDerivedCategory.map (genericComparison X m)) := by
  have : IsIso ((analyticPull X).mapDerivedCategory.map ((arcUnit X).app
      (modelCoefficients X m))) := arcUnit_isIso X (generic_isCocontinuous X) m
  have := analyticPull_genericUnit_isIso X (modelCoefficients X m)
  exact IsIso.of_isIso_fac_left ((Functor.map_comp _ _ _).symm.trans
    (congrArg (analyticPull X).mapDerivedCategory.map (genericComparison_unit X m)))

section Cancellation

private theorem cancel_arc_unit {Y : DerivedCategory (Sheaf (JAdic (eta X)) AddCommGrpCat.{u+1})}
    {f g : (arcSections X).obj (modelCoefficients X m) ⟶
      (genericSections X).rightDerivedFunctor.obj Y}
    (h : (arcUnit X).app (modelCoefficients X m) ≫ f =
      (arcUnit X).app (modelCoefficients X m) ≫ g) : f = g := by
  have := (genericSections_fullyFaithful X).1
  have := (genericSections_fullyFaithful X).2
  exact (local_bijective (genericAdj X) _ (arcUnit_isIso X (generic_isCocontinuous X) m)
    (local_of_derived_inclusion (genericAdj X) Y)).1 h

end Cancellation

/-- The comparison is characterized by its effect on the constant section. -/
theorem genericComparison_unique
    (f : (arcSections X).obj (modelCoefficients X m) ⟶
      (genericSections X).rightDerivedFunctor.obj
        ((analyticPull X).mapDerivedCategory.obj (modelCoefficients X m)))
    (hf : (arcUnit X).app (modelCoefficients X m) ≫ f =
      (genericUnit X).app (modelCoefficients X m)) : f = genericComparison X m :=
  cancel_arc_unit X m (hf.trans (genericComparison_unit X m).symm)

/-- Naturality for all finite coefficient homomorphisms, including reduction. -/
theorem genericComparison_coefficients {n : ℕ} [NeZero n] (φ : ZMod m →+ ZMod n) :
    (arcSections X).map (modelCoefficientsMap X φ) ≫ genericComparison X n =
      genericComparison X m ≫ (genericSections X).rightDerivedFunctor.map
        ((analyticPull X).mapDerivedCategory.map (modelCoefficientsMap X φ)) := by
  apply cancel_arc_unit X m
  rw [← Category.assoc, ← (arcUnit X).naturality, Category.assoc, genericComparison_unit,
    ← Category.assoc, genericComparison_unit]
  exact (genericUnit X).naturality _

section Transport

private theorem genericComparison_iff_unit :
    IsIso ((formalSheaf X).mapDerivedCategory.map (genericComparison X m)) ↔
      IsIso ((formalSheaf X).mapDerivedCategory.map ((genericUnit X).app
        ((arcSections X).obj (modelCoefficients X m)))) := by
  have : IsIso ((analyticPull X).mapDerivedCategory.map ((arcUnit X).app
      (modelCoefficients X m))) := arcUnit_isIso X (generic_isCocontinuous X) m
  exact comparison_iso (analyticPull X).mapDerivedCategory (genericSections X).rightDerivedFunctor
    (formalSheaf X).mapDerivedCategory (genericUnit X) ((arcUnit X).app (modelCoefficients X m))

end Transport

end Coefficients

/-- Assuming the arc calculation of the fixed points, the generic unit
condition is equivalent to descent for the finite constants comparison. -/
theorem genericUnit_iff_genericComparison (r : ℕ+)
    (hf : IsIso ((presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory.map
      (fixedUnit P X r))) :
    IsIso ((formalSheaf X).mapDerivedCategory.map ((genericUnit X).app
      ((arcSections X).obj (Q.obj (fixedPresheaf P X r))))) ↔
    IsIso ((formalSheaf X).mapDerivedCategory.map (genericComparison X (p ^ r.val))) := by
  have := (arcSections_isIso_iff X (fixedUnit P X r)).mpr hf
  let e := asIso ((arcSections X).map (fixedUnit P X r))
  refine Iff.trans ?_ (genericComparison_iff_unit X (p ^ r.val)).symm
  exact NatTrans.isIso_app_iff_of_iso
    (Functor.whiskerRight (genericUnit X) (formalSheaf X).mapDerivedCategory) e.symm

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The only generic input
needed here is the comparison on finite constants after restriction and
sheafification on the formal étale site. -/
theorem bsNearbyMap_isIso_of_genericComparison (hp : TauCeti.DeltaRing.IsPerfect p P.obj.carrier)
    (hR : TauCeti.Perfectoid.IsIntegralPerfectoid p (P.obj.carrier ⧸ P.obj.prism.ideal))
    (o : P.obj.prism.Orientation) (hs : SmoothPadic P X) (r : ℕ+)
    (hf : IsIso ((presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory.map
      (fixedUnit P X r)))
    (ha : IsIso ((formalSheaf X).mapDerivedCategory.map
      ((arcUnit X).app (Q.obj (fixedPresheaf P X r)))))
    (hg : IsIso ((formalSheaf X).mapDerivedCategory.map (genericComparison X (p ^ r.val)))) :
    ∃ _ : IsIso (fixedDescent P X hs r o), IsIso (bsNearbyMap P hp hR o X hs r) :=
  bsNearbyMap_isIso_of_descent X hp hR o hs r hf ha
    ((genericUnit_iff_genericComparison X r hf).mpr hg)

end Masullo.Foundations.PrismaticSite.AdicConstants
