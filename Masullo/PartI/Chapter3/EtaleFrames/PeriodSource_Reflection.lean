module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Complete
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Raise

/-!
# Recognizing the completion arrow in the small universe

Paper: Complete I.3.5.3.1, p. 102. A map of complexes represents
completion if it is the universal map followed by an isomorphism.
This property can be tested after the universe lift.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory DerivedCompletion
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {R : Type} [CommRing R] {n : ℕ} (b : Fin n → R)
local notation "L" => CategoryTheory.Functor.mapDerivedCategory
  (ModuleCat.uliftFunctor R : (ModuleCat R : Type 1) ⥤ (ModuleCat R : Type 2))
local notation "C₀" => derivedCompletionFunctor R b
local notation "η" => derivedCompletionUnit R b

variable {X Y : DerivedCategory (ModuleCat.{0} R)}

/-- A presentation of the reflection map with given source and target. -/
@[expose] def Presents (f : X ⟶ Y) : Prop :=
  ∃ e : (C₀).obj X ≅ Y, (η).app X ≫ e.hom = f

theorem presents_up {f : X ⟶ Y} (d : (L).obj ((C₀).obj X) ≅ (L).obj Y)
    (h : (L).map ((η).app X) ≫ d.hom = (L).map f) : Presents b f := by
  let F : (L).FullyFaithful := Masullo.ADIV.SmallModel.raiseFullyFaithful R
  refine ⟨F.preimageIso d, F.map_injective ?_⟩
  erw [(L).map_comp, F.map_preimage, h]

variable {b}

theorem Presents.universal {f : X ⟶ Y} (h : Presents b f)
    (Z : DerivedCategory (ModuleCat.{0} R))
    (hz : IsDerivedComplete (Ideal.span (Set.range b)) Z) :
    Function.Bijective (fun g : Y ⟶ Z => f ≫ g) := by
  obtain ⟨i, rfl⟩ := h
  have hi : Function.Bijective (fun g : Y ⟶ Z => i.hom ≫ g) := by
    refine ⟨fun _ _ e => (cancel_epi i.hom).mp e, fun k => ⟨i.inv ≫ k, ?_⟩⟩
    exact i.hom_inv_id_assoc k
  have ha : (fun g : Y ⟶ Z => (η).app X ≫ i.hom ≫ g) =
      (fun g : Y ⟶ Z => ((η).app X ≫ i.hom) ≫ g) :=
    funext fun g => (Category.assoc _ _ _).symm
  rw [← ha]
  exact ((derivedCompletion_isReflection R b).2 X Z hz).comp hi

section

private theorem iso_unit {C : Type*} [Category* C] (H : C ⥤ C) (u : 𝟭 C ⟶ H)
    {X : C} (h : ∀ Y : C, Function.Bijective (fun a : H.obj X ⟶ H.obj Y => u.app X ≫ a))
    (k : ∀ Y : C, Function.Bijective (fun a : H.obj (H.obj X) ⟶ H.obj Y =>
      u.app (H.obj X) ≫ a)) : IsIso (H.map (u.app X)) := by
  have e : H.map (u.app X) = u.app (H.obj X) :=
    (h (H.obj X)).injective (u.naturality (u.app X)).symm
  obtain ⟨r, hr : u.app (H.obj X) ≫ _ = 𝟙 _⟩ := (k X).surjective (𝟙 _)
  rw [e]
  refine ⟨r, hr, (k (H.obj X)).injective ?_⟩
  rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]

end

theorem Presents.inverted {f : X ⟶ Y} (h : Presents b f) :
    IsIso ((C₀).map f) := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨hc, he⟩ := derivedCompletion_isReflection R b
  have hu := iso_unit (C₀) (η) (X := X) (fun Y => he X _ (hc Y))
    (fun Y => he _ _ (hc Y))
  erw [(C₀).map_comp]
  exact IsIso.comp_isIso' hu ((C₀).map_isIso i.hom)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
