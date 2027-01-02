module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalSections_Derived
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Restricting sheafification and sections along a functor of sites

Complete, Theorem II.3.8.4.1, p. 211. Restriction on compatible families
is specified by every projection. Its derived version is natural on all
bounded below complexes, including the two-term Frobenius complex.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections

open CategoryTheory Category Limits DerivedCategory
open Masullo.ADIV.Interpolation.NearbyCycles.Descent

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (U : D ⥤ C) (J : GrothendieckTopology D) (K : GrothendieckTopology C)
  [U.IsContinuous J K]

section Sheafification

variable [U.IsCocontinuous J K] [∀ M : Dᵒᵖ ⥤ AddCommGrpCat.{w}, U.op.HasPointwiseRightKanExtension M]
  [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]

/-- Restrict the associated sheaf by first restricting the presheaf.
The comparison is natural in the presheaf. -/
@[expose] def sheafifyIso :
    presheafToSheaf K AddCommGrpCat.{w} ⋙ (U.sheafPushforwardContinuous AddCommGrpCat.{w} J K) ≅
      (Functor.whiskeringLeft _ _ AddCommGrpCat.{w}).obj U.op ⋙ presheafToSheaf J AddCommGrpCat.{w} :=
  (U.pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{w} J K).symm

/-- The inverse comparison takes the sheafification unit to the restricted unit. -/
theorem sheafifyIso_inv_unit (M : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    toSheafify J (U.op ⋙ M) ≫ ((sheafifyIso U J K).inv.app M).hom =
      Functor.whiskerLeft U.op (toSheafify K M) :=
  U.toSheafify_pullbackSheafificationCompatibility AddCommGrpCat.{w} J K M

/-- The forward comparison takes the restricted unit to the sheafification unit. -/
theorem sheafifyIso_unit (M : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    Functor.whiskerLeft U.op (toSheafify K M) ≫ ((sheafifyIso U J K).hom.app M).hom =
      toSheafify J (U.op ⋙ M) := by
  have h := congrArg (sheafToPresheaf J AddCommGrpCat.{w}).map ((sheafifyIso U J K).inv_hom_id_app M)
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h
  erw [← sheafifyIso_inv_unit U J K, assoc]
  exact (congrArg (toSheafify J (U.op ⋙ M) ≫ ·) h).trans (comp_id _)

end Sheafification

/-- Precomposition acts additively on maps of sheaves. -/
theorem pushAdditive : (U.sheafPushforwardContinuous AddCommGrpCat.{w} J K).Additive :=
  ⟨by intros; rfl⟩

variable [HasLimitsOfShape Cᵒᵖ AddCommGrpCat.{w}] [HasLimitsOfShape Dᵒᵖ AddCommGrpCat.{w}]

/-- Global sections as compatible families over the whole site. -/
@[expose] def sections : Sheaf K AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} :=
  sheafToPresheaf K _ ⋙ lim

/-- Reindex compatible families along the functor on tests. -/
@[expose] def restrict :
    sections K ⟶ U.sheafPushforwardContinuous AddCommGrpCat.{w} J K ⋙ sections J where
  app M := limit.pre M.obj U.op
  naturality _ _ f := limit.map_pre f.hom U.op

/-- At each test the restriction is the original projection at its image. -/
theorem restrict_π (M : Sheaf K AddCommGrpCat.{w}) (X : Dᵒᵖ) :
    (restrict U J K).app M ≫ limit.π (U.op ⋙ M.obj) X = limit.π M.obj (U.op.obj X) :=
  limit.pre_π M.obj U.op X

variable [HasSheafify K AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  [EnoughInjectives (Sheaf K AddCommGrpCat.{w})] [EnoughInjectives (Sheaf J AddCommGrpCat.{w})]
  [PreservesFiniteLimits (U.sheafPushforwardContinuous AddCommGrpCat.{w} J K)]
  [PreservesFiniteColimits (U.sheafPushforwardContinuous AddCommGrpCat.{w} J K)]

attribute [local instance] HasDerivedCategory.standard

instance sectionsAdditive : (sections.{w} K).Additive := by
  unfold sections
  exact Functor.additive_of_preserves_binary_products _

attribute [local instance] pushAdditive

local notation "θ" => U.sheafPushforwardContinuous AddCommGrpCat J K

/-- Restriction of derived sections with the target evaluated at the
termwise restriction of the original complex. -/
@[expose] def derived :
    DerivedCategory.Plus.Q ⋙ (sections K).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⟶
      (U.sheafPushforwardContinuous AddCommGrpCat.{w} J K).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⋙
        (sections J).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι :=
  deriveRestriction (restrict U J K)

/-- Compatibility with the unit for a complex which need not be injective. -/
theorem derived_unit (L : CochainComplex.Plus (Sheaf K AddCommGrpCat.{w})) :
    GenericUnit.derive (sections K) L ≫ (derived U J K).app L =
      Q.map ((NatTrans.mapHomologicalComplex (restrict U J K) (.up ℤ)).app L.obj) ≫
        GenericUnit.derive (sections J) ((θ).mapCochainComplexPlus.obj L) :=
  deriveRestriction_unit (restrict U J K) L

/-- On an injective complex, compute restriction on the two ordinary
complexes of compatible families. -/
theorem derived_injective
    [(U.sheafPushforwardContinuous AddCommGrpCat.{w} J K).PreservesInjectiveObjects]
    (I : CochainComplex.Plus (Sheaf K AddCommGrpCat.{w})) [∀ i, Injective (I.obj.X i)] :
    letI := derive_isIso (sections K) I
    letI : ∀ i, Injective (((θ).mapCochainComplexPlus.obj I).obj.X i) :=
      fun i => (θ).injective_obj (I.obj.X i)
    letI := derive_isIso (sections J) ((θ).mapCochainComplexPlus.obj I)
    (derived U J K).app I =
      (asIso (GenericUnit.derive (sections K) I)).inv ≫
        Q.map ((NatTrans.mapHomologicalComplex (restrict U J K) (.up ℤ)).app I.obj) ≫
          (asIso (GenericUnit.derive (sections J) ((θ).mapCochainComplexPlus.obj I))).hom :=
  deriveRestriction_injective (restrict U J K) I

end Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections
