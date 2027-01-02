module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Site
public import Masullo.Foundations.ChartSite.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Abelian
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.DenseBasis
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import StacksFrontier.CategoryTheory.Preadditive.Injective.Adjunction

/-! # Sheaves on all smooth schemes and their restrictions

Complete, Part II, §II.3.1.3, p. 176. Restriction of sheaves of modules from the étale site of all
smooth schemes to the small affine étale site of one of them is exact, preserves injectives,
commutes with sheafification, and computes sections as global sections on the small site.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII.Scholze (smoothAlgebras)
open Masullo.Complete.UncompletedCrystalline
open Masullo.Foundations.ChartSite (globalSections)

section

variable {k : Type} [CommRing k] (R : Type) [CommRing R]

local notation "Sm" => ObjectProperty.FullSubcategory (smoothOver k)
local notation "V" => (ModuleCat R : Type 1)
local notation "J" => smoothTopology k

private theorem basis_small : EssentiallySmall.{0} (smoothAlgebras k).FullSubcategoryᵒᵖ := by
  have := smoothAlgebras_essentiallySmall k
  infer_instance

private theorem basis_full : (smoothSpec k).Full := (smoothSpec_fullyFaithful k).full
private theorem basis_faithful : (smoothSpec k).Faithful := (smoothSpec_fullyFaithful k).faithful

attribute [local instance] basis_small basis_full basis_faithful smoothSpec_dense

/-- Paper: Complete §II.3.1.3, p. 176. Presheaves of modules on all smooth schemes have associated
étale sheaves. -/
instance instHasSheafifySmooth : HasSheafify J V :=
  (AffineRestriction.sheaf_category (R := R) J (smoothSpec k)).1

/-- Paper: Complete §II.3.1.3, p. 176. There are enough injective étale sheaves of modules on all
smooth schemes. -/
instance instEnoughInjectivesSmooth : EnoughInjectives (Sheaf J V) :=
  (AffineRestriction.sheaf_category (R := R) J (smoothSpec k)).2

end

section

variable {k : Type} [CommRing k] (Y : (smoothOver k).FullSubcategory)

/-- Paper: Complete §II.3.1.3, p. 176. An affine étale chart of `Y`, as a smooth scheme over the
base. -/
@[expose] def affineForget : Y.obj.left.AffineEtale ⥤ (smoothOver k).FullSubcategory :=
  Scheme.AffineEtale.Spec Y.obj.left ⋙ forget Y

private theorem spec_cocontinuous :
    (Scheme.AffineEtale.Spec Y.obj.left).IsCocontinuous
      (Scheme.AffineEtale.topology Y.obj.left) Y.obj.left.smallEtaleTopology := by
  rw [Scheme.AffineEtale.topology, ← Functor.restrictedTopology_eq_inducedTopology]
  infer_instance

/-- Paper: Complete §II.3.1.3, p. 176. Étale sheaves restrict to the affine étale charts. -/
instance instAffineForgetContinuous : (affineForget Y).IsContinuous
    (Scheme.AffineEtale.topology Y.obj.left) (smoothTopology k) := by
  have := forget_continuous Y
  exact Functor.isContinuous_comp _ _ _ Y.obj.left.smallEtaleTopology _

/-- Paper: Complete §II.3.1.3, p. 176. Coverings lift to coverings by affine étale charts. -/
instance instAffineForgetCocontinuous : (affineForget Y).IsCocontinuous
    (Scheme.AffineEtale.topology Y.obj.left) (smoothTopology k) := by
  have := forget_cocontinuous Y
  have := spec_cocontinuous Y
  exact isCocontinuous_comp _ _ _ Y.obj.left.smallEtaleTopology

/-- Paper: Complete §II.3.1.3, p. 176. The structure map of an affine étale chart of `Y`, as a map
of smooth schemes. -/
@[expose] def chartMap (U : Y.obj.left.AffineEtale) : (affineForget Y).obj U ⟶ Y :=
  ObjectProperty.homMk (Over.homMk U.hom)

/-- Paper: Complete §II.3.1.3, p. 176. Maps of charts commute with the maps to `Y`. -/
theorem chartMap_naturality {U W : Y.obj.left.AffineEtale} (u : U ⟶ W) :
    (affineForget Y).map u ≫ chartMap Y W = chartMap Y U :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext u.w)

variable (R : Type) [CommRing R]

local notation "Sm" => ObjectProperty.FullSubcategory (smoothOver k)
local notation "V" => (ModuleCat R : Type 1)
local notation "J" => smoothTopology k
local notation "j" => Scheme.AffineEtale.topology Y.obj.left

/-- Paper: Complete §II.3.1.3, p. 176. Restriction of a sheaf on all smooth schemes to the small
affine étale site of `Y`. -/
@[expose] def restrictSheaf : Sheaf J V ⥤ Sheaf j V :=
  (affineForget Y).sheafPushforwardContinuous V j J

private theorem hasKan (F : Y.obj.left.AffineEtaleᵒᵖ ⥤ V) :
    (affineForget Y).op.HasPointwiseRightKanExtension F := by
  intro i
  have : HasLimitsOfShape (StructuredArrow i (affineForget Y).op) V :=
    hasLimitsOfShape_of_essentiallySmall.{0} _ _
  infer_instance

attribute [local instance] hasKan

/-- Paper: Complete §II.3.1.3, p. 176. Restriction to the affine étale charts commutes with
passage to the associated sheaf. -/
def restrictSheafify :
    (Functor.whiskeringLeft _ _ V).obj (affineForget Y).op ⋙ presheafToSheaf j V ≅
      presheafToSheaf J V ⋙ restrictSheaf Y R :=
  (affineForget Y).pushforwardContinuousSheafificationCompatibility V j J

/-- Paper: Complete §II.3.1.3, p. 176. The comparison with the associated sheaf restricts the
canonical map to the associated sheaf. -/
theorem restrictSheafify_unit (F : (Sm)ᵒᵖ ⥤ V) :
    toSheafify j ((affineForget Y).op ⋙ F) ≫ ((restrictSheafify Y R).hom.app F).hom =
      Functor.whiskerLeft (affineForget Y).op (toSheafify J F) :=
  (affineForget Y).toSheafify_pullbackSheafificationCompatibility V j J F

instance instRestrictSheafLimits : PreservesFiniteLimits (restrictSheaf Y R) := by
  have : PreservesFiniteLimits (restrictSheaf Y R ⋙ sheafToPresheaf j V) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J V ⋙
      (Functor.whiskeringLeft _ _ V).obj (affineForget Y).op))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf j V)

instance instRestrictSheafColimits : PreservesFiniteColimits (restrictSheaf Y R) := by
  have : (restrictSheaf Y R).IsLeftAdjoint :=
    ((affineForget Y).sheafAdjunctionCocontinuous V j J).isLeftAdjoint
  infer_instance

instance instRestrictSheafAdditive : (restrictSheaf Y R).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Paper: Complete §II.3.1.3, p. 176. Restriction to the small affine étale site preserves
injective sheaves, because pullbacks of étale schemes make the left adjoint exact. -/
instance instRestrictSheafInjectives : (restrictSheaf Y R).PreservesInjectiveObjects := by
  have := forget_continuous Y
  have := basis_small (k := k)
  have := basis_full (k := k)
  have := basis_faithful (k := k)
  have := smoothSpec_dense k
  constructor
  intro I hi
  let P := (forget Y).sheafPushforwardContinuous V Y.obj.left.smallEtaleTopology J
  let Q := (Scheme.AffineEtale.Spec Y.obj.left).sheafPushforwardContinuous V j
    Y.obj.left.smallEtaleTopology
  refine Q.injective_obj_of_injective (X := P.obj I) ?_
  apply (sheafToPresheaf Y.obj.left.smallEtaleTopology V).injective_of_map_injective
  let E := ModuleCat.uliftFunctor.{1,0} R
  apply ((Functor.whiskeringRight _ _ _).obj E).injective_of_map_injective
  have h := AffineRestriction.dense_local (smoothSpec k) J E I hi
  exact AffineRestriction.restrict_injective (forget Y).op (forget_exactIndex Y) _ h.injective_full

/-- Paper: Complete §II.3.1.3, p. 176. Sections over `Y` restrict compatibly to all its charts. -/
@[expose] def chartCone (F : (Sm)ᵒᵖ ⥤ V) : Cone ((affineForget Y).op ⋙ F) where
  pt := F.obj (op Y)
  π :=
    { app U := F.map (chartMap Y U.unop).op
      naturality U W u := by
        refine (Category.id_comp _).trans ?_
        rw [← chartMap_naturality Y u.unop, op_comp, F.map_comp]
        rfl }

/-- Paper: Complete §II.3.1.3, p. 176. Sections of an étale sheaf over `Y` are the compatible
families of sections over its affine étale charts. -/
theorem chartCone_isLimit (F : Sheaf J V) : Nonempty (IsLimit (chartCone Y R F.obj)) := by
  have := forget_continuous Y
  let i := Scheme.AffineEtale.Spec Y.obj.left
  let H := ((forget Y).sheafPushforwardContinuous V Y.obj.left.smallEtaleTopology J).obj F
  let T : Y.obj.left.Etale := Scheme.Etale.mk (𝟙 Y.obj.left)
  let p (U : Y.obj.left.Etale) : U ⟶ T :=
    MorphismProperty.Over.homMk U.hom (Category.comp_id _)
  have uniq (U : Y.obj.left.Etale) (u : U ⟶ T) : u = p U :=
    MorphismProperty.Over.Hom.ext ((Category.comp_id u.left).symm.trans
      (MorphismProperty.Over.w u))
  let c : Cone H.obj :=
    { pt := H.obj.obj (op T)
      π :=
        { app U := H.obj.map (p U.unop).op
          naturality U W u := by
            exact (Category.id_comp _).trans
              ((congrArg (fun f => H.obj.map (Quiver.Hom.op f))
                (uniq _ (u.unop ≫ p _)).symm).trans (H.obj.map_comp _ _)) } }
  have d (A : V) : Function.Bijective
      (Functor.whiskerLeft (i).op : ((Functor.const _).obj A ⟶ H.obj) → _) :=
    Functor.whiskerLeft_obj_map_bijective_of_isCoverDense Y.obj.left.smallEtaleTopology i
      _ H.obj H.property
  let t : (forget Y).obj T ≅ Y := (smoothOver k).isoMk (Over.isoMk (Iso.refl _) rfl)
  have ht (U : Y.obj.left.AffineEtale) : (forget Y).map (p (i.obj U)) ≫ t.hom = chartMap Y U := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact Category.comp_id _
  suffices IsLimit (Cone.whisker i.op c) from ⟨IsLimit.ofIsoLimit this
    (Cone.ext (F.obj.mapIso t.op).symm fun U => by
      have h : (forget Y).map (p (i.obj U.unop)) = chartMap Y U.unop ≫ t.inv :=
        (Iso.eq_comp_inv t).mpr (ht U.unop)
      exact (congrArg (fun m => F.obj.map (Quiver.Hom.op m)) h).trans (F.obj.map_comp _ _))⟩
  let ext (s : Cone ((i).op ⋙ H.obj)) := ((d s.pt).surjective s.π).choose
  have he (s : Cone ((i).op ⋙ H.obj)) : Functor.whiskerLeft (i).op (ext s) = s.π :=
    ((d s.pt).surjective s.π).choose_spec
  refine IsLimit.mk (fun s => (ext s).app (op T)) ?_ ?_
  · intro s U
    have h := (ext s).naturality (p ((i).obj U.unop)).op
    exact h.symm.trans ((Category.id_comp _).trans (NatTrans.congr_app (he s) U))
  · intro s m hm
    have hh : (Functor.const _).map m ≫ c.π = ext s := by
      apply (d s.pt).injective
      rw [he]
      exact NatTrans.ext (funext hm)
    have h := NatTrans.congr_app hh (op T)
    change m ≫ H.obj.map (p T).op = _ at h
    rw [← uniq T (𝟙 _), op_id, H.obj.map_id] at h
    exact (Category.comp_id m).symm.trans h

/-- Paper: Complete §II.3.1.3, p. 176. Sections over `Y`, as a functor of the sheaf. -/
@[expose] def sectionsAt : Sheaf J V ⥤ V := sheafToPresheaf J V ⋙ (evaluation _ V).obj (op Y)

/-- Paper: Complete §II.3.1.3, p. 176. Sections over `Y` are left exact. -/
instance instSectionsAtLimits : PreservesFiniteLimits (sectionsAt Y R) :=
  inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J V ⋙ (evaluation _ V).obj (op Y)))

/-- Paper: Complete §II.3.1.3, p. 176. Sections over `Y` are additive. -/
instance instSectionsAtAdditive : (sectionsAt Y R).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Paper: Complete §II.3.1.3, p. 176. Sections over `Y` are the global sections of the
restriction to the small affine étale site of `Y`. -/
def sectionsAtIso : sectionsAt Y R ≅ restrictSheaf Y R ⋙ globalSections R j :=
  NatIso.ofComponents
    (fun F => (chartCone_isLimit Y R F).some.conePointUniqueUpToIso (limit.isLimit _))
    (fun {F H} f => by
      apply limit.hom_ext
      intro U
      have h₁ := (chartCone_isLimit Y R F).some.conePointUniqueUpToIso_hom_comp
        (limit.isLimit _) U
      have h₂ := (chartCone_isLimit Y R H).some.conePointUniqueUpToIso_hom_comp
        (limit.isLimit _) U
      refine (Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t) h₂).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (fun t => _ ≫ t) (limMap_π _ _)).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (fun t => t ≫ _) h₁).symm
      exact (f.hom.naturality _).symm)

/-- Paper: Complete §II.3.1.3, p. 176. On a chart, the comparison with global sections is the
restriction of sections along the chart. -/
@[reassoc]
theorem sectionsAtIso_hom_π (F : Sheaf J V) (U : Y.obj.left.AffineEtaleᵒᵖ) :
    (sectionsAtIso Y R).hom.app F ≫ limit.π ((affineForget Y).op ⋙ F.obj) U =
      F.obj.map (chartMap Y U.unop).op :=
  (chartCone_isLimit Y R F).some.conePointUniqueUpToIso_hom_comp (limit.isLimit _) U

end

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
