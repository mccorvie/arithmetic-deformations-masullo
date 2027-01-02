module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCobarRestriction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedEvaluation

/-!
# The cobar comparison for the posted affine nerves

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. Restrict the cone on the
ambient cobar resolution along the full chart-simplex diagram. Its image
under comparison is the strict cone of the fixed cover restriction.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRestriction

open CategoryTheory AlgebraicGeometry Opposite DerivedCategory HomologicalComplex
open Masullo.Foundations.PrismaticSite Masullo.Roos
open Masullo.ADIV.Interpolation.HodgeTateSpectral
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open Prismatic SiteSquare
attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G)

local notation "B" => CompletedBase G p
local notation "𝐏" => completedBP p N
local notation "Y₀" => adamsOver p N f
local notation "L" => DiagonalChart f × SimplexCategory
local notation "D" => Functor.uncurry.obj (resolution (sourceReference p N f)) ⋙ forgetMod B
local notation "T" => deltaRings 𝐏 Y₀ ⋙ forgetMod B
local notation "b" => openTests f p N
local notation "pull" => Functor.obj (Functor.whiskeringLeft _ _ _) (b) ⋙
  Functor.obj (Functor.whiskeringRight (L) _ _) (low B)
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation "emb" => ComplexShape.embeddingUpNat

/-- The coefficient identification on the small diagram before raising modules. -/
@[expose] def openCoefficients : (b) ⋙ (T) ≅ (D) :=
  Functor.isoWhiskerRight (openTestsIso f p N) (forgetMod B)

local notation "c" => openCoefficients f p N

/-- The restricted resolution uses the actual large-site module presheaf. -/
@[expose] def openComparison :
    (mc (pull)).obj (cobar (deltaPre 𝐏 Y₀)) ⟶
      (mc ((Functor.whiskeringRight (L) _ _).obj (ModuleCat.uliftFunctor.{u+1,u} B))).obj
        (cobar (D)) :=
  comparison (T) (b) (c)

theorem openComparison_quasiIso : QuasiIso (openComparison f p N) :=
  comparison_quasiIso (T) (b) (c)

/-- The coefficient edge before applying alternating cochains in the simplex direction. -/
@[expose] def openAugmentation :
    (CochainComplex.single₀ _).obj ((D) ⋙ ModuleCat.uliftFunctor.{u+1,u} B) ⟶
      (mc (pull)).obj (cobar (deltaPre 𝐏 Y₀)) :=
  augmentation (T) (b) (c)

theorem openAugmentation_quasiIso : QuasiIso (openAugmentation f p N) :=
  augmentation_quasiIso (T) (b) (c)

theorem openAugmentation_comparison :
    openAugmentation f p N ≫ openComparison f p N =
      mappedAug (D) ((Functor.whiskeringRight (L) _ _).obj (ModuleCat.uliftFunctor.{u+1,u} B)) :=
  augmentation_comparison (T) (b) (c)

local instance openConstAdditive :
    (Functor.const (L) (C := ModuleCat.{u+1} B)).Additive := ⟨by intros; rfl⟩

/-- The strict cone on pairs, with the lowered large Roos complex as vertex. -/
@[expose] def openCone :
    (mc (Functor.const (L))).obj
        ((mc (low B)).obj (complexFunctor.obj (deltaPre 𝐏 Y₀))) ⟶
      (mc (pull)).obj (cobar (deltaPre 𝐏 Y₀)) :=
  (mc (pull)).map (evaluationCone (deltaPre 𝐏 Y₀))

/-- The small cone, raising the whole product in each degree. -/
@[expose] def raisedCone :=
  (mc ((Functor.whiskeringRight (L) _ _).obj (ModuleCat.uliftFunctor.{u+1,u} B))).map
    (evaluationCone (D))

theorem openCone_comparison :
    openCone f p N ≫ openComparison f p N =
      (mc (Functor.const (L))).map (restrictStrings (T) (b) (c).hom) ≫ raisedCone f p N :=
  evaluation_comparison (T) (b) (c)

/-- Restriction into the derived row of the uncurried small diagram. -/
@[expose] def openRowRestriction :
    RGammaDelta 𝐏 Y₀ ⟶ (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj (derivedRow (D)) :=
  unmarkedRestriction f p N ≫ (raisedRoosIso (D)).inv

local notation "ev" k:arg => Functor.obj (CategoryTheory.evaluation (L) (ModuleCat B)) k

/-- After passage to the derived row, the restriction gives the same
component at every pair as the strict comparison of cones. -/
theorem openCone_raisedRoosIso (k : L) :
    openRowRestriction f p N ≫
        (raisedRoosIso (D)).hom ≫ Q.map (extendMap ((mc (ev k)).map (raisedCone f p N)) emb) =
      (roosToDelta 𝐏 Y₀).inv ≫ Q.map (extendMap
        ((mc (ev k)).map (openCone f p N ≫ openComparison f p N)) emb) := by
  erw [openRowRestriction, Category.assoc, Iso.inv_hom_id_assoc, openCone_comparison,
    CategoryTheory.Functor.map_comp, extendMap_comp, Q.map_comp, unmarkedRestriction,
    Category.assoc]
  rfl

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRestriction
