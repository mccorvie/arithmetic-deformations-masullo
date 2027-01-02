module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedProduct

/-!
# Restriction to the fixed open tests via the product comparison
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarProduct

open CategoryTheory Limits AlgebraicGeometry Opposite DerivedCategory HomologicalComplex
open Masullo.Foundations.PrismaticSite Masullo.Roos SectionModels
open Masullo.ADIV.Interpolation.HodgeTateSpectral
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open Prismatic SiteSquare CobarRestriction CrystallineTower.Finite SimplexEdges
attribute [local instance] HasDerivedCategory.standard diagram_injectives openLimits
  AffineCris.cochainSigns chartAdd

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G)

local notation "B" => CompletedBase G p
local notation "𝐏" => completedBP p N
local notation "Y₀" => adamsOver p N f
local notation "D₀" => Functor.uncurry.obj (resolution (sourceReference p N f)) ⋙ forgetMod B
local notation "T₀" => deltaRings 𝐏 Y₀ ⋙ forgetMod B
local notation "b₀" => openTests f p N
local notation "pull" => Functor.obj (Functor.whiskeringLeft _ _ _) (b₀) ⋙
  Functor.obj (Functor.whiskeringRight (DiagonalChart f × SimplexCategory) _ _) (low B)
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation "V₀" => Functor.obj (mc (pull)) (cobar (deltaPre 𝐏 Y₀))

/-- Paper: Complete II.3.8.2.1, p. 208. Evaluation on all strings of pairs,
computed using the two edges of the ambient resolution. -/
theorem open_product (J : InjectiveResolution (D₀)) :
    (roosToDelta 𝐏 Y₀).hom ≫ unmarkedRestriction f p N ≫ (cofaceRoosIso J).inv ≫
        chartLimitMap (coefficient (openAugmentation f p N)) =
      Q.map (StrictCone.into (coneEdge (openCone f p N))) ≫ chartUnit (pos (L.obj (V₀))) := by
  erw [unmarkedRestriction, Category.assoc, Iso.hom_inv_id_assoc]
  exact product J (openAugmentation f p N) (openCone f p N) (openComparison f p N)
    (restrictStrings (T₀) (b₀) (openCoefficients f p N).hom) (openAugmentation_quasiIso f p N)
    (openAugmentation_comparison f p N) (openCone_comparison f p N)

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarProduct
