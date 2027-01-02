module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedSourceTests
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedOpenProduct

/-!
# The unmarked cobar comparison on all charts
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory Limits AlgebraicGeometry Opposite DerivedCategory HomologicalComplex
open Masullo.Foundations.PrismaticSite Masullo.Roos SectionModels
open Masullo.ADIV.Interpolation.HodgeTateSpectral
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open Prismatic SiteSquare CrystallineTower CrystallineTower.Marked CrystallineTower.Finite
open SimplexEdges CobarRestriction CobarRoots
attribute [local instance] HasDerivedCategory.standard diagram_injectives openLimits
  AffineCris.cochainSigns chartAdd chartEnough chartConst

universe u

section
private theorem compare_arrows {C : Type*} [Category* C] {U X Y Z W : C}
    (i : U ≅ X) (a : X ⟶ Y) (b : Y ≅ Z) (d : X ⟶ Z) (m : Y ⟶ W) (hm : IsIso m)
    (h : i.hom ≫ a ≫ m = i.hom ≫ d ≫ b.inv ≫ m) :
    a ≫ b.hom = d := by
  have h₁ := (cancel_epi i.hom).mp h
  rw [← Category.assoc, cancel_mono] at h₁
  rw [h₁, Category.assoc, Iso.inv_hom_id, Category.comp_id]
end

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G)

local notation "B" => CompletedBase G p
local notation "𝐏" => completedBP p N
local notation "Y₀" => adamsOver p N f
local notation "M₀" => sourceReference p N f
local notation "D₀" => Functor.uncurry.obj (resolution M₀) ⋙ forgetMod B
local notation "b₀" => openTests f p N
local notation "pull" => Functor.obj (Functor.whiskeringLeft _ _ _) (b₀) ⋙
  Functor.obj (Functor.whiskeringRight (DiagonalChart f × SimplexCategory) _ _) (low B)
local notation:max "mc" H:arg => CategoryTheory.Functor.mapHomologicalComplex H (ComplexShape.up ℕ)
local notation "V₀" => Functor.obj (mc (pull)) (cobar (deltaPre 𝐏 Y₀))
local notation "T₀" => reference f p N
local notation "m₀" => CobarProduct.coefficient (openAugmentation f p N)

private def chartEquiv : (AsSmall.{u+1} (DiagonalChart f))ᵒᵖᵒᵖ ≌ DiagonalChart f :=
  { (opOpEquivalence (AsSmall.{u + 1} (DiagonalChart f))).trans AsSmall.equiv.symm with
    functor := charts f }

private theorem source_on_tests :
    (roosToDelta 𝐏 Y₀).hom ≫ toRlim 𝐏 (targets p f N) Y₀ (augmentation p f N) ≫
      (sourceChartIso (chartEquiv f) (resolution M₀) (sectionDiagram 𝐏 (targets p f N))
        (rootedSourceIso (presentations M₀))).hom ≫ (sourceCofaceIso (resolution M₀)).inv ≫
      chartLimitMap (m₀) =
      Q.map (StrictCone.into (coneEdge (openCone f p N))) ≫ chartUnit (pos (L.obj (V₀))) := by
  refine Placement.source_tests (P := 𝐏) (X := Y₀) (V := targets p f N) (chartEquiv f)
    (resolution M₀) (F := presentations M₀) (c := augmentation p f N) (T₀) (b₀)
    (openNerve f p N) (openAugmentation f p N) (openCofaces f p N).hom
    ?_ ?_ ?_ ?_
  · exact readPairs_quasiIso f p N
  · exact readPairs_vertical f p N
  · exact openNerve_fromCofaces f p N
  · exact open_vertex f p N

/-- The comparison of the source with the limit over all cofaces is
the evaluation edge in the common resolution. -/
theorem source_edge :
    (roosToDelta 𝐏 Y₀).hom ≫ (unmarkedSourceIso p N f).hom ≫ chartLimitMap (m₀) =
      Q.map (StrictCone.into (coneEdge (openCone f p N))) ≫ chartUnit (pos (L.obj (V₀))) := by
  have hf : chartFamily M₀ = presentations M₀ := chartFamily_def M₀
  rw [unmarkedSourceIso_def]
  rw [hf]
  erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, sections_hom,
    Category.assoc (toRlim _ _ _ _), Category.assoc (sourceChartIso _ _ _ _).hom]
  exact source_on_tests f p N

/-- Paper: Complete II.3.8.2.1, p. 208. The unmarked comparison in
any product resolution agrees with restriction on strings of pairs. -/
theorem unmarkedSourceIso_restriction (J : InjectiveResolution (D₀)) :
    (unmarkedSourceIso p N f).hom ≫ (cofaceRoosIso J).hom = unmarkedRestriction f p N :=
  compare_arrows (roosToDelta 𝐏 Y₀) _ (cofaceRoosIso J) _ (chartLimitMap (m₀))
    (chartLimitMap_isIso _ (CobarProduct.coefficient_quasiIso _ (openAugmentation_quasiIso f p N)))
    ((source_edge f p N).trans (CobarProduct.open_product f p N J).symm)

variable {f p N} (M : MarkedFamily p N f)

/-- Paper: Complete II.3.8.2.1, p. 208. The named marked comparison
is restriction to the Adams tests in the raised Roos model. -/
theorem markedSourceComparison_restriction :
    (markedSourceComparison M).hom ≫ (raisedRoosIso (M.algebras ⋙ forgetMod B)).hom =
      markedRestriction M := by
  let J := InjectiveResolution.of (D₀)
  exact (markedSourceComparison_restriction_iff M J).mpr (unmarkedSourceIso_restriction f p N J)

end Masullo.ADIV.PrimeComparison.MarkedDescent
