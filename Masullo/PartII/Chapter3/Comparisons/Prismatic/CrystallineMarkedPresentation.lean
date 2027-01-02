module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedUnmarked
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedReduction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedAlgebraModel

/-!
# The named comparison in the two models of evaluation
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps

open CategoryTheory Limits AlgebraicGeometry Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite Masullo.ADIV.Interpolation.HodgeTateSpectral
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open Prismatic CrystallineTower CrystallineTower.Marked CanonicalComparison CrystallineEvaluationAlgebra
attribute [local instance] HasDerivedCategory.standard instCocontinuous_of_bs_3_12 diagram_injectives

universe u

section
variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}

private theorem transpose_cancel (a : L ⊣ R)
    {X U Y W : C} {B T Z : D} (x : X ⟶ U) (m : U ⟶ W) (v : X ⟶ Y) (w : Y ≅ W)
    (f : L.obj Y ⟶ Z) (g : L.obj X ≅ B) (y : B ⟶ T) (n : T ⟶ Z)
    (t : U ⟶ R.obj T) (p : W ⟶ R.obj Z)
    (hi : x ≫ m = v ≫ w.hom)
    (hr : x ≫ t = a.homEquiv _ _ g.hom ≫ R.map y)
    (ht : m ≫ p = t ≫ R.map n)
    (hp : a.homEquiv _ _ (L.map w.inv ≫ f) = p) :
    y ≫ n = g.inv ≫ L.map v ≫ f := by
  apply (cancel_epi g.hom).mp
  rw [Iso.hom_inv_id_assoc]
  apply (a.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, R.map_comp, ← Category.assoc, ← hr,
    Category.assoc, ← ht, ← Category.assoc, hi, ← hp, ← Adjunction.homEquiv_naturality_left,
    L.map_comp, Category.assoc, ← L.map_comp_assoc w.hom w.inv, Iso.hom_inv_id, L.map_id, Category.id_comp]

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "q" => Ideal.Quotient.mk (Ideal.map (toCompletedBase G p) G.I)
local notation "𝐏" => completedBP p N
local notation "π₀" => crystallineProjection p N
local notation "Y" => adamsOver p N f
local notation "r" => restrict M.twistedTests M.twistedTestsIso
local notation "α" => globalProjectionComparison p N f (Iso.refl (RGammaDelta 𝐏 Y))
local notation "V" => M.algebras ⋙ forgetMod B

theorem adams_model (J : InjectiveResolution (V)) :
    restrict M.adamsTests M.adamsTestsIso ≫ (model J).hom =
      (markedSourceComparison M).hom ≫
        (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.map (Fibre.resolution J).hom := by
  change markedRestriction M ≫ (model J).hom = _
  erw [model_hom, ← markedSourceComparison_restriction M, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

/-- Paper: Complete II.3.8.2.1, p. 208. Evaluation on the twisted tests
gives the named presentation, for every resolution of the fibre diagram. -/
theorem twisted_model (K : InjectiveResolution M.fibreModules) :
    (r) ≫ (model K).hom = (markedPresentation M K).hom := by
  let J := InjectiveResolution.of (V)
  let w := (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.mapIso (Fibre.resolution J)
  exact transpose_cancel (extAdj π₀) (markedRestriction M) (model J).hom
    (markedSourceComparison M).hom w (Fibre.sectionsIso M K).hom (α) (r) (model K).hom
    (transport q (Fibre.markedClass M)) (largeProjection q (Fibre.markedClass M) J K)
    (adams_model M J) (restriction_reduction M)
    (model_projection q (Fibre.markedClass M) J K) (Fibre.resolvedSectionsIso_transpose M J K)
end

section
variable {A : Type} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)

theorem adams_sections (J : InjectiveResolution (M.algebras ⋙ forgetMod (CompletedBase G p))) :
    evaluationSections M.adamsTests M.adamsTestsIso J =
      (markedSourceComparison M).hom ≫
        (ModuleCat.uliftFunctor.{1,0} (CompletedBase G p)).mapDerivedCategory.map
          (Fibre.resolution J).hom :=
  (evaluationSections_eq M.adamsTests M.adamsTestsIso J).trans (adams_model M J)

theorem twisted_sections (K : InjectiveResolution M.fibreModules) :
    evaluationSections M.twistedTests M.twistedTestsIso K = (markedPresentation M K).hom :=
  (evaluationSections_eq M.twistedTests M.twistedTestsIso K).trans (twisted_model M K)

end
end Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps
