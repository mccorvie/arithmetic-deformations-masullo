module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCobarRestriction_Opens

/-!
# The coefficient edge on a chart

Paper: Complete Theorem II.3.8.2.1, p. 208. Compute the inverse of the
Čech cochain identification used in the chart family. In coefficient
degree zero the curried edge is this inverse followed by augmentation.
Evaluation on rooted strings commutes with this augmentation.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRestriction

open CategoryTheory AlgebraicGeometry Opposite HomologicalComplex AlgebraicTopology
open Masullo.Foundations.PrismaticSite Masullo.Roos
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open Prismatic SiteSquare CrystallineTower NerveRoos ChaoticNerve
open scoped Simplicial

universe u
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)

section
private theorem map_square_degree {V W : Type*} [Category* V] [Category* W]
    [Preadditive V] [Preadditive W] (H : V ⥤ W) [H.PreservesZeroMorphisms]
    {S T U Z : CochainComplex V ℕ} {X : CochainComplex W ℕ}
    {a : S ⟶ T} {b : T ⟶ Z} {d : S ⟶ U} {e : U ⟶ Z}
    (h : a ≫ b = d ≫ e) (x : X ⟶ (mc H).obj S) (n : ℕ)
    {y : X.X n ⟶ H.obj (T.X n)} (hy : y = (x ≫ (mc H).map a).f n) :
    y ≫ ((mc H).map b).f n = ((x ≫ (mc H).map d) ≫ (mc H).map e).f n := by
  rw [hy, ← comp_f, Category.assoc, ← CategoryTheory.Functor.map_comp, h,
    CategoryTheory.Functor.map_comp, Category.assoc]
end

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G)
  (i : (AsSmall.{u+1} (DiagonalChart f))ᵒᵖᵒᵖ)

local notation "B" => CompletedBase G p
local notation "𝐏" => completedBP p N
local notation "Y₀" => adamsOver p N f
local notation "C" => Functor.obj (charts f) i
local notation "g" => IsAffineOpen.fromSpec (DiagonalChart.affine C) ≫ f
local notation "post" => Functor.op (siteMap
  (adamsMap (IsAffineOpen.fromSpec (DiagonalChart.affine C)) p N f))
local notation "K" => tests p N i
local notation "M" => deltaPre 𝐏 Y₀
local notation "T" => deltaRings 𝐏 Y₀ ⋙ forgetMod B
local notation "b" => openTests f p N
local notation "c" => openCoefficients f p N
local notation "χ" => @HodgeTateChart.chartCochains A _ G N p _
  (Finite.sections C) _ _ (Finite.chart N C) (g) (base_map C) (cover p N C)

/-- The inverse ring identification at the posted test is the inverse
of the coefficient isomorphism of the affine nerve. -/
theorem openTestsIso_inv (a : SimplexCategory) :
    (openTestsIso f p N).inv.app (C, a) = (coefficients p N i).inv.app a := by
  have h : (openTestsIso f p N).app (C, a) = (coefficients p N i).app a :=
    Iso.ext (openTestsIso_app f p N (C, a))
  exact congrArg Iso.inv h

/-- On the actual Čech cochains the inverse acts by the lifted inverse
coefficient map, including the change of scalars on the large site. -/
theorem chartCochains_inverse (n : ℕ) :
    (χ).inv.f n = (coefficientsIso (T) (b) (c)).hom.app (C, ⦋n⦌) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => congrArg ULift.up ?_)
  exact ConcreteCategory.congr_hom (openTestsIso_inv f p N i ⦋n⦌).symm x.down

local notation "a₀" => Functor.whiskerLeft (post) (cbAug (M))
local notation "aK" => Functor.whiskerLeft (K) (a₀)
local notation "r" => unroot (Functor.obj (K) ⦋0⦌)
local notation "hK" => tests_nerve p N i
local notation "lowC" => mc (low B)
local notation "alt" => alternatingCofaceMapComplex _

/-- Every degree of the curried augmentation has the prescribed chart
cochain formula, before evaluating on rooted strings. -/
theorem curried_augmentation (n : ℕ) :
    ((Functor.curry.map ((openAugmentation f p N).f 0)).app C).app ⦋n⦌ =
      ((χ).inv ≫ (lowC).map ((alt).map (aK))).f n := by
  have h := NatTrans.congr_app (augmentation_zero (T) (b) (c)) (C, ⦋n⦌)
  refine h.trans ?_
  erw [comp_f, chartCochains_inverse]
  rfl

/-- The rooted augmentation of the local coefficients is the map on
Roos complexes induced by the global cobar augmentation. -/
@[expose] def rootedAugmentation :=
  (lowC).map (complexFunctor.map (Functor.whiskerLeft (r) (a₀)))

/-- The coefficient edge followed by nerve evaluation agrees in every
simplex degree with the chart cochain inverse, evaluation on the roots
and then the rooted augmentation. -/
theorem curried_augmentation_roots (n : ℕ) :
    ((Functor.curry.map ((openAugmentation f p N).f 0)).app C).app ⦋n⦌ ≫
        ((lowC).map (nerveRoos (hK) ((post) ⋙ cbObj (M) 0))).f n =
      (((χ).inv ≫ byRoots (hK)) ≫ rootedAugmentation f p N i).f n := by
  exact map_square_degree (low B) (nerveRoos_natural (hK) (a₀)) (χ).inv n
    (curried_augmentation f p N i n)

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRestriction
