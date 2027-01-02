module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedStringTotals
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedTransposeAdjunction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedTransport
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedEvaluation

/-!
# Comparing the reduction and the twisted test model
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps

open CategoryTheory Limits AlgebraicGeometry Opposite DerivedCategory TauCeti
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimewiseComparisonUncompleted
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open Prismatic CrystallineFlatAlgebra CrystallineTower CrystallineTower.Marked CanonicalComparison
attribute [local instance] HasDerivedCategory.standard instCocontinuous_of_bs_3_12

universe u

section
variable {C D : Type*} [Category* C] [Category* D] (R : D ⥤ C)

private theorem reduce {X Y Z : C} {B T W : D}
    (x : X ⟶ Y) (t : Y ⟶ R.obj T) (y : B ⟶ T) (q : X ⟶ R.obj B)
    (j : Y ≅ Z) (k : T ≅ W) (r : Z ⟶ R.obj W)
    (h : j.hom ≫ r = t ≫ R.map k.hom)
    (e : (x ≫ j.hom) ≫ r = q ≫ R.map (y ≫ k.hom)) :
    x ≫ t = q ≫ R.map y := by
  apply (cancel_mono (R.map k.hom)).mp
  rw [Category.assoc, ← h, ← Category.assoc, e, R.map_comp, Category.assoc]

end

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "S" => B ⧸ Ideal.map (toCompletedBase G p) G.I
local notation "q" => Ideal.Quotient.mk (Ideal.map (toCompletedBase G p) G.I)
local notation "𝐏" => completedBP p N
local notation "𝐐" => crystallineBP p N
local notation "π₀" => crystallineProjection p N
local notation "Y" => adamsOver p N f
local notation "Z" => MarkedFamily.twistedTarget f p N
local notation "r" => restrict M.twistedTests M.twistedTestsIso
local notation "α" => globalProjectionComparison p N f (Iso.refl (RGammaDelta 𝐏 Y))
local notation "D" => replacement (indexDown (DiagonalChart f × SimplexCategory) ⋙ M.fibre)
local notation "t" => transport q (Fibre.markedClass M)
local notation "U" => ModuleCat.restrictScalars q

private theorem transposed :
    (toDelta 𝐏 Y).hom ≫ (extAdj π₀).homEquiv _ _ (α).hom =
      (extAdj π₀).homEquiv _ _ ((ext π₀).map (toDelta 𝐏 Y).hom ≫
        rawBC π₀ Y ≫ deltaPullback 𝐐 (adamsTwistIso p N f).inv) := by
  erw [Adjunction.homEquiv_naturality_left, globalProjectionComparison_hom p N f, Iso.refl_inv,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

private theorem enlarged_reduction :
    (enlargedTotal M.algebras).hom ≫ (total B).map M.reduceStrings ≫ (restrictTotal q D).hom =
      (t) ≫ (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.map (enlargedTotal M.fibre).hom :=
  enlarged_transport M.algebras M.fibre q (Fibre.markedClass M) M.reduceStrings
    (fun _ x s => M.reduceStrings_apply _ x s)

/-- Paper: Complete II.3.8.2.1, p. 208. Restriction to the marked Adams tests
followed by reduction is the adjoint of base change followed by restriction
to the twisted tests. -/
theorem restriction_reduction :
    markedRestriction M ≫ (t) = (extAdj π₀).homEquiv _ _ (α).hom ≫
      (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.map (r) := by
  refine reduce (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory
    (restrict M.adamsTests M.adamsTestsIso) (t) (r) _
    (enlargedTotal M.algebras) (enlargedTotal M.fibre) _ (enlarged_reduction M) ?_
  apply (cancel_epi (toDelta 𝐏 Y).hom).mp
  erw [restrict_enlarged, restrict_enlarged, ← Category.assoc (toDelta 𝐏 Y).hom
    ((extAdj π₀).homEquiv _ _ (α).hom), transposed, Category.assoc (evaluateDelta M.adamsTests)]
  exact M.evaluationSquare_delta

end Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps
