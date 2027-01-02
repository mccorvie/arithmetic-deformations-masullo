module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedSourceComparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineQuotientTests

/-!
# Evaluation of the fixed cover on the marked Adams tests

Paper: Complete Theorem II.3.8.2.1, p. 208. Push the affine nerves to the
whole scheme and retain both chart and simplex substitutions.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory AlgebraicGeometry Opposite
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimewiseComparisonUncompleted
open Prismatic HodgeTateChart CrystallineTower.Marked

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)

local notation "𝐏" => completedBP p N
local notation "Y₀" => adamsOver p N f
local notation "L" => DiagonalChart f × SimplexCategory
local notation "M₀" => sourceReference p N f
local notation "Z" => Functor.uncurry.obj (resolution M₀)
local notation "aff" C:arg => @affineDiagram A _ G N p _
  (CrystallineTower.Finite.sections C) _ _ (CrystallineTower.Finite.chart N C)
  (IsAffineOpen.fromSpec (DiagonalChart.affine C) ≫ f) (base_map C) (cover p N C)
local notation "push" C:arg => @pushTests A _ G X
  (Spec (CommRingCat.of (CrystallineTower.Finite.sections C))) f
  (IsAffineOpen.fromSpec (DiagonalChart.affine C) ≫ f) N p _
  (IsAffineOpen.fromSpec (DiagonalChart.affine C)) rfl

section
open CrystallineTower

/-- Change of chart for the fixed family of tests. -/
@[expose] def coverArrow {C D : DiagonalChart f} (g : C ⟶ D) (a : SimplexCategory) :
    ((aff C) ⋙ (push C)).obj a ⟶ ((aff D) ⋙ (push D)).obj a :=
  let d := (@affineMap A _ G N p _
    (Finite.sections C) _ _ (Finite.chart N C) (Finite.sections D) _ _ (Finite.chart N D)
    (C.affine.fromSpec ≫ f) (D.affine.fromSpec ≫ f) (base_map C) (base_map D)
    (Finite.restriction g) (specMap_over g)
    (cover p N C) (cover p N D) ((resolution M₀).map g) (changeCover_restricts M₀ g)).app a
  { ring := d.ring
    delta := d.delta
    point := fun n => by
      refine Eq.trans (congrArg (((aff D).obj a).point n ≫ ·) (specMap_inclusion g).symm) ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ C.affine.fromSpec) (d.point n)).trans (Category.assoc _ _ _)) }

variable (f p N) in
/-- The diagram of fixed tests on the chosen cover. -/
@[expose] def coverFixed : L ⥤ FixedSpaceTest f N p where
  obj i := ((aff i.1) ⋙ (push i.1)).obj i.2
  map {i j} g := coverArrow g.1 i.2 ≫ ((aff j.1) ⋙ (push j.1)).map g.2
  map_id i := FixedSpaceTest.Hom.ext ((Z).map_id i)
  map_comp g h := FixedSpaceTest.Hom.ext ((Z).map_comp g h)

/-- Evaluation on a single pair. -/
@[expose] def evalArrow (C : DiagonalChart f) (a : SimplexCategory) :
    (coverFixed f p N).obj (C,a) ⟶ M.fixedTests.obj (C,a) :=
  let R := Finite.sections C
  let d := (@affineMap A _ G N p _
    (Finite.sections C) _ _ (Finite.chart N C) (Finite.sections C) _ _ (Finite.chart N C)
    (C.affine.fromSpec ≫ f) (C.affine.fromSpec ≫ f) (base_map C) (base_map C)
    (AlgHom.id _ _) spec_id (cover p N C) (M.diagram C) (evaluate M C)
    (isRestriction_of_evaluation (evaluate_spec M C))).app a
  { ring := d.ring
    delta := d.delta
    point := fun n => by
      have h := d.point n
      have e : Spec.map (CommRingCat.ofHom (AlgHom.id (A ⧸ G.I) R).toRingHom) = 𝟙 _ :=
        Spec.map_id _
      let y := ((@affineDiagram A _ G N p _ (Finite.sections C) _ _ (Finite.chart N C)
        (C.affine.fromSpec ≫ f) (base_map C) (M.diagram C)).obj a).point n
      have hy := (Category.comp_id y).symm.trans (congrArg (y ≫ ·) e.symm)
      exact (congrArg (· ≫ C.affine.fromSpec) (hy.trans h)).trans (Category.assoc _ _ _) }

/-- Evaluation before transport to the prismatic site. -/
@[expose] def evalFixed : coverFixed f p N ⟶ M.fixedTests where
  app i := evalArrow M i.1 i.2
  naturality _ _ g := FixedSpaceTest.Hom.ext ((Functor.uncurry.map (sourceEvaluation M)).naturality g)

end

variable (f p N) in
/-- The Čech–Alexander nerves with each point followed by its open inclusion. -/
@[expose] def unmarkedTests : L ⥤ (Site 𝐏 Y₀)ᵒᵖ :=
  coverFixed f p N ⋙ (chosenTestIdentification f N p).equivalence.inverse

variable (f p N) in
/-- The identification with the fixed diagram on pairs. -/
@[expose] def unmarkedTestsIso :
    unmarkedTests f p N ⋙ deltaRings 𝐏 Y₀ ≅ Z :=
  Functor.isoWhiskerLeft (coverFixed f p N)
    (Iso.inverseCompIso (chosenTestIdentification f N p).ringIso)

/-- The evaluation natural transformation on the entire category of pairs. -/
@[expose] def evaluationTests : unmarkedTests f p N ⟶ M.adamsTests :=
  Functor.whiskerRight (evalFixed M) (chosenTestIdentification f N p).equivalence.inverse

/-- Evaluation of tests induces the prescribed map of algebras. -/
theorem evaluationTests_rings :
    Functor.whiskerRight (evaluationTests M) (deltaRings 𝐏 Y₀) ≫ M.adamsTestsIso.hom =
      (unmarkedTestsIso f p N).hom ≫ Functor.uncurry.map (sourceEvaluation M) :=
  NatTrans.ext (funext fun i =>
    (Iso.inverseCompIso (chosenTestIdentification f N p).ringIso).hom.naturality
      ((evalFixed M).app i))

end Masullo.ADIV.PrimeComparison.MarkedDescent
