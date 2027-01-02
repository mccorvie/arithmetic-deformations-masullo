module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCobarRoots_Tests
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Transpose
import Mathlib.Algebra.Homology.Functor

/-!
# Two natural transformations into a complex of chart diagrams

Paper: Complete Theorem II.3.8.2.1, p. 208. Apply global restriction and
nerve evaluation to an arbitrary ambient coefficient before forming any
derived limit. Both transformations can then be applied to the cobar
resolution in the coefficient direction.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots

open CategoryTheory CategoryTheory.Limits Opposite Simplicial NerveRoos
open Masullo.Foundations.PrismaticSite Masullo.Roos SiteSquare AlgebraicTopology
open TauCeti

universe u

section

variable {J : Type (u + 1)} [SmallCategory J] (B : Type u) [CommRing B]

/-- Transpose a diagram of complexes, including its morphisms. -/
@[expose] def transpose :
    (J ⥤ CochainComplex (ModuleCat.{u + 1} B) ℕ) ⥤
      CochainComplex (J ⥤ ModuleCat.{u + 1} B) ℕ where
  obj := transposeLarge B
  map a :=
    { f := fun n => Functor.whiskerRight a (HomologicalComplex.eval _ _ n)
      comm' := fun n m _ => NatTrans.ext (funext fun i => (a.app i).comm n m) }
  map_id _ := by apply HomologicalComplex.hom_ext; intro n; rfl
  map_comp _ _ := by apply HomologicalComplex.hom_ext; intro n; rfl

end

namespace Placement

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
  {J : Type (u + 1)} [SmallCategory J]
  {V : J ⥤ (PadicFormalTarget P)ᵒᵖ}
  {D : J ⥤ CosimplicialObject (CommAlgCat.{u} P.obj.carrier)}
  {F : FrameFamily V D} {X : PadicFormalTarget P}
  {c : (Functor.const J).obj (op X) ⟶ V}
  (T : Placement F c) {i j : J}
local notation "p₀" i:arg => Functor.op (siteMap (Placement.incl T i))
local notation "Φ" a:arg => Functor.op (siteMap (FrameFamily.u F a))
local notation "χ" a:arg => FrameFamily.change F a
local notation "E" => (Site P X)ᵒᵖ
local notation "R" => P.obj.carrier

section
variable (M : (Site P X)ᵒᵖ ⥤ (ModuleCat.{u + 1} (ULift.{u + 1} P.obj.carrier)))

/-- Comparison at a chart change for the ambient coefficient. -/
@[expose] def coefficientChange (a : i ⟶ j) : (Φ a) ⋙ (p₀ i) ⋙ M ⟶ (p₀ j) ⋙ M :=
  Functor.whiskerRight (eqToHom (T.post_eq a)) M

theorem coefficientChange_app (a : i ⟶ j) (Y : (Site P (F.Y j))ᵒᵖ) :
    (T.coefficientChange M a).app Y = M.map (T.transport a Y) :=
  congrArg M.map (eqToHom_app (T.post_eq a) Y)

/-- The pullback on rooted strings has exactly the comparison of
coefficients used by the change of nerve. -/
theorem pull_change (a : i ⟶ j) :
    pull M (reindex F a) (T.forget_eq a) =
      roosPullComplex (reindex F a)
        (rootCoefficients (Φ a) (T.coefficientChange M a) ((χ a).app ⦋0⦌)) := by
  refine congrArg (roosPullComplex (G := T.forget i ⋙ M) (G' := T.forget j ⋙ M)
    (reindex F a)) (NatTrans.ext (funext fun Y => ?_))
  change M.map ((eqToHom (T.forget_eq a)).app Y) = (T.coefficientChange M a).app Y.obj
  rw [eqToHom_app, T.coefficientChange_app]
  rfl

theorem substitute_change (a : i ⟶ j) :
    Functor.whiskerRight (T.substitute a) M = nerveChange (Φ a) (χ a) (T.coefficientChange M a) := by
  refine NatTrans.ext (funext fun t => ?_)
  exact M.map_comp ((p₀ i).map ((χ a).app t)) ((eqToHom (T.post_eq a)).app ((F.K j).obj t))

end

/-- Rooted complexes over the lifted ring on all charts, functorial in the ambient module. -/
@[expose] def rows : (E ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) ⥤
    J ⥤ CochainComplex (ModuleCat.{u + 1} (ULift.{u + 1} R)) ℕ where
  obj M :=
    { obj i := complexFunctor.obj (T.forget i ⋙ M)
      map a := pull M (reindex F a) (T.forget_eq a)
      map_id i := pull_id _ _ _ (reindex_id (F := F) i)
      map_comp a b := pull_comp _ _ _ _ _ _ _ (reindex_comp (F := F) a b) }
  map a :=
    { app i := complexFunctor.map (Functor.whiskerLeft (T.forget i) a)
      naturality _ _ b := pull_natural _ (T.forget_eq b) a }
  map_id _ := NatTrans.ext (funext fun _ => by apply HomologicalComplex.hom_ext; intro n; rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => by apply HomologicalComplex.hom_ext; intro n; rfl)

/-- The alternating complexes of the restrictions to the posted tests. -/
@[expose] def simplices : (E ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) ⥤
    J ⥤ CochainComplex (ModuleCat.{u + 1} (ULift.{u + 1} R)) ℕ :=
  Functor.whiskeringRight SimplexCategory E (ModuleCat.{u + 1} (ULift.{u + 1} R)) ⋙
    (Functor.whiskeringLeft _ _ _).obj T.posted ⋙
    (Functor.whiskeringRight _ _ _).obj (alternatingCofaceMapComplex _)

/-- Global cochains restrict to the rooted strings on every chart. -/
@[expose] def restrictionRows : complexFunctor ⋙ Functor.const J ⟶ T.rows where
  app M :=
    { app i := restrict M (T.forget i)
      naturality _ _ a := (Category.id_comp _).trans (restrict_pull M _ (T.forget_eq a)).symm }
  naturality _ _ f := NatTrans.ext (funext fun i => restrict_natural (T.forget i) f)

/-- Evaluation by gluing the roots of a string, with simultaneous naturality
in the ambient module and in the chart. -/
@[expose] def nerveRows : T.simplices ⟶ T.rows where
  app M :=
    { app i := nerveRoos (F.nerve i) ((p₀ i) ⋙ M)
      naturality i j a := by
        change (alternatingCofaceMapComplex _).map (Functor.whiskerRight (T.substitute a) M) ≫ _ =
          _ ≫ pull M (reindex F a) (T.forget_eq a)
        rw [T.substitute_change, T.pull_change]
        exact (nerveRoos_change (Φ a) (χ a) (T.coefficientChange M a) (F.nerve i) (F.nerve j)).symm }
  naturality _ _ f := NatTrans.ext (funext fun i =>
    nerveRoos_natural (F.nerve i) (Functor.whiskerLeft (p₀ i) f))

/-- Lower scalar rings without changing the universe of the carriers. -/
@[expose] def assemble (B : Type u) [CommRing B] (I : Type (u + 1)) [SmallCategory I] :
    (I ⥤ CochainComplex (ModuleCat.{u + 1} (ULift.{u + 1} B)) ℕ) ⥤
    CochainComplex (I ⥤ ModuleCat.{u + 1} B) ℕ :=
  (Functor.whiskeringRight _ _ _).obj ((low B).mapHomologicalComplex (.up ℕ)) ⋙ transpose B

/-- The functor of rooted Roos complexes in the category of chart diagrams. -/
@[expose] def rooted : (E ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) ⥤
    CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℕ :=
  T.rows ⋙ assemble R J

/-- The functor of alternating complexes of restricted coefficients. -/
@[expose] def alternating : (E ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) ⥤
    CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℕ :=
  T.simplices ⋙ assemble R J

/-- Natural restriction from the constant global complex. -/
@[expose] def restriction :
    (complexFunctor ⋙ Functor.const J) ⋙ assemble R J ⟶ T.rooted :=
  Functor.whiskerRight T.restrictionRows (assemble R J)

/-- The natural map from the alternating complex to rooted Roos cochains. -/
@[expose] def nerve : T.alternating ⟶ T.rooted :=
  Functor.whiskerRight T.nerveRows (assemble R J)

theorem nerve_quasiIso (M : E ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) : QuasiIso (T.nerve.app M) := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun i => ?_
  exact HomologicalComplex.quasiIso_map_of_preservesHomology
    (nerveRoos (F.nerve i) ((p₀ i) ⋙ M)) (low R)
    (hφ := nerveRoos_quasiIso _ (F.nerve i))

end Placement

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
