module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodTaylorDerived

/-!
# The derived Taylor map after coefficient restriction
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period

open CategoryTheory HomologicalComplex AlgebraicTopology
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze.RelativeTotal
open Masullo.Complete.EInfinity.AbsoluteTaylor
open Masullo.ADIV.PrimeComparison Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
open DerivedCategory (Q)
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "SN" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "HN" => SimplexCategory ⥤ (CommAlgCat Habiro : Type 1)
local notation "AH" => affineCochains Habiro
local notation "AT" => affineCochains Sh
local notation "W" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras taylor)
local notation "F" => ModuleCat.restrictScalars taylor
local notation "RC" => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation "ι" => ComplexShape.embeddingUpNat
local notation "QH" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1) ⋙ Q
local notation "A₀" => (AT) ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1)
variable {X : HN} {Y : SN} (u : X ⟶ (W).obj Y)

/-- The concrete map of alternating cochains from the semilinear
map over Taylor expansion. -/
@[expose] def read_taylor : (AH).obj X ⟶ (RC).obj ((AT).obj Y) :=
  (AH).map u ≫ read_coefficients Y

theorem read_taylor_apply (n : ℕ) (x : X.obj ⦋n⦌) :
    (read_taylor u).f n x = (u.app ⦋n⦌).hom x :=
  read_coefficients_apply Y n _

theorem read_taylor_derived :
    (QH).map ((AH).map u) ≫ (restrictedDerivedIso Y).inv =
      Q.map (restrict_chain taylor (read_taylor u)) ≫
        (F).mapDerivedCategoryFactors.inv.app ((A₀).obj Y) := by
  rw [restrictedDerivedIso_inv]
  have e := read_derived Y
  change Q.map (extendMap (read_coefficients Y) ι) =
    Q.map (extendMap (restrictAlternating.inv.app Y) ι) at e
  unfold restrict_chain read_taylor
  rw [extendMap_comp, Q.map_comp, Q.map_comp, e]
  erw [Category.assoc, Category.assoc]
  rfl

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
