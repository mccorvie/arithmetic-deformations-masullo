module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodAlternatingMate
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_SiteComparison
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Cochains

/-!
# Taylor restriction with a formula on elements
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
local notation "AH" => affineCochains Habiro
local notation "AT" => affineCochains Sh
local notation "W" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras taylor)
local notation "F" => ModuleCat.restrictScalars taylor
local notation "RC" => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
variable (Y : SN)

/-- The canonical identity on the individual terms of the two complexes. -/
@[expose] def restricted_identity :
    (alternatingCofaceMapComplex (ModuleCat Habiro)).obj (Y ⋙ Taylor.restricted) ≅
      (RC).obj ((AT).obj Y) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact coface (F) (Y ⋙ algebraModules Sh) i)

/-- Coefficientwise restriction over the Taylor base on the raw
alternating complex, with identity on each underlying element. -/
@[expose] def read_coefficients :
    ((AH).obj ((W).obj Y)) ⟶ (RC).obj ((AT).obj Y) :=
  (taylorCoefficients Y).inv ≫ (restricted_identity Y).hom

theorem read_coefficients_apply (n : ℕ) (x : Y.obj ⦋n⦌) :
    (read_coefficients Y).f n x = x := by
  have h := congrArg (fun z => ((taylorCoefficients Y).inv.f n) z)
    (taylorCoefficients_apply Y n x)
  exact h.symm.trans (ConcreteCategory.congr_hom
    (congrArg (fun z => HomologicalComplex.Hom.f z n) (taylorCoefficients Y).hom_inv_id) x)

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
