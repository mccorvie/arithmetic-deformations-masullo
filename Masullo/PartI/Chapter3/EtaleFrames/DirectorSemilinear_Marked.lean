module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_WeightedSquare
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Mate
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_AlgebraUnits

/-!
# Reading change of scalars on a cosimplicial algebra by transposition
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory SSet SSet.HomotopyCategory
open Masullo.ADII.Higher Masullo.ADII.Scholze RelativeTotal RelativeAlgebra
open Masullo.ADIV.PrimeComparison OperatorSingleton
open Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Δ" => SimplexCategory
local notation "Alt" T:max => (affineCochains T ⋙
  ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat T : Type 1) ⋙ Q)
local notation "ResN" t:max => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras t)
local notation "Rel" T:max => RelativeAlgebra.functor T
local notation "Res" t:max => ModuleCat.restrictScalars t

variable {R S : CommRingCat.{0}} {J : Type 1} [SmallCategory J]
variable (φ : R →+* S) (A : J ⥤ Δ ⥤ CommAlgCat.{0} R)

/-- A single source comparison works simultaneously for all
targets and semilinear coefficient maps. -/
@[expose] def MarkedRelative : Prop :=
  ∃ m : A ⋙ Alt R ⋙ (derived φ).functor ≅
      read (paramAlgebra (A ⋙ Rel R) ≫ extend φ) ⋙ AlgebraRoof.forget S,
    ∀ (B : J ⥤ Δ ⥤ CommAlgCat.{0} S) (u : A ⟶ B ⋙ ResN φ),
      ∃ e : Edge pt(paramAlgebra (A ⋙ Rel R) ≫ extend φ) pt(paramAlgebra (B ⋙ Rel S)),
        ∀ j, (derived φ).adjunction.homEquiv _ _
          (m.hom.app j ≫ (CechLimit.Rows.readOver e).app j ≫
            (realizationMark (B ⋙ Rel S)).hom.app j ≫
            Q.map ((toAlternating S).app (B.obj j))) =
          Q.map (alternating φ (moduleMap φ (u.app j))) ≫
            (Res φ).mapDerivedCategoryFactors.inv.app _

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
