module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_RelativeMark
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ChangeMate

/-!
# The prescribed semilinear arrow on alternating cochains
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
local notation "ev" T:max => ChainAlgebra.evaluation T
local notation "UC" t:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars t) (ComplexShape.up ℤ)
variable (φ : R →+* S) (A : J ⥤ Δ ⥤ CommAlgCat.{0} R)


attribute [local instance] FintypeCat.fintype

variable {B : J ⥤ Δ ⥤ CommAlgCat.{0} S}
local notation "pt₁" => FintypeCat.of (Fin 1)

/-- On cosimplicial algebras the transpose of the fixed algebra arrow
is precisely the alternating cochain map. -/
theorem relative_mate (h : StepsFormula S) (u : A ⟶ B ⋙ ResN φ)
    (t : SemilinearChains φ (A ⋙ Rel R) (B ⋙ Rel S)) (j : J)
    (hc : Q.map (t.app j pt₁ ≫ (UC φ).map ((toAlternating S).app (B.obj j))) =
      Q.map ((toAlternating R).app (A.obj j) ≫ alternating φ (moduleMap φ (u.app j)))) :
    (derived φ).adjunction.homEquiv _ _
      ((relativeMark φ A).hom.app j ≫ (CechLimit.Rows.readOver t.algebra).app j ≫
        (realizationMark (B ⋙ Rel S)).hom.app j ≫
          Q.map ((toAlternating S).app (B.obj j))) =
      Q.map (alternating φ (moduleMap φ (u.app j))) ≫
        (Res φ).mapDerivedCategoryFactors.inv.app _ := by
  erw [Q.map_comp, Q.map_comp] at hc
  exact change_mate (derived φ).adjunction ((alternatingIso R).app (A.obj j))
    ((directMark φ (A ⋙ Rel R)).hom.app j)
    ((CechLimit.Rows.readOver t.algebra).app j)
    ((realizationMark (B ⋙ Rel S)).hom.app j)
    (Q.map ((toAlternating S).app (B.obj j)))
    (Q.map (t.app j pt₁)) (Q.map (alternating φ (moduleMap φ (u.app j))))
    (Q.map ((UC φ).map ((toAlternating S).app (B.obj j))))
    ((Res φ).mapDerivedCategoryFactors.inv.app _)
    ((Res φ).mapDerivedCategoryFactors.inv.app _)
    (t.direct_mate h j)
    ((Res φ).mapDerivedCategoryFactors.inv.naturality ((toAlternating S).app (B.obj j))) hc

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
