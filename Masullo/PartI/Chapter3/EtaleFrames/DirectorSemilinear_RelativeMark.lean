module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_DirectMate
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Marked

/-!
# Marking relative algebras by alternating cochains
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


/-- The specified alternating comparison is invertible after passage
to the derived category, naturally in the cosimplicial algebra. -/
@[expose] def alternatingIso (R : CommRingCat.{0}) :
    (Rel R) ⋙ ev R ⋙ Q ≅ Alt R :=
  let a := Functor.whiskerRight (toAlternating R) Q
  have _ha (x : Δ ⥤ CommAlgCat.{0} R) : IsIso (a.app x) := by
    have := quasiIso_toAlternating_app R x
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr this
  have ha := NatIso.isIso_of_isIso_app a
  @asIso _ _ _ _ a ha

theorem alternatingIso_hom (R : CommRingCat.{0}) (x : Δ ⥤ CommAlgCat.{0} R) :
    (alternatingIso R).hom.app x = Q.map ((toAlternating R).app x) := by rfl

/-- A natural mark chosen only from the source diagram. -/
@[expose] def relativeMark :
    A ⋙ Alt R ⋙ (derived φ).functor ≅
      read (paramAlgebra (A ⋙ Rel R) ≫ extend φ) ⋙ AlgebraRoof.forget S :=
  Functor.isoWhiskerLeft A (Functor.isoWhiskerRight (alternatingIso R).symm (derived φ).functor) ≪≫
    directMark φ (A ⋙ Rel R)

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
