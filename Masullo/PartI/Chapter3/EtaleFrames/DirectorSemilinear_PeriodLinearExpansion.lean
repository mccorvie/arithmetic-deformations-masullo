module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodTaylorChain

/-!
# Linear expansion on the marked coefficients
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
local notation "ι" => ComplexShape.embeddingUpNat
local notation "QH" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1) ⋙ Q
local notation "A₀" => (AT) ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1)
local notation "T₀" => (AH) ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1)
variable {X : HN} {Y : SN} (u : X ⟶ (W).obj Y)
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ChangeOfRings
variable {S : Type} [CommRing S] (g : Sh →+* S)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1) ⋙ Q
local notation "D" => DerivedCategory (ModuleCat Habiro : Type 1)

/-- The second change of coefficients is the indicated tensor unit
on the expansion of every original element. -/
theorem tensor_on_taylor (n : ℕ) (x : X.obj ⦋n⦌) :
    (((tensorCochains g).hom.app Y).f n) ((1 : S) ⊗ₜ[Sh,g] (read_taylor u).f n x) =
      (1 : S) ⊗ₜ[Sh,g] (show Y.obj ⦋n⦌ from (u.app ⦋n⦌).hom x) :=
  congrArg (fun z : Y.obj ⦋n⦌ => (1 : S) ⊗ₜ[Sh,g] z) (read_taylor_apply u n x)

theorem read_linear {M : D} (d : Q.obj ((T₀).obj X) ⟶ M)
    (v : (totalDerivedExtensionScalars.{0,0,0} taylor).functor.obj M ⟶ (Qh).obj (Affine.normalize Y))
    (hv : d ≫ (totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.homEquiv _ _ v ≫
      (F).mapDerivedCategory.map ((Qh).map (Descent.normalizationInclusion.app Y)) ≫
      (restrictedDerivedIso Y).hom = (QH).map ((AH).map u)) :
    d ≫ (totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.homEquiv _ _ v ≫
      (F).mapDerivedCategory.map ((Qh).map (Descent.normalizationInclusion.app Y)) =
    Q.map (restrict_chain taylor (read_taylor u)) ≫
      (F).mapDerivedCategoryFactors.inv.app ((A₀).obj Y) := by
  rw [← read_taylor_derived]
  apply (Iso.eq_comp_inv (restrictedDerivedIso Y)).mpr
  erw [Category.assoc d, Category.assoc _ _ (restrictedDerivedIso Y).hom]
  exact hv

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
