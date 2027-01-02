module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodLinearExpansion

/-!
# Taylor mate on the marked coefficients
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
local notation "T₀" => (AH) ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1)
variable {X : HN} {Y : SN} (u : X ⟶ (W).obj Y)
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ChangeOfRings
variable {S : Type} [CommRing S] (g : Sh →+* S)
local notation "AY" => affineCochains S
local notation "K" => tensorNerve g
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1) ⋙ Q
local notation "Z" => (Functor.obj (AY) (Functor.obj (K) Y))
local notation "D" => DerivedCategory (ModuleCat Habiro : Type 1)
local notation "U" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars (RingHom.comp g taylor)) (ComplexShape.up ℤ)
local notation "atNat" T:max n:max => HomologicalComplex.extendXIso T ι (ComplexShape.embeddingUpNat_f n)

/-- For Taylor expansion followed by extension of coefficients, a
semilinear map with the stated values on generators has precisely the
transpose computed using the fixed comparison and the normalized inclusion. -/
theorem taylor_mate {M : D} (d : Q.obj ((T₀).obj X) ⟶ M)
    (v : (totalDerivedExtensionScalars.{0,0,0} taylor).functor.obj M ⟶ (Qh).obj (Affine.normalize Y))
    (a : ((AH).obj X).extend ι ⟶ (U).obj ((Z).extend ι))
    (hv : d ≫ (totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.homEquiv _ _ v ≫
      (F).mapDerivedCategory.map ((Qh).map (Descent.normalizationInclusion.app Y)) ≫
      (restrictedDerivedIso Y).hom = (QH).map ((AH).map u))
    (ha : ∀ (n : ℕ) (x : (((AH).obj X).extend ι).X n),
      (atNat (Z) n).hom (a.f n x) = (1 : S) ⊗ₜ[Sh,g]
        (show Y.obj ⦋n⦌ from (u.app ⦋n⦌).hom ((atNat ((AH).obj X) n).hom x))) :
    (totalDerivedExtensionScalars.{0,0,0} (g.comp taylor)).adjunction.homEquiv _ _
      ((totalDerivedExtensionScalars.{0,0,0} (g.comp taylor)).functor.map d ≫
        (totalDerivedExtensionScalarsComp.{0,0} taylor g).inv.app M ≫
          (totalDerivedExtensionScalars.{0,0,0} g).functor.map v ≫
            (totalDerivedExtensionScalars.{0,0,0} g).comparison.app ((Affine.normalize Y).extend ι) ≫
              Q.map (tensor_chain g ((tensorInclusion g).app Y))) =
      Q.map a ≫ (ModuleCat.restrictScalars (g.comp taylor)).mapDerivedCategoryFactors.inv.app _ := by
  refine alternating_mate taylor g d v (Descent.normalizationInclusion.app Y)
    (read_taylor u) ((tensorCochains g).hom.app Y) a (read_linear u d v hv) ?_
  intro n x
  exact (ha n x).trans (tensor_on_taylor u g n _).symm

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
