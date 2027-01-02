module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_TaylorLimit

/-!
# The marked relative Taylor algebra

Paper: Complete I.3.5.5.1, p. 107. The coherent algebra on the expanded nerve is
identified over the original power series base. Restriction gives the two
specific Habiro towers, including the one from the completed input.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTaylor

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.ADII.Scholze.HabiroRelativeComplex
open RelativeNerve RelativeTotal RelativeSheafBridge RelativeSheafLimit
open Holim SectionLimit.Reindex Masullo.Roos
attribute [local instance] RelativeTotal.cyclotomic_additive
open scoped TensorProduct

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
open RelativeTower

local notation "S" => Polynomial ℤ
local notation "RQ" => S ⊗[ℤ] R
local notation "Sh" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "k" => CommRingCat.of Sh
local notation "hs" => algebraMap S Sh h
local notation "upN" => ComplexShape.embeddingUpNat
local notation "EC" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1)
local notation "Qℕ" => (EC ⋙ Q)
local notation "AC" => (affineCochains Sh ⋙ EC)
local notation "D" => TotalLoc.derivedAlgebras k
local notation "forgetA" => algebraToDerived k
local notation "U" => RelativeTower.universal Sh
local notation "X(" E ")" => (Functor.obj (relativeNerve F) E)
local notation "qΩ" => RelativeBridge.qOmegaRel F

local notation "P" => powerPrecision hs
local notation "HP" => algebraMap S Habiro h
local notation "towerN" => relativeNerve F ⋙ RelativeTower.complete P
local notation "w(" E ")" => RelativeTower.completionMap P X(E)

open Pretriangulated DerivedCompleteRecurrence
local notation "Res" => CategoryTheory.Functor.mapDerivedCategory (ModuleCat.restrictScalars (ground R))
local notation "Q𝒜" => (relativeNerve F ⋙ diagram (realize Sh) ⋙ forgetA)

/-- The underlying object of the algebra itself computes the prescribed
derived tower, including before the cyclotomic completion. -/
theorem taylorAlgebra_limits (E : Sm) :
    IsDerivedLimit ((tensorTower polynomialTower).obj ((crystalline F).obj E))
      ((Res).obj ((Q𝒜).obj E)) ∧
    IsDerivedLimit ((tensorTower polynomialTower).obj ((total F).obj E))
      ((Res).obj ((Q𝒜).obj E)) := by
  let e := (Res).mapIso ((taylorUnderlying F).app E)
  exact ⟨transportLimit (Iso.refl _) e (relativeDerived_limits F E).1,
    transportLimit (Iso.refl _) e (relativeDerived_limits F E).2⟩

/-- Paper: Complete I.3.5.5.1, p. 107, c1. A coherent algebra structure
over R⟦h⟧ on the named relative qΩ, with the unit equivalence into the
actual tower of commutative algebra quotients. -/
theorem relative_taylor_algebra :
    Nonempty (diagram (taylorFunctor F) ⋙ forgetA ≅ qΩ) ∧
    (mapTransformation (realize Sh) (completedFamily F)).IsEquivalence ∧
    ∀ E : Sm,
      tip (precisionCone P X(E)) = algebra ((towerN).obj E) ∧
      IsLimitCone (precisionCone P X(E)) ∧
      ((CategoryTheory.nerve.edgeMk (w(E))).map (realize Sh)).IsEquivalence ∧
      IsDerivedLimit ((tensorTower polynomialTower).obj ((crystalline F).obj E))
        ((Res).obj ((Q𝒜).obj E)) ∧
      IsDerivedLimit ((tensorTower polynomialTower).obj ((total F).obj E))
        ((Res).obj ((Q𝒜).obj E)) :=
  ⟨taylorFunctor_underlying F, completedFamily_coherent F, fun E =>
    ⟨precisionCone_tip P X(E), precisionCone_limit P X(E), completedFamily_equivalence F E,
      taylorAlgebra_limits F E⟩⟩

end Masullo.Complete.EInfinity.RelativeTaylor
