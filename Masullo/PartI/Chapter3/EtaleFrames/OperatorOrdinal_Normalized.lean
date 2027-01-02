module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Derived
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarPath_Comparison

/-!
# The normalized presentation

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. Give the realized weighted cochains their specified normalized cochain presentation on every cosimplicial commutative algebra.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorOrdinal

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open Masullo.ADII.Higher Masullo.ADII.Scholze
open SSet CAlgEndpoint SectionLimit AlgebraTotalization Holim Holim.OrdinalResolution
open scoped Simplicial

open Masullo.ADIV.PrimeComparison RelativeTower Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.Foundations.ChartSite TauCeti Opposite
attribute [local instance] CategoryTheory.uliftCategory HasDerivedCategory.standard

variable {R : Type} [CommRing R]

local notation "Δ" => SimplexCategory
local notation "M" => (ModuleCat R : Type 1)
local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "S" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "AC" => (affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor M)
local notation "W" => RelativeAlgebra.functor R
local notation "E" => ChainAlgebra.evaluation (RS)


local notation "T" => RelativeTower.universal R
local notation "C₀" => (Functor.const Δ : Alg ⥤ S)
local notation "D₀" => (TotalLoc.derivedAlgebras RS)
local notation "D" => (ULift.downFunctor : (ULift Δ : Type 1) ⥤ Δ)
local notation "u" => (TotalLoc.underlying RS)
local notation "r" => realize R

open DerivedCategory

local notation "A₀" => (OperatorSingleton.realize RS)
local notation "U₀" => (AlgebraRoof.forget RS)
local notation "ε₀" => OperatorSingleton.forgetIso (RS)
local notation "a₀" => RelativeAlgebra.toAlternating R
local notation "pt" => FintypeCat.of (Fin 1)


open BEPeriods NormalizedLimit BEDecalage.Residue
local notation "ι" => ComplexShape.embeddingUpNat
local notation "N₀" => (normalizedNerve R ⋙ ComplexShape.embeddingUpNat.extendFunctor M)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R : Type 1)

variable (R)

/-- Include the joint kernels of the degeneracies into the alternating cochains. -/
@[expose] def includeNormalized : N₀ ⟶ AC :=
  Functor.whiskerRight
    (show normalizedNerve R ⟶ RelativeAlgebra.modules R ⋙ Alt from
      { app := fun X => inclusion (levelModules X)
        naturality := fun _ _ f => inclusion_natural (nerveModulesMap f) }) _

/-- The comparison starts at the original normalized complex and lands in the
underlying object of the actual commutative algebra. -/
def cochainMark : (N₀) ⋙ Q ≅ algebras R ⋙ U₀ := by
  let trans₀ := Functor.whiskerRight (includeNormalized R) Q
  have : ∀ Z, IsIso (trans₀.app Z) := fun Z => (isIso_Q_map_iff_quasiIso _ _).mpr
    ((quasiIso_extendMap_iff _ ι).mpr (inclusion_quasiIso (levelModules Z)))
  have := NatIso.isIso_of_isIso_app trans₀
  exact asIso trans₀ ≪≫ (alternatingIso R).symm

theorem cochainMark_hom (Z : SimplexCategory ⥤ CommAlgCat.{0} R) :
    (cochainMark R).hom.app Z ≫ (ε₀).hom.app ((W).obj Z) ≫ Q.map ((a₀).app Z) =
      Q.map (extendMap (inclusion (levelModules Z)) ι) := by
  erw [← alternatingIso_hom]
  have h : (cochainMark R).hom.app Z =
      Q.map (extendMap (inclusion (levelModules Z)) ι) ≫ (alternatingIso R).inv.app Z := by rfl
  erw [h, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end Masullo.Complete.EInfinity.OperatorOrdinal
