module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Marking
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Total
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodCoherent_Arrows

/-!
# The underlying alternating complex

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The singleton comparison followed by the actual transformation to alternating cochains gives a natural identification in the ordinary derived category, with its normalization on constants.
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

variable (R)

/-- Realized commutative algebra totalization in the homotopy category. -/
@[expose] def algebras : (S) ⥤ (D₀).obj.HomotopyCategory := W ⋙ (A₀)

/-- The singleton picks out the alternating cochains. -/
def alternatingIso : algebras R ⋙ U₀ ≅ (AC) ⋙ Q :=
  have h (Z : SimplexCategory ⥤ CommAlgCat.{0} R) : IsIso (Q.map ((a₀).app Z)) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr (RelativeAlgebra.quasiIso_toAlternating_app R Z)
  Functor.isoWhiskerLeft (W) (ε₀) ≪≫
    NatIso.ofComponents
      (fun Z => @asIso _ _ _ _ (Q.map ((a₀).app Z)) (h Z))
      fun f => by
        erw [asIso_hom, asIso_hom, Functor.comp_map, Functor.comp_map, ← Q.map_comp,
          ← Q.map_comp, (a₀).naturality f]
        rfl

theorem alternatingIso_hom (Z : SimplexCategory ⥤ CommAlgCat.{0} R) :
    (alternatingIso R).hom.app Z =
      (ε₀).hom.app ((W).obj Z) ≫ Q.map ((a₀).app Z) := by rfl

theorem constants_mark (B : CommAlgCat.{0} R) :
    (U₀).map ((A₀).map ((augmentation R).app B)) ≫ (alternatingIso R).hom.app ((C₀).obj B) =
      (ε₀).hom.app ((RelativeAlgebra.discrete R).embed.obj B) ≫
        Q.map (OperatorDiscrete.read (R := RS) B pt) ≫ Q.map (insertAlgebra B) := by
  rw [alternatingIso_hom]
  have h := (ε₀).hom.naturality ((augmentation R).app B)
  erw [← Category.assoc, h, Category.assoc, ← Q.map_comp, ← Q.map_comp, augmentation_insert]
  rfl

end Masullo.Complete.EInfinity.OperatorOrdinal
