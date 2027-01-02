module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDiscrete_Inclusion

/-!
# Constant cochains compute the discrete algebra

Paper: Complete I.3.5.5.1, pp. 107–108. The explicit inclusion in degree zero is a quasi-isomorphism.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "preH" t:max => mapHomotopyCategory (NatTrans.app (pre t) Y)
local notation "atH" t:max => mapHomotopyCategory (evalAt t Y)

local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U
local notation "jbase" K:max => join.inr Δ[0] K

open CAlgEndpoint AlgebraTotalization RelativeTower
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R]
local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Δ" => SimplexCategory
local notation "S" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "J" => (ULift SimplexCategory : Type 1)
local notation "C₀" => (Functor.const SimplexCategory : Alg ⥤ S)
local notation "G₀" => AlgebraTotalization.levels (R := CommRingCat.of R) (inputs R)
local notation "p₀" => nerveMap (C₀)
local notation "k₀" => nerveEquiv.symm (ULift.up (⦋0⦌ : Δ) : J)

open Masullo.ADIV.PrimeComparison TauCeti Masullo.ADII.Higher Masullo.ADII.Hab.PrimePower.CosimplicialCup
open HomologicalComplex Masullo.Foundations.ChartSite DiscreteResolution
local notation "One" => (fiber (derivedArity R) (FinPointed.vertex (FinPointed.mk 1)) : SSet)
local notation "T" => RelativeTower.universal R
local notation "U" => TotalLoc.underlying RS
local notation "A₀" => TotalFamily.functor (T) ≫ (U)
local notation "AC" => (affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1))
local notation "M₀" => nerveMap (AC) ≫ toSingleton R
local notation "res" => mapHomotopyCategory (NatTrans.app (pre (p₀)) (One))

open Masullo.ADII.Hab.PrimePower
local notation "C" B:max => Functor.obj (C₀) B
local notation "V" B:max => Functor.obj (DiscreteResolution.underlying (RS)) B
local notation "D₀" => (DiscreteResolution.underlying (RS) ⋙ degreeZero (RS))
local notation "sn" B:max => singleObjXSelf (ComplexShape.up ℤ) 0 (V B)
local notation "upN" => ComplexShape.embeddingUpNat

variable (B : CommAlgCat.{0} R)

private theorem insert_quasi_zero :
    QuasiIsoAt (insertAlgebra B) 0 := by
  rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp)]
  apply +allowSynthFailures ShortComplex.quasiIso_of_epi_of_isIso_of_mono
  · change Epi ((insertAlgebra B).f (-1))
    exact (((affineCochains R).obj (C B)).isZero_extend_X upN (-1)
      (fun i hi => by rw [ComplexShape.embeddingUpNat_f] at hi; omega)).epi _
  · change IsIso ((insertAlgebra B).f 0)
    rw [insert_zero]
    exact inferInstanceAs (IsIso ((sn B) ≪≫ insertTerm B).hom)
  · change Mono ((insertAlgebra B).f 1)
    exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 (V B) 1 (by decide)).mono _

theorem insert_quasi : QuasiIso (insertAlgebra B) := by
  rw [quasiIso_iff]
  intro i
  by_cases hi : i = 0
  · subst i
    exact insert_quasi_zero B
  erw [quasiIsoAt_iff_exactAt (insertAlgebra B) i (exactAt_single_obj _ _ (V B) _ hi)]
  by_cases h : ∃ j, (upN).f j = i
  · obtain ⟨j, rfl⟩ := h
    apply (extend_exactAt_iff _ upN rfl).mpr
    cases j with
    | zero => exact (hi rfl).elim
    | succ j => exact constant_exact (V B) j
  · exact extend_exactAt _ upN i (fun j hj => h ⟨j,hj⟩)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
