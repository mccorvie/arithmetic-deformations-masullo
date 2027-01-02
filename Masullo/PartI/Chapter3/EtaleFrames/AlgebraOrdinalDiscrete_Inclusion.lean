module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalMarking_Universal

/-!
# The constant cochains

Paper: Complete I.3.5.5.1, pp. 107–108. Place an algebra in cochain degree zero of its constant diagram.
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

@[expose] def insertTerm : V B ≅ (A (C B)).X 0 :=
  (((affineCochains R).obj (C B)).extendXIso upN (ComplexShape.embeddingUpNat_f 0)).symm

theorem insert_closed (m : ℤ) (hm₀ : (ComplexShape.up ℤ).Rel 0 m) :
    (insertTerm B).hom ≫ (A (C B)).d 0 m = 0 := by
  change 0 + 1 = m at hm₀
  subst m
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h : diagonalDifferential (C B) 0 x = 0 := by
    erw [diagonalDifferential_apply, Fin.sum_univ_two]
    change _ • x + _ • x = 0
    simp
    erw [one_zsmul, neg_one_zsmul, add_neg_cancel]
    rfl
  change (A (C B)).d 0 1 (CosimplicialCup.cochain (C B) 0 x) = 0
  erw [CosimplicialCup.d_cochain (C B) 0, h, map_zero]

@[expose] def insertAlgebra : (D₀).obj B ⟶ (AC).obj (C B) :=
  mkHomFromSingle (insertTerm B).hom (insert_closed B)

theorem insert_zero :
    (insertAlgebra B).f 0 = (sn B).hom ≫ (insertTerm B).hom := by
  erw [insertAlgebra, mkHomFromSingle_f]
  rfl

theorem insert_apply (x : B) :
    (insertAlgebra B).f 0 ((sn B).inv x) = CosimplicialCup.cochain (C B) 0 x := by
  erw [← ModuleCat.comp_apply, insert_zero, Iso.inv_hom_id_assoc]

theorem insert_natural {B B' : Alg} (f : B ⟶ B') :
    (D₀).map f ≫ insertAlgebra B' = insertAlgebra B ≫ (AC).map ((C₀).map f) := by
  apply from_single_hom_ext (j := (0 : ℤ)) (A := V B)
  apply (cancel_epi (sn B).inv).mp
  rw [comp_f, comp_f, insert_zero, insert_zero]
  erw [single_map_f_self]
  simp only [Iso.inv_hom_id_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (Amap_cochain (C B) ((C₀).map f) 0 x).symm

variable (R) in
/-- Put an ordinary algebra in degree zero of its alternating cochains. -/
@[expose] def insertConstants : D₀ ⟶ C₀ ⋙ AC where
  app := insertAlgebra
  naturality _ _ := insert_natural

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
