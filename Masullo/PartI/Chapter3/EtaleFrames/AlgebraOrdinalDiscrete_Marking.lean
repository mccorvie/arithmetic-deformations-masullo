module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDiscrete_Resolution

/-!
# The marked comparison

Paper: Complete I.3.5.5.1, pp. 107–108. Fix the equivalence from the actual algebra to its alternating cochains by the resolution square on constants.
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

local notation "d₀" => toCAlg (RS)
local notation "F₀" => TotalFamily.functor (T)
local notation "point" f:max => ConcreteCategory.hom (NatTrans.app (NatTrans.app (pre (p₀)) (One)) (op ⦋0⦌)) (ℒ f)

local notation "res₀" => resolution (RS) ⋙ flatUnderlying (RS)
local notation "P₀" => nerveMap (res₀) ≫ toSingleton R
local notation "Z₀" => nerveMap (D₀) ≫ toSingleton R
local notation "dU" => discreteUnderlying (RS)
local notation "endPt" f:max => ℒ (nerveMap f ≫ toSingleton R)
local notation "i₁" => onSingleton R

attribute [local instance high] resolutionFlatBraided
variable (R)


/-- A coherent equivalence as an isomorphism. -/
@[expose] def edgeIsoOf {x y : X _⦋0⦌} (e : Edge x y) (he : e.IsEquivalence) :
    hm x ≅ hm y :=
  have := he.isIso_homotopyCategoryHomMk
  asIso (homMk e)

theorem marking_cancel {D : Type*} [Category* D] {a b c d e : D}
    (l : a ≅ b) (r : c ≅ b) (p : c ≅ d) (j : d ≅ e) :
    r.hom ≫ l.inv ≫ (l ≪≫ r.symm ≪≫ p ≪≫ j).hom = p.hom ≫ j.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- Mark the restriction by the level, flat resolution, augmentation, and inclusion of constants. -/
@[expose] def discreteMarking : hm (point (A₀)) ≅ hm (point (M₀)) :=
  edgeIsoOf (underlyingLeg R) (underlyingLeg_equiv R) ≪≫
    (edgeIsoOf (toUnderlying R) (toUnderlying_equiv R)).symm ≪≫
    edgeIsoOf (toModule R) (toModule_equiv R) ≪≫ edgeIsoOf (toAlternating R) (toAlternating_equiv R)

/-- The isomorphism of the entire underlying functor with its alternating cochains. -/
def marked : hm (ℒ (A₀)) ≅ hm (ℒ (M₀)) :=
  (prescribe_alternating (R := R) (discreteMarking R)).choose

theorem marked_restriction :
    (res).map (marked R).hom = (discreteMarking R).hom :=
  (prescribe_alternating (R := R) (discreteMarking R)).choose_spec

/-- On constant algebras the comparison is prescribed by a commutative square in
the homotopy category of the entire functor quasicategory. -/
theorem marked_square :
    homMk (toUnderlying R) ≫ (edgeIsoOf (underlyingLeg R) (underlyingLeg_equiv R)).inv ≫
        (discreteMarking R).hom =
      homMk (toModule R) ≫ homMk (toAlternating R) :=
  marking_cancel (edgeIsoOf (underlyingLeg R) (underlyingLeg_equiv R))
    (edgeIsoOf (toUnderlying R) (toUnderlying_equiv R)) (edgeIsoOf (toModule R) (toModule_equiv R))
    (edgeIsoOf (toAlternating R) (toAlternating_equiv R))

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
