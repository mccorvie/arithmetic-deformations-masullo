module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDiscrete_Equivalence

/-!
# The leg on constant algebras

Paper: Complete I.3.5.5.1, pp. 107–108. Fix the edge at the zeroth level before and after forgetting the algebra structure.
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

theorem post_vertex {Z : SSet.{1}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((ihom X).map g).app _ (ℒ f) = ℒ (f ≫ g) := by
  apply (Equiv.eq_symm_apply _).mpr
  rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply]

variable (R) in
/-- Projection on constants as a morphism of algebra-valued functors. -/
@[expose] def constantLeg :
    Edge (ℒ (p₀ ≫ F₀)) (ℒ (d₀)) := by
  let t := constantFamily R
  let e := legMap t.cone t.over (ULift.up.{1} (⦋0⦌ : Δ))
  have h : t.functor = p₀ ≫ F₀ := (T).restrict_functor (C₀)
  exact e.ofEq (congrArg (ihomObj₀Equiv _ _).symm h) rfl

variable (R) in
theorem constantLeg_equiv : (constantLeg R).IsEquivalence :=
  by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr (constant_equivalence R)
    rfl

variable (R) in
@[expose] def underlyingLeg :
    Edge (point (A₀)) (ℒ (discreteUnderlying (RS))) :=
  ((constantLeg R).map ((ihom (nerve (Alg))).map (U))).ofEq
    ((post_vertex _ _).trans ((congrArg (ihomObj₀Equiv _ _).symm (Category.assoc _ _ _)).trans
      (pre_app_app_ihomObj₀Equiv_symm _ _).symm))
    (post_vertex _ _)

variable (R) in
theorem underlyingLeg_equiv : (underlyingLeg R).IsEquivalence :=
  by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr
      ((constantLeg_equiv R).map ((ihom (nerve (Alg))).map (U)))
    rfl

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
