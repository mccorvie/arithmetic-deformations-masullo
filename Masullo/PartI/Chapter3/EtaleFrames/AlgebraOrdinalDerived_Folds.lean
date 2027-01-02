module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDerived_Marking

/-!
# The two fold maps

Paper: Complete I.3.5.5.1, pp. 107–108. The nullary and binary operations are read in the ordinary derived category in the same natural coordinates on the output.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U


open TauCeti CAlgEndpoint CategoryOfOperators DiscreteResolution
attribute [local instance high] resolutionFlatBraided
variable (R : Type) [CommRing R]
local notation "H" w:max => hm (ℒ w)
local notation "M" φ:max τ:max => homMk (mapTransformation φ τ)
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "ι" => ObjectProperty.ι (flatCochains R)
local notation "one" => FinPointed.mk 1
local notation "π" => CategoryTheory.Pi.eval (fun _ : Fin 1 ↦ Flat) 0
local notation "T₁" => onTuples R one
local notation "S₁" => onSingleton R
local notation "Q" => toSingleton R
variable {B C : Type 1} [Category.{0} B] [Category.{0} C]

variable {m : FinPointed.{1}}
local notation "P" => derivedArity R
local notation "Tuples" => (Fin m.len → Flat)
local notation "Tₘ" => onTuples R m
local notation "Tup" k:max => strictTuple R k
local notation "I₁" => Subcomplex.ι (fiber (P) (FinPointed.vertex one))
local notation "Rstr" => (Tup one) ⋙ π ⋙ ι

local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "At" i:max => atArity (derivedArity R) i
local notation "r" => resolution (RS)
local notation "r₀" => nerveMap (resolution (RS))
local notation "d₀" => toCAlg (RS)
local notation "R₀" => resolution (RS) ⋙ flatUnderlying (RS)
local notation "D₀" => (DiscreteResolution.underlying (RS) ⋙ degreeZero (RS))
local notation "Str" => strictToCAlg R (And.left (TotalLoc.endpoint R)) (And.right (TotalLoc.endpoint R))

open AlgebraTotalization RelativeTower Masullo.ADIV.PrimeComparison Masullo.ADII.Higher
open Masullo.ADII.Hab.PrimePower.CosimplicialCup Masullo.Foundations.ChartSite
attribute [local instance] HasDerivedCategory.standard
local notation "S" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "C₀" => (Functor.const SimplexCategory : Alg ⥤ S)
local notation "p₀" => nerveMap (C₀)
local notation "AC" => (affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1))
local notation "M₀" => nerveMap (AC) ≫ toSingleton R
local notation "Mₘ" => tupleModel R m
local notation "Tot" => TotalFamily.functor (RelativeTower.universal R)
local notation "pA" => (C₀) ⋙ AC
local notation "FlatIn" U:max => repeatInputs R m U
local notation "μ₀" => augmentation (RS) ≫ insertConstants R

local notation "Y₁" => (fiber (derivedArity R) (FinPointed.vertex one) : SSet)
local notation "U" => TotalLoc.underlying (RS)
local notation "A₀" => (Tot) ≫ U
local notation "α" => prePoint (p₀) (A₀)
local notation "β" => prePoint (p₀) (M₀)
local notation "L₁" => edgeIsoOf (arityLeg R one) (arityLeg_equiv R one)
local notation "L₀" => edgeIsoOf (underlyingLeg R) (underlyingLeg_equiv R)

local notation "Lₘ" => edgeIsoOf (arityLeg R m) (arityLeg_equiv R m)
local notation "Iₘ" => edgeIsoOf (arityCounit R m) (arityCounit_equiv R m)
local notation "Φₘ" => preArrow (p₀) (Iso.hom (markedTuple R m))
local notation "Φ₁" => preArrow (p₀) (Iso.hom (marked R))


local notation "Δ" => oneToDerived (CommRingCat.of R)
local notation "L" => (DerivedCategory.Q : Ch ⥤ DerivedCategory (ModuleCat R : Type 1))
local notation "inF" => FlatIn (AC)

local notation "n" k:max => FinPointed.mk k
local notation "φ" k:max => FinPointed.fold (n k)
local notation "foldSize" k:max => length_fold (n k)
local notation "alg" z:max => NatTrans.app (Tot) (op ⦋0⦌) (Equiv.symm nerveEquiv z)
local notation "value" k:max t:max z:max => CategoryTheory.Functor.map (Δ)
  (homMk (component (operation (P) (φ k) t) (alg z)))


local notation "inMark" k:max T:max χ:max Z:max => Iso.app (inputMark R (φ k) T χ) Z
local notation "outMark" Z:max => Iso.app (outputMark R) Z

local notation "Fk" k:max => onTuples R (n k)
local notation "Target" k:max => nerveMap (tensorTransport R (φ k)) ≫ T₁
local notation "Transport" k:max => CoCartesianTransport (P) (nerve.edgeMk (φ k))
local notation "Over" k:max t:max => H ((Fk k) ≫ CoCartesianTransport.functor t) ≅ H (Target k)
local notation "LiftOK" k:max t:max χ:max => homMk (liftedEdge (P) t (Fk k)) ≫
  postArrow (I₁) (Iso.hom χ) = homMk (tensorEdge R (φ k) (And.left (TotalLoc.endpoint R)))


/-- The fold from zero inputs is the alternating unit. -/
theorem fold_unit (T : Transport 0) :
    ∃ χ : Over 0 T, (LiftOK 0 T χ) ∧
      ∀ Z : SimplexCategory ⥤ CommAlgCat.{0} R,
        ((inMark 0 T χ Z) ≪≫ zeroTensor Z _ (foldSize 0)).inv ≫ value 0 T Z ≫
          (realizationMark R).hom.app Z = unitD Z := by
  obtain ⟨χ, hχ, c⟩ := marked_operations R (φ 0) T
  exact ⟨χ, hχ, fun Z => (c Z).1 (foldSize 0)⟩

/-- The fold from two inputs is the derived Alexander–Whitney product. -/
theorem fold_product (T : Transport 2) :
    ∃ χ : Over 2 T, (LiftOK 2 T χ) ∧
      ∀ Z : SimplexCategory ⥤ CommAlgCat.{0} R,
        ((inMark 2 T χ Z) ≪≫ twoTensor Z _ (foldSize 2)).inv ≫ value 2 T Z ≫
          (realizationMark R).hom.app Z = cupD Z := by
  obtain ⟨χ, hχ, c⟩ := marked_operations R (φ 2) T
  exact ⟨χ, hχ, fun Z => (c Z).2.2 (foldSize 2)⟩


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
