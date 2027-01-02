module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalConstants_Marking

/-!
# The marking on the input tuples

Paper: Complete I.3.5.5.1, pp. 107–108. The axis of the marking on constant algebras is computed by the actual map of complexes from the resolution to the constant cochains.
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

variable {m : FinPointed.{1}} (u : m ⟶ one)
local notation "P" => derivedArity R
local notation "Tuples" => (Fin m.len → Flat)
local notation "Tₘ" => onTuples R m
local notation "Πu" => tensorTransport R u
local notation "Tgt" => nerveMap (Πu) ≫ T₁
local notation "Tr" => CoCartesianTransport (P) (nerve.edgeMk u)
local notation "Comparison" t:max => H ((Tₘ) ≫ CoCartesianTransport.functor t) ≅ H (Tgt)
local notation "Out" F:max => (((F ⋙ Πu) ⋙ π) ⋙ ι)
local notation "mapOut" f:max => Functor.whiskerRight
  (Functor.whiskerRight (Functor.whiskerRight f Πu) π) ι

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
local notation "Z" k:max => resolution (RS) ⋙ strictTuple R k
local notation "Rq" k:max => nerveMap (Z k) ≫ onTuples R k

local notation "op₀" t:max => homMk (operation (P) u t)
local notation "Lifts" t:max χ:max => homMk (liftedEdge (P) t (Tₘ)) ≫ postArrow (I₁) (Iso.hom χ) =
  homMk (tensorEdge R u (And.left (TotalLoc.endpoint R)))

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

theorem repeatMorphism_comp (n : FinPointed.{1}) {A D E : C ⥤ Ch} (f : A ⟶ D) (g : D ⟶ E) :
    repeatMorphism R n f ≫ repeatMorphism R n g = repeatMorphism R n (f ≫ g) := by
  exact NatTrans.ext (funext fun X => funext fun _ =>
    ((flatReplacement R).map_comp (f.app X) (g.app X)).symm)

theorem tuple_mark :
    homMk (arityCounit R m) ≫ (Lₘ).inv ≫ Φₘ = M Tₘ (repeatMorphism R m (μ₀)) := by
  refine (markedTuple_square R m).trans ?_
  refine (stage_comp (Tₘ) (repeatMorphism R m (augmentation (RS)))
    (repeatMorphism R m (insertConstants R))).trans ?_
  exact congrArg (fun t => M Tₘ t) (repeatMorphism_comp R m (augmentation (RS)) (insertConstants R))

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
