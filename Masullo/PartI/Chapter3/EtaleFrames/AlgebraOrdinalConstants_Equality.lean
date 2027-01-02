module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalConstants_Pasting

/-!
# Comparison on all constants together

Paper: Complete I.3.5.5.1, pp. 107–108. Checking the actual square on the constant resolution suffices for equality on the restriction to the category of all constant algebras.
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

theorem constant_operation (T : Tr) (χ : Comparison T) (hχ : Lifts T χ)
    (a : Out (FlatIn (AC)) ⟶ AC) (ha : OnConstants R u a) :
    preArrow (p₀) (preArrow (Tot) (op₀ T)) ≫ Φ₁ =
      postArrow T.functor (Φₘ) ≫ preArrow (p₀) (alternatingOperation R u T χ a) :=
  paste_operations (s := postIso T.functor (Iₘ)) (l := postIso T.functor (Lₘ))
    (v := L₁) (operation_leg R u T) (flat_operation R u T χ hχ)
    (post_tuple_mark R u T) (singleton_mark R) (alternating_restriction R u T χ a ha)

theorem on_constants_equal (T : Tr) (χ : Comparison T) (hχ : Lifts T χ)
    (a : Out (FlatIn (AC)) ⟶ AC) (ha : OnConstants R u a) :
    preArrow (p₀) (preArrow (Tot) (op₀ T) ≫ (marked R).hom) =
      preArrow (p₀) (postArrow T.functor (markedTuple R m).hom ≫
        alternatingOperation R u T χ a) := by
  have := derivedArity_symmetricMonoidal R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2
  have : ((ihom (nerve (S))).obj (fiber (P) (nerveEquiv.symm m) : SSet)).Quasicategory :=
    inferInstanceAs (((ihom (nerve (S))).obj (fiber (P) m.vertex : SSet)).Quasicategory)
  refine (preArrow_comp (p₀) (preArrow (Tot) (op₀ T)) (marked R).hom).trans ?_
  refine Eq.trans ?_ (preArrow_comp (p₀) (postArrow T.functor (markedTuple R m).hom)
    (alternatingOperation R u T χ a)).symm
  exact (constant_operation R u T χ hχ a ha).trans
    (congrArg (· ≫ preArrow (p₀) (alternatingOperation R u T χ a))
      (post_pre (p₀) T.functor (markedTuple R m).hom))

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
