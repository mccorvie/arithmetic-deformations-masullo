module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalRealized_Inputs

/-!
# Marked input and output in the ordinary derived category

Paper: Complete I.3.5.5.1, pp. 107–108. Use the same singleton marking for every operation and read the tensor input through its specified coCartesian comparison, with both identifications natural.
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

local notation "Src" T:max => (((Tot) ≫ At m) ≫ CoCartesianTransport.functor T)
local notation "Δ" => oneToDerived (CommRingCat.of R)
local notation "L" => (DerivedCategory.Q : Ch ⥤ DerivedCategory (ModuleCat R : Type 1))
local notation "inF" => FlatIn (AC)
local notation "outF" => Out (inF)


local instance qcRead :
    (fiber (derivedArity R) (nerveEquiv.symm (FinPointed.mk 1)) : SSet).Quasicategory :=
  TotalLoc.quasicategory_singleton R

local instance qcReadTarget : (Y₁).Quasicategory := TotalLoc.quasicategory_singleton R

private theorem paste_read {A B : Type*} [Category* A] [Category* B]
    (G : A ⥤ B) {x y w z : A} {j k : B}
    {g : x ⟶ y} {f : y ⟶ w} {i : x ⟶ z} {l : z ⟶ w}
    {a : G.obj w ⟶ j} {b : G.obj z ⟶ k} {h : k ⟶ j}
    (h₀ : g ≫ f = i ≫ l) (h₁ : G.map l ≫ a = b ≫ h) :
    G.map g ≫ G.map f ≫ a = (G.map i ≫ b) ≫ h := by
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h₀, CategoryTheory.Functor.map_comp,
    Category.assoc, h₁, Category.assoc]

/-- The alternating coordinates on the singleton fibre. -/
@[expose] def outputMark : diagram (A₀) ⋙ (Δ) ≅ (AC) ⋙ (L) :=
  Functor.isoWhiskerRight (readIso (marked R)) (Δ) ≪≫ seeChains R (AC)

/-- The ordered tensor coordinates at the source of this operation. -/
@[expose] def inputMark (T : Tr) (χ : Comparison T) :
    diagram (Src T) ⋙ (Δ) ≅ (outF) ⋙ (L) :=
  Functor.isoWhiskerRight (readIso (tensorMark R u T χ)) (Δ) ≪≫ seeChains R (outF)

/-- The algebra operation, in the ordinary derived category. -/
@[expose] def ordinaryOp (T : Tr) :
    diagram (Src T) ⋙ (Δ) ⟶ diagram (A₀) ⋙ (Δ) :=
  Functor.whiskerRight (readMap (preArrow (Tot) (op₀ T))) (Δ)

theorem ordinary_operation (T : Tr) (χ : Comparison T) (hχ : Lifts T χ) :
    ordinaryOp R u T ≫ (outputMark R).hom = (inputMark R u T χ).hom ≫
      Functor.whiskerRight (alternatingAW R u) (L) := by
  let G := (Functor.whiskeringRight (S) _ _).obj (Δ)
  exact paste_read G (a := (seeChains R (AC)).hom) (b := (seeChains R (outF)).hom)
    (h := Functor.whiskerRight (alternatingAW R u) (L))
    (read_operation R u T χ hχ) (see_natural R (alternatingAW R u))

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
