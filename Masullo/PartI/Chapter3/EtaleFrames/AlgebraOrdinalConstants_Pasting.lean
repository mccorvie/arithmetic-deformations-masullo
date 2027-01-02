module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalConstants_Cone

/-!
# Pasting the comparisons on constants

Paper: Complete I.3.5.5.1, pp. 107–108. A comparison of the marked operations is reduced to the square between the strict product and the product on constant cochains.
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

theorem paste_operations {D : Type*} [Category* D] {a b c d e f g h : D}
    {s : a ≅ d} {l : b ≅ d} {v : f ≅ g} {k : b ⟶ c} {p : f ⟶ h}
    {x : b ⟶ f} {y : d ⟶ g} {z : a ⟶ e} {j : a ⟶ c} {w : e ⟶ h}
    {q : e ⟶ g} {o : c ⟶ h}
    (hl : l.hom ≫ y = x ≫ v.hom)
    (hs : s.hom ≫ y = z ≫ q)
    (hj : s.hom ≫ l.inv ≫ k = j)
    (hw : q ≫ v.inv ≫ p = w)
    (ho : j ≫ o = z ≫ w) :
    x ≫ p = k ≫ o := by
  have he : l.inv ≫ x = y ≫ v.inv := by
    rw [← cancel_epi l.hom, Iso.hom_inv_id_assoc, ← Category.assoc, hl,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply (cancel_epi (s.hom ≫ l.inv)).mp
  rw [Category.assoc, ← Category.assoc l.inv, he, ← Category.assoc, ← Category.assoc,
    hs, Category.assoc z, Category.assoc z, Category.assoc q, hw, ← Category.assoc _ k o,
    Category.assoc _ l.inv k, hj, ho]

theorem post_tuple_mark (T : Tr) :
    (postIso T.functor (Iₘ)).hom ≫ (postIso T.functor (Lₘ)).inv ≫
        postArrow T.functor (Φₘ) =
      postArrow T.functor (M Tₘ (repeatMorphism R m (μ₀))) := by
  have h := congrArg (postArrow T.functor) (tuple_mark R (m := m))
  rw [postArrow_comp, postArrow_comp] at h
  exact h

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
