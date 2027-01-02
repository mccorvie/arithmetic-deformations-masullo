module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalResolved_Operation

/-!
# Resolved inputs and the strict product

Paper: Complete I.3.5.5.1, pp. 107–108. Compare the individual flat replacements of the underlying complex with the multiplicative resolution, before applying the fold.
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

/-- Resolve and repeat any diagram of complexes. -/
@[expose] def repeatInputs (n : FinPointed.{1}) (A : C ⥤ Ch) :
    C ⥤ (Fin n.len → Flat) :=
  A ⋙ flatReplacement R ⋙ repeatFlat R n

/-- Functorial change of repeated inputs. -/
@[expose] def repeatMorphism (n : FinPointed.{1}) {A D : C ⥤ Ch} (f : A ⟶ D) :
    repeatInputs R n A ⟶ repeatInputs R n D :=
  CategoryTheory.Functor.whiskerRight
    (CategoryTheory.Functor.whiskerRight f (flatReplacement R)) (repeatFlat R n)

/-- Compare the individual flat inputs with the strict commutative resolution. -/
@[expose] def inputCounit (n : FinPointed.{1}) :
    repeatInputs R n (R₀) ⟶ Z n :=
  CategoryTheory.Functor.whiskerRight (resolutionCounit (RS)) (repeatFlat R n)

theorem inputCounit_eq (n : FinPointed.{1}) :
    M (onTuples R n) (inputCounit R n) ≫ (resolvedArity R n).inv =
      homMk (arityCounit R n) :=
  change_target (congrArg (ihomObj₀Equiv _ _).symm (resolution_arity R n).symm)
    (mapTransformation (onTuples R n) (inputCounit R n)) (arityCounit R n) rfl

/-- Operation on individual flat inputs induced by the multiplication of the commutative
resolution, before localization. -/
@[expose] def flatProduct : Out (repeatInputs R m (R₀)) ⟶ R₀ :=
  mapOut (inputCounit R m) ≫ resolutionProduct R u

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
