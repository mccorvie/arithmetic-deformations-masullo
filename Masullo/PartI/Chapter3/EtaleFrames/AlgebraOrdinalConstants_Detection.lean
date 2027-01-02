module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalConstants_Equality

/-!
# Detection at every cosimplicial algebra

Paper: Complete I.3.5.5.1, pp. 107–108. Apply the ordinal resolution to operations after transport to the alternating model.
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

theorem move_reflects [X.Quasicategory] (r : X ⟶ Y) {x y : X _⦋0⦌} {s t : Y _⦋0⦌}
    (h : r.app _ x = s) (k : r.app _ y = t) (a b : hm x ⟶ hm y)
    (e : moveArrow r h k a = moveArrow r h k b) :
    (mapHomotopyCategory r).map a = (mapHomotopyCategory r).map b := by
  subst s t
  erw [move_eq r rfl rfl a _ rfl, move_eq r rfl rfl b _ rfl, eqToHom_refl,
    eqToHom_refl, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id] at e
  exact e

theorem pre_reflects [Y.Quasicategory] {p q : X ⟶ Y} (w : K ⟶ X)
    (a b : H p ⟶ H q) (e : preArrow w a = preArrow w b) :
    (mapHomotopyCategory ((pre w).app Y)).map a = (mapHomotopyCategory ((pre w).app Y)).map b :=
  move_reflects _ _ _ a b e

open SectionLimit Masullo.Roos

theorem alternating_limit (Z : SimplexCategory ⥤ CommAlgCat.{0} R) :
    IsLimitCone (RowLimit.strict (blocks Z) (source Z) ≫ M₀) := by
  have := TotalLoc.quasicategory_singleton R
  obtain ⟨g, hg, e, he⟩ := (replaced_isLocalization (R := R)).exists_isCategoricalEquivalence
    (toSingleton_localizes R (TotalLoc.endpoint R).2)
  have hη : Alike (replaced R ≫ g) (toSingleton R) := alike_iff_exists.mpr ⟨e, he⟩
  apply ((hη.pre (nerveMap (AC))).pre _).related.isLimitCone_iff.mp
  rw [← Category.assoc, ← Category.assoc]
  exact (isLimitCone_comp_iff_of_isCategoricalEquivalence hg _).2 (complex_limit Z)

theorem operation_detect (T : Tr)
    (Z : SimplexCategory ⥤ CommAlgCat.{0} R)
    (a b : H (((Tot) ≫ At m) ≫ T.functor) ⟶ H (M₀))
    (h : preArrow (p₀) a = preArrow (p₀) b) :
    (mapHomotopyCategory (evalAt (nerveEquiv.symm Z) (Y₁))).map a =
      (mapHomotopyCategory (evalAt (nerveEquiv.symm Z) (Y₁))).map b := by
  have := derivedArity_symmetricMonoidal R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2
  have := (TotalLoc.derivedAlgebras (CommRingCat.of R)).property
  have hQ := TotalLoc.quasicategory_singleton R
  refine detect_on_constants Z ?_ (alternating_limit R Z) a b (pre_reflects _ _ _ h)
  intro i
  exact ((level_algebra_equiv Z i).map (At m)).map T.functor

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
