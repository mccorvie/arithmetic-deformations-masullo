module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_TaylorPowers

/-!
# Taylor algebra as limit of its power reductions

Paper: Complete I.3.5.5.1, p. 107. The unit of the expanded nerve is an isomorphism
at each simplex. It induces an equivalence of coherent algebra diagrams over R⟦h⟧.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTaylor

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.ADII.Scholze.HabiroRelativeComplex
open RelativeNerve RelativeTotal RelativeSheafBridge RelativeSheafLimit
open Holim SectionLimit.Reindex Masullo.Roos
attribute [local instance] RelativeTotal.cyclotomic_additive
open scoped TensorProduct

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
open RelativeTower

local notation "S" => Polynomial ℤ
local notation "RQ" => S ⊗[ℤ] R
local notation "Sh" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "k" => CommRingCat.of Sh
local notation "hs" => algebraMap S Sh h
local notation "upN" => ComplexShape.embeddingUpNat
local notation "EC" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1)
local notation "Qℕ" => (EC ⋙ Q)
local notation "AC" => (affineCochains Sh ⋙ EC)
local notation "D" => TotalLoc.derivedAlgebras k
local notation "forgetA" => algebraToDerived k
local notation "U" => RelativeTower.universal Sh
local notation "X(" E ")" => (Functor.obj (relativeNerve F) E)
local notation "qΩ" => RelativeBridge.qOmegaRel F

local notation "P" => powerPrecision hs
local notation "HP" => algebraMap S Habiro h
local notation "towerN" => relativeNerve F ⋙ RelativeTower.complete P
local notation "w(" E ")" => RelativeTower.completionMap P X(E)

theorem completion_at (E : Sm) (a : SimplexCategory) :
    IsIso ((w(E)).app a) := by
  letI : Module Habiro (X(E).obj a) :=
    inferInstanceAs (Module Habiro (((expandedNerve F).obj E).obj a))
  apply simplex_iso X(E) a hs HP (relativeNerve_h_smul F E a)
  exact completeAlgebra_complete ((RelativeNerve.nerve F E).obj a)

theorem completion_isIso (E : Sm) : IsIso w(E) := by
  have hi := completion_at F E
  exact NatIso.isIso_of_isIso_app _

/-- Simultaneous projection to the limit of the towers. -/
@[expose] def completedFamily : relativeNerve F ⟶ towerN :=
  Functor.whiskerLeft (relativeNerve F) (RelativeTower.completionUnit P)

theorem completedFamily_equivalence (E : Sm) :
    ((CategoryTheory.nerve.edgeMk (w(E))).map (realize Sh)).IsEquivalence := by
  have := (D).property
  exact ((CategoryTheory.nerve.isEquivalence_edgeMk_iff _).mpr (completion_isIso F E)).map _

/-- The equivalence is coherent for all smooth R-algebras. -/
theorem completedFamily_coherent :
    (mapTransformation (realize Sh) (completedFamily F)).IsEquivalence := by
  have := (D).property
  exact mapTransformation_equivalence (realize Sh) (completedFamily F)
    (completedFamily_equivalence F)

theorem completedFamily_projection (E : Sm) (n : ℕᵒᵖ) :
    (completedFamily F).app E ≫ limit.π (RelativeTower.stages P X(E)) n =
      projectAt P X(E) n.unop :=
  completionMap_π _ _ _

theorem regular_quotients (E : Sm) (n : ℕ) (i : ℤ) :
    let f := (Amap (projectAt P X(E) n)).f i
    IsSMulRegular ((A X(E)).X i) (hs ^ n) ∧
      Function.Surjective f ∧ ∀ x, f x = 0 ↔ ∃ y, hs ^ n • y = x :=
  ⟨(PrincipalTower.regular hs X(E) (relativeNerve_regular F E) i).pow n,
    stage_quotient P X(E) n i⟩

end Masullo.Complete.EInfinity.RelativeTaylor
