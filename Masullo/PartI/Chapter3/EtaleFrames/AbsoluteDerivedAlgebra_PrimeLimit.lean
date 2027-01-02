module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_PrimeMap
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_PrimeUniversal
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Limit

/-!
# Identifying algebraic p-completion

Paper: Complete I.3.5.2.2, p. 101. The algebra equivalence is induced by actual quotient maps and
identifies the projection of the common resolution with its prescribed unit.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "RS" => CommRingCat.of Sh
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1) ⋙ Q)
local notation "DSh" => TotalLoc.derivedAlgebras RS
local notation "forgetA" => algebraToDerived RS

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
local notation "C" => Affine.commonFunctor
local notation "U" => AbsoluteTaylor.universal
local notation "res" g:max => homMk (arrow g)
local notation "wh" => Functor.whiskeringRight SimplexCategory (CommAlgCat Sh) (CommAlgCat Sh)

open PrincipalTower
local notation "Alg" => (CommAlgCat Sh : Type 1)
local notation "pt" p:max => ((p : ℕ) : Sh)


local notation "AC" => (affineCochains Sh ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1))

variable (p : Nat.Primes) (Y : SmoothZ)
local notation "X" => Affine.commonFunctor.obj Y
local notation "D" => completedCommon p Y
local notation "c" => NatTrans.app (primeComparison p) Y

private def primeIso : Q.obj (A D) ≅ (Qℕ).obj (normalize D) :=
  barIso D ≪≫ normalizationIso.app D

private theorem prime_unit :
    Q.map (Amap (unit (pt p) X)) ≫ Q.map (Amap c) ≫ (primeIso p Y).hom =
    (affineCochainIso Y).hom ≫ qOmegaShToPrimeCompletion p Y := by
  have e : Amap (unit (pt p) X) ≫ Amap c = Amap (toCompletedCommon p Y) :=
    ((AC).map_comp _ _).symm.trans (congrArg (AC).map (marked p Y))
  erw [← Category.assoc, ← Functor.map_comp, e, primeIso, Iso.trans_hom, Iso.app_hom,
    ← Category.assoc, ← barIso_natural, Category.assoc, unit_identification,
    ← Category.assoc, bar_affine]

theorem prime_equivalence : (arrow c).IsEquivalence := by
  obtain ⟨hc, hq⟩ := qOmegaShToPrimeCompletion_derivedCompletion p Y
  have hf := completion_unique (pt p) (Q.map (Amap (unit (pt p) X)))
    (qOmegaShToPrimeCompletion p Y) (affineCochainIso Y)
    (Q.map (Amap c) ≫ (primeIso p Y).hom) (prime_unit p Y)
    (completion_test (pt p) X (common_p Y p)).1 hc (prime_universal p Y) hq
  apply edge_of_iso
  exact (isIso_comp_right_iff _ (primeIso p Y).hom).mp hf

/-- Comparison as coherent diagrams of algebras over Ŝ. -/
theorem prime_family_equivalence :
    Alike (nerveMap (C ⋙ complete (pt p)) ≫ (U).functor) (nerveMap (prime p) ≫ (U).functor) := by
  have := (DSh).property
  refine alike_of_transformation (primeComparison p) (U).functor (fun i => ?_)
  refine (Edge.isEquivalence_iff_of_edge_eq
    (e' := arrow ((primeComparison p).app i)) ?_).mpr (prime_equivalence p i)
  rfl

theorem prime_marked :
    res (unit (pt p) X) ≫ res c = res (toCompletedCommon p Y) := by
  have e := (diagram (U).functor).map_comp (unit (pt p) X) c
  rw [marked] at e
  exact e.symm

end Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear
