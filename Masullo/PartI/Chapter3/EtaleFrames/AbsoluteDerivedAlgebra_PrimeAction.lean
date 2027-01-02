module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_PrimeLimit

/-!
# Frobenius on the algebra limit

Paper: Complete I.3.5.2.2, p. 101. This identifies the coherent semilinear Frobenius on the named
completed model with an action on the algebraic limit of the p-power tower.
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


open SectionLimit.Reindex

local notation "X" Y:max => Affine.commonFunctor.obj Y
local notation "P" p:max Y:max => powerCone (pt p) (X Y)
local notation "u" p:max Y:max => unit (pt p) (X Y)
local notation "c" p:max Y:max => NatTrans.app (primeComparison p) Y
local notation "red" p:max Y:max => reductions (pt p) (X Y)

theorem prime_projection (p : Nat.Primes) (Y : SmoothZ) (n : ℕ) :
    res (u p Y) ≫ eqToHom (congrArg HomotopyCategory.mk (powerCone_tip (pt p) (X Y)).symm) ≫
        leg (U).functor (P p Y) (powerCone_base (pt p) (X Y)) (ULift.up (op n)) =
      res ((red p Y).π.app (op n)) := by
  rw [powerCone_leg]
  exact homMk_comp_homMk (((nerve.nonempty_compStruct_iff
    (u p Y) (limit.π (tower (pt p) (X Y)) (op n)) _).2
    (unit_proj (pt p) (X Y) (op n))).some.map (U).functor)

/-- Paper: Complete Proposition I.3.5.2.2, p. 101. The Frobenius is a
semilinear map of the named algebras which are identified simultaneously
with the limits of their p-power approximations. All maps out of the
original common resolution are retained. -/
theorem frobenius_on_algebra_limit {p : Nat.Primes} (F : Frobenius p) :
    Alike (nerveMap (C ⋙ complete (pt p)) ≫ (U).functor) (nerveMap (prime p) ≫ (U).functor) ∧
    (∀ Y : SmoothZ,
      IsLimitCone (P p Y) ∧ (arrow (c p Y)).IsEquivalence ∧
      res (u p Y) ≫ res (c p Y) = res (toCompletedCommon p Y) ∧
      (∀ n : ℕ, res (u p Y) ≫
        eqToHom (congrArg HomotopyCategory.mk (powerCone_tip (pt p) (X Y)).symm) ≫
        leg (U).functor (P p Y) (powerCone_base (pt p) (X Y)) (ULift.up (op n)) =
        res ((red p Y).π.app (op n))) ∧
      ((coherentFrobenius F).map (evalAt (nerveEquiv.symm Y) (DSh).obj)).edge =
        (arrow (F.toCosimplicialHom Y)).edge ∧
      (forgetA).map (res (F.toCosimplicialHom Y)) ≫ (twistedUnderlying (p := p) Y).hom =
        normalizationIso.hom.app (completedCommon p Y) ≫ qOmegaShFrobenius F Y) :=
  ⟨prime_family_equivalence p, fun Y => ⟨powerCone_limit (pt p) (X Y), prime_equivalence p Y,
    prime_marked p Y, prime_projection p Y, coherentFrobenius_at F Y,
    frobenius_identification F Y⟩⟩

end Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear
