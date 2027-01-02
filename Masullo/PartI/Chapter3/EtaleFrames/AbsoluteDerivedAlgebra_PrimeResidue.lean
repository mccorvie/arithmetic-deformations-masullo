module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Frobenius
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Family

/-!
# From powers of p to the two-generator ideal

Paper: Complete I.3.5.2.2, p. 101. The algebra over Ŝ obtained by taking the limit of the p-power reductions
maps to the (p,h)-completed model. We construct each projection first.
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


variable (p : Nat.Primes)

private theorem incl (n : ℕ) (B : Alg) :
    ideal (pt p) n B ≤ primeIdeal p B ^ n := by
  rw [ideal, map_pow, map_natCast, Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) _

/-- Change from the p-power quotient to the corresponding (p,h)-power quotient. -/
def residue (n : ℕ) (B : Alg) :
    (quotient (pt p) n B) →ₐ[Sh] B ⧸ primeIdeal p B ^ n :=
  Ideal.Quotient.factorₐ Sh (incl p n B)

theorem residue_project (n : ℕ) (B : Alg) (x : B) :
    residue p n B ((project (pt p) n B).hom x) =
      Ideal.Quotient.mk (primeIdeal p B ^ n) x := by rfl

theorem residue_change {m n : ℕ} (h : m ≤ n) (B : Alg) (x : quotient (pt p) n B) :
    (Ideal.Quotient.factorₐ Sh (Ideal.pow_le_pow_right h))
      (residue p n B x) =
    residue p m B ((change (pt p) h (𝟙 B)).hom x) := by
  obtain ⟨z, rfl⟩ := project_surj (pt p) n B x
  rfl

variable (X : Nerve)
local notation "T" => tower (pt p) X
local notation "L" => completed (pt p) X

/-- The marks at each level of the (p,h)-system. -/
def levelAt (a : SimplexCategory) (n : ℕ) :
    (L).obj a →ₐ[Sh] (X.obj a) ⧸ primeIdeal p (X.obj a) ^ n :=
  (residue p n (X.obj a)).comp ((limit.π T (op n)).app a).hom

theorem levelAt_change (a : SimplexCategory) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ Sh (Ideal.pow_le_pow_right h)).comp (levelAt p X a n) =
      levelAt p X a m := by
  apply AlgHom.ext
  intro x
  refine (residue_change p h (X.obj a) (((limit.π T (op n)).app a).hom x)).trans ?_
  let e := (homOfLE h).op
  have w := congrArg (fun z => (z.app a).hom x) (limit.w T e)
  exact congrArg (residue p m (X.obj a)) w

/-- The comparison from the strict p-power limit on each term. -/
def mapAt (a : SimplexCategory) :
    (L).obj a →ₐ[Sh] AdicCompletion (primeIdeal p (X.obj a)) (X.obj a) :=
  AdicCompletion.liftAlgHom _ (levelAt p X a) (levelAt_change p X a)

theorem mapAt_proj (a : SimplexCategory) (n : ℕ) (x : (L).obj a) :
    AdicCompletion.evalₐ _ n (mapAt p X a x) =
      residue p n (X.obj a) (((limit.π T (op n)).app a).hom x) :=
  AdicCompletion.evalₐ_liftAlgHom _ _ _ n x


end Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear
