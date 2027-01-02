module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_PrimeAction
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Derived tensor interpretation of the p-power diagram

Paper: Complete I.3.5.2.2, p. 101. Compare the entire p-power system, with its maps, to the actual derived
tensor products over the completed ground ring.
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


open CochainComplex.DerivedTensor
local notation "ι₀" => DerivedCategory.singleFunctor (ModuleCat Sh) 0
local notation "τ" => canonicalDerivedTensorProductFunctor Sh
local notation "AC" => (affineCochains Sh ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1))

variable (p : Nat.Primes)

/-- The ground quotients with their actual reduction maps. -/
@[expose] def residues : ℕᵒᵖ ⥤ ModuleCat.{0} Sh :=
  Functor.ofOpSequence (X := fun r => ModuleCat.of Sh (Sh ⧸ Ideal.span {(pt p) ^ r}))
    (fun r => ModuleCat.ofHom (Ideal.Quotient.factorₐ Sh (Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow (pt p) (Nat.le_succ r)))).toLinearMap)

/-- Tensor the given object with every p-power quotient of Ŝ. -/
@[expose] def tensorPowers :
    DerivedCategory (ModuleCat.{0} Sh) ⥤ ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{0} Sh) :=
  (τ) ⋙ (Functor.whiskeringLeft _ _ _).obj (residues p ⋙ ι₀)

local notation "power" s:max => (pt p) ^ s

private theorem projection_natural {m n : ℕᵒᵖ} (f : m ⟶ n) :
    PrincipalTensor.quotient (power m.unop) ≫ (residues p).map f =
      PrincipalTensor.quotient (power n.unop) := by
  let u : (Functor.const ℕᵒᵖ).obj (ModuleCat.of Sh Sh) ⟶ residues p :=
    NatTrans.ofOpSequence (fun j => PrincipalTensor.quotient (power j)) (fun j => by
      erw [Category.id_comp]
      unfold residues
      erw [Functor.ofOpSequence_map_homOfLE_succ]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      rfl)
  exact (u.naturality f).symm.trans (Category.id_comp _)

private theorem primeRegular : IsRegular (pt p) := by
  have hr : IsRegular (p.val : S) :=
    isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)
  have h₀ : IsSMulRegular Sh (p.val : S) := Module.Flat.isSMulRegular_of_isRegular hr
  have h₁ : IsSMulRegular Sh (algebraMap S Sh (p.val : S)) :=
    (isSMulRegular_algebraMap_iff Sh).mpr h₀
  rw [map_natCast] at h₁
  exact (Commute.isRegular_iff (fun b => mul_comm (pt p) b)).mpr h₁

private theorem powerRegular (n : ℕ) : IsRegular (power n) := IsRegular.pow n (primeRegular p)

variable {X : Nerve}

private theorem cochainRegular (hX : ∀ a, IsSMulRegular (X.obj a) (pt p)) (n : ℕ) (i : ℤ) :
    IsSMulRegular ((A X).X i) (power n) :=
  IsSMulRegular.pow n (regular (pt p) X hX i)

private theorem quotients (X : Nerve) (n : ℕ) :
    PrincipalTensor.IsQuotient (power n) (Amap ((reductions (pt p) X).π.app (op n))) :=
  cochain_quotient (pt p) X n

/-- The algebraic tower after forgetting to complexes. -/
@[expose] def primePowers (X : Nerve) : ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{0} Sh) :=
  tower (pt p) X ⋙ AC ⋙ Q

/-- The comparison on all arrows of the tower. -/
def tensorPowersIso (hX : ∀ a, IsSMulRegular (X.obj a) (pt p)) :
    (tensorPowers p).obj (Q.obj (A X)) ≅ primePowers p X :=
  NatIso.ofComponents (fun n => PrincipalTensor.derived (power n.unop)
    (powerRegular p n.unop) (cochainRegular p hX n.unop) (quotients p X n.unop))
    (fun {m n} f => by
      have he : Amap ((reductions (pt p) X).π.app m) ≫ Amap ((tower (pt p) X).map f) =
          Amap ((reductions (pt p) X).π.app n) :=
        ((AC).map_comp _ _).symm.trans (congrArg (AC).map ((reductions (pt p) X).w f))
      exact PrincipalTensor.derived_natural _ _ (powerRegular p _) (powerRegular p _)
        (cochainRegular p hX _) (cochainRegular p hX _) (quotients p X _) (quotients p X _)
        _ (projection_natural p f) (Amap ((tower (pt p) X).map f)) he)

theorem tensorPowersIso_unit (hX : ∀ a, IsSMulRegular (X.obj a) (pt p)) (n : ℕᵒᵖ) :
    ((τ).obj (Q.obj (A X))).map ((ι₀).map (PrincipalTensor.quotient (power n.unop))) ≫
      (tensorPowersIso p hX).hom.app n =
      (derivedTensorProductRightUnitorIso (Q.obj (A X))).hom ≫
        Q.map (Amap ((reductions (pt p) X).π.app n)) :=
  PrincipalTensor.derived_unit _ (powerRegular p _) (cochainRegular p hX _) (quotients p X _)

theorem tensorPowersIso_natural {Y : Nerve} (hX : ∀ a, IsSMulRegular (X.obj a) (pt p))
    (hY : ∀ a, IsSMulRegular (Y.obj a) (pt p)) (f : X ⟶ Y) (n : ℕᵒᵖ) :
    ((tensorPowers p).map (Q.map (Amap f))).app n ≫ (tensorPowersIso p hY).hom.app n =
      (tensorPowersIso p hX).hom.app n ≫ Q.map (Amap ((changeTower (pt p) f).app n)) := by
  have h : Amap ((reductions (pt p) X).π.app n) ≫ Amap ((changeTower (pt p) f).app n) =
      Amap f ≫ Amap ((reductions (pt p) Y).π.app n) := by
    have he := congrArg (AC).map (reductions_natural (pt p) f n)
    exact ((AC).map_comp _ _).symm.trans (he.trans ((AC).map_comp _ _))
  exact PrincipalTensor.derived_left _ (powerRegular p _) (cochainRegular p hX _) (cochainRegular p hY _)
    (quotients p X _) (quotients p Y _) _ _ h

end Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear
