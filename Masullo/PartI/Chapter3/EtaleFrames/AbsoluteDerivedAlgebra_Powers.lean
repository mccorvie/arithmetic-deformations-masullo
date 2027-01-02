module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Equivalence
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraPowers_Etale
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Naturality

/-!
# Derived tensor interpretation of the powers of h

Paper: Complete I.3.5.1.1, p. 98. After restricting the actual Ŝ-algebra
diagram along Taylor expansion, its quotient tower is the tower of
derived tensors over ℋ. The comparison uses the natural map from
derived tensor to ordinary tensor at every precision.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor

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
open Holim SectionLimit.Reindex PrincipalTower Masullo.Roos
local notation "AC" => (affineCochains Sh ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1))
local notation "hs" => algebraMap S Sh h
local notation "U" => universal

local notation "valA" X:max => HomotopyCategory.mk (algebra X)
local notation "res" f:max => homMk (arrow f)

open Masullo.ADII.Hab.TaylorBaseChange TaylorNatural
open CochainComplex.DerivedTensor
local notation "H₀" => ModuleCat.of Habiro Habiro
local notation "ι₀" => DerivedCategory.singleFunctor (ModuleCat Habiro) 0
local notation "τ" => canonicalDerivedTensorProductFunctor Habiro
local notation "pT" => Hab.quotientTower (h ^ ·) h_pow_dvd_succ
local notation "power" s:max => algebraMap (Polynomial ℤ) Habiro (h ^ s)


local notation "R₀" => ModuleCat.restrictScalars taylor
local notation "RC" => CategoryTheory.Functor.mapHomologicalComplex R₀ (ComplexShape.up ℤ)
local notation "Res" => CategoryTheory.Functor.mapDerivedCategory R₀


private theorem projection_natural {m n : ℕᵒᵖ} (f : m ⟶ n) :
    PrincipalTensor.quotient (power m.unop) ≫ (pT).map f =
      PrincipalTensor.quotient (power n.unop) := by
  let u : (Functor.const ℕᵒᵖ).obj H₀ ⟶ (pT) :=
    NatTrans.ofOpSequence (fun j => PrincipalTensor.quotient (power j)) (fun j => by
      erw [Category.id_comp]
      unfold Hab.quotientTower
      erw [Functor.ofOpSequence_map_homOfLE_succ]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      rfl)
  exact (u.naturality f).symm.trans (Category.id_comp _)

private theorem powerRegular (n : ℕ) : IsRegular (power n) := by
  rw [map_pow]
  exact IsRegular.pow n (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h)


variable {X : Nerve}

private theorem action (n : ℕ) (i : ℤ) (x : (A X).X i) :
    (power n) • (show ((RC).obj (A X)).X i from x) =
      (show ((RC).obj (A X)).X i from (hs)^n • x) := by
  change taylor (power n) • x = _
  rw [taylor_algebraMap, map_pow]

private theorem cochainRegular (hX : ∀ a, IsSMulRegular (X.obj a) hs) (n : ℕ) (i : ℤ) :
    IsSMulRegular (((RC).obj (A X)).X i) (power n) := by
  intro x y he
  apply IsSMulRegular.pow n (regular hs X hX i)
  exact (action (X := X) n i x).symm.trans (he.trans (action (X := X) n i y))

private theorem quotients (X : Nerve) (n : ℕ) :
    PrincipalTensor.IsQuotient (power n) ((RC).map (Amap ((reductions hs X).π.app (op n)))) := by
  intro i
  obtain ⟨hsur, hk⟩ := cochain_quotient hs X n i
  refine ⟨hsur, fun x => (hk x).trans (exists_congr fun y => ?_)⟩
  exact iff_of_eq (congrArg (· = x) (action (X := X) n i y).symm)

/-- Underlying complexes of the actual Ŝ-algebra tower, restricted to ℋ. -/
@[expose] def powers (X : Nerve) : ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{0} Habiro) :=
  tower hs X ⋙ AC ⋙ RC ⋙ Q

/-- The identification respects every transition map. -/
def powersIso (hX : ∀ a, IsSMulRegular (X.obj a) hs) :
    taylorTower.obj (Q.obj ((RC).obj (A X))) ≅ powers X :=
  NatIso.ofComponents (fun n => PrincipalTensor.derived (power n.unop)
    (powerRegular n.unop) (cochainRegular hX n.unop) (quotients X n.unop))
    (fun {m n} f => by
      have h : Amap ((reductions hs X).π.app m) ≫ Amap ((tower hs X).map f) =
          Amap ((reductions hs X).π.app n) :=
        ((AC).map_comp _ _).symm.trans (congrArg (AC).map ((reductions hs X).w f))
      exact PrincipalTensor.derived_natural _ _ (powerRegular _) (powerRegular _)
        (cochainRegular hX _) (cochainRegular hX _) (quotients X _) (quotients X _)
        _ (projection_natural f) ((RC).map (Amap ((tower hs X).map f)))
        (((RC).map_comp _ _).symm.trans (congrArg (RC).map h)))

theorem powersIso_unit (hX : ∀ a, IsSMulRegular (X.obj a) hs) (n : ℕᵒᵖ) :
    ((τ).obj (Q.obj ((RC).obj (A X)))).map ((ι₀).map (PrincipalTensor.quotient (power n.unop))) ≫
      (powersIso hX).hom.app n =
      (derivedTensorProductRightUnitorIso (Q.obj ((RC).obj (A X)))).hom ≫
        Q.map ((RC).map (Amap ((reductions hs X).π.app n))) :=
  PrincipalTensor.derived_unit _ (powerRegular _) (cochainRegular hX _) (quotients X _)

/-- The algebra map at every power gives the expected map of the derived
quotients, simultaneously with the transition maps. -/
theorem powersIso_natural {Y : Nerve} (hX : ∀ a, IsSMulRegular (X.obj a) hs)
    (hY : ∀ a, IsSMulRegular (Y.obj a) hs) (f : X ⟶ Y) (n : ℕᵒᵖ) :
    (taylorTower.map (Q.map ((RC).map (Amap f)))).app n ≫ (powersIso hY).hom.app n =
      (powersIso hX).hom.app n ≫ Q.map ((RC).map (Amap ((changeTower hs f).app n))) := by
  have h : (RC).map (Amap ((reductions hs X).π.app n)) ≫
        (RC).map (Amap ((changeTower hs f).app n)) =
      (RC).map (Amap f) ≫ (RC).map (Amap ((reductions hs Y).π.app n)) := by
    have he := congrArg (AC ⋙ RC).map (reductions_natural hs f n)
    exact ((AC ⋙ RC).map_comp _ _).symm.trans (he.trans ((AC ⋙ RC).map_comp _ _))
  exact PrincipalTensor.derived_left _ (powerRegular _) (cochainRegular hX _) (cochainRegular hY _)
    (quotients X _) (quotients Y _) _ _ h

end Masullo.Complete.EInfinity.AbsoluteTaylor
