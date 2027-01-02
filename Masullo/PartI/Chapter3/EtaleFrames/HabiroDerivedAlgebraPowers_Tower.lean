module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Completed
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraPowers_Comparison
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.TaylorNatural

/-!
# The finite levels of the Taylor algebra limit

Paper: Complete I.3.2.1.4, p. 85. Identify the whole strict quotient
tower, including every transition, with the derived quotient tower of
the same cosimplicial algebra's total complex.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.HabiroFamily

open CategoryTheory Limits Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals PairedSite RawSitePullback
open PrimePower PrimePower.SiteProduct PrimePower.CosimplicialCup TaylorNatural SiteMultiplication
open Masullo.Complete.UncompletedCrystalline
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open Masullo.ADIV.PrimeComparison
open SSet SSet.HomotopyCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "HH" => CommRingCat.of Habiro
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat Habiro : Type 1)
local notation "U" => universal
local notation "forgetA" => algebraToDerived HH
local notation "valA" X:max => HomotopyCategory.mk (algebraOf U X)
local notation "res" f:max => homMk (algebraMapOf U f)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1) ⋙ Q)


open Holim SectionLimit.Reindex PrincipalTower Masullo.Roos
local notation "DH" => TotalLoc.derivedAlgebras HH
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "AC" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1))

local notation "Taylor" => taylorCompletionFunctor
local notation "ιD" => DerivedCategory.Plus.ι
open TaylorGlobal
local notation "cmp" => SiteMultiplication.charts

open CochainComplex.DerivedTensor
local notation "H₀" => ModuleCat.of Habiro Habiro
local notation "ι₀" => DerivedCategory.singleFunctor (ModuleCat Habiro) 0
local notation "τ" => canonicalDerivedTensorProductFunctor Habiro
local notation "pT" => Hab.quotientTower (h ^ ·) h_pow_dvd_succ
local notation "power" s:max => algebraMap (Polynomial ℤ) Habiro (h ^ s)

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

variable {X : SimplexCategory ⥤ CommAlgCat.{0} Habiro}

private theorem cochainRegular (hX : ∀ a, IsSMulRegular (X.obj a) H) (n : ℕ) (i : ℤ) :
    IsSMulRegular ((A X).X i) (power n) := by
  rw [map_pow]
  exact IsSMulRegular.pow n (regular H X hX i)

private theorem quotients (X : Nerve) (n : ℕ) :
    PrincipalTensor.IsQuotient (power n) (Amap ((reductions H X).π.app (op n))) := by
  rw [map_pow]
  exact cochain_quotient H X n

/-- The computed tower in the derived category, using the very same
powers as the coherent diagram in algebras. -/
@[expose] def powerDiagram (X : Nerve) :
    ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{0} Habiro) :=
  tower H X ⋙ AC ⋙ Q

/-- Comparison of towers by the canonical map from derived to ordinary
tensor and the quotient isomorphism in every cochain degree. -/
def powerDiagramIso (hX : ∀ a, IsSMulRegular (X.obj a) H) :
    taylorTower.obj (Q.obj (A X)) ≅ powerDiagram X :=
  NatIso.ofComponents (fun n => PrincipalTensor.derived (power n.unop)
    (powerRegular n.unop) (cochainRegular hX n.unop) (quotients X n.unop))
    (fun {m n} f => by
      have h : Amap ((reductions H X).π.app m) ≫ Amap ((tower H X).map f) =
          Amap ((reductions H X).π.app n) :=
        ((AC).map_comp _ _).symm.trans (congrArg (AC).map ((reductions H X).w f))
      exact PrincipalTensor.derived_natural _ _ (powerRegular _) (powerRegular _)
        (cochainRegular hX _) (cochainRegular hX _) (quotients X _) (quotients X _)
        _ (projection_natural f) _ h)

/-- On every power, the projection of the original cochains is the
one induced by the ring quotient. -/
theorem powerDiagramIso_unit (hX : ∀ a, IsSMulRegular (X.obj a) H) (n : ℕᵒᵖ) :
    ((τ).obj (Q.obj (A X))).map ((ι₀).map (PrincipalTensor.quotient (power n.unop))) ≫
      (powerDiagramIso hX).hom.app n =
      (derivedTensorProductRightUnitorIso (Q.obj (A X))).hom ≫
        Q.map (Amap ((reductions H X).π.app n)) :=
  PrincipalTensor.derived_unit _ (powerRegular _) (cochainRegular hX _) (quotients X _)

end Masullo.Complete.EInfinity.HabiroFamily
