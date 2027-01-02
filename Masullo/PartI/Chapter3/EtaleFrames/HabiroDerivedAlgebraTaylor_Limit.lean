module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Comparison
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraSite_EvaluatedResolution
public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.SurjectiveTower

/-!
# The Taylor limit in commutative algebras

Paper: Complete I.3.2.1.4, p. 85. A single algebra cone realizes all
power projections. The proof uses the surjectivity of the transition
maps on cochains, including in negative degrees.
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

variable (X : Nerve)
local notation "T" => tower H X
local notation "L" => limit.cone T

private theorem powerAcyclic (i : ℤ) :
    RoAcyclic (((T) ⋙ AC) ⋙ HomologicalComplex.eval _ _ i) := by
  apply SurjectiveTower.vanishing
  intro n y
  let f := (homOfLE (Nat.le_succ n)).op
  obtain ⟨x, hx⟩ := (cochain_quotient H X n i).1 y
  have h := (reductions H X).w f
  have e : Amap ((reductions H X).π.app (op (n+1))) ≫ Amap ((T).map f) =
      Amap ((reductions H X).π.app (op n)) :=
    ((AC).map_comp _ _).symm.trans (congrArg (AC).map h)
  exact ⟨(Amap ((reductions H X).π.app (op (n+1)))).f i x,
    (ConcreteCategory.congr_hom (congr_hom e i) x).trans hx⟩

/-- The cone induced by the actual power projections. -/
@[expose] def taylorAlgebraCone : join Δ[0] (nerve (ULift.{1} ℕᵒᵖ)) ⟶ (DH).obj :=
  lifted T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor

theorem taylorAlgebraCone_base :
    join.inr _ _ ≫ taylorAlgebraCone X = nerveMap (ULift.downFunctor ⋙ T) ≫ (U).functor :=
  lifted_base T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor

theorem taylorAlgebraCone_tip :
    tip (taylorAlgebraCone X) = algebraOf U (taylorNerveLimit X) :=
  lifted_tip T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor

theorem taylorAlgebraCone_leg (n : ℕ) :
    eqToHom (congrArg HomotopyCategory.mk (taylorAlgebraCone_tip X).symm) ≫
      leg (U).functor (taylorAlgebraCone X) (taylorAlgebraCone_base X) (ULift.up (op n)) =
      res (limit.π T (op n)) :=
  lifted_leg T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor (ULift.up (op n))

theorem taylorAlgebraCone_limit : IsLimitCone (taylorAlgebraCone X) := by
  have := preserveAC (J := ℕᵒᵖ)
  have hd := RowLimit.realized_limit T L AC
    (isLimitOfPreserves (AC) (limit.isLimit T)) (powerAcyclic X) 0
    (fun i hi j => ((affineCochains Habiro).obj ((T).obj j)).isZero_extend_X upN i
      (by intro m hm; rw [ComplexShape.embeddingUpNat_f] at hm; omega))
  have hl := (U).limit_of_complex HabiroFamily.normalization AC alternatingProjection
    alternatingProjection_quasiIso (RowLimit.strict T L) hd
  unfold taylorAlgebraCone lifted
  change IsLimitCone (join.map (𝟙 Δ[0]) (𝟙 (nerve (ULift.{1} ℕᵒᵖ))) ≫ _)
  rw [join.map_id, Category.id_comp]
  exact hl

end Masullo.Complete.EInfinity.HabiroFamily
