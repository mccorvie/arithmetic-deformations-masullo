module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Tower

/-!
# The power tower as a limit of coherent algebras

Paper: Complete I.3.5.1.1 and I.3.5.2.2, pp. 98–100.
Use the actual algebra maps of reduction at every power. Equivalences
are detected on the alternating cochains.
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


variable (t : Sh) (X : Nerve)
local notation "T" => tower t X
local notation "L" => limit.cone T

private theorem powerAcyclic (i : ℤ) :
    RoAcyclic (((T) ⋙ AC) ⋙ HomologicalComplex.eval _ _ i) := by
  apply SurjectiveTower.vanishing
  intro n y
  let f := (homOfLE (Nat.le_succ n)).op
  obtain ⟨x, hx⟩ := (cochain_quotient t X n i).1 y
  have h := (reductions t X).w f
  have e : Amap ((reductions t X).π.app (op (n+1))) ≫ Amap ((T).map f) =
      Amap ((reductions t X).π.app (op n)) :=
    ((AC).map_comp _ _).symm.trans (congrArg (AC).map h)
  exact ⟨(Amap ((reductions t X).π.app (op (n+1)))).f i x,
    (ConcreteCategory.congr_hom (congr_hom e i) x).trans hx⟩

/-- The cone induced by the actual power projections. -/
@[expose] def powerCone : join Δ[0] (nerve (ULift.{1} ℕᵒᵖ)) ⟶ (DSh).obj :=
  lifted T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor

theorem powerCone_base :
    join.inr _ _ ≫ powerCone t X = nerveMap (ULift.downFunctor ⋙ T) ≫ (U).functor :=
  lifted_base T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor

theorem powerCone_tip :
    tip (powerCone t X) = algebra (completed t X) :=
  lifted_tip T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor

theorem powerCone_leg (n : ℕ) :
    eqToHom (congrArg HomotopyCategory.mk (powerCone_tip t X).symm) ≫
      leg (U).functor (powerCone t X) (powerCone_base t X) (ULift.up (op n)) =
      res (limit.π T (op n)) :=
  lifted_leg T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor (ULift.up (op n))

theorem powerCone_limit : IsLimitCone (powerCone t X) := by
  have := preserveAC (J := ℕᵒᵖ)
  have hd := RowLimit.realized_limit T L AC
    (isLimitOfPreserves (AC) (limit.isLimit T)) (powerAcyclic t X) 0
    (fun i hi j => ((affineCochains Sh).obj ((T).obj j)).isZero_extend_X upN i
      (by intro m hm; rw [ComplexShape.embeddingUpNat_f] at hm; omega))
  have hl := (U).limit_of_complex AbsoluteTaylor.normalization AC alternatingProjection
    alternatingProjection_quasiIso (RowLimit.strict T L) hd
  unfold powerCone lifted
  change IsLimitCone (join.map (𝟙 Δ[0]) (𝟙 (nerve (ULift.{1} ℕᵒᵖ))) ≫ _)
  rw [join.map_id, Category.id_comp]
  exact hl


end Masullo.Complete.EInfinity.AbsoluteTaylor
