module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_Realization

/-!
# The algebra limit at varying precision

Paper: Complete I.3.5.4.1, p. 106. The homotopy limit of algebras is computed on
the actual compatible quotient cones. Identify every leg after applying the nerve.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTower

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

variable {R : Type} [CommRing R]
local notation "RS" => CommRingCat.of R
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1) ⋙ Q)
local notation "DR" => TotalLoc.derivedAlgebras RS
local notation "forgetA" => algebraToDerived RS

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Holim SectionLimit.Reindex Masullo.Roos
local notation "AC" => (affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1))
local notation "U" => universal R


local notation "valA" X:max => HomotopyCategory.mk (algebra X)
local notation "res" f:max => homMk (arrow f)


/-- Complete at a sequence of precisions by inverse limit. -/
@[expose] def complete (t : Precision R) : Nerve ⥤ (Nerve) := family t ⋙ lim

variable (t : Precision R) (X : SimplexCategory ⥤ CommAlgCat.{0} R)
local notation "T" => stages t X
local notation "L" => limit.cone T

/-- The map realizing the full family of quotients. -/
def completionMap : X ⟶ (complete t).obj X := limit.lift T (projections t X)

theorem completionMap_π (n : ℕᵒᵖ) :
    completionMap t X ≫ limit.π T n = projectAt t X n.unop :=
  limit.lift_π _ _

theorem completionMap_natural {X Y : Nerve} (f : X ⟶ Y) :
    f ≫ completionMap t Y = completionMap t X ≫ (complete t).map f := by
  apply limit.hom_ext
  intro n
  change (f ≫ _) ≫ limit.π (stages t Y) n =
    (completionMap t X ≫ limMap (mapStages t f)) ≫ limit.π (stages t Y) n
  erw [Category.assoc, completionMap_π, Category.assoc, limMap_π, ← Category.assoc,
    completionMap_π, project_natural]

/-- Natural unit of completion on all input algebras. -/
@[expose] def completionUnit : 𝟭 _ ⟶ complete t where
  app := completionMap t
  naturality _ _ f := completionMap_natural t f

private theorem stageAcyclic (i : ℤ) :
    RoAcyclic (((T) ⋙ AC) ⋙ HomologicalComplex.eval _ _ i) := by
  apply SurjectiveTower.vanishing
  intro n y
  let f := (homOfLE (Nat.le_succ n)).op
  obtain ⟨x, hx⟩ := (stage_quotient t X n i).1 y
  have h := (projections t X).w f
  have e : Amap ((projections t X).π.app (op (n+1))) ≫ Amap ((T).map f) =
      Amap ((projections t X).π.app (op n)) :=
    ((AC).map_comp _ _).symm.trans (congrArg (AC).map h)
  exact ⟨(Amap ((projections t X).π.app (op (n+1)))).f i x,
    (ConcreteCategory.congr_hom (congr_hom e i) x).trans hx⟩

/-- The cone induced by the actual precision projections. -/
@[expose] def precisionCone : join Δ[0] (nerve (ULift.{1} ℕᵒᵖ)) ⟶ (DR).obj :=
  lifted T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor

theorem precisionCone_base :
    join.inr _ _ ≫ precisionCone t X = nerveMap (ULift.downFunctor ⋙ T) ≫ (U).functor :=
  lifted_base T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor

theorem precisionCone_tip :
    tip (precisionCone t X) = algebra (((complete t).obj X)) :=
  lifted_tip T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor

theorem precisionCone_leg (n : ℕ) :
    eqToHom (congrArg HomotopyCategory.mk (precisionCone_tip t X).symm) ≫
      leg (U).functor (precisionCone t X) (precisionCone_base t X) (ULift.up (op n)) =
      res (limit.π T (op n)) :=
  lifted_leg T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor (ULift.up (op n))

theorem precisionCone_limit : IsLimitCone (precisionCone t X) := by
  have := preserveAC (R := R) (J := ℕᵒᵖ)
  have hd := RowLimit.realized_limit T L AC
    (isLimitOfPreserves (AC) (limit.isLimit T)) (stageAcyclic t X) 0
    (fun i hi j => ((affineCochains R).obj ((T).obj j)).isZero_extend_X upN i
      (by intro m hm; rw [ComplexShape.embeddingUpNat_f] at hm; omega))
  have hl := (U).limit_of_complex (normalizedFamily R) AC alternatingProjection
    (alternatingProjection_quasiIso (R := R)) (RowLimit.strict T L) hd
  unfold precisionCone lifted
  change IsLimitCone (join.map (𝟙 Δ[0]) (𝟙 (nerve (ULift.{1} ℕᵒᵖ))) ≫ _)
  rw [join.map_id, Category.id_comp]
  exact hl



end Masullo.Complete.EInfinity.RelativeTower
