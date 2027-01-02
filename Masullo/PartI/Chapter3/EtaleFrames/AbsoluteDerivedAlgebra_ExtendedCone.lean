module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_SiteLimit

/-!
# The algebra limit of the scalar-extended quotients

Paper: Complete I.3.5.1.1, p. 98. The extension does not change the surjectivity of the transition maps.
This lets us construct the limit in derived commutative algebras over Ŝ.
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


local notation "H₀" => algebraMap S Habiro h
local notation "HN" => (SimplexCategory ⥤ (CommAlgCat Habiro : Type 1))


variable (X : HN)
local notation "T" => extendTower X
local notation "L" => limit.cone T

private theorem onto (r : ℕ) (a : SimplexCategory) :
    Function.Surjective (((T).map (homOfLE (Nat.le_succ r)).op).app a).hom := by
  intro y
  obtain ⟨x, hx⟩ := project_surj H₀ r (X.obj a) y
  refine ⟨(project H₀ (r+1) (X.obj a)).hom x, ?_⟩
  have e := congrArg (fun z => z.hom x) (project_change H₀ (Nat.le_succ r) (𝟙 (X.obj a)))
  exact e.trans hx

private theorem extendedAcyclic (i : ℤ) :
    RoAcyclic (((T) ⋙ AC) ⋙ HomologicalComplex.eval _ _ i) := by
  apply SurjectiveTower.vanishing
  intro r y
  rcases lt_or_ge i 0 with h|h
  · have ht := ModuleCat.isZero_iff_subsingleton.mp
      (((affineCochains Sh).obj ((T).obj (op r))).isZero_extend_X upN i (by
        intro j hj
        rw [ComplexShape.embeddingUpNat_f] at hj
        omega))
    exact ⟨0, ht.elim _ _⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  obtain ⟨z, rfl⟩ := (Masullo.ADII.Hab.PrimePower.CosimplicialCup.cochain ((T).obj (op r)) n).surjective y
  obtain ⟨x, rfl⟩ := onto X r ⦋n⦌ z
  let f := (T).map (homOfLE (Nat.le_succ r)).op
  exact ⟨Masullo.ADII.Hab.PrimePower.CosimplicialCup.cochain ((T).obj (op (r+1))) n x, Amap_cochain _ f n x⟩

/-- The cone induced by the actual power projections. -/
@[expose] def extendedCone : join Δ[0] (nerve (ULift.{1} ℕᵒᵖ)) ⟶ (DSh).obj :=
  lifted T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor

theorem extendedCone_base :
    join.inr _ _ ≫ extendedCone X = nerveMap (ULift.downFunctor ⋙ T) ≫ (U).functor :=
  lifted_base T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor

theorem extendedCone_tip :
    tip (extendedCone X) = algebra (extendedLimit X) :=
  lifted_tip T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor

theorem extendedCone_leg (n : ℕ) :
    eqToHom (congrArg HomotopyCategory.mk (extendedCone_tip X).symm) ≫
      leg (U).functor (extendedCone X) (extendedCone_base X) (ULift.up (op n)) =
      res (limit.π T (op n)) :=
  lifted_leg T L (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (U).functor (ULift.up (op n))

theorem extendedCone_limit : IsLimitCone (extendedCone X) := by
  have := preserveAC (J := ℕᵒᵖ)
  have hd := RowLimit.realized_limit T L AC
    (isLimitOfPreserves (AC) (limit.isLimit T)) (extendedAcyclic X) 0
    (fun i hi j => ((affineCochains Sh).obj ((T).obj j)).isZero_extend_X upN i
      (by intro m hm; rw [ComplexShape.embeddingUpNat_f] at hm; omega))
  have hl := (U).limit_of_complex AbsoluteTaylor.normalization AC alternatingProjection
    alternatingProjection_quasiIso (RowLimit.strict T L) hd
  unfold extendedCone lifted
  change IsLimitCone (join.map (𝟙 Δ[0]) (𝟙 (nerve (ULift.{1} ℕᵒᵖ))) ≫ _)
  rw [join.map_id, Category.id_comp]
  exact hl


end Masullo.Complete.EInfinity.AbsoluteTaylor
