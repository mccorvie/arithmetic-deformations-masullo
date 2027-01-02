module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineCoefficientAlgebras
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_ReindexStrictLegs
import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_Realization

/-!
# Totalizing a tower of structure algebras

Paper: Complete II.3.8.2.1, p. 208. For a tower with surjective restrictions
at every object, the string replacement commutes with its limit. Its
alternating cochains have acyclic rows. The resulting cone is limiting
in the quasicategory of derived commutative algebras.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open Masullo.ADIV.SmallModel CrystallineCoefficientAlgebras
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.SectionLimit
open SSet SSet.HomotopyCategory
open scoped Simplicial
attribute [local instance] uliftCategory
open Holim SectionLimit.Reindex Masullo.Roos
attribute [local instance] HasDerivedCategory.standard

variable {R I : Type} [CommRing R] [SmallCategory I]
  (D : ℕᵒᵖ ⥤ I ⥤ CommAlgCat.{0} R)

local notation "Alg" => (CommAlgCat R : Type 1)
local notation "U" => smallReplacement I R
local notation "T" => D ⋙ U
local notation "C" => Functor.mapCone (U) (limit.cone D)
local notation "F" => totalAlgebras R
local notation "A" => TotalLoc.derivedAlgebras (CommRingCat.of R)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "AC" => affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1)

section

private def stringLimit : IsLimit (C) := by
  have : PreservesLimitsOfShape ℕᵒᵖ (CategoryTheory.forget (Alg)) :=
    inferInstanceAs (PreservesLimitsOfShape ℕᵒᵖ
      ((commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙ Under.forget _ ⋙ forget CommRingCat))
  refine evaluationJointlyReflectsLimits _ fun a => ?_
  have := reflectsLimit_of_reflectsIsomorphisms ((T) ⋙ (evaluation SimplexCategory (Alg)).obj a)
    (CategoryTheory.forget (Alg))
  apply isLimitOfReflects (CategoryTheory.forget (Alg))
  refine ((Types.isLimit_iff _).2 fun y hy => ?_).some
  have hs (s : Fin (a.len+1) ⥤ I) :
      ∃! x : (limit D).obj (s.obj (Fin.last a.len)), ∀ n,
        ((limit.π D n).app (s.obj (Fin.last a.len))).hom x = y n s := by
    let G := (evaluation I (Alg)).obj (s.obj (Fin.last a.len)) ⋙ CategoryTheory.forget (Alg)
    exact (Types.isLimit_iff _).mp ⟨isLimitOfPreserves G (limit.isLimit D)⟩
      (fun n => y n s) (fun t => congrFun (hy t) s)
  choose x hx hu using hs
  exact ⟨x, fun n => funext fun s => hx s n,
    fun z hz => funext fun s => hu s (z s) (fun n => congrFun (hz n) s)⟩

private theorem extendSurjective {X Y : CochainComplex (ModuleCat.{0} R) ℕ} (f : X ⟶ Y)
    (h : ∀ n, Function.Surjective (f.f n).hom) (i : ℤ) :
    Function.Surjective ((extendMap f upN).f i).hom := by
  apply (ModuleCat.epi_iff_surjective _).mp
  by_cases hi : ∃ n, (upN).f n = i
  · obtain ⟨n, hn⟩ := hi
    rw [extendMap_f f upN hn]
    have : Epi (f.f n) := (ModuleCat.epi_iff_surjective _).mpr (h n)
    infer_instance
  · exact (Y.isZero_extend_X upN i (fun n hn => hi ⟨n, hn⟩)).epi _

private theorem acyclic (h : ∀ (n : ℕ) i,
    Function.Surjective ((D.map (homOfLE n.le_succ).op).app i).hom) (d : ℤ) :
    RoAcyclic (((T) ⋙ AC) ⋙ HomologicalComplex.eval _ _ d) := by
  apply SurjectiveTower.vanishing
  intro n
  apply extendSurjective ((affineCochains R).map ((T).map (homOfLE n.le_succ).op)) _ d
  intro k y
  choose x hx using fun s : Fin (k+1) ⥤ I => h n (s.obj (Fin.last k)) (y s)
  exact ⟨x, funext hx⟩

end

/-- The coherent algebra cone of precision projections. -/
@[expose] def towerCone : join Δ[0] (nerve (ULift.{1} ℕᵒᵖ)) ⟶ (A).obj :=
  lifted (T) (C) (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (F).functor

theorem towerCone_base :
    join.inr _ _ ≫ towerCone D = nerveMap (ULift.downFunctor ⋙ T) ≫ (F).functor :=
  lifted_base (T) (C) (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (F).functor

theorem towerCone_tip : tip (towerCone D) = derivedAlgebra (strings (limit D)) :=
  lifted_tip (T) (C) (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (F).functor

theorem towerCone_leg (n : ℕᵒᵖ) :
    eqToHom (congrArg HomotopyCategory.mk (towerCone_tip D).symm) ≫
      Reindex.leg (F).functor (towerCone D) (towerCone_base D) (ULift.up n) =
      homMk (derivedMap ((U).map (limit.π D n))) :=
  lifted_leg (T) (C) (CategoryTheory.Equivalence.refl : ULift.{1} ℕᵒᵖ ≌ _) (F).functor (ULift.up n)

/-- Degreewise surjectivity on the diagram suffices for the cone to be
a limit after totalization, including all its higher simplices. -/
theorem towerCone_limit (h : ∀ (n : ℕ) i,
    Function.Surjective ((D.map (homOfLE n.le_succ).op).app i).hom) :
    IsLimitCone (towerCone D) := by
  have := RelativeTower.preserveAC (R := R) (J := ℕᵒᵖ)
  have hd := RowLimit.realized_limit (T) (C) (AC)
    (isLimitOfPreserves (AC) (stringLimit D)) (acyclic D h) 0
    (fun i hi j => ((affineCochains R).obj ((T).obj j)).isZero_extend_X upN i
      (by intro m hm; rw [ComplexShape.embeddingUpNat_f] at hm; omega))
  have hl := (F).limit_of_complex (totalNormalization R) (AC)
    RelativeTower.alternatingProjection RelativeTower.alternatingProjection_quasiIso
    (RowLimit.strict (T) (C)) hd
  unfold towerCone lifted
  change IsLimitCone (join.map (𝟙 Δ[0]) (𝟙 (nerve (ULift.{1} ℕᵒᵖ))) ≫ _)
  rw [join.map_id, Category.id_comp]
  exact hl

end Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra
