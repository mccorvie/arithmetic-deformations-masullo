module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_AffineUnit

/-!
# The augmentation of a constant cosimplicial group

The successive differentials of its alternating complex sum to the identity.
This contracts the positive degrees and exhibits the single object model.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Marked

open CategoryTheory Category Limits Simplicial AlgebraicTopology
open HomologicalComplex CochainComplex NearbyCech NearbyRoof NearbyLaurent
open ComplexShape (embeddingUpNat)

universe u

variable (G : AddCommGrpCat.{u})

local notation "Y" => Functor.obj (Functor.const SimplexCategory) G
local notation "K" => Functor.obj (alternatingCofaceMapComplex _) (Y)

private theorem diff_sum (n : ℕ) :
    (show G ⟶ G from (K).d n (n + 1)) + (show G ⟶ G from (K).d (n + 1) (n + 2)) = 𝟙 G := by
  rw [Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d (Y) n,
    Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d (Y) (n + 1)]
  simp only [AlternatingCofaceMapComplex.objD, CosimplicialObject.δ, Functor.const_obj_map]
  rw [Fin.sum_univ_succ (n := n + 2)]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_smul, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib]
  abel

theorem closed : 𝟙 G ≫ (K).d 0 1 = 0 :=
  coface_cocycle (Y) (𝟙 G) rfl

private theorem quasiIso_zero :
    QuasiIso ((fromSingle₀Equiv (K) G).symm ⟨𝟙 G, closed G⟩) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · have he : (show G ⟶ G from ((fromSingle₀Equiv (K) G).symm ⟨𝟙 G, closed G⟩).f 0) = 𝟙 G :=
        fromSingle₀Equiv_symm_apply_f_zero (C := (K)) _ _
      constructor
      · refine (ShortComplex.ab_exact_iff _).mpr fun x _ => ⟨x, ?_⟩
        exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom he) x
      · exact (congrArg (fun f => Mono f) he).mpr inferInstance
    all_goals rfl
  | succ n =>
    refine (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ n)).mpr ?_
    refine (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)).mpr ?_
    refine (ShortComplex.ab_exact_iff _).mpr fun x hx => ⟨x, ?_⟩
    let d (n : ℕ) : G ⟶ G := (K).d n (n + 1)
    have h : d n x + d (n + 1) x = (x : G) :=
      DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (diff_sum G n)) x
    have h₀ : d (n + 1) x = 0 := hx
    rw [h₀, add_zero] at h
    exact h

/-- The canonical map into constant alternating cochains. -/
@[expose] def constantInclusion : (singleFunctor _ 0).obj G ⟶ (K).extend embeddingUpNat :=
  zeroSection (K) (𝟙 G) (closed G)

theorem quasiIso_constantInclusion : QuasiIso (constantInclusion G) :=
  quasiIso_comp _ _ (hφ := inferInstance) (hφ' := (quasiIso_extendMap_iff _ _).mpr (quasiIso_zero G))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Marked
