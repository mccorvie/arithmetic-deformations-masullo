module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Positive
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Augmentation
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Passing from the right derived functors to the actual resolution

Restriction to nonnegative indices gives an injective resolution of
the original object. Left exactness deals with degree zero separately.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open ModMuBypass.Coefficient

attribute [local instance] HasDerivedCategory.standard
variable {A B : Type 2} [Category.{1} A] [Category.{1} B] [Abelian A] [Abelian B]

local notation "cc" => ComplexShape.up ℤ
local notation "nn" => ComplexShape.up ℕ
local notation "emb" => embeddingUpNat

section

variable (U : A ⥤ B) [U.Additive] [PreservesFiniteLimits U]
  {K L : CochainComplex A ℤ} [K.IsStrictlyGE 0] [L.IsStrictlyGE 0]

private theorem left_at (i : ℤ) (hi : i ≤ 0) :
    U.PreservesLeftHomologyOf ((shortComplexFunctor A cc i).obj K) :=
  U.preservesLeftHomology_of_zero_f _ ((K.isZero_of_isStrictlyGE 0 ((cc).prev i)
    (by simp; omega)).eq_of_src _ _)

/-- Left exactness preserves isomorphism on homology up to degree zero
for nonnegative complexes. -/
theorem quasiIsoAt_nonpositive (u : K ⟶ L) [QuasiIso u] (i : ℤ) (hi : i ≤ 0) :
    QuasiIsoAt ((U.mapHomologicalComplex cc).map u) i := by
  have := left_at U (K := K) i hi
  have := left_at U (K := L) i hi
  have := (quasiIsoAt_iff u i).mp inferInstance
  refine ⟨?_⟩
  exact ShortComplex.quasiIso_map_of_preservesLeftHomology
    (F := U) ((shortComplexFunctor A cc i).map u)

end

section

variable {X : A} {I : CochainComplex A ℤ} [I.IsStrictlyGE 0]
  [∀ n, Injective (I.X n)] (u : (single A cc 0).obj X ⟶ I) [QuasiIso u]

private def natInclusion : (single A nn 0).obj X ⟶ I.restriction emb :=
  (embeddingUpNat.extendFunctor A).preimage
    ((extendSingleIso emb X 0 0 (by simp)).hom ≫ u ≫ inv (I.ιStupidTrunc emb))

private theorem natInclusion_quasiIso : QuasiIso (natInclusion u) := by
  rw [← quasiIso_extendMap_iff _ emb]
  change QuasiIso ((embeddingUpNat.extendFunctor A).map ((embeddingUpNat.extendFunctor A).preimage _))
  rw [Functor.map_preimage]
  infer_instance

private def natResolution : InjectiveResolution X where
  cocomplex := I.restriction emb
  injective n := ‹∀ i, Injective (I.X i)› (embeddingUpNat.f n)
  ι := natInclusion u
  quasiIso := natInclusion_quasiIso u

end

variable {R : Type 1} [CommRing R] (p : ℕ) (a : ℕ → R)
local notation "M" => (ModuleCat R : Type 2)

/-- Test the resolution using the ordinary positive right derived functors. -/
theorem almostOnResolution_of_rightDerived [EnoughInjectives A]
    (hrec : ∀ n, ∃ b, a n = ((p : R) + b * a (n+1)) * a (n+1))
    (U : A ⥤ M) [U.Additive] [PreservesFiniteLimits U] (X : A)
    (h : ∀ n : ℕ, 0 < n → AlmostGroup p a ((U.rightDerived n).obj X)) :
    AlmostOnResolution p a U X := by
  intro I hI hi u hu
  refine almost_map_of_positive p a hrec _ (quasiIsoAt_nonpositive U u) ?_ ?_
  · intro i hi
    apply StacksDraft.TotalComplexQuasiIso.isZero_homology_of_isZero_X
    exact U.map_isZero (CochainComplex.isZero_of_isStrictlyLE ((single A cc 0).obj X) 0 i hi)
  · intro i hi
    let Y : CochainComplex M ℤ := (U.mapHomologicalComplex cc).obj I
    have : Y.IsStrictlyGE 0 := by
      rw [CochainComplex.isStrictlyGE_iff]
      exact fun j hj => U.map_isZero (I.isZero_of_isStrictlyGE 0 j hj)
    let e := (homologyFunctor M cc i).mapIso (asIso (Y.ιStupidTrunc emb)).symm
    let d := (Y.restriction emb).extendHomologyIso emb (show embeddingUpNat.f i.toNat = i
      from Int.toNat_of_nonneg hi.le)
    let j := (natResolution u).isoRightDerivedObj U i.toNat
    exact AlmostGroup.of_iso p a (e ≪≫ d ≪≫ j.symm) (h _ (by omega))
