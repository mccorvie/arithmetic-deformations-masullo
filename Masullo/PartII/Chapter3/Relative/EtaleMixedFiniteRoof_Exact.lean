module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Stages

/-!
# Acyclicity of the augmented resolution
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [PartialOrder J] {R S : Type u} [CommRing R] [CommRing S]

section

variable {C : Type*} [Category* C] [Abelian C]

/-- An exact pair stays exact after precomposition by an epimorphism and
postcomposition by a monomorphism. -/
theorem exact_pair {W X Y Z T : C} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (d : Z ⟶ T)
    [Epi a] [Mono d] (w : b ≫ c = 0) (h : (ShortComplex.mk b c w).Exact)
    (u : (a ≫ b) ≫ c ≫ d = 0) : (ShortComplex.mk (a ≫ b) (c ≫ d) u).Exact := by
  let S := ShortComplex.mk b (c ≫ d) (by rw [← Category.assoc, w, zero_comp])
  let f : ShortComplex.mk b c w ⟶ S :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) d ((Category.id_comp _).trans (Category.comp_id _).symm)
      (Category.id_comp _)
  let g : ShortComplex.mk (a ≫ b) (c ≫ d) u ⟶ S :=
    ShortComplex.homMk a (𝟙 _) (𝟙 _) (Category.comp_id _).symm
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  have : Epi f.τ₁ := inferInstanceAs (Epi (𝟙 X))
  have : IsIso f.τ₂ := inferInstanceAs (IsIso (𝟙 Y))
  have : Mono f.τ₃ := inferInstanceAs (Mono d)
  have : Epi g.τ₁ := inferInstanceAs (Epi a)
  have : IsIso g.τ₂ := inferInstanceAs (IsIso (𝟙 Y))
  have : Mono g.τ₃ := inferInstanceAs (Mono (𝟙 T))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono g).mpr
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).mp h)

open HomologicalComplex

/-- A map supported at the initial term is a quasi-isomorphism if its
component there is a kernel and the remaining sequence is exact. -/
theorem resolution_quasi {K L : CochainComplex C ℕ} (f : K ⟶ L)
    (hz : ∀ n : ℕ, IsZero (K.X (n+1))) (w : f.f 0 ≫ L.d 0 1 = 0)
    (h : (ShortComplex.mk _ _ w).Exact) (hm : Mono (f.f 0))
    (he : ∀ n : ℕ, L.ExactAt (n+1)) : QuasiIso f := by
  refine ⟨fun n ↦ ?_⟩
  cases n with
  | succ n => exact (quasiIsoAt_iff_exactAt f _ (ExactAt.of_isZero (hz n))).mpr (he n)
  | zero =>
    have e := (IsZero.eq_of_tgt (hz 0) (K.d 0 1) 0)
    have : IsIso (K.iCycles 0) := by
      have hi := K.cyclesIsKernel 0 1 (by simp)
      have c := KernelFork.IsLimit.lift' hi (𝟙 _) (by simp [e])
      obtain ⟨p, hp⟩ := c
      change p ≫ K.iCycles 0 = 𝟙 _ at hp
      exact ⟨p, (cancel_mono (K.iCycles 0)).mp (by rw [Category.assoc, hp,
        Category.comp_id, Category.id_comp]), hp⟩
    have hcyc : IsIso (cyclesMap f 0) := by
      let i := IsLimit.conePointUniqueUpToIso h.fIsKernel (L.cyclesIsKernel 0 1 (by simp))
      suffices cyclesMap f 0 = K.iCycles 0 ≫ i.hom by rw [this]; infer_instance
      rw [← cancel_mono (L.iCycles 0), cyclesMap_i, Category.assoc]
      exact congrArg (K.iCycles 0 ≫ ·)
        (IsLimit.conePointUniqueUpToIso_hom_comp h.fIsKernel
          (L.cyclesIsKernel 0 1 (by simp)) WalkingParallelPair.zero).symm
    have : IsIso (K.homologyπ 0) := K.isoHomologyπ₀.isIso_hom
    have : IsIso (L.homologyπ 0) := L.isoHomologyπ₀.isIso_hom
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have : IsIso (K.homologyπ 0 ≫ homologyMap f 0) := by
      rw [homologyπ_naturality]
      infer_instance
    exact IsIso.of_isIso_comp_left (K.homologyπ 0) _

end

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
