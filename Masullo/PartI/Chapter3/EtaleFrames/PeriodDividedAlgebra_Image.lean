module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodDividedAlgebra_Criterion

/-!
# Checking the correction on image complexes

Paper: Complete I.3.5.3.1, pp. 102–103. Use exactness of the image modulo the relevant power. The witness need only compute the kernel in the two adjacent degrees and lift incoming boundaries.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage

open CategoryTheory HomologicalComplex BarrattEccles Equiv External BEOperations

variable {R : CommRingCat.{0}} {r n : ℕ}
local notation "Op" r => Homogeneous (DGOperad.obj (BE R) r)
local notation "El" K => (Σ i : ℤ, ModuleCat.carrier (HomologicalComplex.X K i))

open Masullo.ADI.Scholze
namespace Integral
variable {A B : BEAlgebra R} {μ : R}

local notation "U" => etaObj μ B.X

open CategoryTheory.ShortComplex

/-- A chain model for the reduced image at one positive degree. -/
structure ImageTest (μ : R) (f : A ⟶ B) (n : ℤ) where
  K : CochainComplex (ModuleCat.{0} R) ℤ
  π : A.X ⟶ K
  onto : Function.Surjective (π.f n).hom
  vanish : K.ExactAt (n+1)
  kernel : ∀ i, ∀ x : A.X.X i, (π.f i).hom x = 0 ↔
    ∃ y : B.X.X i, μ^(n+1).toNat • y = (f.map.f i).hom x

namespace ImageTest

variable {f : A ⟶ B} {j : ℤ} (S : ImageTest μ f j)

theorem closed (hj : 0 < j+1) (x : A.X.X (j+1))
    (hx : Divides μ f (j+1+1) ((A.X.d (j+1) (j+1+1)).hom x)) :
    (S.K.d (j+1) (j+1+1)).hom ((S.π.f (j+1)).hom x) = 0 := by
  refine (ConcreteCategory.congr_hom (S.π.comm _ _) x).trans ?_
  apply (S.kernel _ _).mpr
  obtain ⟨y,hy⟩ := hx
  exact ⟨μ • y, by rw [← mul_smul, ← pow_succ,
    show (j+1).toNat + 1 = (j+1+1).toNat by omega]; exact hy⟩

include S in
theorem correct (hj : 0 < j+1) (x : A.X.X (j+1))
    (hx : Divides μ f (j+1+1) ((A.X.d (j+1) (j+1+1)).hom x)) :
    ∃ y : A.X.X j, Divides μ f (j+1) (x - (A.X.d j (j+1)).hom y) := by
  have he : ∀ t : S.K.X (j+1), (S.K.d (j+1) (j+1+1)).hom t = 0 →
      ∃ z, (S.K.d j (j+1)).hom z = t := by
    have hv := S.vanish
    rw [S.K.exactAt_iff' j (j+1) (j+1+1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at hv
    exact hv
  obtain ⟨z,hz⟩ := he _ (S.closed hj x hx)
  obtain ⟨y,rfl⟩ := S.onto z
  refine ⟨y, (S.kernel _ _).mp ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr (hz.symm.trans (ConcreteCategory.congr_hom (S.π.comm j (j+1)) y))

end ImageTest

theorem correction_of_images (f : A ⟶ B) (tests : ∀ n : ℤ, 0 < n+1 → Nonempty (ImageTest μ f n)) :
    Correction μ f :=
  fun n hn => (tests n hn).some.correct hn

theorem source_quasiIso (h : Regular μ B) (f : A ⟶ B) (tests : ∀ n : ℤ, 0 < n+1 → Nonempty (ImageTest μ f n)) :
    QuasiIso (forget h f).map :=
  forget_quasiIso h f (correction_of_images f tests)

end Integral

end Masullo.Complete.EInfinity.BEDecalage
