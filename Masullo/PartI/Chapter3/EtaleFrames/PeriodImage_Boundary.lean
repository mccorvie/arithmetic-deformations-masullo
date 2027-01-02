module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodDividedAlgebra_Image

/-!
# Boundary lifting for the integral preimage

Paper: Complete I.3.5.3.1, pp. 102–103. Lifting boundaries suffices. At degree zero a summand may act by cycles without any hypothesis that it lifts.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

/-- The second map detects divisibility of the first by a fixed scalar. -/
@[expose] def Detect {A B D : ModuleCat.{0} R} (r : R) (f : A ⟶ B) (π : A ⟶ D) : Prop :=
  ∀ x : A, π.hom x = 0 ↔ ∃ y : B, r • y = f.hom x

/-- A degreewise lift up to a cycle in the target. -/
@[expose] def LiftBoundaries {A D T : ModuleCat.{0} R} (π : A ⟶ D) (d : D ⟶ T) : Prop :=
  ∀ z : D, ∃ y : A, d.hom (π.hom y) = d.hom z

theorem of_surjective {A D T : ModuleCat.{0} R} {π : A ⟶ D} (d : D ⟶ T)
    (h : Function.Surjective π.hom) : LiftBoundaries π d := by
  intro z
  obtain ⟨y,rfl⟩ := h z
  exact ⟨y,rfl⟩

section Correction
open Masullo.ADI.Scholze Integral
variable {S : CommRingCat.{0}} {A B : BEAlgebra S} {μ : S}

/-- A calculation of the image on positive terms. Only the boundaries from
degree zero need to lift. -/
structure PositiveImage (μ : S) (f : A ⟶ B) (n : ℤ) where
  K : CochainComplex (ModuleCat.{0} S) ℤ
  π : A.X ⟶ K
  lift : LiftBoundaries (π.f n) (K.d n (n+1))
  vanish : K.ExactAt (n+1)
  kernel : ∀ i, 0 < i → Detect (μ^(n+1).toNat) (f.map.f i) (π.f i)

theorem PositiveImage.correct {f : A ⟶ B} {n : ℤ} (W : PositiveImage μ f n)
    (hn : 0 < n+1) (x : A.X.X (n+1))
    (hx : Divides μ f (n+1+1) ((A.X.d (n+1) (n+1+1)).hom x)) :
    ∃ y : A.X.X n, Divides μ f (n+1) (x - (A.X.d n (n+1)).hom y) := by
  have h : (W.K.d (n+1) (n+1+1)).hom ((W.π.f (n+1)).hom x) = 0 := by
    refine (ConcreteCategory.congr_hom (W.π.comm _ _) x).trans ?_
    apply (W.kernel _ (by omega) _).mpr
    obtain ⟨y,hy⟩ := hx
    exact ⟨μ • y, by rw [← mul_smul, ← pow_succ,
      show (n+1).toNat + 1 = (n+1+1).toNat by omega]; exact hy⟩
  have hv := W.vanish
  rw [W.K.exactAt_iff' n (n+1) (n+1+1) (by simp) (by simp),
    CategoryTheory.ShortComplex.moduleCat_exact_iff] at hv
  obtain ⟨z,hz⟩ := hv _ h
  obtain ⟨y,hy⟩ := W.lift z
  refine ⟨y, (W.kernel _ hn _).mp ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr ((hy.trans hz).symm.trans (ConcreteCategory.congr_hom (W.π.comm n (n+1)) y))

theorem correction (f : A ⟶ B)
    (w : ∀ n : ℤ, 0 < n+1 → Nonempty (PositiveImage μ f n)) : Correction μ f :=
  fun n hn => (w n hn).some.correct hn

end Correction

end Masullo.Complete.EInfinity.BEDecalage.Residue
