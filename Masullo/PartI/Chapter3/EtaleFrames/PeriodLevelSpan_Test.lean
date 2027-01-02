module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelSpan_Membership
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodImage_Boundary

/-!
# Lifting boundaries in a level of the image quotient

Paper: Complete I.3.5.3.1, pp. 102–103. The quotient depends on the degree. Exactness is required only at that degree.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

variable (μ : R)

variable (f : A ⟶ B) (I : FintypeCat.{0})

open BEDecalage.Residue

theorem adjust_of_test {n : ℤ} (hn : 0 < n+1)
    {K : CochainComplex (ModuleCat.{0} R) ℤ} (π : A.level I ⟶ K)
    (hk : ∀ i, 0 < i → Detect (μ^(n+1).toNat) ((f.app I).f i) (π.f i))
    (hl : LiftBoundaries (π.f n) (K.d n (n+1))) (hv : K.ExactAt (n+1))
    (x : (A.level I).X (n+1))
    (hx : Divides μ f I (n+1+1) (((A.level I).d (n+1) (n+1+1)).hom x)) :
    ∃ y : (A.level I).X n, Divides μ f I (n+1) (x - ((A.level I).d n (n+1)).hom y) := by
  have h : (K.d (n+1) (n+1+1)).hom ((π.f (n+1)).hom x) = 0 := by
    refine (ConcreteCategory.congr_hom (π.comm _ _) x).trans ?_
    apply (hk _ (by omega) _).mpr
    obtain ⟨y,hy⟩ := (powers_iff μ (n+1+1) _ _).mp hx
    refine ⟨μ • y, ?_⟩
    rw [← mul_smul, ← pow_succ, show (n+1).toNat + 1 = (n+1+1).toNat by omega]
    exact hy
  rw [K.exactAt_iff' n (n+1) (n+1+1) (by simp) (by simp),
    CategoryTheory.ShortComplex.moduleCat_exact_iff] at hv
  obtain ⟨z,hz⟩ := hv _ h
  obtain ⟨y,hy⟩ := hl z
  refine ⟨y,(powers_iff μ (n+1) _ _).mpr ((hk _ hn _).mp ?_)⟩
  rw [map_sub]
  exact sub_eq_zero.mpr ((hy.trans hz).symm.trans (ConcreteCategory.congr_hom (π.comm n (n+1)) y))

end Masullo.Complete.EInfinity.Levels
