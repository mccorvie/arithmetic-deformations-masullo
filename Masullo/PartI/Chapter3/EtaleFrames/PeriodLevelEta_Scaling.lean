module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelEta_Differential
public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalage_Cohomology

/-!
# Embedding the pair model in the original complex

Paper: Complete I.3.5.3.1, pp. 102–103. Use nonnegative degrees for the cochain map and regularity for injectivity.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

variable (μ : R)

open Masullo.ADI.Scholze BEDecalage

variable (K : CochainComplex (ModuleCat.{0} R) ℤ)

/-- Hypotheses ensuring a comparison to the integral subcomplex. -/
structure Admissible : Prop where
  regular (i : ℤ) : IsSMulRegular (K.X i) μ
  nonnegative (i : ℤ) : i < 0 → Subsingleton (K.X i)

theorem scale_d (h : Admissible μ K) (i : ℤ) (x : (etaObj μ K).X i) :
    K.d i (i+1) (μ^i.toNat • first μ K i x) =
      μ^(i+1).toNat • first μ K _ ((etaObj μ K).d i (i+1) x) := by
  rw [map_smul, d_first]
  by_cases hi : 0 ≤ i
  · rw [← mul_smul, ← pow_succ, show i.toNat + 1 = (i+1).toNat by omega]
  · have := h.nonnegative i (by omega)
    have hx : x = 0 := first_injective μ K h.regular i (Subsingleton.elim _ _)
    rw [hx, map_zero, map_zero, smul_zero, smul_zero, smul_zero]

/-- The chain map multiplying a divided pair in degree i by the ith power. -/
@[expose] def scaled (h : Admissible μ K) : etaObj μ K ⟶ K where
  f i := ModuleCat.ofHom (μ^i.toNat • first μ K i)
  comm' := by
    rintro i _ rfl
    exact ModuleCat.hom_ext (LinearMap.ext (scale_d μ K h i))

theorem scaled_injective (h : Admissible μ K) (i : ℤ) :
    Function.Injective ((scaled μ K h).f i).hom :=
  ((h.regular i).pow i.toNat).comp (first_injective μ K h.regular i)

theorem scaled_mem (h : Admissible μ K) (i : ℤ) (x : (etaObj μ K).X i) :
    ((scaled μ K h).f i).hom x ∈ divided μ K i := by
  refine (divided_iff _ _ _).mpr ⟨⟨first μ K i x,rfl⟩,?_⟩
  exact ⟨first μ K _ ((etaObj μ K).d i (i+1) x),(scale_d μ K h i x).symm⟩

end Masullo.Complete.EInfinity.Levels
