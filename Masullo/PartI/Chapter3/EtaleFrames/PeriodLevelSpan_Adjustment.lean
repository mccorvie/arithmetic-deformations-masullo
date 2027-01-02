module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSubalgebra_Square
import StacksFrontier.Algebra.Homology.AbelianGroupComplexResolutions

/-!
# A criterion for the level inclusions

Paper: Complete I.3.5.3.1, pp. 102–103. If each cochain whose differential lies in the subcomplex can be adjusted by a boundary, the inclusion induces a cohomology isomorphism.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

namespace Family

variable (M : Family A)

variable (I : FintypeCat.{0})

/-- Lifting a cocycle in the quotient to a boundary. -/
@[expose] def Adjust : Prop :=
  ∀ (n : ℤ) (x : (A.level I).X (n+1)),
    ((A.level I).d (n+1) (n+1+1)).hom x ∈ M.term I (n+1+1) →
      ∃ y : (A.level I).X n, x - ((A.level I).d n (n+1)).hom y ∈ M.term I (n+1)

theorem incl_quasiIso (h : M.Adjust I) : QuasiIso (M.incl I) := by
  apply (quasiIso_map_iff_of_preservesHomology _ (forget₂ (ModuleCat R) AddCommGrpCat)).mp
  refine ⟨fun i => ?_⟩
  obtain ⟨n,rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
  apply HomologicalComplex₂.quasiIsoAt_of_elements _ n
  · intro x hx
    change (A.level I).X (n+1) at x
    change ((A.level I).d (n+1) (n+1+1)).hom x = 0 at hx
    obtain ⟨y,hy⟩ := h n x (by rw [hx]; exact Submodule.zero_mem _)
    refine ⟨⟨_,hy⟩, ?_, y, (sub_add_cancel _ _).symm⟩
    apply Subtype.ext
    have he : ((A.level I).d (n+1) (n+1+1)).hom (((A.level I).d n (n+1)).hom y) = 0 :=
      ConcreteCategory.congr_hom ((A.level I).d_comp_d _ _ _) y
    change ((A.level I).d (n+1) (n+1+1)).hom (x - ((A.level I).d n (n+1)).hom y) = 0
    rw [map_sub,hx,he,sub_zero]
  · intro x _ y hy
    change (A.level I).X n at y
    change x.val = ((A.level I).d n (n+1)).hom y at hy
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    obtain ⟨z,hz⟩ := h m y (hy ▸ x.property)
    refine ⟨⟨_,hz⟩,Subtype.ext ?_⟩
    have he : ((A.level I).d (m+1) (m+1+1)).hom (((A.level I).d m (m+1)).hom z) = 0 :=
      ConcreteCategory.congr_hom ((A.level I).d_comp_d _ _ _) z
    change ((A.level I).d (m+1) (m+1+1)).hom (y - ((A.level I).d m (m+1)).hom z) = x.val
    rw [map_sub,he,sub_zero,hy]

end Family

end Masullo.Complete.EInfinity.Levels
