module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelEta_Powers

/-!
# The divided subcomplex at each finite set

Paper: Complete I.3.5.3.1, pp. 102–103. Impose consecutive powers on a vector and its differential. Every morphism of complexes respects the condition.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

variable (μ : R)

variable {K L : CochainComplex (ModuleCat.{0} R) ℤ}

/-- Simultaneous divisibility in two consecutive degrees. -/
@[expose] def divided (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) :
    Submodule R (K.X i) :=
  powers μ i (K.X i) ⊓ (powers μ (i+1) (K.X (i+1))).comap (K.d i (i+1)).hom

theorem divided_iff (i : ℤ) (x : K.X i) :
    x ∈ divided μ K i ↔ x ∈ powers μ i (K.X i) ∧
      (K.d i (i+1)).hom x ∈ powers μ (i+1) (K.X (i+1)) := Iff.rfl

theorem divided_zero {i : ℤ} {x : K.X i} (h : i ≤ 0) (hx : (K.d i (i+1)).hom x = 0) :
    x ∈ divided μ K i := by
  apply (divided_iff _ _ _).mpr
  refine ⟨(powers_iff _ _ _ _).mpr ⟨x,?_⟩,hx.symm ▸ Submodule.zero_mem _⟩
  rw [show i.toNat = 0 by omega,pow_zero,one_smul]

theorem divided_d (i j : ℤ) (x : divided μ K i) :
    (K.d i j).hom x.val ∈ divided μ K j := by
  by_cases h : i + 1 = j
  · subst j
    refine ⟨x.property.2,?_⟩
    have he : (K.d (i+1) (i+1+1)).hom ((K.d i (i+1)).hom x.val) = 0 :=
      ConcreteCategory.congr_hom (K.d_comp_d _ _ _) x.val
    exact (show _ ∈ powers μ (i+1+1) (K.X (i+1+1)) from he.symm ▸ Submodule.zero_mem _)
  · rw [K.shape i j h]
    exact Submodule.zero_mem _

theorem divided_map (g : K ⟶ L) (i : ℤ) {x : K.X i} (hx : x ∈ divided μ K i) :
    (g.f i).hom x ∈ divided μ L i := by
  refine (divided_iff _ _ _).mpr ⟨powers_map μ (g.f i) hx.1, ?_⟩
  have e : (L.d i (i+1)).hom ((g.f i).hom x) = (g.f (i+1)).hom ((K.d i (i+1)).hom x) :=
    ConcreteCategory.congr_hom (g.comm i (i+1)) x
  rw [e]
  exact powers_map μ _ hx.2

/-- The family of divided terms of a positive chain algebra. -/
@[expose] def family (A : ChainAlgebra R) : Family A where
  term I i := divided μ (A.level I) i
  d_mem I i j x := divided_d μ i j x
  rename_mem u i x := divided_map μ (A.rename u) i x.property

end Masullo.Complete.EInfinity.Levels
