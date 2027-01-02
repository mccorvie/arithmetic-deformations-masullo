module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Reflection
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars

/-!
# Independent finite precisions on the completion units

Paper: Complete I.3.5.3.1, p. 102. A completion presentation induces
an isomorphism on derived extension to any coefficient ring where each
generator is nilpotent, with no uniform exponent required.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory DerivedCompletion CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ} {b : Fin n → R}
variable {X Y : DerivedCategory (ModuleCat.{0} R)} {f : X ⟶ Y}

private theorem complete_nilpotent (g : R →+* S) (hg : ∀ i, IsNilpotent (g (b i)))
    (Z : DerivedCategory (ModuleCat.{0} S)) :
    IsDerivedComplete (Ideal.span (Set.range b)) ((ModuleCat.restrictScalars g).mapDerivedCategory.obj Z) := by
  apply (isDerivedComplete_restrictScalars_iff R S g _ Z).mpr
  obtain ⟨I, hi, hI⟩ := exists_isRadical_ideal_isDerivedCompleteAt S Z
  have h : Ideal.map g (Ideal.span (Set.range b)) ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := hg i
    exact hi (show g (b i) ∈ I.radical from ⟨m, hm.symm ▸ I.zero_mem⟩)
  exact fun r hr => (hI r).mp (h hr)

theorem Presents.reduce (h : Presents b f) (g : R →+* S) (hg : ∀ i, IsNilpotent (g (b i))) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} g).functor.map f) := by
  apply isIso_of_coyoneda_map_bijective
  intro Z
  let F := totalDerivedExtensionScalars.{0,0,0} g
  let e := F.adjunction.homEquiv
  apply (Function.Bijective.of_comp_iff' (e X Z).bijective _).mp
  have he : (e X Z ∘ fun v => F.functor.map f ≫ v) =
      ((fun v => f ≫ v) ∘ e Y Z) := funext fun v => F.adjunction.homEquiv_naturality_left f v
  rw [he]
  exact (h.universal _ (complete_nilpotent g hg Z)).comp (e Y Z).bijective

theorem Presents.powers {r s : R} (h : Presents ![r, s] f) (k m : ℕ) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0}
      (Ideal.Quotient.mk (Ideal.span {r ^ k, s ^ m}))).functor.map f) := by
  apply h.reduce
  intro i
  fin_cases i
  · refine ⟨k, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · refine ⟨m, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
