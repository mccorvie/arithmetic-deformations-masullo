module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Linear

/-!
# Derived completeness of congruent pairs and their ideal

Paper: Complete I.3.5.3.1, p. 102. The two coefficients decompose both modules. Each generator
in the new problem acts by restriction from the old one.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open TauCeti TauCeti.QCrys TauCeti.DeltaRing
variable {R : Type} [CommRing R] (t : R)

theorem complete_prod {M : Type} [AddCommGroup M] [Module R M]
    {I : Ideal R} (hM : IsDerivedComplete I M) (hR : IsDerivedComplete I R) :
    IsDerivedComplete I (M × R) := by
  rw [isDerivedComplete_iff] at hM hR ⊢
  intro f hf
  constructor
  · intro a b e
    have h₁ : (fun n => (a n).1) = fun n => (b n).1 :=
      (hM f hf).injective (by
        funext n
        have hn := congrFun e n
        rw [telescope_apply, telescope_apply] at hn ⊢
        exact congrArg Prod.fst hn)
    have h₂ : (fun n => (a n).2) = fun n => (b n).2 :=
      (hR f hf).injective (by
        funext n
        have hn := congrFun e n
        rw [telescope_apply, telescope_apply] at hn ⊢
        exact congrArg Prod.snd hn)
    exact funext fun n => Prod.ext (congrFun h₁ n) (congrFun h₂ n)
  · intro a
    obtain ⟨x,hx⟩ := (hM f hf).surjective (fun n => (a n).1)
    obtain ⟨y,hy⟩ := (hR f hf).surjective (fun n => (a n).2)
    refine ⟨fun n => (x n, y n), ?_⟩
    funext n
    have h₁ := congrFun hx n
    have h₂ := congrFun hy n
    rw [telescope_apply] at h₁ h₂ ⊢
    exact Prod.ext h₁ h₂

theorem complete_map {S : Type} [CommRing S] [Algebra R S]
    {M : Type} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    {a b : R} (h : IsDerivedComplete (Ideal.span {a,b}) M) :
    IsDerivedComplete (Ideal.span {algebraMap R S a, algebraMap R S b}) M := by
  have hc : ∀ f ∈ ({a,b} : Set R), Function.Bijective (telescope M (algebraMap R S f)) := by
    intro f hf
    have ht : (telescope M f : (ℕ → M) → (ℕ → M)) =
        (telescope M (algebraMap R S f) : (ℕ → M) → (ℕ → M)) := by
      ext u n
      simp only [telescope_apply, algebraMap_smul]
    exact ht ▸ (isDerivedComplete_span_iff.mp h f hf)
  apply isDerivedComplete_span_iff.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | h'
  · exact hc _ (Set.mem_insert _ _)
  rw [Set.mem_singleton_iff.mp h']
  exact hc _ (by simp)

theorem ring_complete (ht : IsRegular t) {a b : R}
    (h : IsDerivedComplete (Ideal.span {a,b}) R) :
    IsDerivedComplete (Ideal.span {algebraMap R (pairs t) a, algebraMap R (pairs t) b})
      (pairs t) :=
  complete_map ((complete_prod h h).of_linearEquiv (coefficients t ht))

theorem ideal_complete (ht : IsRegular t) {a b : R} {J : Ideal R}
    (h : IsDerivedComplete (Ideal.span {a,b}) R)
    (hJ : IsDerivedComplete (Ideal.span {a,b}) J) :
    IsDerivedComplete (Ideal.span {algebraMap R (pairs t) a, algebraMap R (pairs t) b})
      (ideal t J) :=
  complete_map ((complete_prod hJ h).of_linearEquiv (idealCoefficients t ht J))

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
