module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSimpleRoot
public import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Lifting analytic dependence through étale ring maps

A single standard presentation after localization suffices. The
selection outside the localization locus does not affect the germ.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Filter Topology TopologicalSpace

variable {E A S : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [CommRing A] [CommRing S]

private theorem extend_points (u : E → S →+* ℂ) (x : E)
    (hc : ∀ a, ContinuousAt (fun y => u y a) x) (f : S) (hf : u x f ≠ 0) :
    ∃ v : E → Localization.Away f →+* ℂ,
      (∀ᶠ y in 𝓝 x, ∀ s, v y (algebraMap S _ s) = u y s) ∧
      ∀ a, ContinuousAt (fun y => v y a) x := by
  classical
  let v : E → Localization.Away f →+* ℂ := fun y =>
    if h : u y f ≠ 0 then IsLocalization.Away.lift f (isUnit_iff_ne_zero.mpr h)
    else IsLocalization.Away.lift f (isUnit_iff_ne_zero.mpr hf)
  have he : ∀ᶠ y in 𝓝 x, ∀ s, v y (algebraMap S _ s) = u y s := by
    filter_upwards [((hc f).ne_iff_eventually_ne continuousAt_const).mp hf] with y hy
    intro s
    rw [show v y = _ from dite_eq_left hy, IsLocalization.Away.lift_eq]
  refine ⟨v,he,fun a => ?_⟩
  obtain ⟨n,s,hs⟩ := IsLocalization.Away.surj f a
  apply ((hc s).div ((hc f).pow n) (pow_ne_zero n hf)).congr
  filter_upwards [he,((hc f).ne_iff_eventually_ne continuousAt_const).mp hf] with y hy hn
  apply (div_eq_iff (pow_ne_zero n hn)).mpr
  dsimp only
  rw [← hy,← hy,← map_pow,← map_mul,hs]

private theorem lift_over [Algebra A S] [Algebra.Etale A S]
    (u : E → S →+* ℂ) (x : E) (h : ∀ a, AnalyticAt ℂ (fun y => u y (algebraMap A S a)) x)
    (hc : ∀ a, ContinuousAt (fun y => u y a) x) (a : S) :
    AnalyticAt ℂ (fun y => u y a) x := by
  have := RingHom.ker_isPrime (u x)
  obtain ⟨f,hf,hs⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) (RingHom.ker (u x))
  obtain ⟨v,he,hv⟩ := extend_points u x hc f hf
  let P := Classical.arbitrary (StandardEtalePresentation A (Localization.Away f))
  have ha (b : A) : AnalyticAt ℂ (fun y => v y (algebraMap A _ b)) x := by
    apply (h b).congr
    filter_upwards [he] with y hy
    rw [IsScalarTower.algebraMap_apply A S (Localization.Away f),hy]
  exact (analytic_standard_etale P v x ha hv (algebraMap S _ a)).congr
    (he.mono fun _ h => h a)

/-- Coordinatewise analyticity of any continuous family of lifts along
an étale morphism of affine schemes. -/
theorem analytic_etale (g : A →+* S) (hg : g.Etale)
    (u : E → S →+* ℂ) (x : E) (h : ∀ a, AnalyticAt ℂ (fun y => u y (g a)) x)
    (hc : ∀ a, ContinuousAt (fun y => u y a) x) (a : S) :
    AnalyticAt ℂ (fun y => u y a) x := by
  let := g.toAlgebra
  have : Algebra.Etale A S := hg.toAlgebra
  exact lift_over (A := A) u x h hc a

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
