module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_CompletedChange
public import Masullo.PartII.Chapter3.Comparisons.UncompletedSiteCompletion

/-!
# Detection of isomorphisms after derived completion
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Sections

open CategoryTheory Limits Opposite
universe u
local notation "upZ" => ComplexShape.up ℤ
local notation "CAb" => CochainComplex Ab ℤ

open ADIV ADIV.PrimeComparison.SemilinearBaseChange
open Masullo.PartII.Chapter2 (derivedBaseChange)
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}

/-- Paper: Complete II.3.5.2.3, p. 191. A map inducing an
isomorphism modulo I induces an isomorphism on derived completions. -/
theorem complete_iso (N : AllOrders.Normalized G)
    {K L : DerivedCategory (ModuleCat.{u} A)} (u : K ⟶ L)
    (h : IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map u)) :
    IsIso ((completionFunctor G.I G.locallyPrincipal.fg).map u) := by
  have gen : ∃ s : A, G.I = Ideal.span {s} ∧ (s = 0 ∨ IsLeftRegular s) := by
    rcases N.principal with hI | ⟨s, hr, he⟩
    · exact ⟨0, hI.trans Ideal.span_singleton_zero.symm, .inl rfl⟩
    · exact ⟨s, he, .inr hr⟩
  obtain ⟨s, he, hr⟩ := gen
  let T := derivedBaseChange (Ideal.Quotient.mk G.I)
  let F := completionFunctor G.I G.locallyPrincipal.fg
  let p := completionUnit G.I G.locallyPrincipal.fg
  refine PerfectTower.isIso_of_reduction G.I he hr
    (completion_complete G.I G.locallyPrincipal.fg K)
    (completion_complete G.I G.locallyPrincipal.fg L) _ ?_
  change IsIso (T.map (F.map u))
  have hu : IsIso (T.map u) := h
  have hk : IsIso (T.map (p.app K)) :=
    UncompletedSiteCompletion.isIso_reduction_completionUnit G.locallyPrincipal.fg K
  have hl : IsIso (T.map (p.app L)) :=
    UncompletedSiteCompletion.isIso_reduction_completionUnit G.locallyPrincipal.fg L
  have e : p.app K ≫ F.map u = u ≫ p.app L := (p.naturality u).symm
  rw [← isIso_comp_left_iff (T.map (p.app K)), ← Functor.map_comp, e, Functor.map_comp]
  infer_instance

end Masullo.PartII.Chapter3.EtaleMixed.Sections
