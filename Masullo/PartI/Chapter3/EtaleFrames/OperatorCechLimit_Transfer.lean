module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit

/-!
# Existence of a limit after an equivalence of diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison in this step is an equivalence of whole diagrams, including all higher simplices.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher
open CAlgEndpoint SectionLimit Holim
open scoped Simplicial

attribute [local instance] uliftCategory


variable {K Y : SSet.{1}} [Quasicategory Y]

/-- A limiting cone on the prescribed coherent diagram. -/
@[expose] def Admits (g : K ⟶ Y) : Prop :=
  ∃ e : join Δ[0] K ⟶ Y, join.inr _ _ ≫ e = g ∧ IsLimitCone e

theorem Admits.transport {f g : K ⟶ Y} (h : Admits f) (e : Alike f g) : Admits g := by
  obtain ⟨d, hd, hl⟩ := h
  rw [← hd] at e
  obtain ⟨_, h'⟩ := Alike.exists_comparison e
  obtain ⟨c, hc, _, hh, _⟩ := Comparison.exists_isLimitCone hl h'
  exact ⟨c, hc, hh⟩

end Masullo.Complete.EInfinity.CechLimit
