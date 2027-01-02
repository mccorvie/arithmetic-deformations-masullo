module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Totalization
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_FamilyAlike

/-!
# Transporting a family limit across an equivalence of diagrams

Paper: Complete I.1.6.4.3, p. 46. Both the limit at each parameter and the equivalence
of the entire cone point functor survive the transport.
-/

public section

open CategoryTheory SSet Simplicial MonoidalClosed Opposite

namespace Masullo.Complete.EInfinity.SectionLimit

open AlgebraTotalization CAlgEndpoint

variable {X Y : SSet.{1}} {C J : Type 1} [Category.{0} C] [Category.{0} J]

theorem Comparison.alike [Quasicategory Y] {f g : X ⟶ Y} {t : Components f g}
    (h : Comparison f g t) : Alike f g := by
  obtain ⟨φ, hi, -⟩ := comparison_iff.mp h
  exact ⟨asIso φ⟩

theorem transport_family [Quasicategory Y] {c : join Δ[0] (nerve J) ⟶ (ihom (nerve C)).obj Y}
    (hl : ∀ s : C, IsLimitCone (c ≫ evalAt (nerveEquiv.symm s) Y))
    {f : nerve J ⟶ (ihom (nerve C)).obj Y} (h : Alike (join.inr _ _ ≫ c) f) :
    ∃ (e : join Δ[0] (nerve J) ⟶ (ihom (nerve C)).obj Y),
      join.inr _ _ ≫ e = f ∧ (∀ s : C, IsLimitCone (e ≫ evalAt (nerveEquiv.symm s) Y)) ∧
      Alike (apexFunctor c) (apexFunctor e) := by
  obtain ⟨t, ht⟩ := h.exists_comparison
  obtain ⟨e, he, u, -, hu, -⟩ := ht.exists_isLimitCone (isLimitCone_of_evalAt hl)
  refine ⟨e, he, fun s ↦ ?_, ?_⟩
  · exact (hu.alike.post (evalAt (nerveEquiv.symm s) Y)).related.isLimitCone_iff.mp (hl s)
  · rw [Alike, apexFunctor_symm, apexFunctor_symm, apex, apex, yonedaEquiv_comp, yonedaEquiv_comp]
    have hi := hu.isIso (joinApex _)
    exact ⟨@asIso _ _ _ _ _ hi⟩

end Masullo.Complete.EInfinity.SectionLimit
