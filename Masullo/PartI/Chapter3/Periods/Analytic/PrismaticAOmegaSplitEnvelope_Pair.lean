module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaSplitEnvelope_Adic

/-!
# The completed target descends to a split subring

Paper: Complete I.3.5.3.1–2, pp. 102–104. Use the projection on the ideal of definition and on the Frobenius divisibility witnesses, and the inclusion for closedness.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope

open Masullo.ADII Masullo.ADII.Scholze
open scoped Classical

open TauCeti DeltaRing PeriodEnvelope
variable {A D : Type} [CommRing A] [CommRing D]
    (i : A →+* D) (r : D →+* A)

theorem regular_of_injection (h : Function.Injective i) (a : A)
    (hr : IsRegular (i a)) : IsRegular a := by
  constructor
  · intro x y e
    exact h (hr.left (by simpa only [map_mul] using congrArg i e))
  · intro x y e
    exact h (hr.right (by simpa only [map_mul] using congrArg i e))

variable {p : ℕ} [Fact p.Prime] [DeltaRing p A] [DeltaRing p D]

theorem target_of_split (h : Function.LeftInverse r i) (hr : IsDeltaMap p r)
    (q x : A) (J : Ideal D) (hj : J ≤ (J.comap i).comap r)
    (ht : IsTarget p (i q) (i x) J) : IsTarget p q x (J.comap i) := by
  obtain ⟨hc, hs, hg, hf, hγ⟩ := ht
  have hi : (Ideal.span {(p : A), x}).map i = Ideal.span {(p : D), i x} := by
    rw [Ideal.map_span, Set.image_pair, map_natCast]
  have hgr : IsRegular (QCrys.qInteger q p) :=
    regular_of_injection i h.injective _ (by rw [QCrys.map_qInteger]; exact hg)
  have hf' (z : A) (hz : i z ∈ J) :=
    map_gamma hr (h q) hgr (hf hz)
  refine ⟨complete_of_split i r h _ (hi.symm ▸ hc),
    closed_comap i _ J (hi.symm ▸ hs), hgr, fun z hz => ?_, fun z hz => ?_⟩
  · simpa only [h z] using (hf' z hz).1
  · have he := (hf' z hz).2
    rw [h z] at he
    rw [he]
    exact hj (hγ (i z) hz)

end Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope
