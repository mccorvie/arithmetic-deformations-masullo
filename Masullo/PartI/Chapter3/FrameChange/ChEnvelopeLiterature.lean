module

public import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Pointed
public import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Envelope
import Masullo.PartI.Chapter3.FrameChange.ToricEnvelopeFlatnessProof

/-!
# Relative complete flatness of toric q-PD envelopes

Paper: Complete Lemmas I.3.5.6.2 and I.3.5.7.3, pp. 110 and 113; Bhatt–Scholze,
*Prisms and prismatic cohomology*, arXiv:1905.08229v4, Lemma 16.10(1)–(2),
p. 110 (with §1.2, p. 12, and Remark 16.16, p. 113).

Previously declared as a kernel-tracked `standard_result`, now constructively
proved outright in `ToricEnvelopeFlatnessProof.lean` using only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open CategoryTheory TauCeti Masullo.Foundations.PrismaticSite
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise

local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))

/-- Paper: Complete Lemmas I.3.5.6.2 and I.3.5.7.3, pp. 110 and 113; Bhargav
Bhatt and Peter Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4,
Lemma 16.10(1)–(2), p. 110 (with §1.2, p. 12, and Remark 16.16, p. 113). Any
pointed universal toric `q`-PD envelope `W : Pointed T F` over a bijective-point
`q`-PD test `T` is `(p, [p]_q)`-completely flat over `B(T)`. -/
public theorem bs_16_10_toric_completelyFlat
    {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ}
    {T : Test p R} {F : ZFrame d R} (W : Pointed T F) :
    letI := ρ(W.base).toAlgebra
    IsCompletelyFlatModule B(T) (ChRetraction.joint T)
      (ModuleCat.of B(T) B(W.U)) :=
  bs_16_10_toric_completelyFlat_proved W

end Masullo.ADII.Scholze.PComplete.ChEnvelope
