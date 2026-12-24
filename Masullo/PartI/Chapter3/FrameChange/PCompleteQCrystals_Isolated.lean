module

public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals

/-!
# Quarantined auxiliary witness `plane_witness` (`PCompleteQCrystals`)

Paper: Complete Lemma I.3.5.7.3, p. 113 (project auxiliary witness — NOT a manuscript claim).

Held here as a `Prop` definition per `AGENTS.md` following the owner-approved `QPDTest`
derived ideal-completeness repair (`.agent/logs/prismatic-phase4/QPDTEST_REPAIR_PROPOSAL.md`,
Order 1 Package 1):

- `QPDTest.ideal_complete` (reading [BS, Definition 16.2] as requiring derived
  `(p, [p]_q)`-completeness of the `q`-PD ideal, supported by [BS, Lemma 16.10(2)]) blocks the
  pre-repair unclosed-ideal counterexample formerly recorded in `PCompleteQCrystals_Printed.lean`
  (preserved in git history at Batch 364).
- `plane_witness` (a project auxiliary witness at `p = 5, m = 2`, not a manuscript claim)
  remains open while `Mixed` and `Associated` existence on the repaired primewise site remain
  under construction. The printed manuscript (Complete Lemma I.3.5.7.3, p. 113) is NOT refuted.
-/

public section
noncomputable section

namespace Masullo.ADII.Scholze.PComplete.Isolated

open CategoryTheory Opposite ModuleCat
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open MixedTest MixedFrameJets
open Masullo.ADII.Scholze.PComplete
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "Rp(" p "," R ")" => AdicCompletion (Ideal.span {((Subtype.val p : ℕ) : R)}) R
local notation "rat(" p "," R ")" => Localization.Away ((Subtype.val p : ℕ) : Rp(p,R))
local notation "plane" => MvPolynomial (Fin 2) ℤ
local notation "π(" L "," p "," R "," m ")" => Lift.reduce L (algebraMap Rp(p,R) rat(p,R)) m
local notation "ι(" L "," m ")" => Lift.reduce L (RingHom.id _) m

/-- Project auxiliary witness (not a manuscript claim): the `p = 5, m = 2` affine-plane witness
formerly stated as `PComplete.plane_witness`. With `QPDTest.ideal_complete` in place, the
pre-repair unclosed-ideal counterexample is blocked; this auxiliary `Prop` remains isolated
and open while `Mixed` and `Associated` existence on the repaired site are constructed.
The printed manuscript (Complete Lemma I.3.5.7.3, p. 113) is NOT refuted. -/
@[expose] def plane_witness : Prop :=
  let p : Nat.Primes := ⟨5, Nat.prime_five⟩
  let F := ZFrame.polynomial 2
  ∃ (A : Associated p (QObj.unit F)) (G : ZFrame 2 plane) (b : Lift p G)
    (P : Mixed A.source b),
    G ≠ F ∧ A.source.dilation 0 ≠ 𝟙 A.source.T ∧
    Nontrivial (value A.crystal A.source.T) ∧
    Horizontal A.crystal A.source b 2 π(A.source,p,plane,2) π(b,p,plane,2)
      (comparison A.crystal P 2 (by decide)).hom ∧
    ∃ f : (extendScalars ι(b,2)).obj (value A.crystal b.T) ≅
        (extendScalars ι(A.source,2)).obj (value A.crystal A.source.T),
      Horizontal A.crystal A.source b 2 ι(A.source,2) ι(b,2) f.hom ∧
      ∀ v, (comparison A.crystal P 2 (by decide)).hom
        (changeScalars (diagonalInclusion p.val plane 2) (reduce_inclusion b 2) _ v) =
        changeScalars (diagonalInclusion p.val plane 2) (reduce_inclusion A.source 2) _ (f.hom v)

end Masullo.ADII.Scholze.PComplete.Isolated

end
end
