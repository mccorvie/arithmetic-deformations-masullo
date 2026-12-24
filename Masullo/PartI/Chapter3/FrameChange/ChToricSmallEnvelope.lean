module

public import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Special
public import Masullo.PartI.Chapter3.FrameChange.ChRetraction

/-!
# Ch's relative pointed envelope

Complete I.3.5.6.2 and I.3.5.7.3, pp. 110, 113. The relative application
of BS Lemma 16.10 gives the pointed universal object. The classical fibre
is computed independently of flatness, by comparing the two universal
maps on coefficients and divided monomials.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open CategoryTheory TauCeti Masullo.Foundations.PrismaticSite
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open Ch
variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ}

local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))

/-- Paper: Ch Proposition 1.1.2, pp. 2–4. Complete flatness over the
original test for the joint ideal suffices for the general retraction
construction. The original test need not be p-torsion-free. -/
@[expose] def GeneralEnvelopeWitness.ofCompleteFlat (T : ChTest p R) (F : ZFrame d R)
    (hf : letI := ρ((smallEnvelope T F).base).toAlgebra
          IsCompletelyFlatModule B(T.obj) (ChRetraction.joint T.obj)
            (ModuleCat.of B(T.obj) B((smallEnvelope T F).U))) :
    ChRetraction.GeneralEnvelopeWitness T.obj F :=
  let W := smallEnvelope T F
  { point := W.point
    presentation := W.presentation
    U := W.U
    residue := W.residue
    base := W.base
    leg := W.leg
    series := W.series
    series_delta := W.series_delta
    series_C := W.series_C
    series_X := W.series_X
    series_tau := W.series_tau
    universal := W.universal
    flat := hf
    special := W.special
    special_C := W.special_C
    special_X := W.special_X }

end Masullo.ADII.Scholze.PComplete.ChEnvelope
