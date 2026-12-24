module

public import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope
public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChUnit
import Masullo.PartI.Chapter3.FrameChange.ChEnvelopeLiterature

/-!
# General-base toric q-PD envelope witnesses and Ch evaluation full faithfulness

Paper: Complete Lemmas I.3.5.6.2 and I.3.5.7.3, pp. 110, 113;
Ch Proposition 1.1.2, pp. 2–4, and Theorem 1.3.3.

Combines the pointed universal toric `q`-PD envelope construction
(`ChToricSmallEnvelope`) with `bs_16_10_toric_completelyFlat` (BS Lemma 16.10(1))
to discharge `ChRetraction.GeneralEnvelopeWitness` for arbitrary `ChTest`s and
arbitrary coordinate lifts, yielding `Ch.HasChEnvelopes p F` and full faithfulness
of evaluation on the Chatzistamatiou site (`chEvaluationFullyFaithful_unconditional`).
-/

public section
noncomputable section

namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open CategoryTheory TauCeti Masullo.Foundations.PrismaticSite
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open Ch ChToric ChRetraction ToricPresenter

local instance instPrimeChEnvUncond (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ}

local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "π(" T ")" => Ideal.Quotient.mk (QPDTest.ideal (Test.pair T))
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))

/-- Paper: Ch Proposition 1.1.2, pp. 2–4. Any pointed universal toric `q`-PD
envelope yields a full `GeneralEnvelopeWitness` via `bs_16_10_toric_completelyFlat`
and `Pointed.special`. -/
def generalEnvelopeWitnessOfPointed {T : Test p R} {F : ZFrame d R} (W : Pointed T F) :
    ChRetraction.GeneralEnvelopeWitness T F where
  point := W.point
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
  flat := bs_16_10_toric_completelyFlat W
  special := W.special
  special_C := W.special_C
  special_X := W.special_X

/-- Paper: Complete Lemmas I.3.5.6.2 and I.3.5.7.3, pp. 110, 113. Full
`GeneralEnvelopeWitness` for an arbitrary bijective-point `ChTest` `T` and
frame `F`, discharging the complete-flatness hypothesis of
`GeneralEnvelopeWitness.ofCompleteFlat`. -/
def generalEnvelopeWitness (T : ChTest p R) (F : ZFrame d R) :
    ChRetraction.GeneralEnvelopeWitness T.obj F :=
  GeneralEnvelopeWitness.ofCompleteFlat T F
    (bs_16_10_toric_completelyFlat (smallEnvelope T F))

section Coordinates

variable {T : ChTest p R} {F : ZFrame d R} {b : Coordinates T.obj F}

private theorem polynomial_envelope_of (W : RankEnvelope T b.a) :
    ∃ f : ToricPresenter T.obj F →+* B(W.U),
      (polynomial b).IsEnvelopeOn (fun _ => True) W.base f ∧
      ∀ i, f (eps b i) = W.x i - ρ(W.base) (b.a i) := by
  let := W.U.pair.delta
  obtain ⟨f, ⟨fd, fc, ft⟩, _⟩ := ToricPresenter.lift F W.base W.x W.rank
  have fe (i) : f (eps b i) = W.x i - ρ(W.base) (b.a i) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← RingHom.congr_fun fc, RingHom.comp_apply, ← map_add, eps_add, ft]
  refine ⟨f, ⟨⟨fd, fc, fun i => by change f (eps b i) ∈ _; rw [fe]; exact W.mem i⟩, ?_⟩, fe⟩
  intro V _ v g hg
  let := V.pair.delta
  change ToricPresenter T.obj F →+* B(V) at g
  have gt (i) : g (t T.obj F i) = g (eps b i) + ρ(v) (b.a i) := by
    rw [← eps_add b i, map_add]
    exact congrArg (g (eps b i) + ·) (RingHom.congr_fun hg.2.1 _)
  have hd (i) : V.pair.delta.delta (g (t T.obj F i)) = 0 := by
    rw [gt]
    exact Presenter.rankOne hg i
  obtain ⟨u, ⟨hu, hx⟩, uniq⟩ := W.universal V v _ hd (fun i => by
    rw [gt, add_sub_cancel_right]; exact hg.2.2 i)
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · have du : DeltaRing.IsDeltaMap p.val ρ(u) := ⟨u.hom.map_delta⟩
    apply (ToricPresenter.lift F v _ hd).unique _ ⟨hg.1, hg.2.1, fun _ => rfl⟩
    refine ⟨du.comp fd, ?_, fun i => ?_⟩
    · exact (RingHom.comp_assoc (base T.obj F) f ρ(u)).trans (by rw [fc, ← hu]; rfl)
    · exact (congrArg ρ(u) (ft i)).trans (hx i)
  rintro w ⟨hw, he⟩
  exact uniq w ⟨hw, fun i => (congrArg ρ(w) (ft i).symm).trans (RingHom.congr_fun he _)⟩

/-- Existence of a pointed universal toric `q`-PD envelope with prescribed
coordinate lifts `b : Coordinates T.obj F`. -/
theorem pointed_exists_of (T : ChTest p R) (F : ZFrame d R) (b : Coordinates T.obj F) :
    ∃ W : Pointed T.obj F, W.presentation.coord = b.a := by
  obtain ⟨W⟩ := rank_exists T F b.a
  obtain ⟨f, hf, fe⟩ := polynomial_envelope_of (b := b) W
  obtain ⟨g, ⟨hg, ge, he⟩, _⟩ := envelope_comparison hf.1
  obtain ⟨P, ha, hδ, hc⟩ := exists_presentation b T.property
  let := W.U.pair.delta
  have gd (x) : g (P.delta.delta x) = W.U.pair.delta.delta (g x) := by
    rw [hδ]
    exact hg.1.map_delta x
  have gc (x) : g (MvPowerSeries.C x) = ρ(W.base) x := RingHom.congr_fun hg.2.1 x
  have gx (i) : g (MvPowerSeries.X i) ∈ W.U.pair.ideal := hg.2.2 i
  have hr (i) : π(W.U) (W.x i) = residue W.U F i :=
    (Ideal.Quotient.eq.mpr (W.mem i)).trans (W.base.point _ _ (b.lift i).symm).symm
  obtain ⟨l, _, hu⟩ := toric_arrow (U := W.U) P.frame W.residue W.x hr W.rank
  obtain ⟨l₀, hl₀⟩ := exists_leg P hc W.residue W.base g gd gc gx
  have hl : g.comp P.tau = ρ(l) := by
    have ht (i) : ρ(l₀) (ChToric.parameter P.frame i) = W.x i := by
      rw [← hl₀, RingHom.comp_apply, ChToric.parameter, P.difference, map_add, gc, ha, ge, fe,
        add_comm, sub_add_cancel]
    rw [← hu l₀ ht, hl₀]
  refine ⟨⟨T.property, P, W.U, W.residue, W.base, l, g, gd, gc, gx, hl, ?_, ?_, ?_⟩, ha⟩
  · intro V v k kd kc kx
    let := V.pair.delta
    rw [hδ] at kd
    exact ((he _).mp hf).2 V trivial v k ⟨⟨kd⟩, RingHom.ext kc, kx⟩
  · rw [hδ, ha]
    exact (series b).toric
  · rw [hδ, ha]
    intro V v z hz ht
    let := V.pair.delta
    obtain ⟨k, ⟨kd, kc, kx⟩, uniq⟩ := (series b).eval v z hz ht
    exact ⟨k, ⟨kd.map_delta, RingHom.congr_fun kc, kx⟩,
      fun u h => uniq u ⟨⟨h.1⟩, RingHom.ext h.2.1, h.2.2⟩⟩

end Coordinates

/-- Paper: Complete Lemma I.3.5.6.2, p. 110; Ch Proposition 1.1.2, pp. 2–4.
Unconditional availability of relative toric `q`-PD envelopes for every
`ChTest` and every choice of coordinate lifts `b : Coordinates T.obj F`. -/
theorem hasChEnvelopes (p : Nat.Primes) (F : ZFrame d R) : Ch.HasChEnvelopes p F := by
  intro T b
  obtain ⟨W, hW⟩ := pointed_exists_of T F b
  exact ⟨generalEnvelopeWitnessOfPointed W, hW⟩

/-- Paper: Complete Lemma I.3.5.6.2, p. 110; Ch Theorem 1.3.3. Bijectivity of
evaluation on morphisms of Chatzistamatiou `q`-crystals into intertwining maps
on a self-coproduct `ChMixed a a`. -/
theorem chEvalHom_bijective_unconditional {F : ZFrame d R} {a : Lift p F}
    (P : ChMixed a a) (C D : ChCrystal p R) :
    Function.Bijective (Ch.chEvalHom P (C := C) (D := D)) :=
  Ch.chEvalHom_bijective (hasChEnvelopes p F) P C D

/-- Paper: Complete Lemma I.3.5.6.2, p. 110; Ch Theorem 1.3.3. Full faithfulness
of the evaluation functor `chEvaluation P : ChCrystal p R ⥤ ChFrameModule P`. -/
def chEvaluationFullyFaithful_unconditional {F : ZFrame d R} {a : Lift p F}
    (P : ChMixed a a) : (Ch.chEvaluation P).FullyFaithful :=
  Ch.chEvaluationFullyFaithful (hasChEnvelopes p F) P

end Masullo.ADII.Scholze.PComplete.ChEnvelope
