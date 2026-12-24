module

public import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Presentation
public import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Rank

/-! # The pointed envelope of the formal difference ring -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open CategoryTheory TauCeti Masullo.Foundations.PrismaticSite
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open Ch ChToric
local instance instPrimeSmallPointed (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ}
local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "π(" T ")" => Ideal.Quotient.mk (QPDTest.ideal (Test.pair T))
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))

open ChRetraction ToricPresenter
local notation "P(" T "," d ")" => MvPowerSeries (Fin d) B(T)

/-- Paper: Ch Proposition 1.1.2, p. 3. The pointed universal object,
before considering its flatness or its classical fibre. -/
structure Pointed (T : Test p R) (F : ZFrame d R) where
  point : Function.Bijective T.point
  presentation : DifferencePresentation T F
  U : Test p R
  residue : Function.Bijective U.point
  base : T ⟶ U
  leg : presentation.frame.T ⟶ U
  series : P(T,d) →+* B(U)
  series_delta : ∀ a, series (presentation.delta.delta a) = U.pair.delta.delta (series a)
  series_C : ∀ a, series (MvPowerSeries.C a) = ρ(base) a
  series_X : ∀ i, series (MvPowerSeries.X i) ∈ U.pair.ideal
  series_tau : series.comp presentation.tau = ρ(leg)
  universal : ∀ (V : Test p R) (f : T ⟶ V) (g : P(T,d) →+* B(V)),
    (∀ a, g (presentation.delta.delta a) = V.pair.delta.delta (g a)) →
    (∀ a, g (MvPowerSeries.C a) = ρ(f) a) →
    (∀ i, g (MvPowerSeries.X i) ∈ V.pair.ideal) →
    ∃! u : U ⟶ V, base ≫ u = f ∧ ρ(u).comp series = g
  toric : ∀ i, presentation.delta.delta
    (MvPowerSeries.X i + MvPowerSeries.C (presentation.coord i)) = 0
  evaluate : ∀ (V : Test p R) (f : T ⟶ V) (z : Fin d → B(V)),
    (∀ i, z i ∈ V.pair.ideal) →
    (∀ i, V.pair.delta.delta (z i + ρ(f) (presentation.coord i)) = 0) →
    ∃! g : P(T,d) →+* B(V), (∀ a, g (presentation.delta.delta a) = V.pair.delta.delta (g a)) ∧
      (∀ a, g (MvPowerSeries.C a) = ρ(f) a) ∧ ∀ i, g (MvPowerSeries.X i) = z i

section
variable {T : ChTest p R} {F : ZFrame d R} {b : Coordinates T.obj F}

private theorem polynomial_envelope (W : RankEnvelope T b.a) :
    ∃ f : ToricPresenter T.obj F →+* B(W.U),
      (polynomial b).IsEnvelopeOn (fun _ => True) W.base f ∧
      ∀ i, f (eps b i) = W.x i - ρ(W.base) (b.a i) := by
  let := W.U.pair.delta
  obtain ⟨f,⟨fd,fc,ft⟩,_⟩ := ToricPresenter.lift F W.base W.x W.rank
  have fe (i) : f (eps b i) = W.x i - ρ(W.base) (b.a i) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← RingHom.congr_fun fc, RingHom.comp_apply, ← map_add, eps_add, ft]
  refine ⟨f, ⟨⟨fd,fc,fun i => by change f (eps b i) ∈ _; rw [fe]; exact W.mem i⟩,?_⟩, fe⟩
  intro V _ v g hg
  let := V.pair.delta
  change ToricPresenter T.obj F →+* B(V) at g
  have gt (i) : g (t T.obj F i) = g (eps b i) + ρ(v) (b.a i) := by
    rw [← eps_add b i, map_add]
    exact congrArg (g (eps b i) + ·) (RingHom.congr_fun hg.2.1 _)
  have hd (i) : V.pair.delta.delta (g (t T.obj F i)) = 0 := by
    rw [gt]
    exact Presenter.rankOne hg i
  obtain ⟨u,⟨hu,hx⟩,uniq⟩ := W.universal V v _ hd (fun i => by
    rw [gt,add_sub_cancel_right]; exact hg.2.2 i)
  refine ⟨u,⟨hu,?_⟩,?_⟩
  · have du : DeltaRing.IsDeltaMap p.val ρ(u) := ⟨u.hom.map_delta⟩
    apply (ToricPresenter.lift F v _ hd).unique _ ⟨hg.1,hg.2.1,fun _ => rfl⟩
    refine ⟨du.comp fd,?_,fun i => ?_⟩
    · exact (RingHom.comp_assoc (base T.obj F) f ρ(u)).trans (by rw [fc,← hu]; rfl)
    · exact (congrArg ρ(u) (ft i)).trans (hx i)
  rintro w ⟨hw,he⟩
  exact uniq w ⟨hw,fun i => (congrArg ρ(w) (ft i).symm).trans (RingHom.congr_fun he _)⟩

private theorem pointed_exists (T : ChTest p R) (F : ZFrame d R) :
    Nonempty (Pointed T.obj F) := by
  let b := chooseCoordinates T.obj F
  obtain ⟨W⟩ := rank_exists T F b.a
  obtain ⟨f,hf,fe⟩ := polynomial_envelope (b := b) W
  obtain ⟨g,⟨hg,ge,he⟩,_⟩ := envelope_comparison hf.1
  obtain ⟨P,ha,hδ,hc⟩ := exists_presentation b T.property
  let := W.U.pair.delta
  have gd (x) : g (P.delta.delta x) = W.U.pair.delta.delta (g x) := by
    rw [hδ]
    exact hg.1.map_delta x
  have gc (x) : g (MvPowerSeries.C x) = ρ(W.base) x := RingHom.congr_fun hg.2.1 x
  have gx (i) : g (MvPowerSeries.X i) ∈ W.U.pair.ideal := hg.2.2 i
  -- The toric arrow uses precisely the rank-one lifts of the BS envelope.
  have hr (i) : π(W.U) (W.x i) = residue W.U F i :=
    (Ideal.Quotient.eq.mpr (W.mem i)).trans (W.base.point _ _ (b.lift i).symm).symm
  obtain ⟨l,_,hu⟩ := toric_arrow (U := W.U) P.frame W.residue W.x hr W.rank
  obtain ⟨l₀,hl₀⟩ := exists_leg P hc W.residue W.base g gd gc gx
  have hl : g.comp P.tau = ρ(l) := by
    have ht (i) : ρ(l₀) (ChToric.parameter P.frame i) = W.x i := by
      rw [← hl₀,RingHom.comp_apply,ChToric.parameter,P.difference,map_add,gc,ha,ge,fe,
        add_comm,sub_add_cancel]
    rw [← hu l₀ ht,hl₀]
  refine ⟨⟨T.property,P,W.U,W.residue,W.base,l,g,gd,gc,gx,hl,?_,?_,?_⟩⟩
  · intro V v k kd kc kx
    let := V.pair.delta
    rw [hδ] at kd
    exact ((he _).mp hf).2 V trivial v k ⟨⟨kd⟩,RingHom.ext kc,kx⟩
  · rw [hδ,ha]
    exact (series b).toric
  · rw [hδ,ha]
    intro V v z hz ht
    let := V.pair.delta
    obtain ⟨k,⟨kd,kc,kx⟩,uniq⟩ := (series b).eval v z hz ht
    exact ⟨k,⟨kd.map_delta,RingHom.congr_fun kc,kx⟩,
      fun u h => uniq u ⟨⟨h.1⟩,RingHom.ext h.2.1,h.2.2⟩⟩

end

/-- Paper: Complete I.3.5.6.2 and I.3.5.7.3, pp. 110, 113. The relative
envelope with the chosen toric lifts and its full series universal property. -/
def smallEnvelope (T : ChTest p R) (F : ZFrame d R) : Pointed T.obj F :=
  Classical.choice (pointed_exists T F)

end Masullo.ADII.Scholze.PComplete.ChEnvelope
