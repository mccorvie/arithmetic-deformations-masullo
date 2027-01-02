module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateRankOneJets
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTransversalComplete
import Masullo.PartII.Chapter3.PrimewiseComparison.Bounded

/-!
# Evaluation of the universal prismatic logarithm

Complete II.3.8.1.2, p. 207 and BL §2.5, pp. 29–31. Work relative to a
transversal presentation. Only its source needs to be Noetherian. The
universal evaluation uses one variable, and the product law uses two.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.TateUniversalLog

open TauCeti DeltaRing TateTransversalLine TateTransversalComplete
open TatePrismaticLog (rankOneUnits rankOneUnits_def mapRankOneUnits mapRankOneUnits_apply
  logHom logHom_apply twistMap_logHom)
open TateRankOneJets (Completion unitValue)

variable {p : ℕ} [Fact p.Prime] {S T R : Type*} [CommRing S] [CommRing T] [CommRing R]
  [DeltaRing p S] [DeltaRing p T] [DeltaRing p R] {P : Prism p S} {Q : Prism p T}
  {V : Prism p R}

/-- An auxiliary orientation and a lift of its class in the positive twist. -/
structure Frame (h : P.IsTransversal) where
  d : P.Orientation
  e : h.twist
  lifts : projection h e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩

/-- Choose the lift only after fixing the orientation. -/
def frame (h : P.IsTransversal) (d : P.Orientation) : Frame h :=
  ⟨d, _, (projection_surjective h (P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)).choose_spec⟩

theorem frame_def (h : P.IsTransversal) (d : P.Orientation) : (frame h d).d = d := by rfl

section Universal

private def universal {h : P.IsTransversal} (F : Frame h)
    [IsNoetherianRing S] (I : Type) [Finite I] : Prism p (Completion p F.d.gen I) :=
  (TateRankOneJets.completion_transversal F.d I h).choose

private theorem transversal {h : P.IsTransversal} (F : Frame h)
    [IsNoetherianRing S] (I : Type) [Finite I] : (universal F I).IsTransversal :=
  (TateRankOneJets.completion_transversal F.d I h).choose_spec.1

private theorem ideal_eq {h : P.IsTransversal} (F : Frame h)
    [IsNoetherianRing S] (I : Type) [Finite I] :
    (universal F I).ideal = Ideal.span {algebraMap S (Completion p F.d.gen I) F.d.gen} :=
  (TateRankOneJets.completion_transversal F.d I h).choose_spec.2

private def base {h : P.IsTransversal} (F : Frame h)
    [IsNoetherianRing S] (I : Type) [Finite I] : P.Hom (universal F I) where
  toRingHom := algebraMap S (Completion p F.d.gen I)
  isDeltaMap := TateRankOneJets.completion_isDeltaMap p F.d.gen I
  map_ideal_le := by
    rw [F.d.ideal_eq, Ideal.map_span, Set.image_singleton, ideal_eq]

private def point {h : P.IsTransversal} (F : Frame h)
    [IsNoetherianRing S] (I : Type) [Finite I] (i : I) : rankOneUnits (universal F I) :=
  ⟨(TateRankOneJets.unitValue_isUnit p F.d.gen I i).unit, (rankOneUnits_def _).mpr
    ⟨by
      change unitValue p F.d.gen I i - 1 ∈ _
      rw [ideal_eq, unitValue, add_sub_cancel_left]
      exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩,
    (TatePrismaticLog.rank_one_iff (transversal F I) _).mp
      (TateRankOneJets.unitValue_delta p F.d.gen I i)⟩⟩

private theorem map_ext {a b : rankOneUnits Q} (w : (a.val : T) = b.val) : a = b :=
  Subtype.ext (Units.ext w)

private theorem substitute {h : P.IsTransversal} (F : Frame h)
    [IsNoetherianRing S] (I : Type) [Finite I] (f : P.Hom Q) (b : Q.IsBounded) (hp : IsLeftRegular (p : T))
    (v : I → rankOneUnits Q) :
    ∃! g : (universal F I).Hom Q,
      g.comp (base F I) = f ∧ ∀ i, mapRankOneUnits g (point F I i) = v i := by
  let := f.toRingHom.toAlgebra
  have hd : Q.ideal = Ideal.span {algebraMap S T F.d.gen} :=
    (transportOrientation f F.d).ideal_eq
  have hc := boundedPrism_complete Q b (transportOrientation f F.d)
  rw [hd] at hc
  have hδ (i : I) : delta p ((v i).val : T) = 0 := by
    apply hp
    change (p : T) * _ = p * 0
    rw [← frobenius_sub_pow, ((rankOneUnits_def _).mp (v i).property).2, sub_self, mul_zero]
  obtain ⟨g, ⟨hg, he⟩, hu⟩ := TateRankOneJets.unitValue_lift p F.d.gen f.isDeltaMap
    (transportOrientation f F.d).isRegular.left (fun i => ((v i).val : T))
    (fun i => hd ▸ ((rankOneUnits_def _).mp (v i).property).1) hδ
  have hi : (universal F I).ideal.map g.toRingHom ≤ Q.ideal := by
    rw [ideal_eq, Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, AlgHom.commutes, hd]
  let j : (universal F I).Hom Q := ⟨g.toRingHom, hg, hi⟩
  refine ⟨j, ⟨Prism.Hom.ext ((Prism.Hom.comp_toRingHom _ _).trans g.comp_algebraMap),
    fun i => map_ext ((mapRankOneUnits_apply _ _).trans (he i))⟩, ?_⟩
  rintro k ⟨hk, hx⟩
  let l : (Completion p F.d.gen I) →ₐ[S] T :=
    { toRingHom := k.toRingHom
      commutes' := fun a => (Prism.Hom.comp_apply _ _ a).symm.trans (DFunLike.congr_fun hk a) }
  have hl : l = g := hu l ⟨k.isDeltaMap, fun i =>
    (mapRankOneUnits_apply k (point F I i)).symm.trans
      (congrArg (fun z : rankOneUnits Q => (z.val : T)) (hx i))⟩
  exact Prism.Hom.ext (congrArg AlgHom.toRingHom hl)

end Universal

section Evaluation

private def evaluate {h : P.IsTransversal} (F : Frame h)
    [IsNoetherianRing S] (f : P.Hom Q) (b : Q.IsBounded) (hp : IsLeftRegular (p : T))
    (v : rankOneUnits Q) : (universal F Unit).Hom Q :=
  (substitute F Unit f b hp (fun _ => v)).exists.choose

private theorem eval_spec {h : P.IsTransversal} (F : Frame h)
    [IsNoetherianRing S] (f : P.Hom Q) (b : Q.IsBounded) (hp : IsLeftRegular (p : T))
    (v : rankOneUnits Q) :
    (evaluate F f b hp v).comp (base F Unit) = f ∧
      mapRankOneUnits (evaluate F f b hp v) (point F Unit ()) = v :=
  let w := (substitute F Unit f b hp (fun _ => v)).exists.choose_spec
  ⟨w.1, w.2 ()⟩

private theorem map_comp (f : P.Hom Q) (j : Q.Hom V) (v : rankOneUnits P) :
    mapRankOneUnits (j.comp f) v = mapRankOneUnits j (mapRankOneUnits f v) := by
  apply map_ext
  rw [mapRankOneUnits_apply, mapRankOneUnits_apply, mapRankOneUnits_apply]
  exact Prism.Hom.comp_apply _ _ _

/-- Paper: BL Proposition 2.5.10, pp. 29–30. The scalar coefficient of
the logarithm, evaluated on a bounded target in which p is regular. -/
def coeff {h : P.IsTransversal} (F : Frame h)
    [IsNoetherianRing S] (f : P.Hom Q) (b : Q.IsBounded) (hp : IsLeftRegular (p : T))
    (v : rankOneUnits Q) : T :=
  evaluate F f b hp v (coordinate (base F Unit) h (transversal F Unit) F.d F.e F.lifts
    (logHom (transversal F Unit) (point F Unit ())).toAdd)

/-- Naturality of evaluation over the fixed source. -/
theorem coeff_map {h : P.IsTransversal} (F : Frame h)
    [IsNoetherianRing S] (f : P.Hom Q) (b : Q.IsBounded) (hp : IsLeftRegular (p : T))
    (j : Q.Hom V) (c : V.IsBounded) (hr : IsLeftRegular (p : R))
    (v : rankOneUnits Q) :
    coeff F (j.comp f) c hr (mapRankOneUnits j v) = j (coeff F f b hp v) := by
  have w := eval_spec F f b hp v
  have wj := eval_spec F (j.comp f) c hr (mapRankOneUnits j v)
  have he : evaluate F (j.comp f) c hr (mapRankOneUnits j v) =
      j.comp (evaluate F f b hp v) := by
    apply (substitute F Unit (j.comp f) c hr (fun _ => mapRankOneUnits j v)).unique
    · exact ⟨wj.1, fun _ => wj.2⟩
    · exact ⟨by rw [Prism.Hom.comp_assoc, w.1], fun _ => by rw [map_comp, w.2]⟩
  rw [coeff, he, Prism.Hom.comp_apply, coeff]

/-- Evaluation on a transversal target agrees with the stage logarithm. -/
theorem coeff_apply {h : P.IsTransversal} (F : Frame h)
    [IsNoetherianRing S] (f : P.Hom Q) (hQ : Q.IsTransversal) (v : rankOneUnits Q) :
    coeff F f hQ.isBounded hQ.isLeftRegular_natCast v =
      coordinate f h hQ F.d F.e F.lifts (logHom hQ v).toAdd := by
  have w := eval_spec F f hQ.isBounded hQ.isLeftRegular_natCast v
  rw [coeff, ← coordinate_twistMap (base F Unit) _ h (transversal F Unit) hQ,
    twistMap_logHom, w.1, w.2]

/-- Scalar evaluation can use any transversal factorization carrying the given unit. -/
theorem coeff_of_lift {h : P.IsTransversal} (F : Frame h)
    [IsNoetherianRing S] (f : P.Hom Q) (b : Q.IsBounded) (hp : IsLeftRegular (p : T))
    (g : P.Hom V) (j : V.Hom Q) (hV : V.IsTransversal)
    (w : j.comp g = f) (v : rankOneUnits Q) (u : rankOneUnits V)
    (hu : mapRankOneUnits j u = v) :
    coeff F f b hp v = j (coordinate g h hV F.d F.e F.lifts (logHom hV u).toAdd) := by
  rw [← w, ← hu, coeff_map F g hV.isBounded hV.isLeftRegular_natCast, coeff_apply]

/-- Paper: BL Proposition 2.5.16, p. 30. Evaluate both inputs at once,
so that the product has the same evaluation map as the factors. -/
theorem coeff_mul {h : P.IsTransversal} (F : Frame h)
    [IsNoetherianRing S] (f : P.Hom Q) (b : Q.IsBounded) (hp : IsLeftRegular (p : T))
    (v w : rankOneUnits Q) :
    coeff F f b hp (v * w) = coeff F f b hp v + coeff F f b hp w := by
  obtain ⟨j, ⟨hj, hu⟩, -⟩ := substitute F Bool f b hp (fun i => if i then v else w)
  have H := coeff_of_lift F f b hp (base F Bool) j (transversal F Bool) hj
  have hv : mapRankOneUnits j (point F Bool true) = v := hu true
  have hw : mapRankOneUnits j (point F Bool false) = w := hu false
  rw [H v _ hv, H w _ hw, H _ (point F Bool true * point F Bool false)
    (by rw [map_mul, hv, hw]), map_mul, toAdd_mul, map_add, map_add]

end Evaluation

section Conormal

/-- Paper: BL Proposition 2.5.19, p. 31. The scalar modulo the target ideal
is the divided difference, including for non-transversal bounded targets. -/
theorem coeff_mod {h : P.IsTransversal} (F : Frame h)
    [IsNoetherianRing S] (f : P.Hom Q) (b : Q.IsBounded) (hp : IsLeftRegular (p : T))
    (v : rankOneUnits Q) (t : T) (ht : (v.val : T) - 1 = f F.d.gen * t) :
    coeff F f b hp v - t ∈ Q.ideal := by
  let j := evaluate F f b hp v
  let i := base F Unit
  let u := point F Unit ()
  have hj : j.comp i = f ∧ mapRankOneUnits j u = v := eval_spec F f b hp v
  have hi := (rankOneUnits_def _).mp u.property
  have hm := hi.1
  rw [(transportOrientation i F.d).ideal_eq, transportOrientation_gen,
    Ideal.mem_span_singleton] at hm
  obtain ⟨z, hz⟩ := hm
  have he : j z = t := by
    apply (transportOrientation f F.d).isRegular.left
    have hx := congrArg j hz
    rw [map_sub, map_one, map_mul, ← Prism.Hom.comp_apply, hj.1,
      ← mapRankOneUnits_apply, hj.2, ht] at hx
    exact hx.symm
  rw [coeff_of_lift F f b hp i j (transversal F Unit) hj.1 v u hj.2,
    ← he, ← map_sub, logHom_apply]
  exact j.map_mem (coordinate_log_mod i h (transversal F Unit) F.d F.e F.lifts hi.1 hi.2
    ((mul_comm _ _).trans hz.symm))

/-- The universal coordinate specializes by the prescribed change of generator. -/
theorem substitute_coordinate {h : P.IsTransversal} (F : Frame h)
    [IsNoetherianRing S] (f : P.Hom Q) (b : Q.IsBounded) (hp : IsLeftRegular (p : T))
    (v : rankOneUnits Q) (t : T) (ht : (v.val : T) - 1 = f F.d.gen * t) :
    ∃ j : Completion p F.d.gen Unit →+* T, IsDeltaMap p j ∧
      j.comp (algebraMap S _) = f.toRingHom ∧
      j (unitValue p F.d.gen Unit ()) = v.val ∧ j (TateRankOneJets.coordinate p F.d.gen Unit ()) = t := by
  let j := evaluate F f b hp v
  have w := eval_spec F f b hp v
  have hx : j (unitValue p F.d.gen Unit ()) = v.val :=
    (mapRankOneUnits_apply j (point F Unit ())).symm.trans
      (congrArg (fun y : rankOneUnits Q => (y.val : T)) w.2)
  have he : j.toRingHom.comp (algebraMap S _) = f.toRingHom :=
    (Prism.Hom.comp_toRingHom _ _).symm.trans (congrArg Prism.Hom.toRingHom w.1)
  refine ⟨j.toRingHom, j.isDeltaMap, he, hx, ?_⟩
  have hg : j (algebraMap S _ F.d.gen) = f F.d.gen := RingHom.congr_fun he _
  rw [← hx, unitValue, map_add, map_one, map_mul, hg, add_sub_cancel_left] at ht
  exact (transportOrientation f F.d).isRegular.left ht

end Conormal

section Change

/-- The two auxiliary lifts differ by a unit after transport, even for
different orientations. -/
theorem frame_unit {h : P.IsTransversal} (F : Frame h)
    (k : P.Hom V) {hV : V.IsTransversal} (G : Frame hV) : ∃ a : Rˣ, (a : R) • twistMap k h hV F.e = G.e :=
  exists_unit_smul hV (transportOrientation k F.d) G.d _ _
    (projection_transport k h hV F.d F.lifts) G.lifts

private theorem coord_change {h : P.IsTransversal} (F : Frame h)
    (k : P.Hom V) {hV : V.IsTransversal} (G : Frame hV) {D : Type*} [CommRing D] [DeltaRing p D] {W : Prism p D}
    (j : V.Hom W) (hW : W.IsTransversal) (a : Rˣ)
    (ha : (a : R) • twistMap k h hV F.e = G.e) (x : hW.twist) :
    coordinate (j.comp k) h hW F.d F.e F.lifts x =
      j a * coordinate j hV hW G.d G.e G.lifts x := by
  rw [coordinate_eq_iff, mul_comm, mul_smul, twistMap_comp k j h hV hW]
  have he : j a • twistMap j hV hW (twistMap k h hV F.e) = twistMap j hV hW G.e :=
    (map_smulₛₗ (twistMap j hV hW) _ _).symm.trans (congrArg (twistMap j hV hW) ha)
  rw [he, coordinate_apply]

/-- Paper: BL Remark 2.5.17, p. 30. A change of transversal presentation and
of orientation changes the scalar by exactly the change of basis. -/
theorem coeff_change {h : P.IsTransversal} (F : Frame h)
    (k : P.Hom V) {hV : V.IsTransversal} (G : Frame hV) [IsNoetherianRing S] [IsNoetherianRing R]
    (f : P.Hom Q) (g : V.Hom Q) (w : g.comp k = f)
    (b : Q.IsBounded) (hp : IsLeftRegular (p : T))
    (a : Rˣ) (ha : (a : R) • twistMap k h hV F.e = G.e) (v : rankOneUnits Q) :
    coeff F f b hp v = g a * coeff G g b hp v := by
  let j := evaluate G g b hp v
  let i := base G Unit
  let u := point G Unit ()
  have hj : j.comp i = g ∧ mapRankOneUnits j u = v := eval_spec G g b hp v
  have hw : j.comp (i.comp k) = f := by rw [← Prism.Hom.comp_assoc, hj.1, w]
  rw [coeff_of_lift F f b hp _ j (transversal G Unit) hw v u hj.2,
    coeff_of_lift G g b hp i j (transversal G Unit) hj.1 v u hj.2,
    coord_change F k G i (transversal G Unit) a ha, map_mul,
    ← Prism.Hom.comp_apply, hj.1]

end Change

end Masullo.ADIV.PrimeComparison.TateUniversalLog
