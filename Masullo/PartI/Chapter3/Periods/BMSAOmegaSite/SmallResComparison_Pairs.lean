module

public import Masullo.Foundations.PrismaticSite.SmallEnvelopesProof_Ring
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_Pairs_Imports

/-!
# Smallest q-PD ideals and the point modulo q − 1

The conditions on the ideal of a q-PD pair pass to arbitrary intersections and
to inverse images along δ-maps. A set of admissible elements therefore lies in
a smallest q-PD ideal, which maps into every q-PD ideal receiving the set. No
condition on the residue ring is needed. The ideal (q − 1) also gives a q-PD
pair, and this supplies a point of the universal toric algebra modulo q − 1.
-/

noncomputable section
namespace Masullo.Foundations.PrismaticSite.ToricSplit

open TauCeti DeltaRing

variable {p : ℕ} [Fact p.Prime]
local notation "K(" q ")" => Ideal.span {Nat.cast p, QCrys.qInteger q p}
local notation "N(" q ")" => QCrys.frobeniusPreimageIdeal p q

private theorem inf_complete {D : Type} {ι : Type*} [CommRing D] {K : Ideal D}
    (hd : IsDerivedComplete K D) (H : ι → Ideal D) (h : ∀ i, IsDerivedComplete K (D ⧸ H i)) :
    IsDerivedComplete K (⨅ i, H i : Ideal D) := by
  have hk := hd.ker (IsDerivedComplete.pi h) (LinearMap.pi fun i => (H i).mkQ)
  have he : LinearMap.ker (LinearMap.pi fun i => (H i).mkQ) = ⨅ i, H i := by
    rw [LinearMap.ker_pi]
    exact iInf_congr fun i => (H i).ker_mkQ
  exact he ▸ hk

private theorem residue_complete {D : Type} [CommRing D] {K H : Ideal D}
    (hd : IsDerivedComplete K D) (h : IsDerivedComplete K H) : IsDerivedComplete K (D ⧸ H) := by
  have he := h.quotient_range hd H.subtype
  rwa [Submodule.range_subtype] at he

private theorem map_gamma {D E : Type} [CommRing D] [CommRing E] [DeltaRing p D] [DeltaRing p E]
    (u : D →+* E) (hu : IsDeltaMap p u) {q : D} (hr : IsRegular (QCrys.qInteger (u q) p))
    {x : D} (hx : x ∈ N(q)) : u (QCrys.gamma p q x) = QCrys.gamma p (u q) (u x) := by
  apply Eq.symm
  apply QCrys.gamma_eq_of_mul_eq hr
  have he := congrArg u (QCrys.pAnalog_mul_gamma hx)
  rwa [map_mul, QCrys.map_qInteger, map_add, hu.map_delta, hu.map_frobenius] at he

section Smallest

variable {Z Y : BP.{0} p} {q : Z.obj.carrier}

private theorem pair_inter {ι : Type*} [Nonempty ι] (H : ι → Ideal Z.obj.carrier)
    (h : ∀ i, IsQPD Z q (H i)) : IsQPD Z q (⨅ i, H i) := by
  have h0 := h (Classical.arbitrary ι)
  exact
    { delta_q := h0.delta_q
      sub_one := Ideal.mem_iInf.mpr fun i => (h i).sub_one
      prismIdeal := h0.prismIdeal
      regular := h0.regular
      ringComplete := h0.ringComplete
      idealComplete := inf_complete h0.ringComplete H fun i =>
        residue_complete h0.ringComplete (h i).idealComplete
      frobenius := (iInf_le _ _).trans h0.frobenius
      gamma_mem := fun x hx => Ideal.mem_iInf.mpr fun i =>
        (h i).gamma_mem x (Ideal.mem_iInf.mp hx i)
      pRegular := h0.pRegular
      tor := h0.tor }

private theorem pair_comap (hZ : IsQPD Z q (N(q))) (u : Z.obj.carrier →+* Y.obj.carrier)
    (hu : IsDeltaMap p u) {J : Ideal Y.obj.carrier} (hY : IsQPD Y (u q) J) :
    IsQPD Z q (N(q) ⊓ J.comap u) := by
  have hc : IsDerivedComplete (K(q)) (Z.obj.carrier ⧸ J.comap u) := by
    let := u.toAlgebra
    have h1 : IsDerivedComplete ((K(q)).map (algebraMap Z.obj.carrier Y.obj.carrier))
        (Y.obj.carrier ⧸ J) := by
      rw [show algebraMap Z.obj.carrier Y.obj.carrier = u from rfl, Ideal.map_span,
        Set.image_pair, map_natCast, QCrys.map_qInteger]
      exact residue_complete hY.ringComplete hY.idealComplete
    have h2 : IsDerivedComplete (K(q)) (Y.obj.carrier ⧸ J) :=
      IsDerivedComplete.of_map (S := Y.obj.carrier) h1
    let f := (J.mkQ.restrictScalars Z.obj.carrier).comp
      (Algebra.linearMap Z.obj.carrier Y.obj.carrier)
    have hf : LinearMap.ker f = J.comap u := by
      ext x
      exact Submodule.Quotient.mk_eq_zero J
    exact residue_complete hZ.ringComplete (hf ▸ hZ.ringComplete.ker h2 f)
  have hi : (N(q)) ⊓ J.comap u = ⨅ i : Bool, cond i (N(q)) (J.comap u) := by
    rw [iInf_bool_eq]
    rfl
  exact
    { delta_q := hZ.delta_q
      sub_one := ⟨hZ.sub_one, by
        change u _ ∈ J
        rw [map_sub, map_one]
        exact hY.sub_one⟩
      prismIdeal := hZ.prismIdeal
      regular := hZ.regular
      ringComplete := hZ.ringComplete
      idealComplete := hi ▸ inf_complete hZ.ringComplete _ (fun i => by
        cases i with
        | true => exact residue_complete hZ.ringComplete hZ.idealComplete
        | false => exact hc)
      frobenius := inf_le_left
      gamma_mem := fun x hx => ⟨hZ.gamma_mem x hx.1, by
        change u _ ∈ J
        rw [map_gamma u hu hY.regular hx.1]
        exact hY.gamma_mem _ hx.2⟩
      pRegular := hZ.pRegular
      tor := hZ.tor }

/-- Paper: BS Lemma 16.10(2), p. 110. The smallest q-PD ideal containing a
given set of elements whose Frobenius is divisible by [p]. It maps to every
q-PD ideal which receives the set. The residue ring is unrestricted. -/
public theorem exists_smallest (hZ : IsQPD Z q (N(q))) (S : Set Z.obj.carrier)
    (hS : S ⊆ N(q)) : ∃ J : Ideal Z.obj.carrier, IsQPD Z q J ∧ S ⊆ J ∧
      ∀ {Y : BP.{0} p} {H : Ideal Y.obj.carrier} (u : Z.obj.carrier →+* Y.obj.carrier),
        IsDeltaMap p u → IsQPD Y (u q) H → (∀ x ∈ S, u x ∈ H) → J ≤ H.comap u := by
  let ι := {H : Ideal Z.obj.carrier // IsQPD Z q H ∧ S ⊆ H}
  have : Nonempty ι := ⟨⟨_, hZ, hS⟩⟩
  refine ⟨⨅ i : ι, i.val, pair_inter _ fun i => i.property.1,
    fun x hx => Ideal.mem_iInf.mpr fun i => i.property.2 hx, ?_⟩
  intro Y H u hu hY hH
  let i : ι := ⟨N(q) ⊓ H.comap u, pair_comap hZ u hu hY, fun x hx => ⟨hS hx, hH x hx⟩⟩
  exact (iInf_le (fun i : ι => i.val) i).trans inf_le_right

end Smallest

section Point

variable {X : BP.{0} p} {q : X.obj.carrier} {I : Ideal X.obj.carrier} {d : ℕ}
local notation "H(" q ")" => Ideal.span {q - 1}

open scoped Pointwise in
private theorem quotient_complete (h : IsQPD X q I) :
    IsDerivedComplete (K(q)) (X.obj.carrier ⧸ H(q)) := by
  have hd := h.ringComplete.quotSMulTop (q - 1)
  change IsDerivedComplete (K(q))
    (X.obj.carrier ⧸ ((q - 1) • (⊤ : Submodule X.obj.carrier X.obj.carrier))) at hd
  rwa [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top] at hd

private theorem unit_pair (h : IsQPD X q I) : IsQPD X q (H(q)) := by
  have hm := QCrys.sub_one_mem_frobeniusPreimageIdeal h.delta_q
  have hs : H(q) ≤ QCrys.gammaIdeal h.regular (H(q)) := by
    apply (QCrys.span_le_gammaIdeal_iff h.regular).mpr
    rintro _ (rfl : _ = q - 1)
    refine ⟨Ideal.mem_span_singleton_self _, hm, ?_⟩
    rw [QCrys.gamma_sub_one h.delta_q h.regular]
    apply Ideal.sub_mem _ (Ideal.mem_span_singleton_self _)
    have hz : delta p (q-1+1) = 0 := by rw [sub_add_cancel, h.delta_q]
    rw [delta_add, delta_one, add_zero] at hz
    rw [eq_neg_of_add_eq_zero_left hz]
    exact neg_mem (addCorrection_mem_of_mem_left 1 (Ideal.mem_span_singleton_self _))
  exact
    { delta_q := h.delta_q
      sub_one := Ideal.mem_span_singleton_self _
      prismIdeal := h.prismIdeal
      regular := h.regular
      ringComplete := h.ringComplete
      idealComplete := (H(q)).ker_mkQ ▸ h.ringComplete.ker (quotient_complete h) (H(q)).mkQ
      frobenius := hs.trans (QCrys.gammaIdeal_le_frobeniusPreimageIdeal _ _)
      gamma_mem := fun _ hx => ((QCrys.mem_gammaIdeal h.regular).mp (hs hx)).2.2
      pRegular := h.pRegular
      tor := h.tor }

private theorem quotient_adic (h : IsQPD X q I) :
    IsAdicComplete (Ideal.span {(p : X.obj.carrier ⧸ H(q))}) (X.obj.carrier ⧸ H(q)) := by
  have hd := (quotient_complete h).of_le ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.subset_span (Set.mem_insert (p : X.obj.carrier) _)))
  have hs : IsSMulRegular (X.obj.carrier ⧸ H(q)) (p : X.obj.carrier) := by
    intro x y hxy
    apply h.pRegular
    simpa only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] using hxy
  have ha := (isAdicComplete_iff_isDerivedComplete_and_isHausdorff
    (Submodule.fg_span_singleton _)).mpr ⟨hd, hd.isHausdorff_span_singleton_of_isSMulRegular hs⟩
  have hm := (IsAdicComplete.map_algebraMap_iff (S := X.obj.carrier ⧸ H(q)) _ _).mpr ha
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at hm

/-- The universal toric algebra has a point modulo q − 1 over the given pair.
This uses the pair with ideal (q − 1), so it needs no condition on I. -/
public theorem exists_unit_point (h : IsQPD X q I) (a : Fin d → X.obj.carrier)
    {D : Type} [CommRing D] [DeltaRing p D] {f : X.obj.carrier →+* D} {t : Fin d → D}
    (hu : Toric.Universal p q a f t) :
    ∃ g : D →+* X.obj.carrier ⧸ H(q), g.comp f = Ideal.Quotient.mk _ := by
  have := quotient_adic h
  obtain ⟨Z,i,z,g,hZ,hi,hg,hz,hgz,_⟩ :=
    Toric.exists_pair (unit_pair h) (Ideal.Quotient.mk (H(q))) Ideal.mk_ker h.pRegular a
  obtain ⟨w,⟨_,hw,_⟩,_⟩ := hu i z hi (hZ.regular) (Toric.complete hZ) hz (fun j =>
    hZ.frobenius (by
      rw [RingHom.mem_ker, map_sub, hgz, ← RingHom.comp_apply, hg, sub_self]))
  exact ⟨g.comp w, by rw [RingHom.comp_assoc, hw, hg]⟩

/-- The universal property depends on the centre only modulo the Frobenius
preimage of the prism ideal. -/
public theorem universal_congr {A D : Type} [CommRing A] [DeltaRing p A] [CommRing D]
    [DeltaRing p D] {q : A} {a c : Fin d → A} {f : A →+* D} {t : Fin d → D}
    (hu : Toric.Universal p q a f t) (h : ∀ j, a j - c j ∈ N(q)) :
    Toric.Universal p q c f t := by
  intro E _ _ b x hb hr hc hx hm
  refine hu b x hb hr hc hx fun j => ?_
  have h1 : b (a j - c j) ∈ N(b q) := by
    rw [QCrys.mem_frobeniusPreimageIdeal, ← hb.map_frobenius, ← QCrys.map_qInteger]
    exact map_dvd b (QCrys.mem_frobeniusPreimageIdeal.mp (h j))
  have h2 := Ideal.sub_mem _ (hm j) h1
  rwa [map_sub, sub_sub_sub_cancel_right] at h2

end Point

end Masullo.Foundations.PrismaticSite.ToricSplit
