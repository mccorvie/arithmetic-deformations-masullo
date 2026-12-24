module

public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Presentation
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale

/-!
# Rational restrictions of a polynomial presentation

The pointwise universal property commutes with adjoining a bounded
inverse on the base. Two presentations of the same equation are
isomorphic over the base, so étaleness transfers between them.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.affineGeneric.Equation

open TauCeti Huber Polynomial CategoryTheory

section Restriction

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
  (U : Chart A) (V : Chart B) (s : A)

private theorem mapped_inverse (t : A) {D : Type} [CommRing D] [TopologicalSpace D]
    [IsTopologicalRing D] [IsHuberRing D] {T : Huber.Pair D}
    (l : (U.localizedPair t).Hom T) :
    ∃ z ∈ T.plus, z * (l.comp (U.restrictMap t)).toRingHom t = 1 := by
  obtain ⟨y, hy, he⟩ := U.exists_inverse t
  refine ⟨l.toRingHom y, l.map_mem_plus _ (U.localized_le_plus t hy), ?_⟩
  rw [Huber.Pair.Hom.toRingHom_comp, RingHom.comp_apply, ← map_mul, he, map_one]

/-- The equation and the denominator continue to present the chart after
the rational restriction |s| ≥ 1 on the base and its preimage on the source. -/
theorem restrict {F G : R[X]} {i : R →+* U.pair.plus} {f : U.pair.Hom V.pair} {x : V.pair.plus}
    (h : Presents F G i f x) :
    ∃ g : (U.localizedPair s).Hom (V.localizedPair (f.toRingHom s)),
      g.comp (U.restrictMap s) = (V.restrictMap (f.toRingHom s)).comp f ∧
      Presents F G ((plus (U.restrictMap s)).comp i) g
        (plus (V.restrictMap (f.toRingHom s)) x) := by
  let t := f.toRingHom s
  obtain ⟨y, hy, he⟩ := V.exists_inverse t
  obtain ⟨g, hg⟩ := U.lift_inverse s ((V.restrictMap t).comp f)
    ⟨y, V.localized_le_plus t hy, by rw [Huber.Pair.Hom.toRingHom_comp]; exact he⟩
  refine ⟨g, hg, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, ← plus_comp, hg]
    exact h.map _
  intro E _ _ _ _ _ _ _ W a z hz
  rw [← RingHom.comp_assoc, ← plus_comp] at hz
  obtain ⟨l, ⟨hl, hlx⟩, -⟩ := h.lift _ _ hz
  have hinv := mapped_inverse U s a
  rw [← hl, Huber.Pair.Hom.toRingHom_comp, RingHom.comp_apply] at hinv
  obtain ⟨m, hm⟩ := V.lift_inverse t l hinv
  have hmg : m.comp g = a := by
    apply U.localized_ext s
    rw [Huber.Pair.Hom.comp_assoc, hg, ← Huber.Pair.Hom.comp_assoc, hm, hl]
  have hmx : plus m (plus (V.restrictMap t) x) = z := by
    rw [← RingHom.comp_apply, ← plus_comp, hm, hlx]
  refine ⟨m, ⟨hmg, hmx⟩, fun k hk => V.localized_ext t ?_⟩
  apply h.hom_ext
  · rw [Huber.Pair.Hom.comp_assoc, ← hg, ← Huber.Pair.Hom.comp_assoc, hk.1, hm, hl]
  · rw [plus_comp, RingHom.comp_apply, hk.2, plus_comp, RingHom.comp_apply, hmx]

end Restriction

section Comparison

variable {R A B D : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing D]
  [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B]
  [CompleteSpace B] [T2Space B]
  [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D] [IsHuberRing D]
  [CompleteSpace D] [T2Space D]
  {S : Huber.Pair A} {T : Huber.Pair B} {V : Huber.Pair D}
  {F G : R[X]} {i : R →+* S.plus} {f : S.Hom T} {g : S.Hom V} {x : T.plus} {y : V.plus}

private theorem comparison_id (h : Presents F G i f x) (a : T.Hom V) (b : V.Hom T)
    (ha : a.comp f = g) (hb : b.comp g = f) (hx : plus a x = y) (hy : plus b y = x) :
    b.comp a = Huber.Pair.Hom.id T := by
  apply h.hom_ext
  · rw [Huber.Pair.Hom.comp_assoc, ha, hb, Huber.Pair.Hom.id_comp]
  · rw [plus_comp, RingHom.comp_apply, hx, hy, plus_id, RingHom.id_apply]

/-- Transfer étaleness using the isomorphism forced by the two universal properties. -/
theorem Presents.transfer (h : Presents F G i f x) (k : Presents F G i g y)
    (hs : IsSheafyForEveryPresentation S.plus) (ht : IsSheafyForEveryPresentation T.plus)
    (hv : IsSheafyForEveryPresentation V.plus)
    (he : AdicSpace.IsEtaleLocalDescription (AdicSpace.comapOfPair hs hv g)) :
    AdicSpace.IsEtaleLocalDescription (AdicSpace.comapOfPair hs ht f) := by
  obtain ⟨a, ⟨ha, hx⟩, -⟩ := h.lift _ _ k.solution
  obtain ⟨b, ⟨hb, hy⟩, -⟩ := k.lift _ _ h.solution
  let e : AdicSpace.ofPair T ht ≅ AdicSpace.ofPair V hv :=
    { hom := AdicSpace.comapOfPair hv ht b
      inv := AdicSpace.comapOfPair ht hv a
      hom_inv_id := by
        rw [← AdicSpace.comapOfPair_comp, comparison_id h a b ha hb hx hy,
          AdicSpace.comapOfPair_id]
      inv_hom_id := by
        rw [← AdicSpace.comapOfPair_comp, comparison_id k b a hb ha hy hx,
          AdicSpace.comapOfPair_id] }
  have hw : e.hom ≫ AdicSpace.comapOfPair hs hv g = AdicSpace.comapOfPair hs ht f :=
    (AdicSpace.comapOfPair_comp hs hv ht g b).symm.trans (congrArg _ hb)
  rw [← hw]
  have : IsIso e.hom := ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩
  exact MorphismProperty.RespectsIso.precomp AdicSpace.IsEtaleLocalDescription e.hom _ he

end Comparison
end Masullo.Foundations.PrismaticSite.affineGeneric.Equation
