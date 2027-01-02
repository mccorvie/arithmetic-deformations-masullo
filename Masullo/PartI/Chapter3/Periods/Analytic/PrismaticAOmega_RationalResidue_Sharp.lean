module

public import TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.Map
import TauCeti.Topology.Algebra.Ring.Subring

/-!
# Laurent coordinates and differences on primitive untilts

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS §5 and Sch1, Lemma 4.5.
The input for the overlap is the locally constant quotient conclusion
of the characteristic p Laurent model. The untilting ideal contains p − [π].
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {D : Type*} [CommRing D] [TopologicalSpace D]
  [IsTopologicalRing D] [IsTateRing D] {Q : Pair D}

section Restriction

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsTateRing A] {P : Pair A} {I : Ideal (WittVector p P.plus)}
  {J : Ideal (WittVector p Q.plus)}

/-- A map of Tate pairs preserving the untilting ideals gives a continuous
restriction on untilts. Integral fractions remain integral with numerator
and denominator replaced by their sharps. This includes both f and 1/f. -/
theorem sharpRestriction (f : A →+* D) (hf : Continuous f)
    (hb : ∀ x ∈ P.plus, f x ∈ Q.plus)
    (hi : I ≤ J.comap (WittVector.map (f.restrict P.plus Q.plus hb))) :
    ∃ g : untilt p P I →+* untilt p Q J, Continuous g ∧
      (∀ x ∈ untiltPlus p P I, g x ∈ untiltPlus p Q J) ∧
      (∀ x, g (untilt.sharp p P I x) = untilt.sharp p Q J (f x)) ∧
      ∀ a b : A, IsUnit (f b) → ∀ z : Q.plus, f a = f b * z →
        IsUnit (g (untilt.sharp p P I b)) ∧
        g (untilt.sharp p P I a) = g (untilt.sharp p P I b) * untilt.sharp p Q J z ∧
        untilt.sharp p Q J z ∈ untiltPlus p Q J := by
  refine ⟨untilt.map f hb hi, untilt.continuous_map f hf hb hi,
    fun _ => untilt.map_mem_untiltPlus f hb hi, untilt.map_sharp f hb hi, ?_⟩
  intro a b h z hz
  rw [untilt.map_sharp, untilt.map_sharp, hz, map_mul]
  exact ⟨h.map _, rfl, untilt.sharp_mem_untiltPlus z⟩

end Restriction

section Residue

variable [CharP D p] [PerfectRing D p] {ξ : WittVector p Q.plus}
  {π : Q.plus}

local notation "W" => untiltPlus p Q (Ideal.span (Singleton.singleton ξ))

/-- Reduction of sharp modulo p on the plus ring of a primitive untilt is
a locally constant surjective ring map when the chosen π has sharp p. -/
theorem sharpResidue (hξ : ξ.IsPrimitive) (hu : IsUnit (π : D))
    (hd : π ∣ ξ.coeff 0)
    (hp : (p : WittVector p Q.plus) - WittVector.teichmuller p π ∈ Ideal.span {ξ}) :
    ∃ σ : Q.plus →+* W ⧸ Ideal.span {(p : W)}, Function.Surjective σ ∧
      IsLocallyConstant σ ∧ ∀ a, σ a =
        Ideal.Quotient.mk _ (⟨untilt.sharp p Q _ a, untilt.sharp_mem_untiltPlus a⟩ : W) := by
  let t : W := ⟨untilt.sharp p Q _ π, untilt.sharp_mem_untiltPlus π⟩
  have ht : t = p := Subtype.ext (by
    change untilt.sharp p Q _ π = (W).subtype p
    rw [untilt.sharp_eq_natCast hp, map_natCast])
  rw [← ht]
  let k := Ideal.Quotient.mk (Ideal.span {π})
  let E := (untilt.quotientSharpEquiv hξ hd).symm
  have hk : IsLocallyConstant k :=
    isLocallyConstant_of_ker_eq_span (ϖ := hu.unit) Q.isRingOfIntegralElements.isOpen
      π.property (by ext x; exact Ideal.Quotient.eq_zero_iff_mem)
  exact ⟨E.toRingHom.comp k, E.surjective.comp Ideal.Quotient.mk_surjective,
    hk.comp E, untilt.quotientSharpEquiv_symm_mk hξ hd⟩

/-- Transport the Laurent difference test to a primitive untilt. The
ranges need only contain sharps of the two characteristic p images,
as happens for the restrictions constructed by sharpRestriction. -/
theorem sharpDifference {L R M N : Type*} [CommRing L] [CommRing R] [CommRing M] [CommRing N]
    (hξ : ξ.IsPrimitive) (hu : IsUnit (π : D)) (hd : π ∣ ξ.coeff 0)
    (hp : (p : WittVector p Q.plus) - WittVector.teichmuller p π ∈ Ideal.span {ξ})
    (l : L →+* Q.plus) (r : R →+* Q.plus) (u : M →+* W) (v : N →+* W)
    (hl : ∀ a, untilt.sharp p Q (Ideal.span {ξ}) (l a) ∈ ((W).subtype.comp u).range)
    (hr : ∀ b, untilt.sharp p Q (Ideal.span {ξ}) (r b) ∈ ((W).subtype.comp v).range)
    (diff : ∀ σ : Q.plus → W ⧸ Ideal.span {(p : W)}, IsLocallyConstant σ →
      ∀ x : Q.plus, IsTopologicallyNilpotent (x : D) → ∀ z : Q.plus,
        ∃ a b, σ (x * z) = σ (l a - r b))
    (x : Q.plus) (hx : IsTopologicallyNilpotent (x : D)) (z : W) :
    ∃ a b w, (⟨untilt.sharp p Q _ x, untilt.sharp_mem_untiltPlus x⟩ : W) * z =
      u a - v b + p * w := by
  obtain ⟨σ, onto, hc, hs⟩ := sharpResidue hξ hu hd hp
  obtain ⟨y, hy⟩ := onto (Ideal.Quotient.mk _ z)
  obtain ⟨a,b,h⟩ := diff σ hc x hx y
  obtain ⟨c, hcl⟩ := hl a
  obtain ⟨d, hdr⟩ := hr b
  have he : σ (l a) = Ideal.Quotient.mk _ (u c) :=
    (hs _).trans (congrArg _ (Subtype.ext hcl.symm))
  have hf : σ (r b) = Ideal.Quotient.mk _ (v d) :=
    (hs _).trans (congrArg _ (Subtype.ext hdr.symm))
  rw [map_mul, map_sub, he, hf, hy, hs, ← map_mul, ← map_sub,
    Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨w, hw⟩ := h
  exact ⟨c, d, w, by rw [← hw, add_sub_cancel]⟩

end Residue

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
