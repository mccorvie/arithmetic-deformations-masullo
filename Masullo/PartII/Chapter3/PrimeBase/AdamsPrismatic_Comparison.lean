module

public import Masullo.PartII.Chapter3.PrimeBase.AdamsPrismatic_Successive

/-!
# The direct and successive models

Paper: Complete Theorem II.3.6.4.1, p. 197. The direct completion has the same finite quotients as the successive completion. Hence it is flat and admits extensions to derived-complete rings.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits

universe u t

variable {A : Type u} [CommRing A] {G : Prism A}
variable {P : Type u} [CommRing P] [Algebra A P]
variable {R : Type*} [CommRing R] [Algebra A R]
variable (Q : DivisionsExact.Presentation G P R) (N : Normalized G) (p : Nat.Primes)

local notation "F" => Q.fractions N
local notation "H" => Ideal.span {(p.val : A)} ⊔ G.I
local notation "HP" => Ideal.map (algebraMap A P) H
local notation "HF" => Ideal.map (ground Q N) H
local notation "Ap" => AdicCompletion H A
local notation "Pp" => AdicCompletion HP P
local notation "D" => AdicCompletion HF F

local notation "JF" => G.I.map (ground Q N)
local notation "E" => AdicCompletion JF F
local notation "HE" => Ideal.map (algebraMap F E) HF
local notation "D₂" => AdicCompletion HE E

/-- First completing at I is invisible modulo every power of (p,I). -/
theorem successive :
    ∃ e : D ≃ₐ[F] D₂, ∀ x : F,
      e (AdicCompletion.of HF F x) = AdicCompletion.of HE E (algebraMap F E x) := by
  let i := Algebra.ofId F E
  apply completion_equiv_of_quotients HF HE i Ideal.le_comap_map
  intro b
  have hj : JF ≤ HF := Ideal.map_mono le_sup_right
  obtain ⟨g, hg⟩ := completion_open_quotient (G.locallyPrincipal.fg.map (ground Q N))
    ⟨b.val, Ideal.pow_right_mono hj b.val⟩
  have eq : ((HF) ^ b.val).map (algebraMap F E) = (HE) ^ b.val := Ideal.map_pow _ _ _
  let eq' : (E ⧸ ((HF) ^ b.val).map (algebraMap F E)) ≃+* E ⧸ (HE) ^ b.val :=
    Ideal.quotEquivOfEq eq
  refine ⟨g.trans eq', fun x => ?_⟩
  exact congrArg eq' (hg x)

/-- Flatness of the full completion over A. -/
theorem joint_flat : ((algebraMap F D).comp (ground Q N)).Flat := by
  obtain ⟨e,he⟩ := successive Q N p
  have ht : e.symm.toRingEquiv.toRingHom.comp
      ((algebraMap E D₂).comp (algebraMap F E)) = algebraMap F D := by
    refine RingHom.ext fun x => ?_
    exact (congrArg e.symm (he x).symm).trans (e.symm_apply_apply _)
  rw [← ht, RingHom.comp_assoc, RingHom.comp_assoc]
  exact (second_flat Q N p).comp (RingHom.Flat.of_bijective e.symm.bijective)

/-- Extension into rings which need only be derived complete. -/
theorem joint_lift {T : Type*} [CommRing T]
    (a : F →+* T) (c : A →+* T) (h : c = a.comp (ground Q N))
    (hc : TauCeti.IsDerivedComplete ((H).map c) T) :
    ∃ g : D →+* T, g.comp (algebraMap F D) = a := by
  have hpr : JF = ⊥ ∨ ∃ r : F, IsLeftRegular r ∧ JF = Ideal.span {r} := by
    rcases N.principal with hI | ⟨r,hr,hI⟩
    · exact Or.inl (by rw [hI, Ideal.map_bot])
    · exact Or.inr ⟨_, ground_regular Q N r hr, by rw [hI, Ideal.map_span, Set.image_singleton]⟩
  have hJ : (JF).map a ≤ (H).map c := by rw [Ideal.map_map, ← h]; exact Ideal.map_mono le_sup_right
  obtain ⟨l,hl⟩ := lift_ordinary_completion JF hpr a (hc.of_le hJ)
  obtain ⟨hp, e, he⟩ := second_model Q N p
  have ht : Function.Bijective (telescope T (l (p.val : E))) := by
    rw [map_natCast]
    apply hc.bijective
    simpa only [map_natCast] using Ideal.mem_map_of_mem c
      (show (p.val : A) ∈ H from Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  obtain ⟨g,hg⟩ := principal_extend _ hp e he l ht
  obtain ⟨v,hv⟩ := successive Q N p
  refine ⟨g.comp v.toRingEquiv.toRingHom, RingHom.ext fun x => ?_⟩
  exact (congrArg g (hv x)).trans ((RingHom.congr_fun hg (algebraMap F E x)).trans
    (RingHom.congr_fun hl x))

end Masullo.ADIV.AllOrders.AdamsCompletion
