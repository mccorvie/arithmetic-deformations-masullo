module

public import Masullo.PartII.Chapter3.PrimeBase.AdamsPrismatic_Lift

/-!
# The Adams envelope at a prime

Paper: Complete Theorem II.3.6.4.1, p. 197. The joint completion is itself an initial prism under the marked completed presentation.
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

local instance instFactPrimeAdamsPrismaticEnvelope (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

/-- Paper: Complete Theorem II.3.6.4.1, p. 197. On the actual joint completion of the
prime-power fractions, with base and presentation rings as in `base_completion` and
`presentation_completion`, the prime derivation and the image of dₚ give the bounded
prismatic envelope. Its structure map over Pₚ extends the inclusion into the fractions.
The marked ideal uses the images of all relations. The universal property tests maps
into arbitrary prisms in the target universe, with no boundedness assumption there. -/
theorem primewise_prismaticEnvelope :
    let marked := (Ideal.span {algebraMap A P (N.d p.val)} ⊔
      Q.K.map (Q.phi p)).map (algebraMap P Pp)
    ∃ (δA : DeltaRing p.val Ap) (δP : DeltaRing p.val Pp) (δD : DeltaRing p.val D)
      (a : Ap →+* Pp) (i : Pp →+* D),
      letI := δA
      letI := δP
      letI := δD
      (∀ x : A, δA.delta (algebraMap A Ap x) = algebraMap A Ap (canonicalDelta G.lambda p x)) ∧
      (∀ x : P, δP.delta (algebraMap P Pp x) = algebraMap P Pp (canonicalDelta Q.lambda p x)) ∧
      a.comp (algebraMap A Ap) = (algebraMap P Pp).comp (algebraMap A P) ∧
      i.comp (algebraMap P Pp) = (algebraMap F D).comp (algebraMap P F) ∧
      DeltaRing.IsDeltaMap p.val a ∧ DeltaRing.IsDeltaMap p.val i ∧
      ∃ Z₁ : TauCeti.Prism p.val Ap, Z₁.IsBounded ∧ Z₁.ideal = Ideal.span {algebraMap A Ap (N.d p.val)} ∧
      ∃ Z₀ : TauCeti.Prism p.val D, Z₀.IsBounded ∧
        Z₀.ideal = Ideal.span {i (a (algebraMap A Ap (N.d p.val)))} ∧
        marked.map i ≤ Z₀.ideal ∧
        ∀ (T : Type t) [CommRing T] [DeltaRing p.val T] (Z : TauCeti.Prism p.val T)
          (f : Pp →+* T), DeltaRing.IsDeltaMap p.val f → marked.map f ≤ Z.ideal →
          ∃! g : D →+* T, DeltaRing.IsDeltaMap p.val g ∧ Z₀.ideal.map g ≤ Z.ideal ∧
            g.comp i = f := by
  let b := ground Q N
  let c := (algebraMap F D).comp b
  obtain ⟨δA, hA₀, hZ₁⟩ := base_prism N p
  let := δA
  obtain ⟨Z₁, hZI, hZB⟩ := hZ₁
  obtain ⟨δP, δD, a, i, hP, ha, hi, hδa, hδi, eC, hk, hki⟩ := completed_delta_maps Q N p δA hA₀
  let := δP
  let := δD
  have Hc : (i.comp a).comp (algebraMap A Ap) = c := by
    rw [RingHom.comp_assoc, ha, ← RingHom.comp_assoc, hi, RingHom.comp_assoc]
    rfl
  obtain ⟨dA, hdA⟩ := canonicalDelta_isDeltaRing G.lambda G.special p
  let := dA
  have hδ : DeltaRing.IsDeltaMap p.val (algebraMap A Ap) := ⟨fun x => by
    change algebraMap A Ap (dA.delta x) = _
    rw [hdA, hA₀]⟩
  have hφ : c.comp (G.psi p.val p.property.ne_zero) = (DeltaRing.frobenius p.val D).comp c := by
    have hg := ((hδi.comp hδa).comp hδ).comp_frobenius
    have he : DeltaRing.frobenius p.val A = G.psi p.val p.property.ne_zero := by
      apply RingHom.ext
      intro x
      rw [DeltaRing.frobenius_apply, Prism.psi, G.special.coe_adamsRingHom,
        adams_eq_pow_add_delta G.lambda G.special p x]
      exact congrArg (fun y => x ^ p.val + (p.val : A) * y) (congrFun hdA x)
    rwa [Hc, he] at hg
  have hfg : (HF).FG := Ideal.FG.map ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg) _
  have hc : IsAdicComplete ((H).map c) D := by
    have he : (HF).map (algebraMap F D) = (H).map c := by simp only [Ideal.map_map, c, b]
    rw [← he]
    exact (IsAdicComplete.map_algebraMap_iff HF D).mpr (AdicCompletion.isAdicComplete hfg)
  obtain ⟨Z₀, hbound, hQ⟩ := prism_of_flat_complete N p c (joint_flat Q N p) hc hφ
  have he : Z₀.ideal = Ideal.span {i (a (algebraMap A Ap (N.d p.val)))} := by
    rw [hQ, ← N.generates p.val p.property.one_lt, Ideal.map_span, Set.image_singleton, ← Hc]
    rfl
  refine ⟨δA, δP, δD, a, i, hA₀, hP, ha, hi, hδa, hδi, Z₁, hZB, hZI, Z₀, hbound, he, ?_, ?_⟩
  · let K' := Ideal.span {algebraMap A P (N.d p.val)} ⊔ Q.K.map (Q.phi p)
    let k := algebraMap F D
    calc (K'.map (algebraMap P Pp)).map i = K'.map (i.comp (algebraMap P Pp)) := Ideal.map_map _ _
      _ = K'.map (k.comp (algebraMap P F)) := congrArg K'.map hi
      _ ≤ Ideal.span {c (N.d p.val)} := marked_le_span Q N p k
      _ = Z₀.ideal := by rw [hQ, ← N.generates p.val p.property.one_lt, Ideal.map_span, Set.image_singleton]
  · intro T _ _ Z f hf hm
    obtain ⟨g, ⟨hg, hgi⟩, huni⟩ := lift_marked_delta_map Q N p δP δD i hP eC T Z f hf hm hk hki
    refine ⟨g, ⟨hg, ?_, hgi⟩, fun g' hg' => huni g' ⟨hg'.1, hg'.2.2⟩⟩
    rw [he, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    change (g.comp i) (a (algebraMap A Ap (N.d p.val))) ∈ Z.ideal
    rw [hgi]
    have ha' := RingHom.congr_fun ha (N.d p.val)
    change a (algebraMap A Ap (N.d p.val)) = _ at ha'
    rw [ha']
    exact hm (Ideal.mem_map_of_mem f (Ideal.mem_map_of_mem (algebraMap P Pp)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))))

end Masullo.ADIV.AllOrders.AdamsCompletion
