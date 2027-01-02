module

public import Masullo.PartII.Chapter3.PrimeBase.AdamsPrismatic_Prism

/-!
# Transport of the prime derivation

Paper: Complete Theorem II.3.6.4.1, p. 197. Equip the actual completion of F with the δ-structure transported from the single factor. Identify both coefficient maps.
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

local instance instFactPrimeAdamsPrismaticDelta (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

@[instance_reducible] private def pullbackDelta {q : ℕ} {B Y : Type*} [CommRing B] [CommRing Y] [DeltaRing q Y]
    (e : B ≃+* Y) : DeltaRing q B where
  delta x := e.symm (DeltaRing.delta q (e x))
  delta_zero := by rw [map_zero, DeltaRing.delta_zero, map_zero]
  delta_one := by rw [map_one, DeltaRing.delta_one, map_zero]
  delta_add x y := by
    apply e.injective
    simp only [map_add, RingEquiv.apply_symm_apply, DeltaRing.delta_add, DeltaRing.map_addCorrection]
  delta_mul x y := by
    apply e.injective
    simp only [map_mul, map_add, map_pow, map_natCast, RingEquiv.apply_symm_apply,
      DeltaRing.delta_mul]

/-- The δ-operation induced from the one-prime presentation and the two structural maps. -/
theorem completed_delta_maps (δA : DeltaRing p.val Ap)
    (hA₀ : ∀ x : A, δA.delta (algebraMap A Ap x) = algebraMap A Ap (canonicalDelta G.lambda p x)) :
    ∃ (δP : DeltaRing p.val Pp) (δD : DeltaRing p.val D) (a : Ap →+* Pp) (i : Pp →+* D),
      letI := δP
      letI := δD
      (∀ x : P, δP.delta (algebraMap P Pp x) = algebraMap P Pp (canonicalDelta Q.lambda p x)) ∧
      a.comp (algebraMap A Ap) = (algebraMap P Pp).comp (algebraMap A P) ∧
      i.comp (algebraMap P Pp) = (algebraMap F D).comp (algebraMap P F) ∧
      DeltaRing.IsDeltaMap p.val a ∧ DeltaRing.IsDeltaMap p.val i ∧
      letI := Q.factorDelta N p
      let C := Q.formalFactor N p
      let HC := (HP).map (algebraMap P C)
      ∃ e : AdicCompletion HC C ≃+* D,
        let k := e.toRingHom.comp (algebraMap C (AdicCompletion HC C))
        DeltaRing.IsDeltaMap p.val k ∧ k.comp (algebraMap P C) = i.comp (algebraMap P Pp) := by
  let hA : (p.val : A) ∈ H := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hP : (p.val : P) ∈ HP := by
    simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap A P) hA
  obtain ⟨dA, hdA⟩ := canonicalDelta_isDeltaRing G.lambda G.special p
  obtain ⟨dP, hdP⟩ := canonicalDelta_isDeltaRing Q.lambda Q.special p
  let := dA
  let := dP
  let f := Algebra.ofId A P
  have hf : DeltaRing.IsDeltaMap p.val f.toRingHom := by
    refine ⟨fun x => ?_⟩
    change algebraMap A P (dA.delta x) = dP.delta (algebraMap A P x)
    rw [hdA, hdP, canonicalDelta, canonicalDelta, ← RingHom.toIntAlgHom_coe,
      MvPolynomial.comp_aeval_apply]
    simp only [RingHom.toIntAlgHom_coe, Q.map_lambda]
  let δP := DeltaRing.adicCompletion hP
  let a := AdicCompletion.mapₐ f (show H ≤ (HP).comap f from Ideal.le_comap_map)
  have ha := completionMap_delta hA hP f Ideal.le_comap_map hf
  have hA' : δA = DeltaRing.adicCompletion hA :=
    DeltaRing.eq_adicCompletion ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg) hA _
      (fun x => by rw [hA₀, ← hdA])
  let C := Q.formalFactor N p
  let HC := (HP).map (algebraMap P C)
  have hC : (p.val : C) ∈ HC := by
    simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap P C) hP
  let : DeltaRing p.val C := Q.factorDelta N p
  let g := Algebra.ofId P C
  have hg : DeltaRing.IsDeltaMap p.val g.toRingHom := by
    refine ⟨fun x => ?_⟩
    change algebraMap P C (dP.delta x) = _
    rw [hdP]
    exact Q.factor_delta_coeff N p x
  let j := AdicCompletion.mapₐ g (show HP ≤ HC.comap g from Ideal.le_comap_map)
  have hj := completionMap_delta hP hC g Ideal.le_comap_map hg
  obtain ⟨e, he⟩ := factorCompletion_equiv Q N p
  let := DeltaRing.adicCompletion hC
  let δD : DeltaRing p.val D := pullbackDelta e.toRingEquiv.symm
  have hd : @DeltaRing.IsDeltaMap p.val _ _ _ _ _ δD e.toRingEquiv.toRingHom :=
    ⟨fun x => congrArg (fun z => e (DeltaRing.delta p.val z)) (e.symm_apply_apply x).symm⟩
  refine ⟨δP, δD, a.toRingHom, e.toRingEquiv.toRingHom.comp j.toRingHom,
    fun x => (DeltaRing.delta_adicCompletion_algebraMap hP x).trans (congrArg _ (congrFun hdP x)),
    RingHom.ext (AdicCompletion.mapₐ_of f _), ?_, hA'.symm ▸ ha, hd.comp hj, e.toRingEquiv,
    hd.comp ⟨fun x => (DeltaRing.delta_adicCompletion_algebraMap hC x).symm⟩,
    RingHom.ext fun x => congrArg e (AdicCompletion.mapₐ_of g _ x).symm⟩
  apply RingHom.ext
  intro x
  change e (j (AdicCompletion.of HP P x)) = _
  rw [AdicCompletion.mapₐ_of, he]
  exact congrArg (AdicCompletion.of HF F) ((fromFactor Q N p).commutes x)

end Masullo.ADIV.AllOrders.AdamsCompletion
