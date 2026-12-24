module

public import TauCeti.RingTheory.DeltaRing.FreeAlgebra
public import TauCeti.RingTheory.DeltaRing.Quotient

/-!
# Toric polynomial δ-algebras

Complete I.3.5.6.2 and I.3.5.7.3, pp. 110, 113, and Ch, Proposition 1.1.2,
p. 3. Kill all the positive jets before completing. This also works when
multiplication by p on the coefficient ring has a kernel.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChToric

open TauCeti DeltaRing MvPolynomial

/-- Pull a δ-structure back along a change of coordinates. -/
@[instance_reducible] def pullDelta (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] [DeltaRing p B]
    (e : A ≃+* B) : DeltaRing p A where
  delta x := e.symm (delta p (e x))
  delta_zero := by rw [map_zero, delta_zero, map_zero]
  delta_one := by rw [map_one, delta_one, map_zero]
  delta_add x y := by
    rw [map_add, delta_add, map_add, map_add, map_addCorrection,
      e.symm_apply_apply, e.symm_apply_apply]
  delta_mul x y := by
    simp only [map_mul, delta_mul, map_add, map_pow, map_natCast, e.symm_apply_apply]

theorem pullDelta_map (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] [DeltaRing p B]
    (e : A ≃+* B) :
    letI := pullDelta p e
    IsDeltaMap p e.toRingHom := by
  let := pullDelta p e
  exact ⟨fun x => e.apply_symm_apply _⟩

section Quotient

variable (p : ℕ) (S : Type*) [CommRing S] (d : ℕ)
local notation "Free" => FreeDeltaAlgebra p S (Fin d)

/-- The defining ideal of the toric quotient. -/
@[expose] def positiveJets : Ideal Free :=
  Ideal.span (Set.range fun u : Fin d × ℕ => FreeDeltaAlgebra.X u.1 (u.2 + 1))

theorem positiveJets_stable [Fact p.Prime] [DeltaRing p S] :
    ∀ z ∈ positiveJets p S d, delta p z ∈ positiveJets p S d := by
  apply forall_delta_mem_span_iff.mpr
  rintro _ ⟨⟨i,n⟩,rfl⟩
  rw [FreeDeltaAlgebra.delta_X]
  exact Ideal.subset_span ⟨(i,n+1),rfl⟩

local notation "Q" => Free ⧸ positiveJets p S d
local notation "π" => Ideal.Quotient.mk (positiveJets p S d)

private def forgetJets : Free →ₐ[S] MvPolynomial (Fin d) S :=
  let f := (MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial (Fin d) S))
    (fun u : Fin d × ℕ => if u.2 = 0 then X u.1 else 0)).comp
      (FreeDeltaRing.equivMvPolynomial p (Fin d)).toRingHom
  (Algebra.TensorProduct.lift (Algebra.ofId S _) f.toIntAlgHom
    fun _ _ => Commute.all _ _).comp (FreeDeltaAlgebra.equivTensorProduct p S (Fin d)).toAlgHom

private theorem forgetJets_X (i : Fin d) (n : ℕ) :
    forgetJets p S d (FreeDeltaAlgebra.X i n) = if n = 0 then X i else 0 := by
  simp [forgetJets, FreeDeltaRing.equivMvPolynomial_X]

private theorem forgetJets_ker :
    positiveJets p S d ≤ RingHom.ker (forgetJets p S d).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨i,n⟩,rfl⟩
  exact (forgetJets_X p S d i (n+1)).trans (ite_eq_right n.succ_ne_zero)

private def fromQuotient : Q →ₐ[S] MvPolynomial (Fin d) S :=
  Ideal.Quotient.liftₐ _ (forgetJets p S d) fun _ hx => forgetJets_ker p S d hx

private theorem fromQuotient_X (i : Fin d) (n : ℕ) :
    fromQuotient p S d (π (FreeDeltaAlgebra.X i n)) = if n = 0 then X i else 0 :=
  forgetJets_X p S d i n

/-- The ordinary algebra of the toric quotient, with its generator in degree zero. -/
def polynomialEquiv : MvPolynomial (Fin d) S ≃ₐ[S] Q := by
  let f : MvPolynomial (Fin d) S →ₐ[S] Q :=
    aeval fun i => π (FreeDeltaAlgebra.X i 0)
  refine AlgEquiv.ofAlgHom f (fromQuotient p S d) ?_ ?_
  · apply Ideal.Quotient.algHom_ext S
    apply FreeDeltaAlgebra.algHom_ext
    intro i n
    change f (fromQuotient p S d (π (FreeDeltaAlgebra.X i n))) = π (FreeDeltaAlgebra.X i n)
    rw [fromQuotient_X]
    cases n with
    | zero => exact aeval_X _ _
    | succ n =>
      rw [ite_eq_right n.succ_ne_zero, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨(i,n),rfl⟩
  · apply MvPolynomial.algHom_ext
    intro i
    change fromQuotient p S d (f (X i)) = X i
    rw [show f (X i) = _ from aeval_X _ _, fromQuotient_X, ite_eq_left rfl]

theorem polynomialEquiv_X (i : Fin d) :
    polynomialEquiv p S d (X i) = π (FreeDeltaAlgebra.X i 0) :=
  aeval_X _ _

end Quotient

/-- Polynomials on d rank-one coordinates, kept separate from other δ-structures. -/
def ToricDeltaPoly (S : Type*) [CommRing S] (d : ℕ) := MvPolynomial (Fin d) S

namespace ToricDeltaPoly

variable (S : Type*) [CommRing S] (d : ℕ)

instance instCommRing : CommRing (ToricDeltaPoly S d) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin d) S))

instance instAlgebra : Algebra S (ToricDeltaPoly S d) :=
  inferInstanceAs (Algebra S (MvPolynomial (Fin d) S))

/-- Ordinary polynomial coordinates of the toric algebra. -/
def poly : ToricDeltaPoly S d ≃ₐ[S] MvPolynomial (Fin d) S := AlgEquiv.refl

/-- The ith rank-one coordinate. -/
def t (i : Fin d) : ToricDeltaPoly S d := (poly S d).symm (X i)

theorem poly_t (i : Fin d) : poly S d (t S d i) = X i := (poly S d).apply_symm_apply _

theorem poly_C (s : S) : poly S d (algebraMap S _ s) = C s := (poly S d).commutes s

variable (p : ℕ) [Fact p.Prime] [DeltaRing p S]

instance instDelta : DeltaRing p (ToricDeltaPoly S d) :=
  letI := DeltaRing.quotient _ (positiveJets_stable p S d)
  pullDelta p ((poly S d).trans (polynomialEquiv p S d)).toRingEquiv

theorem delta_t (i : Fin d) : delta p (t S d i) = 0 := by
  let := DeltaRing.quotient _ (positiveJets_stable p S d)
  let e := (poly S d).trans (polynomialEquiv p S d)
  apply e.injective
  have h := (pullDelta_map p e.toRingEquiv).map_delta (t S d i)
  change e (delta p (t S d i)) = delta p (e (t S d i)) at h
  rw [h, map_zero, show e (t S d i) = _ from polynomialEquiv_X p S d i,
    delta_quotient_mk, FreeDeltaAlgebra.delta_X, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨(i,0),rfl⟩

theorem delta_base : IsDeltaMap p (algebraMap S (ToricDeltaPoly S d)) := by
  let := DeltaRing.quotient _ (positiveJets_stable p S d)
  let e := (poly S d).trans (polynomialEquiv p S d)
  refine ⟨fun s => e.injective ?_⟩
  have h := (pullDelta_map p e.toRingEquiv).map_delta (algebraMap S _ s)
  change e (delta p _) = delta p (e _) at h
  rw [h, e.commutes, e.commutes]
  exact ((isDeltaMap_quotient_mk (positiveJets_stable p S d)).comp
    FreeDeltaAlgebra.isDeltaMap_algebraMap).map_delta s

variable {S d p} {D : Type*} [CommRing D]

theorem hom_ext {f g : ToricDeltaPoly S d →+* D}
    (hc : ∀ s, f (algebraMap S _ s) = g (algebraMap S _ s))
    (ht : ∀ i, f (t S d i) = g (t S d i)) : f = g := by
  exact MvPolynomial.ringHom_ext hc ht

private theorem toric_induction {P : ToricDeltaPoly S d → Prop}
    (x : ToricDeltaPoly S d) (c : ∀ s, P (algebraMap S _ s))
    (add : ∀ a b, P a → P b → P (a + b))
    (mul_X : ∀ a i, P a → P (a * t S d i)) : P x :=
  MvPolynomial.induction_on (motive := fun y : MvPolynomial (Fin d) S => P y) x c add mul_X

/-- δ-compatibility can be checked on the coefficients and the rank-one variables. -/
theorem isDeltaMap_iff [DeltaRing p D] (f : ToricDeltaPoly S d →+* D) :
    IsDeltaMap p f ↔ IsDeltaMap p (f.comp (algebraMap S _)) ∧
      ∀ i, delta p (f (t S d i)) = 0 := by
  refine ⟨fun h => ⟨h.comp (delta_base S d p), fun i => ?_⟩, ?_⟩
  · rw [← h.map_delta, delta_t, map_zero]
  rintro ⟨hc, ht⟩
  refine ⟨fun x => ?_⟩
  induction x using toric_induction with
  | c s =>
    rw [← (delta_base S d p).map_delta]
    exact hc.map_delta s
  | add a b ha hb => rw [delta_add, map_add, map_add, map_add, delta_add, ha, hb, map_addCorrection]
  | mul_X a i ha =>
    simp only [delta_mul, map_add, map_mul, map_pow, map_natCast, ha, delta_t, ht, map_zero]

/-- The universal δ-map out of the quotient over an arbitrary coefficient δ-map. -/
theorem existsUnique_lift [DeltaRing p D] (c : S →+* D) (hc : IsDeltaMap p c)
    (y : Fin d → D) (hy : ∀ i, delta p (y i) = 0) :
    ∃! f : ToricDeltaPoly S d →+* D, IsDeltaMap p f ∧ f.comp (algebraMap S _) = c ∧
      ∀ i, f (t S d i) = y i := by
  let f : ToricDeltaPoly S d →+* D := MvPolynomial.eval₂Hom c y
  have he : f.comp (algebraMap S _) = c := RingHom.ext (MvPolynomial.eval₂Hom_C c y)
  have ht (i) : f (t S d i) = y i := MvPolynomial.eval₂Hom_X' c y i
  refine ⟨f, ⟨(isDeltaMap_iff f).mpr ⟨he.symm ▸ hc, fun i => by rw [ht, hy]⟩,
    he, ht⟩, fun g hg => hom_ext (fun s => RingHom.congr_fun (hg.2.1.trans he.symm) s)
      (fun i => (hg.2.2 i).trans (ht i).symm)⟩

end ToricDeltaPoly
end Masullo.ADII.Scholze.PComplete.ChToric
