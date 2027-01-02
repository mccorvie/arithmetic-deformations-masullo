module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# One polynomial step of the André tower

Auxiliary algebra for Complete I.3.5.3.1, pp. 102–103 and BS §§7, 10. We describe
a quotient by a surjection and its kernel so that the same argument works with
any choice of representatives for the rings in the tower.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open Polynomial Ideal

variable {D E B : Type} [CommRing D] [CommRing E] [CommRing B]

section

private theorem ker_kill (f : D →+* E) (hf : Function.Surjective f)
    (r : E →+* B) (x : D) (hr : RingHom.ker r = span {f x}) :
    RingHom.ker (r.comp f) = span {x} ⊔ RingHom.ker f := by
  have he : span {f x} = Ideal.map f (span {x}) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← RingHom.comap_ker, hr, he, comap_map_of_surjective f hf]
  rfl

private theorem identify (f : D →+* E) (r : D →+* B) (hf : Function.Surjective f)
    (hr : Function.Surjective r) (h : RingHom.ker f = RingHom.ker r) :
    ∃ e : E ≃+* B, ∀ x, e (f x) = r x := by
  refine ⟨(RingHom.quotientKerEquivOfSurjective hf).symm.trans
    ((quotEquivOfEq h).trans (RingHom.quotientKerEquivOfSurjective hr)), fun x ↦ ?_⟩
  rw [RingEquiv.trans_apply, RingHom.quotientKerEquivOfSurjective_symm_apply,
    RingEquiv.trans_apply, quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]

private theorem pull_regular (f : D →+* E) (hf : Function.Injective f)
    {x : D} (hx : IsRegular (f x)) : IsRegular x := by
  refine (Commute.isRegular_iff (Commute.all x)).mpr fun y z h ↦ hf (hx.left ?_)
  exact (map_mul f x y).symm.trans ((congrArg f h).trans (map_mul f x z))

private theorem regular_C {a : D} (ha : IsRegular a) : IsRegular (C a) := by
  refine (Commute.isRegular_iff (Commute.all (C a))).mpr fun y z h ↦ ?_
  ext i
  apply ha.left
  simpa only [coeff_C_mul] using congrArg (fun f : D[X] ↦ f.coeff i) h

end

/-- Reduction of the polynomial ring itself modulo a constant. -/
theorem polynomialFiber (a : D) :
    ∃ e : (D[X] ⧸ span {C a}) ≃+* (D ⧸ span {a})[X],
      ∀ x, e (Ideal.Quotient.mk _ x) = x.map (Ideal.Quotient.mk _) := by
  apply identify _ (mapRingHom (Ideal.Quotient.mk (span {a})))
    Ideal.Quotient.mk_surjective (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective)
  rw [Polynomial.ker_mapRingHom, mk_ker, mk_ker, Ideal.map_span, Set.image_singleton]

/-- Reducing the relation modulo the parameter makes it the negative of the
old equation. Thus the new variable is free over the old double quotient. -/
theorem stepFiber (a g : D) {q : ℕ} (hq : 0 < q) (π : D[X] →+* E)
    (hs : Function.Surjective π) (hk : RingHom.ker π = span {C a ^ q * X - C g}) :
    ∃ e : (E ⧸ span {π (C a)}) ≃+* (D ⧸ span {a, g})[X],
      ∀ x, e (Ideal.Quotient.mk _ (π x)) = x.map (Ideal.Quotient.mk _) := by
  apply identify ((Ideal.Quotient.mk _).comp π) (mapRingHom (Ideal.Quotient.mk (span {a, g})))
    (Ideal.Quotient.mk_surjective.comp hs) (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective)
  rw [ker_kill π hs _ (C a) mk_ker, hk, ← span_insert, Polynomial.ker_mapRingHom,
    mk_ker, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [pow_succ', mul_assoc, ← neg_sub (C g), span_pair_neg, span_pair_sub_left_mul]

/-- The parameter stays regular after adjoining a solution of the linear relation.
Cancel the old equation in the reduction before cancelling the parameter upstairs. -/
theorem stepRegular {a g : D} (ha : IsRegular a)
    (hg : IsRegular (Ideal.Quotient.mk (span {a}) g)) {q : ℕ} (hq : 0 < q)
    (π : D[X] →+* E) (hs : Function.Surjective π)
    (hk : RingHom.ker π = span {C a ^ q * X - C g}) : IsRegular (π (C a)) := by
  refine (Commute.isRegular_iff (Commute.all _)).mpr
    (isLeftRegular_of_non_zero_divisor _ fun z hz ↦ ?_)
  obtain ⟨x, rfl⟩ := hs z
  rw [← map_mul, ← RingHom.mem_ker, hk, mem_span_singleton] at hz
  obtain ⟨y, hy⟩ := hz
  let r := mapRingHom (Ideal.Quotient.mk (span {a}))
  have hr : r (C a) = 0 := by
    rw [coe_mapRingHom, map_C, Ideal.Quotient.mk_singleton_self, map_zero]
  have he := congrArg r hy
  simp only [map_mul, map_sub, map_pow, hr, zero_pow hq.ne', zero_mul,
    zero_sub, neg_mul, eq_comm (a := (0 : (D ⧸ span {a})[X])), neg_eq_zero] at he
  have hreg : IsRegular (r (C g)) := by
    rw [show r (C g) = C (Ideal.Quotient.mk (span {a}) g) from map_C _]
    exact regular_C hg
  have hzero := hreg.left.mul_left_eq_zero_iff.mp he
  rw [← RingHom.mem_ker, Polynomial.ker_mapRingHom, mk_ker, Ideal.map_span,
    Set.image_singleton, mem_span_singleton] at hzero
  obtain ⟨w, rfl⟩ := hzero
  rw [mul_left_comm] at hy
  rw [← RingHom.mem_ker, hk, mem_span_singleton]
  exact ⟨w, (regular_C ha).left hy⟩

section

private theorem monicFlat {f : B[X]} (hf : f.Monic)
    (hd : Nontrivial B → 0 < f.natDegree) : (AdjoinRoot.of f).FaithfullyFlat := by
  cases subsingleton_or_nontrivial B with
  | inl h =>
    have := (AdjoinRoot.of f).codomain_trivial
    exact .of_bijective ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
      fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | inr h =>
    have := hf.free_adjoinRoot
    have := (AdjoinRoot.of.injective_of_monic_of_degree_pos hf
      (natDegree_pos_iff_degree_pos.mp (hd h))).nontrivial
    exact (RingHom.faithfullyFlat_algebraMap_iff).mpr
      (inferInstanceAs (Module.FaithfullyFlat B (AdjoinRoot f)))

private theorem fiberMonic {a g : E} (e : (E ⧸ span {a}) ≃+* B[X])
    (hm : (e (Ideal.Quotient.mk _ g)).Monic)
    (hd : Nontrivial B → 0 < (e (Ideal.Quotient.mk _ g)).natDegree) :
    IsRegular (Ideal.Quotient.mk (span {a}) g) ∧
      ∃ u : B →+* E ⧸ span {a, g}, u.FaithfullyFlat ∧
        ∀ (x : E) (b : B), e (Ideal.Quotient.mk _ x) = C b →
          u b = Ideal.Quotient.mk _ x := by
  refine ⟨pull_regular e.toRingHom e.injective hm.isRegular, ?_⟩
  let f := e (Ideal.Quotient.mk _ g)
  let r := e.toRingHom.comp (Ideal.Quotient.mk (span {a}))
  have hs : Function.Surjective r := e.surjective.comp Ideal.Quotient.mk_surjective
  have hk : RingHom.ker (AdjoinRoot.mk f) = span {r g} := by
    ext y
    rw [RingHom.mem_ker, AdjoinRoot.mk_eq_zero, mem_span_singleton]
    rfl
  have hk2 : RingHom.ker ((AdjoinRoot.mk f).comp r) =
      RingHom.ker (Ideal.Quotient.mk (span {a, g})) := by
    have hr : RingHom.ker r = span {a} := by
      ext y
      rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff e.toRingHom e.injective,
        Ideal.Quotient.eq_zero_iff_mem]
    rw [ker_kill r hs _ g hk, hr, mk_ker, sup_comm, span_insert]
  obtain ⟨i, hi⟩ := identify ((AdjoinRoot.mk f).comp r) (Ideal.Quotient.mk _)
    (AdjoinRoot.mk_surjective.comp hs)
    Ideal.Quotient.mk_surjective hk2
  refine ⟨i.toRingHom.comp (AdjoinRoot.of f),
    RingHom.FaithfullyFlat.stableUnderComposition _ _ (monicFlat hm hd)
      (.of_bijective i.bijective), fun x b hx ↦ ?_⟩
  have he : r x = C b := hx
  simpa only [RingHom.comp_apply, he, AdjoinRoot.mk_C, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom] using hi x

private theorem mappedMonic (a : E) (π : D[X] →+* E) (r : D →+* B)
    (e : (E ⧸ span {a}) ≃+* B[X])
    (he : ∀ x, e (Ideal.Quotient.mk _ (π x)) = x.map r)
    {f : D[X]} (hm : f.Monic) (hd : Nontrivial D → 0 < f.natDegree) :
    IsRegular (Ideal.Quotient.mk (span {a}) (π f)) ∧
      ∃ u : B →+* E ⧸ span {a, π f}, u.FaithfullyFlat ∧
        ∀ x, u (r x) = Ideal.Quotient.mk _ (π (C x)) := by
  have hmapped : (e (Ideal.Quotient.mk _ (π f))).Monic := he f ▸ hm.map r
  have hdeg : Nontrivial B → 0 < (e (Ideal.Quotient.mk _ (π f))).natDegree := by
    intro h
    rw [he, hm.natDegree_map]
    exact hd (domain_nontrivial r (map_zero r) (map_one r))
  obtain ⟨hreg, u, hu, h⟩ := fiberMonic e hmapped hdeg
  exact ⟨hreg, u, hu, fun x ↦ h _ _ ((he (C x)).trans (map_C _))⟩

end

/-- First stage, with the given presentation of the polynomial ring. -/
theorem initialMonic (t : D) (ht : IsRegular t) (π : D[X] →+* E)
    (hπ : Function.Bijective π) {f : D[X]} (hm : f.Monic)
    (hd : Nontrivial D → 0 < f.natDegree) :
    IsRegular (π (C t)) ∧ IsRegular (Ideal.Quotient.mk (span {π (C t)}) (π f)) ∧
      ∃ u : (D ⧸ span {t}) →+* E ⧸ span {π (C t), π f}, u.FaithfullyFlat ∧
        ∀ x, u (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (π (C x)) := by
  have hk : RingHom.ker ((Ideal.Quotient.mk (span {π (C t)})).comp π) =
      RingHom.ker (mapRingHom (Ideal.Quotient.mk (span {t}))) := by
    rw [ker_kill π hπ.2 _ (C t) mk_ker, (RingHom.injective_iff_ker_eq_bot π).mp hπ.1,
      sup_bot_eq, Polynomial.ker_mapRingHom, mk_ker, Ideal.map_span, Set.image_singleton]
  obtain ⟨e, he⟩ := identify ((Ideal.Quotient.mk _).comp π)
    (mapRingHom (Ideal.Quotient.mk _)) (Ideal.Quotient.mk_surjective.comp hπ.2)
    (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective) hk
  refine ⟨?_, mappedMonic _ π (Ideal.Quotient.mk _) e he hm hd⟩
  let i := RingEquiv.ofBijective π hπ
  apply pull_regular i.symm.toRingHom i.symm.injective
  change IsRegular (i.symm (i (C t)))
  rw [i.symm_apply_apply]
  exact regular_C ht

/-- A monic equation of positive degree in the new variable is regular modulo
the parameter and induces a faithfully flat map of double quotients. -/
theorem stepMonic (a g : D) {q : ℕ} (hq : 0 < q) (π : D[X] →+* E)
    (hs : Function.Surjective π) (hk : RingHom.ker π = span {C a ^ q * X - C g})
    {f : D[X]} (hm : f.Monic) (hd : Nontrivial D → 0 < f.natDegree) :
    IsRegular (Ideal.Quotient.mk (span {π (C a)}) (π f)) ∧
      ∃ u : (D ⧸ span {a, g}) →+* E ⧸ span {π (C a), π f}, u.FaithfullyFlat ∧
        ∀ x, u (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (π (C x)) := by
  obtain ⟨e, he⟩ := stepFiber a g hq π hs hk
  exact mappedMonic _ π (Ideal.Quotient.mk _) e he hm hd

/-- The step used in the tower, with next equation `U^p + b`. -/
theorem stepPower (p : ℕ) [Fact p.Prime] (a g b : D) {q : ℕ} (hq : 0 < q)
    (π : D[X] →+* E) (hs : Function.Surjective π)
    (hk : RingHom.ker π = span {C a ^ q * X - C g}) :
    IsRegular (Ideal.Quotient.mk (span {π (C a)}) (π (X ^ p + C b))) ∧
      ∃ u : (D ⧸ span {a, g}) →+* E ⧸ span {π (C a), π (X ^ p + C b)}, u.FaithfullyFlat ∧
        ∀ x, u (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (π (C x)) := by
  have hp := (Fact.out : p.Prime).pos
  exact stepMonic a g hq π hs hk (monic_X_pow_add_C b hp.ne')
    (fun _ ↦ by rw [natDegree_X_pow_add_C]; exact hp)

end Masullo.Foundations.PrismaticSite.AOmega.Andre
