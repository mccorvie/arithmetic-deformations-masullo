module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreFlat
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreUntilt
public import Mathlib.Algebra.Polynomial.Splits
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreWitt
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Finite perfectoid covers for monic equations

Paper: Complete Theorem I.3.5.3.1, pp. 102–103. Auxiliary construction for the period
comparison, following §1 of the direct Frobenius argument. The characteristic-`p`
Witt equation is an explicit input. We transport its solution through perfection
and completion, then untilt and iterate over finite families.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open TauCeti.Perfectoid Polynomial WittVector Ideal
open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime]

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- The characteristic-`p` input, before perfection or completion of the target. -/
@[expose] def WittInput (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {A : Type} [CommRing A] [CharP A p] (t : A), IsRegular t → ¬IsUnit t →
    ∀ F : (WittVector p A)[X], F.Monic → 0 < F.natDegree →
      ∃ (D : Type) (_ : CommRing D) (_ : CharP D p) (f : A →+* D),
        IsRegular (f t) ∧ (reduction f t).FaithfullyFlat ∧
        ∃ (x : D) (Y : WittVector p D), teichmuller p (f t) * Y =
          F.eval₂ (WittVector.map f) (teichmuller p x) + p * Y

/-- A cover has a `p`-regular integral perfectoid target and faithfully flat special fibre. -/
structure Cover (p : ℕ) [Fact p.Prime] (h : R →+* S) : Prop where
  perfectoid : IsIntegralPerfectoid p S
  regular : (p : S) ∈ S⁰
  flat : (ModP.map p h).FaithfullyFlat

namespace Cover

variable {h : R →+* S} {k : S →+* T}

/-- The identity gives the empty iteration. -/
theorem id [IsIntegralPerfectoid p R] (hr : (p : R) ∈ R⁰) : Cover p (RingHom.id R) := by
  refine ⟨inferInstance, hr, ?_⟩
  rw [ModP.map_id]
  exact .of_bijective Function.bijective_id

/-- Covers compose in the order of ring homomorphisms. -/
theorem comp (hk : Cover p k) (hh : Cover p h) : Cover p (k.comp h) := by
  refine ⟨hk.perfectoid, hk.regular, ?_⟩
  rw [ModP.map_comp]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _ hh.flat hk.flat

/-- Faithful flatness keeps the special fibre nonzero. -/
theorem not_isUnit [Fact ¬IsUnit (p : R)] (hh : Cover p h) : ¬IsUnit (p : S) :=
  mt span_singleton_eq_top.mpr (Ideal.Quotient.nontrivial_iff.mp hh.flat.injective.nontrivial)

/-- A cover of a ring with nonzero special fibre has nontrivial target. -/
theorem nontrivial [Fact ¬IsUnit (p : R)] (hh : Cover p h) : Nontrivial S := by
  have : Nontrivial (ModP S p) := hh.flat.injective.nontrivial
  exact (Ideal.Quotient.mk (span {(p : S)})).domain_nontrivial

/-- The chosen compatible roots of `p` map to compatible roots in the target. -/
theorem map_tilt [IsIntegralPerfectoid p R] [Fact ¬IsUnit (p : R)]
    (hh : Cover p h) {t : PreTilt R p} (ht : t.untilt = (p : R)) :
    letI := hh.perfectoid
    letI : Fact ¬IsUnit (p : S) := ⟨hh.not_isUnit⟩
    (PreTilt.map p h t).untilt = (p : S) := by
  have := hh.perfectoid
  have : Fact ¬IsUnit (p : S) := ⟨hh.not_isUnit⟩
  rw [PreTilt.untilt_natural, ht, map_natCast]

section

private theorem flat_iff (n : ℕ) :
    (ModP.map n h).FaithfullyFlat ↔ (reduction h (n : R)).FaithfullyFlat := by
  let e : S ⧸ span {h (n : R)} ≃+* ModP S n := quotEquivOfEq (by rw [map_natCast])
  have he : ModP.map n h = e.toRingHom.comp (reduction h (n : R)) := by
    refine RingHom.ext fun a ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [ModP.map_mk, RingHom.comp_apply, reduction_mk]
    exact (quotEquivOfEq_mk _ _).symm
  rw [he]
  refine ⟨fun hf ↦ ?_, RingHom.FaithfullyFlat.respectsIso.1 _ _⟩
  have hf2 := RingHom.FaithfullyFlat.respectsIso.1 _ e.symm hf
  simpa only [← RingHom.comp_assoc, RingEquiv.toRingHom_eq_coe, RingEquiv.symm_comp,
    RingHom.id_comp] using hf2

end

/-- The same cover is faithfully flat modulo each positive power of `p`. -/
theorem faithfullyFlat_pow (hh : Cover p h) (n : ℕ) (hn : 1 ≤ n) :
    (ModP.map (p ^ n) h).FaithfullyFlat := by
  rw [flat_iff, Nat.cast_pow]
  apply Andre.faithfullyFlat_pow _ ((flat_iff p).mp hh.flat) n hn
  rw [map_natCast]
  exact isRegular_iff_mem_nonZeroDivisors.mpr hh.regular

end Cover

section Transport

variable {A D E : Type} [CommRing A] [CommRing D] [CommRing E]

private theorem mapEquation {t : A} {F : (WittVector p A)[X]} {f : A →+* D}
    {x : D} {Y : WittVector p D} (i : D →+* E)
    (he : teichmuller p (f t) * Y = F.eval₂ (WittVector.map f) (teichmuller p x) + p * Y) :
    teichmuller p (i.comp f t) * WittVector.map i Y =
      F.eval₂ (WittVector.map (i.comp f)) (teichmuller p (i x)) + p * WittVector.map i Y := by
  simpa only [map_mul, map_add, map_natCast, map_teichmuller, map_wittEval,
    RingHom.comp_apply] using congrArg (WittVector.map i) he

private theorem completeAtImage (a : E) :
    IsAdicComplete (span {algebraMap E (AdicCompletion (span {a}) E) a})
      (AdicCompletion (span {a}) E) := by
  have hc := (IsAdicComplete.map_algebraMap_iff (S := AdicCompletion (span {a}) E)
    (span {a}) (AdicCompletion (span {a}) E)).mpr
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton a))
  rwa [Ideal.map_span, Set.image_singleton] at hc

/-- Faithful flatness rules out the zero completion, so the characteristic is exactly `p`. -/
private theorem targetCharP [CharP A p] {t : A} (ht : ¬IsUnit t) {u : A →+* E}
    (hf : (reduction u t).FaithfullyFlat) : CharP E p := by
  have : Nontrivial (A ⧸ span {t}) :=
    Ideal.Quotient.nontrivial_iff.mpr (mt span_singleton_eq_top.mp ht)
  have : Nontrivial (E ⧸ span {u t}) := hf.injective.nontrivial
  have : Nontrivial E := (Ideal.Quotient.mk (span {u t})).domain_nontrivial
  apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
  rw [← map_natCast u, CharP.cast_eq_zero A p, map_zero]

private theorem completeSolution [CharP A p] [PerfectRing A p] (input : WittInput p)
    (t : A) (hr : IsRegular t) (ht : ¬IsUnit t) (F : (WittVector p A)[X])
    (hm : F.Monic) (hd : 0 < F.natDegree) :
    ∃ (P : Type) (_ : CommRing P) (_ : CharP P p) (_ : PerfectRing P p) (u : A →+* P),
      IsAdicComplete (span {u t}) P ∧ u t ∈ P⁰ ∧ (reduction u t).FaithfullyFlat ∧
      ∃ (x : P) (Y : WittVector p P), teichmuller p (u t) * Y =
        F.eval₂ (WittVector.map u) (teichmuller p x) + p * Y := by
  obtain ⟨D, _, _, f, hreg, hflat, x, Y, he⟩ := input t hr ht F hm hd
  let i := PerfectClosure.of D p
  let a := i (f t)
  let P := AdicCompletion (span {a}) (PerfectClosure D p)
  let j := algebraMap (PerfectClosure D p) P
  obtain ⟨hperf, hu, hff⟩ := completed_perfection p hreg hflat
  exact ⟨P, inferInstance, targetCharP (p := p) ht hff, hperf, j.comp (i.comp f),
    completeAtImage a, hu.mem_nonZeroDivisors, hff, _, _, mapEquation j (mapEquation i he)⟩

end Transport

section Extensions

variable [IsIntegralPerfectoid p R] [Fact ¬IsUnit (p : R)] {t : PreTilt R p}

/-- Adjoin a root of a positive-degree monic polynomial by completing a solution
of the Witt equation and taking the quotient by the Fontaine generator. -/
theorem rootExtension (input : WittInput p) (hr : (p : R) ∈ R⁰) (ht : t.untilt = (p : R))
    {f : R[X]} (hf : f.Monic) (hd : 0 < f.natDegree) :
    ∃ (T : Type) (_ : CommRing T) (h : R →+* T), Cover p h ∧ ∃ z, (f.map h).IsRoot z := by
  obtain ⟨F, hF, hm, hdeg, _⟩ := existsMonicLift p hf hd
  have htreg := isRegular_iff_mem_nonZeroDivisors.mpr (tiltRegular ht hr)
  have htunit : ¬IsUnit t := fun h ↦ (Fact.out : ¬IsUnit (p : R)) (ht ▸ h.map PreTilt.untilt)
  obtain ⟨P, _, _, _, u, hc, hu, hflat, x, Y, he⟩ :=
    completeSolution input t htreg htunit F hm (hdeg.symm ▸ hd)
  have heq : tiltResidueMap u t = reduction u t := by
    refine RingHom.ext fun a ↦ ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [tiltResidueMap_apply, reduction_mk]
  obtain ⟨hperf, hreg, hff, hz⟩ := untiltExtension u ht hc hu (heq.symm ▸ hflat) hF he
  exact ⟨_, _, untiltMap u ht, ⟨hperf, hreg, hff⟩, hz⟩

/-- Split a monic polynomial over a cover by removing one linear factor at a time. -/
theorem splitExtension (input : WittInput p) (hr : (p : R) ∈ R⁰) (ht : t.untilt = (p : R))
    {f : R[X]} (hf : f.Monic) :
    ∃ (T : Type) (_ : CommRing T) (h : R →+* T), Cover p h ∧ (f.map h).Splits := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    by_cases hd : f.natDegree = 0
    · refine ⟨R, _, RingHom.id R, Cover.id hr, ?_⟩
      exact (Splits.of_natDegree_eq_zero hd).map _
    obtain ⟨S, _, h, hh, z, hz⟩ := rootExtension input hr ht hf (Nat.pos_of_ne_zero hd)
    have := hh.perfectoid
    have : Fact ¬IsUnit (p : S) := ⟨hh.not_isUnit⟩
    have : Nontrivial S := hh.nontrivial
    let g := f.map h /ₘ (X - C z)
    have he : (X - C z) * g = f.map h := mul_divByMonic_eq_iff_isRoot.mpr hz
    have hg : g.Monic := (monic_X_sub_C z).of_mul_monic_left (he.symm ▸ hf.map h)
    have hlt : g.natDegree < n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C z), natDegree_X_sub_C, hf.natDegree_map h]
      omega
    obtain ⟨T, _, k, hk, hs⟩ := ih _ hlt hh.regular (hh.map_tilt ht) hg rfl
    refine ⟨T, _, k.comp h, hk.comp hh, ?_⟩
    rw [← Polynomial.map_map, ← he, Polynomial.map_mul]
    exact ((Splits.X_sub_C z).map k).mul hs

/-- Split every member of a finite list over a single cover. -/
theorem splitList (input : WittInput p) (hr : (p : R) ∈ R⁰) (ht : t.untilt = (p : R))
    (fs : List R[X]) (hm : ∀ f ∈ fs, f.Monic) :
    ∃ (T : Type) (_ : CommRing T) (h : R →+* T), Cover p h ∧
      ∀ f ∈ fs, (f.map h).Splits := by
  induction fs with
  | nil => exact ⟨R, _, RingHom.id R, Cover.id hr, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons f fs ih =>
    obtain ⟨S, _, h, hh, hs⟩ := ih fun g hg ↦ hm g (List.mem_cons_of_mem _ hg)
    have := hh.perfectoid
    have : Fact ¬IsUnit (p : S) := ⟨hh.not_isUnit⟩
    obtain ⟨T, _, k, hk, hf⟩ := splitExtension input hh.regular (hh.map_tilt ht)
      ((hm f List.mem_cons_self).map h)
    refine ⟨T, _, k.comp h, hk.comp hh, fun g hg ↦ ?_⟩
    rw [← Polynomial.map_map]
    rcases List.mem_cons.mp hg with rfl | hmem
    · exact hf
    · exact (hs g hmem).map k

variable {ι : Type} [Finite ι]

/-- For indexed families, exhibit the factors with their original degree as index bound.
This works over rings with zero divisors. -/
theorem splitFamily (input : WittInput p) (hr : (p : R) ∈ R⁰) (ht : t.untilt = (p : R))
    (fs : ι → R[X]) (hm : ∀ i, (fs i).Monic) :
    ∃ (T : Type) (_ : CommRing T) (h : R →+* T), Cover p h ∧
      ∃ a : (i : ι) → Fin (fs i).natDegree → T,
        ∀ i, (fs i).map h = ∏ j, (X - C (a i j)) := by
  obtain ⟨l, _, hl⟩ := Finite.exists_univ_list ι
  have hmon : ∀ f ∈ l.map fs, f.Monic := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact hm i
  obtain ⟨T, _, h, hh, hs⟩ := splitList input hr ht (l.map fs) hmon
  have : Nontrivial T := hh.nontrivial
  have hfac (i : ι) : ∃ a : Fin (fs i).natDegree → T,
      (fs i).map h = ∏ j, (X - C (a j)) := by
    obtain ⟨s, he⟩ := splits_iff_exists_multiset.mp (hs (fs i) (List.mem_map_of_mem (hl i)))
    rw [((hm i).map h).leadingCoeff, map_one, one_mul] at he
    have hlen : (fs i).natDegree = s.toList.length := by
      rw [← (hm i).natDegree_map h, he, natDegree_multiset_prod_X_sub_C_eq_card,
        Multiset.length_toList]
    rw [hlen]
    refine ⟨fun j ↦ s.toList[j.val], ?_⟩
    exact he.trans ((Multiset.prod_map_toList s _).symm.trans
      (Fin.prod_univ_fun_getElem s.toList _).symm)
  choose a ha using hfac
  exact ⟨T, _, h, hh, a, ha⟩

/-- Split a list and simultaneously choose compatible roots to depth `m` for
a finite family. A root at the last level determines all the earlier levels. -/
theorem splitListAndRoots (input : WittInput p) (hr : (p : R) ∈ R⁰)
    (ht : t.untilt = (p : R)) (fs : List R[X]) (hm : ∀ f ∈ fs, f.Monic)
    (d : ι → R) (m : ℕ) :
    ∃ (T : Type) (_ : CommRing T) (h : R →+* T), Cover p h ∧
      (∀ f ∈ fs, (f.map h).Splits) ∧ ∃ r : ℕ → ι → T,
        (∀ i, r 0 i = h (d i)) ∧ (∀ n < m, ∀ i, r (n + 1) i ^ p = r n i) ∧
        ∀ i, r m i ^ (p ^ m) = h (d i) := by
  obtain ⟨l, _, hl⟩ := Finite.exists_univ_list ι
  let g (i : ι) : R[X] := X ^ (p ^ m) - C (d i)
  have hpos := pow_pos hp.out.pos m
  have hmon : ∀ f ∈ fs ++ l.map g, f.Monic := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact hm f h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact monic_X_pow_sub_C _ hpos.ne_zero
  obtain ⟨T, _, h, hh, hs⟩ := splitList input hr ht _ hmon
  have : Nontrivial T := hh.nontrivial
  have roots (i : ι) : ∃ z : T, z ^ (p ^ m) = h (d i) := by
    have hsplit := hs (g i) (List.mem_append.mpr (.inr (List.mem_map_of_mem (hl i))))
    dsimp only [g] at hsplit
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at hsplit
    obtain ⟨z, hz⟩ := hsplit.exists_eval_eq_zero
      (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rwa [natDegree_X_pow_sub_C])))
    rw [eval_sub, eval_X_pow, eval_C, sub_eq_zero] at hz
    exact ⟨z, hz⟩
  choose z hz using roots
  refine ⟨T, _, h, hh, fun f hf ↦ hs f (List.mem_append.mpr (.inl hf)),
    fun n i ↦ z i ^ (p ^ (m - n)), ?_, ?_, ?_⟩
  · simpa only [Nat.sub_zero] using hz
  · intro n hn i
    rw [← pow_mul, ← pow_succ, show m - (n + 1) + 1 = m - n by omega]
  · simpa only [Nat.sub_self, pow_zero, pow_one] using hz

/-- Simultaneously adjoin deep roots in the form used for approximation. -/
theorem adjoinRoots (input : WittInput p) (hr : (p : R) ∈ R⁰) (ht : t.untilt = (p : R))
    (d : ι → R) (m : ℕ) :
    ∃ (T : Type) (_ : CommRing T) (h : R →+* T), Cover p h ∧
      ∃ s : ι → T, ∀ i, s i ^ (p ^ m) = h (d i) := by
  obtain ⟨T, _, h, hh, _, r, _, _, hrm⟩ :=
    splitListAndRoots input hr ht [] (fun _ h ↦ (List.not_mem_nil h).elim) d m
  exact ⟨T, _, h, hh, r m, hrm⟩

end Extensions

end Masullo.Foundations.PrismaticSite.AOmega.Andre
