module

public import Masullo.PartI.Chapter1.Completion.HabiroEnvelope
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete, Theorem I.3.5.3.1, p. 102 (`1:thm:s2-period`, lines 7909–7914).
Identify the actual finite Taylor maps from the Habiro ring and the completion
with reduction to the same polynomial quotient. The Habiro ideal is written
as in `Hab.quotientTower` for the sequence `(h ^ ·)`. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "Hpow(" R "," m ")" => Ideal.span {algebraMap S R (h ^ m)}

/-- Write the ideal used by `Hab.taylorLevel` as a principal ideal. -/
theorem taylorLevel_ideal (m : ℕ) : Ih ^ m = Ideal.span {h ^ m} :=
  Ideal.span_singleton_pow h m

/-- The inclusions defining the transition maps for Taylor quotients. -/
theorem hIdeal_anti (R : Type) [CommRing R] [Algebra S R] {m n : ℕ} (hm : m ≤ n) :
    Hpow(R,n) ≤ Hpow(R,m) :=
  Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ (pow_dvd_pow h hm))

/-- Finite Taylor expansion takes polynomials to their residue classes. -/
theorem taylorLevel_algebraMap (m : ℕ) (x : S) :
    taylorLevel m (algebraMap S Habiro x) = Ideal.Quotient.mk (Ih ^ m) x := by
  change taylorLevel m (ofS x) = _
  rw [taylorLevel, RingHom.comp_apply, proj_ofS, Ideal.Quotient.factor_mk]

/-- Finite Taylor expansion is onto, since every residue has a polynomial lift. -/
theorem taylorLevel_surjective (m : ℕ) : Function.Surjective (taylorLevel m) := by
  intro x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨algebraMap S Habiro s, taylorLevel_algebraMap m s⟩

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The kernel of finite Taylor
expansion is exactly `h^m ℋ`. For the reverse inclusion, use a polynomial
representative one level higher so that the proof also covers `m = 0`. -/
theorem taylorLevel_ker (m : ℕ) : RingHom.ker (taylorLevel m) = Hpow(Habiro,m) := by
  have hle : Hpow(Habiro,m) ≤ RingHom.ker (taylorLevel m) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, taylorLevel_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m
  refine le_antisymm (fun x hx => ?_) hle
  obtain ⟨y, hy⟩ := (quotient_bijective isTaylorOrCyclotomic_h
    (Nat.succ_pos m)).surjective (Ideal.Quotient.mk _ x)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.quotientMap_mk] at hy
  have hd := hIdeal_anti Habiro (Nat.le_succ m) (Ideal.Quotient.eq.mp hy)
  have hs := (RingHom.ker (taylorLevel m)).add_mem (hle hd) hx
  rw [sub_add_cancel, RingHom.mem_ker, taylorLevel_algebraMap,
    Ideal.Quotient.eq_zero_iff_mem] at hs
  rw [taylorLevel_ideal, Ideal.mem_span_singleton] at hs
  exact (Submodule.sub_mem_iff_right _ (Ideal.mem_span_singleton.mpr
    (map_dvd (algebraMap S Habiro) hs))).mp hd

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The canonical identification
`ℋ/(h^m) ≃ S/(h^m)` as algebras over the polynomial ring. -/
def habiroTaylorEquiv (m : ℕ) : (Habiro ⧸ Hpow(Habiro,m)) ≃ₐ[S] (S ⧸ Ih ^ m) :=
  let f : Habiro →ₐ[S] S ⧸ Ih ^ m :=
    { taylorLevel m with commutes' := taylorLevel_algebraMap m }
  (Ideal.quotientEquivAlgOfEq S (show Hpow(Habiro,m) = RingHom.ker f from
    (taylorLevel_ker m).symm)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := f) (taylorLevel_surjective m))

/-- The equivalence on representatives is precisely `Hab.taylorLevel`. -/
theorem habiroTaylorEquiv_mk (m : ℕ) (x : Habiro) :
    habiroTaylorEquiv m (Ideal.Quotient.mk _ x) = taylorLevel m x := by
  simp only [habiroTaylorEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]
  rfl

/-- The equivalence intertwines the transition maps in the Taylor tower. -/
theorem habiroTaylorEquiv_natural {m n : ℕ} (hm : m ≤ n) :
    (Ideal.Quotient.factorₐ S (Ideal.pow_le_pow_right (I := Ih) hm)).comp
        (habiroTaylorEquiv n).toAlgHom =
      (habiroTaylorEquiv m).toAlgHom.comp (Ideal.Quotient.factorₐ S (hIdeal_anti Habiro hm)) := by
  apply AlgHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact RingHom.congr_fun (taylorLevel_compat hm) x

/-- Reduction of the completed polynomial ring at precision `m`. -/
def completionTaylorEquiv (m : ℕ) : (Sh ⧸ Hpow(Sh,m)) ≃ₐ[S] (S ⧸ Ih ^ m) :=
  (Ideal.quotientEquivAlgOfEq S (show Hpow(Sh,m) = RingHom.ker (AdicCompletion.evalₐ Ih m) by
    rw [AdicCompletion.ker_evalₐ_eq_map_powTC (I := Ih) (Submodule.fg_span_singleton h),
      taylorLevel_ideal, Ideal.map_span, Set.image_singleton])).trans
    (Ideal.quotientKerAlgEquivOfSurjective (AdicCompletion.surjective_evalₐ Ih m))

/-- The equivalence reduces a series by the evaluation map of the completion. -/
theorem completionTaylorEquiv_mk (m : ℕ) (x : Sh) :
    completionTaylorEquiv m (Ideal.Quotient.mk _ x) = AdicCompletion.evalₐ Ih m x := by
  rw [completionTaylorEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

/-- Reduction from the completion is compatible with every transition. -/
theorem completionTaylorEquiv_natural {m n : ℕ} (hm : m ≤ n) :
    (Ideal.Quotient.factorₐ S (Ideal.pow_le_pow_right (I := Ih) hm)).comp
        (completionTaylorEquiv n).toAlgHom =
      (completionTaylorEquiv m).toAlgHom.comp (Ideal.Quotient.factorₐ S (hIdeal_anti Sh hm)) := by
  apply AlgHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact AdicCompletion.factor_evalₐTC hm x

/-- The Taylor homomorphism induces this isomorphism at every precision. -/
def taylorQuotient (m : ℕ) : (Habiro ⧸ Hpow(Habiro,m)) ≃ₐ[S] (Sh ⧸ Hpow(Sh,m)) :=
  (habiroTaylorEquiv m).trans (completionTaylorEquiv m).symm

/-- The two equivalences to the polynomial quotient agree under Taylor expansion. -/
theorem completionTaylorEquiv_taylorQuotient (m : ℕ) (x : Habiro ⧸ Hpow(Habiro,m)) :
    completionTaylorEquiv m (taylorQuotient m x) = habiroTaylorEquiv m x := by
  rw [taylorQuotient, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]

/-- Reduction of the actual Taylor homomorphism agrees with the isomorphism. -/
theorem taylorQuotient_mk (m : ℕ) (x : Habiro) :
    taylorQuotient m (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (taylor x) := by
  apply (completionTaylorEquiv m).injective
  rw [taylorQuotient, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, habiroTaylorEquiv_mk,
    completionTaylorEquiv_mk]
  exact (AdicCompletion.evalₐ_liftRingHom _ taylorLevel taylorLevel_compat m x).symm

/-- Naturality of the reduced Taylor isomorphisms. -/
theorem taylorQuotient_natural {m n : ℕ} (hm : m ≤ n) :
    (Ideal.Quotient.factorₐ S (hIdeal_anti Sh hm)).comp (taylorQuotient n).toAlgHom =
      (taylorQuotient m).toAlgHom.comp (Ideal.Quotient.factorₐ S (hIdeal_anti Habiro hm)) := by
  apply AlgHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, taylorQuotient_mk,
    Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk]

end Masullo.ADII.Hab
