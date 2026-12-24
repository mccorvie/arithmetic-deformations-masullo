module

public import Masullo.PartI.Chapter2.Globalisation.EnvelopeFiltrations
public import Masullo.PartI.Chapter3.Absolute.Frobenius.ToricAction

/-!
# The prime factor in the two fractional presentations

The homomorphism into F is specified inside the rational localization.
At joint precision, surjectivity follows by eliminating the factors away
from p. Extension from the p-factor gives a left inverse. Consequently
one can test equality of endomorphisms on that single factor.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open Masullo.ADII Masullo.ADII.Scholze.PrimeAction

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
  (p : Nat.Primes)

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The inclusion of
the p-factor into F is characterized by its fraction in the localization. -/
theorem existsUnique_primeFactorF :
    ∃! j : U.Ef U.J p →ₐ[P[e]] FV U, ∀ x,
      adamsRationalize P[e] (inclF U (j x)) =
        U.factorToRational p (x : Localization (U.denoms p)) := by
  refine ⟨(toF U).comp (U.includeFraction U.J p),
    U.toAmbient.multiplication_includeFraction U.J p, fun j hj => ?_⟩
  exact AlgHom.ext fun x => inclF_injective U (U.toAmbient.adamsRationalize_injective
    ((hj x).trans (U.toAmbient.multiplication_includeFraction U.J p x).symm))

/-- The p-factor map into the prime-power subalgebra. -/
def primeFactorF : U.Ef U.J p →ₐ[P[e]] FV U :=
  (existsUnique_primeFactorF U p).exists.choose

theorem primeFactorF_change (x : U.Ef U.J p) :
    toF U (U.includeFraction U.J p x) = primeFactorF U p x :=
  inclF_injective U (U.toAmbient.adamsRationalize_injective
    ((U.toAmbient.multiplication_includeFraction U.J p x).trans
      ((existsUnique_primeFactorF U p).exists.choose_spec x).symm))

/-- On the p-factor both augmentations land in exactly the same
classical divided power envelope. -/
theorem primeFactorF_reduction (x : U.Ef U.J p) :
    rhoF U (primeFactorF U p x) = U.fractional.rho (U.includeFraction U.J p x) := by
  rw [← primeFactorF_change, rhoF_toF]

section Precision
variable {A B : Type} [CommRing A] [CommRing B]

/-- The independent precision bounds in the base and the parameter. -/
@[expose] def jointIdeal (p : Nat.Primes) (k s : ℕ) (t : A) : Ideal A :=
  Ideal.span {(p.val : A) ^ k, t ^ s}

theorem jointIdeal_map (k s : ℕ) {t : A} {u : B} (f : A →+* B) (h : f t = u) :
    (jointIdeal p k s t).map f = jointIdeal p k s u := by
  rw [jointIdeal, jointIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    map_pow, map_natCast, map_pow, h]

/-- Descent of a parameter preserving homomorphism. -/
@[expose] def jointMap (p : Nat.Primes) (k s : ℕ) {t : A} {u : B} (f : A →+* B) (h : f t = u) :
    A ⧸ jointIdeal p k s t →+* B ⧸ jointIdeal p k s u :=
  Ideal.quotientMap _ f (Ideal.map_le_iff_le_comap.mp (jointIdeal_map p k s f h).le)

theorem jointMap_mk (k s : ℕ) {t : A} {u : B} (f : A →+* B) (h : f t = u) (x : A) :
    jointMap p k s f h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) := rfl

private theorem joint_nil (k s : ℕ) (t : A) :
    IsNilpotent (p.val : A ⧸ jointIdeal p k s t) ∧
      IsNilpotent (Ideal.Quotient.mk (jointIdeal p k s t) t) := by
  refine ⟨⟨k, ?_⟩, ⟨s, ?_⟩⟩
  · rw [← map_natCast (Ideal.Quotient.mk (jointIdeal p k s t)), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

end Precision

variable (k s : ℕ)
local notation "t" => algebraMap S P[e] h
local notation "J[" A "]" => jointIdeal p k s (algebraMap P[e] A t)
local notation "E" => U.Ef U.J p
local notation "B" => U.Bf U.J

/-- The B map on simultaneous quotients. -/
@[expose] def jointFactorB : E ⧸ J[E] →+* B ⧸ J[B] :=
  jointMap p k s (U.includeFraction U.J p).toRingHom ((U.includeFraction U.J p).commutes t)

/-- The F map on simultaneous quotients. -/
@[expose] def jointFactorF : E ⧸ J[E] →+* FV U ⧸ J[FV U] :=
  jointMap p k s (primeFactorF U p).toRingHom ((primeFactorF U p).commutes t)

/-- Multiplication on the simultaneous quotients. -/
@[expose] def jointChange : B ⧸ J[B] ≃+* FV U ⧸ J[FV U] :=
  Ideal.quotientEquiv _ _ (RingEquiv.ofBijective (toF U).toRingHom (toF_bijective U))
    (jointIdeal_map p k s (toF U).toRingHom ((toF U).commutes t)).symm

/-- Paper: Complete Proposition I.3.3.1.1, pp. 89–90. The finite
square commutes on every residue class, including unequal precisions. -/
theorem jointFactor_change (x : E ⧸ J[E]) :
    jointChange U p k s (jointFactorB U p k s x) = jointFactorF U p k s x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (Ideal.Quotient.mk J[FV U]) (primeFactorF_change U p y)

private theorem factorBijective {P : Type} [CommRing P] [Algebra S P] [IsDomain P] [CharZero P]
    (L : Ambient P) (I : Ideal P) (a : P →+* ℤ) (ha : a (algebraMap S P Polynomial.X) = 1) :
    Function.Bijective (jointMap p k s (L.includeFraction I p).toRingHom
      ((L.includeFraction I p).commutes (algebraMap S P h))) := by
  let x := algebraMap P (L.Ef I p) (algebraMap S P h)
  let y := algebraMap P (L.Bf I) (algebraMap S P h)
  let r := Ideal.Quotient.mk (jointIdeal p k s x)
  let q := Ideal.Quotient.mk (jointIdeal p k s y)
  obtain ⟨g, hg⟩ := extend_fraction L I p a ha r (joint_nil p k s x).1 (joint_nil p k s x).2
  have gy : g y = r x :=
    (congrArg g ((L.includeFraction I p).commutes _).symm).trans (hg x)
  have hk : jointIdeal p k s y ≤ RingHom.ker g := by
    apply Ideal.span_le.mpr
    rintro z (rfl | hz)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, map_natCast, ← map_natCast r,
        ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · obtain rfl := Set.mem_singleton_iff.mp hz
      rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, gy, ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  constructor
  · apply Function.LeftInverse.injective (g := Ideal.Quotient.lift _ g (fun _ h => hk h))
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hg b
  · intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨c, hc⟩ := fraction_image L I p a ha q (joint_nil p k s y).1 (joint_nil p k s y).2 b
    exact ⟨r c, hc⟩

/-- Paper: Complete Proposition I.3.3.1.1, pp. 89–90. Both quotient
maps are bijections, proved using extension and representatives in the
single prime factor. -/
theorem jointFactor_bijective :
    Function.Bijective (jointFactorB U p k s) ∧ Function.Bijective (jointFactorF U p k s) := by
  let a := MvPolynomial.eval₂Hom (Polynomial.evalRingHom (1 : ℤ)) (fun _ : Fin e => (0 : ℤ))
  have ha : a (algebraMap S P[e] Polynomial.X) = 1 := by
    simp only [a, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, Polynomial.coe_evalRingHom,
      Polynomial.eval_X]
  have hb : Function.Bijective (jointFactorB U p k s) :=
    factorBijective p k s U.toAmbient U.J a ha
  have he : ⇑(jointFactorF U p k s) = jointChange U p k s ∘ jointFactorB U p k s :=
    funext fun x => (jointFactor_change U p k s x).symm
  exact ⟨hb, he.symm ▸ (jointChange U p k s).bijective.comp hb⟩

section Actions

private theorem factor_action_dvd :
    algebraMap P[e] E t ∣ action U.toAmbient U.J p (algebraMap P[e] E t) := by
  simp only [h, map_sub, map_one, action_q U.toAmbient U.J p]
  exact sub_one_dvd_pow_sub_one _ _

/-- The actual fractional Frobenius preserves both bounds in the ideal. -/
theorem factor_action_le :
    J[E] ≤ (J[E]).comap (action U.toAmbient U.J p) := by
  apply Ideal.span_le.mpr
  rintro z (rfl | hz)
  · rw [SetLike.mem_coe, Ideal.mem_comap, map_pow, map_natCast]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · obtain rfl := Set.mem_singleton_iff.mp hz
    rw [SetLike.mem_coe, Ideal.mem_comap, map_pow]
    exact Ideal.mem_of_dvd _ (pow_dvd_pow_of_dvd (factor_action_dvd U p) s)
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- The finite action on the single prime factor. -/
@[expose] def factorAction : E ⧸ J[E] →+* E ⧸ J[E] :=
  Ideal.quotientMap _ (action U.toAmbient U.J p) (factor_action_le U p k s)

section
variable {A D : Type} [CommRing A] [CommRing D]

private theorem unique_action (f : A →+* D) (hf : Function.Bijective f) (a : A →+* A) :
    ∃! v : D →+* D, ∀ x, v (f x) = f (a x) := by
  let i := RingEquiv.ofBijective f hf
  have hw (x : A) : i.symm (f x) = x := i.symm_apply_apply x
  refine ⟨(f.comp a).comp i.symm.toRingHom, fun x => ?_, fun v hv => ?_⟩
  · exact congrArg (f.comp a) (hw x)
  · refine RingHom.ext fun z => ?_
    obtain ⟨x, rfl⟩ := hf.surjective z
    exact (hv x).trans (congrArg (f.comp a) (hw x)).symm

end

/-- Paper: Complete Proposition I.3.5.2.2, p. 101. There is a unique
finite Frobenius on B with the prescribed action on the p-factor. -/
theorem existsUnique_jointActionB :
    ∃! v : B ⧸ J[B] →+* B ⧸ J[B], ∀ x,
      v (jointFactorB U p k s x) = jointFactorB U p k s (factorAction U p k s x) :=
  unique_action _ (jointFactor_bijective U p k s).1 _

/-- The F action has the independent characterization on the p-factor. -/
theorem existsUnique_jointActionF :
    ∃! v : FV U ⧸ J[FV U] →+* FV U ⧸ J[FV U], ∀ x,
      v (jointFactorF U p k s x) = jointFactorF U p k s (factorAction U p k s x) :=
  unique_action _ (jointFactor_bijective U p k s).2 _

/-- Paper: Complete Proposition I.3.5.2.2, p. 101. Multiplication
intertwines the independently normalized actions on all residue classes. -/
theorem jointAction_change (y : B ⧸ J[B]) :
    jointChange U p k s ((existsUnique_jointActionB U p k s).exists.choose y) =
      (existsUnique_jointActionF U p k s).exists.choose (jointChange U p k s y) := by
  obtain ⟨x, rfl⟩ := (jointFactor_bijective U p k s).1.surjective y
  rw [(existsUnique_jointActionB U p k s).exists.choose_spec, jointFactor_change,
    jointFactor_change, (existsUnique_jointActionF U p k s).exists.choose_spec]

open Masullo.ADII.Affine Masullo.ADII.Scholze

local notation "PC" => primeCompletion p (coefficient U)
local notation "u" => RingHom.comp (toricUnit U p) (includeAt U p)
local notation "I" => jointIdeal p k s ((u) (algebraMap P[e] E t))

/-- The F quotient maps to the specified toric coefficients by
the actual inclusion on the p-factor. -/
def jointToToricF : FV U ⧸ J[FV U] →+* PC ⧸ I :=
  (jointMap p k s (u) rfl).comp
    (RingEquiv.ofBijective _ (jointFactor_bijective U p k s).2).symm.toRingHom

theorem jointToToricF_factor (x : E) :
    jointToToricF U p k s (jointFactorF U p k s (Ideal.Quotient.mk _ x)) =
      Ideal.Quotient.mk I ((u) x) := by
  let i := RingEquiv.ofBijective _ (jointFactor_bijective U p k s).2
  exact congrArg (jointMap p k s (u) rfl) (i.symm_apply_apply (Ideal.Quotient.mk _ x))

/-- Paper: Complete Proposition I.3.5.2.2, p. 101. On every B
representative from the p-factor the F action gives the residue of
the named operation on the jointly completed toric ring. -/
theorem jointToToricF_action (x : E) :
    jointToToricF U p k s ((existsUnique_jointActionF U p k s).exists.choose
      (jointChange U p k s (jointFactorB U p k s (Ideal.Quotient.mk _ x)))) =
      Ideal.Quotient.mk I (toricOperation U p ((u) x)) := by
  rw [jointFactor_change, (existsUnique_jointActionF U p k s).exists.choose_spec,
    factorAction, Ideal.quotientMap_mk, jointToToricF_factor]
  exact congrArg (Ideal.Quotient.mk I) (toricOperation_includeAt U p x).symm

end Actions

end Masullo.Complete.Globalisation
