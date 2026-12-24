module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Masullo.PartIII.Chapter4.LubinTateCrystals.Basis
import TauCeti.RingTheory.AdicCompletion.AlgHom
import Masullo.Foundations.Completion.Colon
import Masullo.PartIII.Chapter4.CompletedDeformation

/-!
# Naturality of the two completions

Complete (2026-12-13), Theorem III.4.2.4.1, p. 321, TeX lines 28945–28960.
-/

public section

noncomputable section

namespace Masullo.ADIII.CompletionComparison

open CategoryTheory NumberField

section FilteredAlgebra

variable {S A B : Type} [CommRing S] [CommRing A] [CommRing B]
  [Algebra S A] [Algebra S B]
variable (t : S)

local notation "I[" A "]" => Ideal.span {algebraMap S A t}
local notation "Adic[" A "]" => AdicCompletion I[A] A

/-- The factorial tower after reduction modulo the indicated power of the base element. -/
@[expose] def mixed (T : System A) (m : ℕ) : System A where
  level r := I[A] ^ m ⊔ T.level r
  anti := fun _ _ le ↦ sup_le_sup_left (T.anti le) _

/-- The factorial tower after extension of its ideals to the adic completion. -/
@[expose] def extended (T : System A) : System Adic[A] where
  level r := (T.level r).map (algebraMap A Adic[A])
  anti := fun _ _ le ↦ Ideal.map_mono (T.anti le)

/-- The transition in the power of the base element on the limits of the mixed towers. -/
@[expose] def mixedStep (T : System A) (m : ℕ) :
    (mixed t T (m + 1)).limit →+* (mixed t T m).limit :=
  (mixed t T (m + 1)).map (mixed t T m) (RingHom.id A) id monotone_id
    (fun _ ↦ by
      rw [Ideal.comap_id]
      exact sup_le_sup_right (Ideal.pow_le_pow_right (Nat.le_succ m)) _)

/-- The iterated limit `lim_m lim_r A/(t^m,T_r)` with its actual quotient transitions. -/
@[expose] def mixedLimit (T : System A) : Subring (∀ m, (mixed t T m).limit) :=
  TauCeti.ringTowerLimit (mixedStep t T)

/-- The levelwise quotient maps induce the comparison before taking the source quotient. -/
@[expose] def reduceFromLimit (T : System A) (m : ℕ) :
    T.limit →+* (mixed t T m).limit :=
  T.map (mixed t T m) (RingHom.id A) id monotone_id
    (fun _ ↦ by rw [Ideal.comap_id]; exact le_sup_right)

section Reduction

variable (T : System A)
local instance instBaseOnLimitCompletionsAndTorsion : Algebra S T.limit :=
  (T.of.comp (algebraMap S A)).toAlgebra

private theorem sw328_64_reduceFromLimit_kills (m : ℕ) :
    ∀ x ∈ I[T.limit] ^ m, reduceFromLimit t T m x = 0 := by
  suffices hk : I[T.limit] ^ m ≤ RingHom.ker (reduceFromLimit t T m) from
    fun _ hx ↦ RingHom.mem_ker.mp (hk hx)
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  have he : algebraMap S T.limit t ^ m = T.of (algebraMap S A t ^ m) :=
    (map_pow T.of _ m).symm
  rw [he]
  apply Subtype.ext
  funext r
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (le_sup_left : I[A] ^ m ≤ (mixed t T m).level r)
  rw [Ideal.span_singleton_pow]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- The reduction comparison `(lim_r A/T_r)/t^m → lim_r A/(t^m,T_r)`. -/
@[expose] def reduce (m : ℕ) :
    (T.limit ⧸ I[T.limit] ^ m) →+* (mixed t T m).limit :=
  Ideal.Quotient.lift _ (reduceFromLimit t T m) (by exact sw328_64_reduceFromLimit_kills t T m)

section

private theorem sw340_n02_map_val {D E : Type} [CommRing D] [CommRing E]
    (V : System D) (W : System E) (g : D →+* E)
    (hg : ∀ r, V.level r ≤ (W.level r).comap g) (x : V.limit) (r : ℕ) :
    (V.map W g id monotone_id hg x).val r =
      Ideal.quotientMap (W.level r) g (hg r) (x.val r) := by rfl

end

private theorem sw328_64_reduce_compat (m : ℕ) (x : Adic[T.limit]) :
    mixedStep t T m (reduce t T (m + 1) (AdicCompletion.evalₐ I[T.limit] (m + 1) x)) =
      reduce t T m (AdicCompletion.evalₐ I[T.limit] m x) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I[T.limit] (m + 1) x)
  rw [AdicCompletion.evalₐ_eq_mk_of_le (Nat.le_succ m) hy.symm, ← hy,
    reduce, reduce, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
  apply Subtype.ext
  funext r
  rw [mixedStep, reduceFromLimit, reduceFromLimit, sw340_n02_map_val,
    sw340_n02_map_val, sw340_n02_map_val]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y.val r)
  rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  rfl

/-- Completion in the factorial levels first, compared with the iterated mixed limit. -/
@[expose] def factorialFirst :
    Adic[T.limit] →+* mixedLimit t T where
  toFun x := ⟨fun m ↦ reduce t T m (AdicCompletion.evalₐ I[T.limit] m x),
    by
      apply TauCeti.mem_ringTowerLimit.mpr
      exact fun m ↦ sw328_64_reduce_compat t T m x⟩
  map_zero' := Subtype.ext (funext fun m ↦
    map_zero ((reduce t T m).comp (AdicCompletion.evalₐ I[T.limit] m).toRingHom))
  map_one' := Subtype.ext (funext fun m ↦
    map_one ((reduce t T m).comp (AdicCompletion.evalₐ I[T.limit] m).toRingHom))
  map_add' x y := Subtype.ext (funext fun m ↦
    map_add ((reduce t T m).comp (AdicCompletion.evalₐ I[T.limit] m).toRingHom) x y)
  map_mul' x y := Subtype.ext (funext fun m ↦
    map_mul ((reduce t T m).comp (AdicCompletion.evalₐ I[T.limit] m).toRingHom) x y)

end Reduction

private theorem sw328_64_eval_kills_extended (T : System A) (m r : ℕ) :
    ∀ x ∈ (extended t T).level r,
      Ideal.Quotient.factor (show I[A] ^ m ≤ (mixed t T m).level r from le_sup_left)
        (AdicCompletion.evalₐ I[A] m x) = 0 := by
  let q := (Ideal.Quotient.factor (show I[A] ^ m ≤ (mixed t T m).level r from le_sup_left)).comp
    (AdicCompletion.evalₐ I[A] m).toRingHom
  suffices hk : (T.level r).map (algebraMap A Adic[A]) ≤ RingHom.ker q from
    fun _ hx ↦ RingHom.mem_ker.mp (hk hx)
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, AlgHom.commutes, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact (le_sup_right : T.level r ≤ (mixed t T m).level r) ha

/-- The comparison on a single quotient of the adic completion by an extended factorial ideal. -/
@[expose] def extendedToMixed (T : System A) (m r : ℕ) :
    (Adic[A] ⧸ (extended t T).level r) →+* (A ⧸ (mixed t T m).level r) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.factor le_sup_left).comp (AdicCompletion.evalₐ I[A] m).toRingHom)
    (by exact sw328_64_eval_kills_extended t T m r)

private theorem sw328_64_extendedToMixed_compat (T : System A) (x : (extended t T).limit)
    (m r : ℕ) :
    (mixed t T m).step r (extendedToMixed t T m (r + 1) (x.val (r + 1))) =
      extendedToMixed t T m r (x.val r) := by
  rw [← (extended t T).compat x (Nat.le_succ r)]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (r + 1))
  rw [← ha, Ideal.Quotient.factor_mk, extendedToMixed, extendedToMixed,
    Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk, RingHom.comp_apply, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I[A] m a)
  rw [← hb]
  rfl

/-- At a fixed power of the base element, the adic-first completion maps to the mixed limit. -/
@[expose] def adicFirstRow (T : System A) (m : ℕ) :
    (extended t T).limit →+* (mixed t T m).limit where
  toFun x := ⟨fun r ↦ extendedToMixed t T m r (x.val r),
    by
      apply TauCeti.mem_ringTowerLimit.mpr
      exact sw328_64_extendedToMixed_compat t T x m⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_one' := Subtype.ext (funext fun _ ↦ map_one _)
  map_add' x y := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_mul' x y := Subtype.ext (funext fun _ ↦ map_mul _ _ _)

section

private theorem sw340_n02_row_val (T : System A) (m : ℕ) (x : (extended t T).limit) (r : ℕ) :
    (adicFirstRow t T m x).val r = extendedToMixed t T m r (x.val r) := by rfl

end

private theorem sw328_64_adicFirstRow_compat (T : System A) (m : ℕ) (x : (extended t T).limit) :
    mixedStep t T m (adicFirstRow t T (m + 1) x) = adicFirstRow t T m x := by
  apply Subtype.ext
  funext r
  rw [mixedStep, sw340_n02_map_val, sw340_n02_row_val, sw340_n02_row_val]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val r)
  rw [← ha, extendedToMixed, extendedToMixed, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk,
    RingHom.comp_apply, RingHom.comp_apply]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I[A] (m + 1) a)
  rw [AdicCompletion.evalₐ_eq_mk_of_le (Nat.le_succ m) hb.symm, ← hb]
  rfl

/-- Completion in the powers of the base element first, compared with the iterated mixed limit. -/
@[expose] def adicFirst (T : System A) : (extended t T).limit →+* mixedLimit t T where
  toFun x := ⟨fun m ↦ adicFirstRow t T m x, by
    apply TauCeti.mem_ringTowerLimit.mpr
    exact fun m ↦ sw328_64_adicFirstRow_compat t T m x⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_one' := Subtype.ext (funext fun _ ↦ map_one _)
  map_add' x y := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_mul' x y := Subtype.ext (funext fun _ ↦ map_mul _ _ _)

section Maps

variable {T : System A} {U : System B}
variable (f : A →ₐ[S] B)

private theorem sw328_64_map_pow (m : ℕ) :
    I[A] ^ m ≤ (I[B] ^ m).comap f.toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]

/-- A map of algebras on the quotients by the same power of the base element. -/
@[expose] def powMap (m : ℕ) : (A ⧸ I[A] ^ m) →+* (B ⧸ I[B] ^ m) :=
  Ideal.quotientMap _ f.toRingHom (by exact sw328_64_map_pow t f m)

private theorem sw328_64_adicMap_compat {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn)).comp
        ((powMap t f n).comp (AdicCompletion.evalₐ I[A] n).toRingHom) =
      (powMap t f m).comp (AdicCompletion.evalₐ I[A] m).toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I[A] n x)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [AdicCompletion.evalₐ_eq_mk_of_le hmn ha.symm, ← ha]
  rfl

/-- The induced map on the adic completions, obtained by lifting the maps on the power quotients. -/
@[expose] def adicMap : Adic[A] →+* Adic[B] :=
  AdicCompletion.liftRingHom I[B] (fun m ↦ (powMap t f m).comp (AdicCompletion.evalₐ I[A] m).toRingHom)
    (by exact sw328_64_adicMap_compat t f)

private theorem sw328_64_mixedMap_le (hf : ∀ r, T.level r ≤ (U.level r).comap f.toRingHom)
    (m r : ℕ) :
    (mixed t T m).level r ≤ ((mixed t U m).level r).comap f.toRingHom := by
  apply sup_le
  · exact (sw328_64_map_pow t f m).trans (Ideal.comap_mono le_sup_left)
  · exact (hf r).trans (Ideal.comap_mono le_sup_right)

/-- The induced map on the limit of the mixed quotients at a fixed power of the base element. -/
@[expose] def mixedRowMap (hf : ∀ r, T.level r ≤ (U.level r).comap f.toRingHom)
    (m : ℕ) : (mixed t T m).limit →+* (mixed t U m).limit :=
  (mixed t T m).map (mixed t U m) f.toRingHom id monotone_id
    (by exact sw328_64_mixedMap_le t f hf m)

private theorem sw328_64_mixedMap_compat (hf : ∀ r, T.level r ≤ (U.level r).comap f.toRingHom)
    (m : ℕ) (x : (mixed t T (m + 1)).limit) :
    mixedStep t U m (mixedRowMap t f hf (m + 1) x) =
      mixedRowMap t f hf m (mixedStep t T m x) := by
  apply Subtype.ext
  funext r
  simp only [mixedStep, mixedRowMap, sw340_n02_map_val]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val r)
  rw [← ha]
  rfl

/-- The induced map on the iterated mixed limits, given by the original map on each quotient. -/
@[expose] def mixedMap (hf : ∀ r, T.level r ≤ (U.level r).comap f.toRingHom) :
    mixedLimit t T →+* mixedLimit t U where
  toFun x := ⟨fun m ↦ mixedRowMap t f hf m (x.val m), by
    apply TauCeti.mem_ringTowerLimit.mpr
    intro m
    exact (sw328_64_mixedMap_compat t f hf m (x.val (m + 1))).trans
      (congrArg (mixedRowMap t f hf m) (TauCeti.mem_ringTowerLimit.mp x.property m))⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_one' := Subtype.ext (funext fun _ ↦ map_one _)
  map_add' x y := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_mul' x y := Subtype.ext (funext fun _ ↦ map_mul _ _ _)

private theorem sw328_64_extendedMap_le (hf : ∀ r, T.level r ≤ (U.level r).comap f.toRingHom)
    (r : ℕ) :
    (extended t T).level r ≤ ((extended t U).level r).comap (adicMap t f) := by
  rw [extended, extended]
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  have he : adicMap t f (algebraMap A Adic[A] a) = algebraMap B Adic[B] (f a) := by
    apply AdicCompletion.ext_evalₐ
    intro m
    rw [adicMap, AdicCompletion.evalₐ_liftRingHom _ _ (sw328_64_adicMap_compat t f),
      RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, AlgHom.commutes,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq]
    rfl
  rw [Ideal.mem_comap, Ideal.mem_comap, he]
  exact Ideal.mem_map_of_mem _ (hf r ha)

/-- The induced map after adic completion and then completion in the extended ideals. -/
@[expose] def adicFirstMap (hf : ∀ r, T.level r ≤ (U.level r).comap f.toRingHom) :
    (extended t T).limit →+* (extended t U).limit :=
  (extended t T).map (extended t U) (adicMap t f) id monotone_id
    (by exact sw328_64_extendedMap_le t f hf)

local instance instBaseOnSourceLimitCompletionsAndTorsion : Algebra S T.limit :=
  (T.of.comp (algebraMap S A)).toAlgebra

local instance instBaseOnTargetLimitCompletionsAndTorsion : Algebra S U.limit :=
  (U.of.comp (algebraMap S B)).toAlgebra

private theorem sw328_64_factorialMap_commutes (hf : ∀ r, T.level r ≤ (U.level r).comap f.toRingHom)
    (s : S) :
    T.map U f.toRingHom id monotone_id hf (algebraMap S T.limit s) =
      algebraMap S U.limit s := by
  apply Subtype.ext
  funext r
  exact congrArg (Ideal.Quotient.mk (U.level r)) (f.commutes s)

/-- The induced base-algebra map on the limits of the factorial towers. -/
@[expose] def factorialMap (hf : ∀ r, T.level r ≤ (U.level r).comap f.toRingHom) :
    T.limit →ₐ[S] U.limit where
  __ := T.map U f.toRingHom id monotone_id hf
  commutes' := by exact sw328_64_factorialMap_commutes f hf

/-- The induced map on reductions of the two factorial completions. -/
@[expose] def factorialReductionMap (hf : ∀ r, T.level r ≤ (U.level r).comap f.toRingHom)
    (m : ℕ) : (T.limit ⧸ I[T.limit] ^ m) →+* (U.limit ⧸ I[U.limit] ^ m) :=
  powMap t (factorialMap f hf) m

/-- The induced map after factorial completion and then adic completion. -/
@[expose] def factorialFirstMap (hf : ∀ r, T.level r ≤ (U.level r).comap f.toRingHom) :
    Adic[T.limit] →+* Adic[U.limit] :=
  adicMap t (factorialMap f hf)

end Maps

section

open Ideal.Quotient

-- Read a compatible column of power quotients as a point of the adic completion.
private theorem sw340_n02_lift (J : Ideal A) (x : ∀ m : ℕ, A ⧸ J ^ m)
    (hx : ∀ m, factor (Ideal.pow_le_pow_right (Nat.le_succ m)) (x (m + 1)) = x m) :
    ∃ a : AdicCompletion J A, ∀ m, AdicCompletion.evalₐ J m a = x m := by
  choose b hb using fun m ↦ mk_surjective (x m)
  have hc : AdicCompletion.IsAdicCauchy J A b := by
    apply (AdicCompletion.isAdicCauchy_iff J A b).mpr
    intro n
    have hn := hx n
    rw [← hb, ← hb, factor_mk] at hn
    apply SModEq.sub_mem.mpr
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact Ideal.Quotient.eq.mp hn.symm
  refine ⟨AdicCompletion.mk J A ⟨b, hc⟩, fun n ↦ ?_⟩
  exact (AdicCompletion.evalₐ_mk J n ⟨b, hc⟩).trans (hb n)

-- Closedness of the extended ideal. For J = Gᵣ, the colon formula makes the
-- difference of consecutive representatives at levels r + n and r + n + 1 a multiple
-- of (h^r bᵣ) h^n. Summing the remaining coefficients gives a single multiple
-- of h^r bᵣ in the completion, even if J is infinitely generated.
private theorem sw340_n02_closed (a b : A) (J : Ideal A) (r : ℕ)
    (hb : a ^ r * b ∈ J)
    (hc : ∀ n z, a ^ (r + n) * z ∈ J → b ∣ z)
    (x : AdicCompletion (Ideal.span {a}) A)
    (hx : ∀ n : ℕ, ∃ z ∈ J, AdicCompletion.evalₐ (Ideal.span {a}) n x =
      mk _ z) : x ∈ J.map (algebraMap A _) := by
  let I := Ideal.span {a}
  let i := algebraMap A (AdicCompletion I A)
  choose z hz he using hx
  have hd (n : ℕ) : ∃ d, z (r + (n + 1)) - z (r + n) = (a ^ r * b) * (a ^ n * d) := by
    have e := AdicCompletion.evalₐ_eq_mk_of_le (Nat.le_succ (r + n)) (he (r + (n + 1)))
    rw [he (r + n), Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at e
    obtain ⟨w, hw⟩ := e.neg_right
    rw [neg_sub] at hw
    have hw' : a ^ (r + n) * w ∈ J := by rw [← hw]; exact J.sub_mem (hz _) (hz _)
    obtain ⟨d, rfl⟩ := hc n w hw'
    exact ⟨d, by rw [hw, pow_add]; ac_rfl⟩
  choose d hd' using hd
  let y (n : ℕ) := ∑ k ∈ Finset.range n, a ^ k * d k
  have hy (n : ℕ) : y (n + 1) = y n + a ^ n * d n := Finset.sum_range_succ _ _
  have hzy (n : ℕ) : z (r + n) = z r + (a ^ r * b) * y n := by
    induction n with
    | zero => simp only [y, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    | succ n ih =>
      rw [hy, mul_add, ← add_assoc (z r), ← ih, add_comm (z (r + n))]
      exact sub_eq_iff_eq_add.mp (hd' n)
  obtain ⟨u, hu⟩ := sw340_n02_lift I (fun n ↦ mk _ (y n)) (by
    intro n
    rw [factor_mk, Ideal.Quotient.eq, hy, add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self a) n))
  have hxe : x = i (z r) + i (a ^ r * b) * u := by
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_eq_mk_of_le (Nat.le_add_left n r) (he (r + n)), hzy,
      map_add, map_mul, map_add, map_mul (AdicCompletion.evalₐ _ n), hu]
    rw [AlgHom.commutes, AlgHom.commutes]
    rfl
  rw [hxe]
  exact Ideal.add_mem _ (Ideal.mem_map_of_mem _ (hz _))
    (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hb))

variable (T : System A)

private theorem sw340_n02_ext_inj (r : ℕ) (b : A)
    (hb : algebraMap S A t ^ r * b ∈ T.level r)
    (hc : ∀ n z, algebraMap S A t ^ (r + n) * z ∈ T.level r → b ∣ z)
    (x y : Adic[A] ⧸ (extended t T).level r)
    (he : ∀ m, extendedToMixed t T m r x = extendedToMixed t T m r y) : x = y := by
  obtain ⟨u, rfl⟩ := mk_surjective x
  obtain ⟨v, rfl⟩ := mk_surjective y
  apply Ideal.Quotient.eq.mpr
  apply sw340_n02_closed _ b _ r hb hc
  intro n
  have hz : extendedToMixed t T n r (mk _ (u - v)) = 0 := by
    rw [map_sub, map_sub, he, sub_self]
  obtain ⟨a, ha⟩ := mk_surjective (AdicCompletion.evalₐ I[A] n (u - v))
  rw [extendedToMixed, lift_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, ← ha] at hz
  have hm : a ∈ I[A] ^ n ⊔ T.level r := eq_zero_iff_mem.mp hz
  obtain ⟨w, hw, z, hz', rfl⟩ := Submodule.mem_sup.mp hm
  exact ⟨z, hz', by rw [← ha, map_add, eq_zero_iff_mem.mpr hw, zero_add]⟩

private theorem sw340_n02_ext_surj (x : mixedLimit t T) (r : ℕ) :
    ∃ u : Adic[A] ⧸ (extended t T).level r,
      ∀ m, extendedToMixed t T m r u = (x.val m).val r := by
  let V : System A := ⟨fun m ↦ I[A] ^ m, fun _ _ hij ↦ Ideal.pow_le_pow_right hij⟩
  let W := V.addIdeal (T.level r)
  have hc : (fun m ↦ (x.val m).val r) ∈ W.limit := by
    apply TauCeti.mem_ringTowerLimit.mpr
    intro m
    have he := congrArg (fun z : (mixed t T m).limit ↦ z.val r)
      (TauCeti.mem_ringTowerLimit.mp x.property m)
    exact he
  obtain ⟨y, hy⟩ := V.addIdealMap_surjective (T.level r) ⟨_, hc⟩
  obtain ⟨a, ha⟩ := sw340_n02_lift I[A] y.val (fun m ↦ V.compat y (Nat.le_succ m))
  refine ⟨mk _ a, fun m ↦ ?_⟩
  rw [extendedToMixed, lift_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, ha]
  exact (V.addIdealMap_apply _ y m).symm.trans
    (congrArg (fun z : W.limit ↦ z.val m) hy)

private theorem sw340_n02_adic_bij
    (hi : ∀ r, 1 ≤ r → ∀ x y, (∀ m, extendedToMixed t T m r x =
      extendedToMixed t T m r y) → x = y) : Function.Bijective (adicFirst t T) := by
  constructor
  · intro x y he
    apply Subtype.ext
    funext r
    rw [← (extended t T).compat x (Nat.le_succ r), ← (extended t T).compat y (Nat.le_succ r)]
    exact congrArg _ (hi _ (Nat.succ_pos r) _ _ fun m ↦
      congrArg (fun z : mixedLimit t T ↦ (z.val m).val (r + 1)) he)
  intro x
  choose y hy using sw340_n02_ext_surj t T x
  -- Descend from r + 1 so that uniqueness is needed only at positive levels.
  let z := fun r ↦ (extended t T).step r (y (r + 1))
  have hz (r m : ℕ) : extendedToMixed t T m r (z r) = (x.val m).val r := by
    rw [← (mixed t T m).compat (x.val m) (Nat.le_succ r), ← hy]
    dsimp only [z]
    obtain ⟨a, ha⟩ := mk_surjective (y (r + 1))
    rw [← ha]
    obtain ⟨b, hb⟩ := mk_surjective (AdicCompletion.evalₐ I[A] m a)
    simp only [System.step, factor_mk, extendedToMixed, lift_mk, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← hb]
    rfl
  have hc : z ∈ (extended t T).limit := by
    apply TauCeti.mem_ringTowerLimit.mpr
    intro r
    exact congrArg ((extended t T).step r) (hi (r + 1) (Nat.succ_pos r) (z (r + 1)) (y (r + 1))
      (fun m ↦ (hz _ m).trans (hy _ m).symm))
  exact ⟨⟨z, hc⟩, Subtype.ext (funext fun m ↦ Subtype.ext (funext fun r ↦ hz r m))⟩

end

section

open Ideal.Quotient

variable (T : System A)

private local instance sw340_n02_base (V : System A) : Algebra S V.limit :=
  (V.of.comp (algebraMap S A)).toAlgebra

-- Transport the quotient comparison along equalities of the two ideals and
-- the two towers. Checking representatives fixes the map uniquely.
private theorem sw340_n02_red_aux (a : A) (hc : T.ColonShrinks a)
    (V : System A) (hv : V = T.addIdeal (Ideal.span {a}))
    (J : Ideal T.limit) (hj : J = Ideal.span {T.of a})
    (q : T.limit ⧸ J →+* V.limit)
    (hq : ∀ (x : T.limit) (r : ℕ) (b : A), x.val r = mk (T.level r) b → (q (mk J x)).val r = mk _ b) :
    Function.Bijective q := by
  subst V J
  suffices q = (T.quotientAddIdealEquiv a hc).toRingHom by
    rw [this]
    exact (T.quotientAddIdealEquiv a hc).bijective
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := mk_surjective x
  rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, System.quotientAddIdealEquiv_mk]
  apply Subtype.ext
  funext r
  obtain ⟨b, hb⟩ := mk_surjective (y.val r)
  rw [hq y r b hb.symm, System.addIdealMap_apply, ← hb, factor_mk]

private theorem sw340_n02_red (m : ℕ) (hc : T.ColonShrinks (algebraMap S A t ^ m)) :
    Function.Bijective (reduce t T m) := by
  apply sw340_n02_red_aux T _ hc
  · have he : (mixed t T m).level = (T.addIdeal (Ideal.span {algebraMap S A t ^ m})).level := by
      funext r
      rw [System.addIdeal_level, sup_comm, ← Ideal.span_singleton_pow]
      rfl
    have ext (V W : System A) (e : V.level = W.level) : V = W := by
      cases V
      cases W
      cases e
      rfl
    exact ext _ _ he
  · rw [Ideal.span_singleton_pow, map_pow]
    rfl
  · intro x r b hb
    rw [reduce, lift_mk, reduceFromLimit, sw340_n02_map_val, hb]
    rfl

private theorem sw340_n02_factorial_bij (hi : ∀ m, Function.Bijective (reduce t T m)) :
    Function.Bijective (factorialFirst t T) := by
  constructor
  · intro x y he
    apply AdicCompletion.ext_evalₐ
    intro m
    exact (hi m).1 (congrArg (fun z : mixedLimit t T ↦ z.val m) he)
  intro x
  choose y hy using fun m ↦ (hi m).2 (x.val m)
  have hc (m : ℕ) : factor (Ideal.pow_le_pow_right (Nat.le_succ m)) (y (m + 1)) = y m := by
    obtain ⟨a, ha⟩ := AdicCompletion.surjective_evalₐ I[T.limit] (m + 1) (y (m + 1))
    apply (hi m).1
    rw [← ha, AdicCompletion.factor_evalₐTC (Nat.le_succ m), ← sw328_64_reduce_compat, ha, hy, hy]
    exact TauCeti.mem_ringTowerLimit.mp x.property m
  obtain ⟨a, ha⟩ := sw340_n02_lift _ y hc
  exact ⟨a, Subtype.ext (funext fun m ↦ (congrArg (reduce t T m) (ha m)).trans (hy m))⟩

variable {T} {U : System B} (f : A →ₐ[S] B)

private theorem sw340_n02_red_nat (hf : ∀ r, T.level r ≤ (U.level r).comap f.toRingHom)
    (m : ℕ) (x : T.limit ⧸ I[T.limit] ^ m) :
    mixedRowMap t f hf m (reduce t T m x) =
      reduce t U m (factorialReductionMap t f hf m x) := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  rw [factorialReductionMap, powMap, Ideal.quotientMap_mk, reduce, reduce, lift_mk, lift_mk]
  apply Subtype.ext
  funext r
  have ha : (factorialMap f hf).toRingHom a = T.map U f.toRingHom id monotone_id hf a := rfl
  rw [ha]
  simp only [mixedRowMap, reduceFromLimit, sw340_n02_map_val]
  obtain ⟨b, hb⟩ := mk_surjective (a.val r)
  rw [← hb]
  rfl

private theorem sw340_n02_eval_map (m : ℕ) (x : Adic[A]) :
    AdicCompletion.evalₐ I[B] m (adicMap t f x) =
      powMap t f m (AdicCompletion.evalₐ I[A] m x) :=
  AdicCompletion.evalₐ_liftRingHom _ _ (sw328_64_adicMap_compat t f) _ _

private theorem sw340_n02_factorial_nat (hf : ∀ r, T.level r ≤ (U.level r).comap f.toRingHom) :
    (mixedMap t f hf).comp (factorialFirst t T) =
      (factorialFirst t U).comp (factorialFirstMap t f hf) := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  funext m
  exact (sw340_n02_red_nat t f hf m (AdicCompletion.evalₐ I[T.limit] m x)).trans
    (congrArg (reduce t U m) (sw340_n02_eval_map t (factorialMap f hf) m x).symm)

private theorem sw340_n02_adic_nat (hf : ∀ r, T.level r ≤ (U.level r).comap f.toRingHom) :
    (mixedMap t f hf).comp (adicFirst t T) =
      (adicFirst t U).comp (adicFirstMap t f hf) := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  funext m
  apply Subtype.ext
  funext r
  suffices (mixedRowMap t f hf m (adicFirstRow t T m x)).val r =
      (adicFirstRow t U m (adicFirstMap t f hf x)).val r from this
  rw [mixedRowMap, sw340_n02_map_val, sw340_n02_row_val, sw340_n02_row_val, adicFirstMap,
    sw340_n02_map_val]
  obtain ⟨a, ha⟩ := mk_surjective (x.val r)
  rw [← ha, Ideal.quotientMap_mk]
  simp only [extendedToMixed, lift_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, sw340_n02_eval_map]
  obtain ⟨b, hb⟩ := mk_surjective (AdicCompletion.evalₐ I[A] m a)
  rw [← hb]
  rfl

end

end FilteredAlgebra

section Presentations

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {R R' ι κ : Type} [CommRing R] [CommRing R'] [Algebra (𝓞 H) R] [Algebra (𝓞 H) R']

local notation "S" => PowerSeries (𝓞 H)
local notation "K[" u "]" => RingHom.ker (presentationMap H u)
local notation "E[" u "]" => adamsEnvelope M K[u]
local notation "G[" u "]" => hFactorialSystem M K[u] (presentationMap_ker_mem_h (H := H) u)
local notation "h" => (PowerSeries.X : S)

/-- Paper: Complete Theorem III.4.2.4.1, p. 321. The envelope used in the completion
comparisons is identified with the tensor product of the local envelopes by the
canonical map of (III.4.2.1.2). -/
theorem presentationEnvelope_tensor_iso (u : ι → R) :
    IsIso (adamsEnvelopeTensorComparison M K[u]) := by
  exact adamsEnvelope_tensor_iso M K[u]

section Substitutions

variable (u : ι → R) (v : κ → R') (f : R →ₐ[𝓞 H] R') (φ : ι → κ)

private theorem sw328_64_presentationMap_ker_le (comm : ∀ i, f (u i) = v (φ i)) :
    K[u].map (MvPolynomial.rename φ).toRingHom ≤ K[v] := by
  have he : (presentationMap H v).comp (MvPolynomial.rename φ).toRingHom =
      f.toRingHom.comp (presentationMap H u) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_C, presentationMap, MvPolynomial.eval₂Hom_C, AlgHom.commutes]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_X, presentationMap, MvPolynomial.eval₂Hom_X', comm]
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, he, RingHom.comp_apply,
    RingHom.mem_ker.mp ha, map_zero]

private theorem sw328_64_envelopeMap_base (comm : ∀ i, f (u i) = v (φ i)) (s : S) :
    LTCrystals.envelopeMap M φ (sw328_64_presentationMap_ker_le u v f φ comm)
        (algebraMap S E[u] s) = algebraMap S E[v] s := by
  have he := LTCrystals.envelopeMap_algebraMap M φ
    (sw328_64_presentationMap_ker_le u v f φ comm) (MvPolynomial.C s)
  rw [MvPolynomial.rename_C] at he
  exact he

/-- The map of the algebras of Adams fractions induced by the commuting square of
presentations, sending `X_i` to `X_{φ i}` and fixing the coefficients. -/
@[expose] def presentationEnvelopeMap (comm : ∀ i, f (u i) = v (φ i)) :
    E[u] →ₐ[S] E[v] where
  __ := LTCrystals.envelopeMap M φ (by exact sw328_64_presentationMap_ker_le u v f φ comm)
  commutes' := by exact sw328_64_envelopeMap_base M u v f φ comm

section

open IsDedekindDomain LTCrystals

local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

-- As in the order calculation in LubinTateCrystals.Basis, the denominators become
-- units after rationalization since h is nilpotent in the truncated polynomial ring.
private theorem sw340_n02_divisionFactor_constantCoeff_ne_zero (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (M.divisionFactor v (j + 1)).constantCoeff ≠ 0 := by
  rw [M.divisionFactor_constantCoeff]
  apply (map_ne_zero_iff _ (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j)).injective).mpr
  intro hz
  have hspan := c.generates v
  rw [hz, Ideal.span_singleton_zero] at hspan
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hspan.symm

private theorem sw340_n02_allDenoms_units_of_nilpotent_h {ι A : Type} [CommRing A]
    (f : P[ι] →+* A) (hh : IsNilpotent (f (MvPolynomial.C PowerSeries.X)))
    (hc : ∀ b : 𝓞 H, b ≠ 0 → IsUnit (f (MvPolynomial.C (PowerSeries.C b))))
    (s : allDenoms M ι) : IsUnit (f s.val) := by
  refine (iSup_le fun v ↦ ?_ : allDenoms M ι ≤ (IsUnit.submonoid A).comap f) s.property
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  let d := M.divisionFactor v (j + 1)
  change IsUnit (f (MvPolynomial.C d))
  obtain ⟨u, hu⟩ : PowerSeries.X ∣ d - PowerSeries.C d.constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  rw [sub_eq_iff_eq_add, add_comm] at hu
  rw [hu, map_add, map_mul, map_add, map_mul]
  apply IsNilpotent.isUnit_add_left_of_commute _
    (hc _ (sw340_n02_divisionFactor_constantCoeff_ne_zero M v j))
    (Commute.all _ _)
  obtain ⟨n, hn⟩ := hh
  exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩

private theorem sw340_n02_allDenoms_units_mod_pow {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (s : allDenoms M ι) :
    IsUnit ((Algebra.TensorProduct.includeLeft :
        (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H).toRingHom.comp
      (Ideal.Quotient.mk (K ^ r)) s.val) := by
  let A := TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H
  let l : (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] A := Algebra.TensorProduct.includeLeft
  let t : H →ₐ[𝓞 H] A := Algebra.TensorProduct.includeRight
  let f := l.toRingHom.comp (Ideal.Quotient.mk (K ^ r))
  apply sw340_n02_allDenoms_units_of_nilpotent_h M f _ _ s
  · refine ⟨r, ?_⟩
    rw [← map_pow]
    change l (Ideal.Quotient.mk (K ^ r) (MvPolynomial.C PowerSeries.X ^ r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hh r), map_zero]
  · intro b hb
    have he : f (MvPolynomial.C (PowerSeries.C b)) = t (algebraMap (𝓞 H) H b) :=
      (l.commutes b).trans (t.commutes b).symm
    rw [he]
    have hb' : algebraMap (𝓞 H) H b ≠ 0 := fun hz ↦
      hb ((FaithfulSMul.algebraMap_injective (𝓞 H) H) (hz.trans (map_zero _).symm))
    exact (isUnit_iff_ne_zero.mpr hb').map t

private theorem sw340_n02_order_le {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    orderIdeal M K hh r ≤ (orderIdeal M L hh' r).comap (envelopeMap M φ hKL) := by
  let a := (MvPolynomial.rename (R := S) φ).restrictScalars (𝓞 H)
  have hq : K ^ r ≤ (L ^ r).comap a.toRingHom :=
    Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact pow_le_pow_left' hKL r)
  let q := Algebra.TensorProduct.map (Ideal.quotientMapₐ (L ^ r) a hq) (AlgHom.id (𝓞 H) H)
  let e := (evalOrderMap M L hh' r).comp (envelopeMap M φ hKL)
  have hp (p : P[ι]) : e (algebraMap _ _ p) = q (evalOrderMap M K hh r (algebraMap _ _ p)) := by
    rw [RingHom.comp_apply, envelopeMap_algebraMap, evalOrderMap_algebraMap,
      evalOrderMap_algebraMap]
    rfl
  intro x hx
  obtain ⟨⟨p, d⟩, hd⟩ := IsLocalization.surj (allDenoms M ι) x.val
  have he : x * algebraMap P[ι] (adamsEnvelope M K) d.val = algebraMap _ _ p := Subtype.ext hd
  have hu : IsUnit (e (algebraMap _ _ d.val)) := by
    rw [hp, evalOrderMap_algebraMap]
    exact (sw340_n02_allDenoms_units_mod_pow M K hh r d).map q
  suffices e x = 0 from this
  rw [← hu.mul_left_inj, ← map_mul, he, hp, ← he, map_mul,
    (RingHom.mem_ker.mp hx : evalOrderMap M K hh r x = 0), zero_mul, map_zero, zero_mul]

end

/-- A substitution of presentation variables preserves each level of the factorial filtration. -/
theorem presentationEnvelopeMap_filtered (comm : ∀ i, f (u i) = v (φ i)) (r : ℕ) :
    G[u].level r ≤ (G[v].level r).comap (presentationEnvelopeMap M u v f φ comm).toRingHom := by
  rw [hFactorialSystem_level, hFactorialSystem_level, ← Ideal.map_le_iff_le_comap,
    hFactorialFiltration, hFactorialFiltration, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  exact Ideal.mul_mono le_rfl (Ideal.map_le_iff_le_comap.mpr
    (sw340_n02_order_le M φ (presentationMap_ker_mem_h u) (presentationMap_ker_mem_h v)
      (sw328_64_presentationMap_ker_le u v f φ comm) r))

end Substitutions

section

open IsDedekindDomain

-- Divisibility of the scalar factors, before multiplying by the order ideals.
private theorem sw340_n02_factorialSeries_dvd {i j : ℕ} (hij : i ≤ j) :
    factorialSeries M i ∣ factorialSeries M j := by
  classical
  have support_le (n : ℕ) :
      (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) ↦
        ∏ k ∈ Finset.Icc 1 n, M.divisionFactor v k ^ (n / v.asIdeal.absNorm ^ k)) ⊆
        {v | v.asIdeal.absNorm ≤ n} := by
    intro v hv
    change v.asIdeal.absNorm ≤ n
    by_contra! hlt
    apply hv
    apply Finset.prod_eq_one
    intro k hk
    rw [Nat.div_eq_of_lt (hlt.trans_le (le_self_pow₀ (by omega)
      (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1))), pow_zero]
  let primes : {v : HeightOneSpectrum (𝓞 F) | v.asIdeal.absNorm ≤ j}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le j
  rw [factorialSeries, factorialSeries,
    finprod_eq_finsetProd_of_mulSupport_subset _ (s := primes.toFinset)
      (fun v hv ↦ primes.mem_toFinset.mpr (Nat.le_trans (support_le i hv) hij)),
    finprod_eq_finsetProd_of_mulSupport_subset _ (s := primes.toFinset)
      (fun v hv ↦ primes.mem_toFinset.mpr (support_le j hv))]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun v _ ↦ ?_
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun k _ ↦
    pow_dvd_pow _ (Nat.div_le_div_right hij)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right hij))

-- The two applications of the colon formula use different indices. At level
-- r + m it kills the transition on torsion. At fixed r it gives closedness.
private theorem sw340_n02_pres_bij [Finite ι] (u : ι → R) (hs : Algebra.Smooth (𝓞 H) R)
    (hu : Function.Surjective (presentationMap H u)) :
    (∀ m, Function.Bijective (reduce h G[u] m)) ∧
    Function.Bijective (factorialFirst h G[u]) ∧ Function.Bijective (adicFirst h G[u]) := by
  have hr (m : ℕ) : Function.Bijective (reduce h G[u] m) := by
    apply sw340_n02_red
    intro r
    by_cases hm : m = 0
    · refine ⟨r, le_rfl, fun x hx ↦ ?_⟩
      rwa [hm, pow_zero, one_mul] at hx
    refine ⟨r + m, Nat.le_add_right _ _, fun x hx ↦ ?_⟩
    rw [hFactorialSystem_level] at hx ⊢
    have hz := ((hFactorialFiltration_colon_and_torsion M hs u hu m (r + m)
      (Nat.pos_of_ne_zero hm) (by omega)).1 x).mp hx
    rw [Nat.add_sub_cancel] at hz
    have hb : Ideal.span {algebraMap S E[u] (factorialSeries M (r + m))} ≤
        Ideal.span {algebraMap S E[u] (factorialSeries M r)} :=
      Ideal.span_singleton_le_span_singleton.mpr
        (map_dvd _ (sw340_n02_factorialSeries_dvd M (Nat.le_add_right r m)))
    exact (Ideal.mul_mono hb le_rfl) hz
  refine ⟨hr, sw340_n02_factorial_bij h G[u] hr, sw340_n02_adic_bij h G[u] ?_⟩
  intro r hr'
  apply sw340_n02_ext_inj h G[u] r (algebraMap S E[u] (factorialSeries M r))
  · have hb := (baseFactorialSystem_limit_equiv M K[u] (presentationMap_ker_mem_h u)).1 r
    rw [Ideal.span_singleton_le_iff_mem, map_mul, map_pow] at hb
    rw [hFactorialSystem_level]
    exact hb
  · intro n z hz
    rw [hFactorialSystem_level] at hz
    have hz' := ((hFactorialFiltration_colon_and_torsion M hs u hu (r + n) r
      (by omega) hr').1 z).mp hz
    exact Ideal.mem_span_singleton.mp (Ideal.mul_le_left hz')

private theorem sw340_n02_isIso {D E : Type} [CommRing D] [CommRing E]
    (q : D →+* E) (hq : Function.Bijective q) : IsIso (CommRingCat.ofHom q) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact hq

end

/-- Paper: Complete Theorem III.4.2.4.1, p. 321. Clause c7, naturality in the presentation
of the canonical isomorphisms in (III.4.2.4.2) and (III.4.2.4.3).
For every compatible substitution of presentation variables, the comparisons commute with
the induced maps on the reductions, on both successive completions, and on the iterated
mixed limit. In the second formula the comparison from the right to the middle is used,
so that its inverse gives the printed isomorphism from the middle to the right. -/
theorem completionComparisons_natural [Finite ι] [Finite κ]
    (u : ι → R) (v : κ → R') (_smoothR : Algebra.Smooth (𝓞 H) R)
    (_smoothR' : Algebra.Smooth (𝓞 H) R')
    (_surjU : Function.Surjective (presentationMap H u))
    (_surjV : Function.Surjective (presentationMap H v))
    (f : R →ₐ[𝓞 H] R') (φ : ι → κ) (comm : ∀ i, f (u i) = v (φ i)) :
    let ρ := presentationEnvelopeMap M u v f φ comm
    let hρ := presentationEnvelopeMap_filtered M u v f φ comm
    (∀ m : ℕ, 1 ≤ m →
      IsIso (CommRingCat.ofHom (reduce h G[u] m)) ∧
      IsIso (CommRingCat.ofHom (reduce h G[v] m)) ∧
      (mixedRowMap h ρ hρ m).comp (reduce h G[u] m) =
        (reduce h G[v] m).comp (factorialReductionMap h ρ hρ m)) ∧
    IsIso (CommRingCat.ofHom (factorialFirst h G[u])) ∧
    IsIso (CommRingCat.ofHom (factorialFirst h G[v])) ∧
    (mixedMap h ρ hρ).comp (factorialFirst h G[u]) =
      (factorialFirst h G[v]).comp (factorialFirstMap h ρ hρ) ∧
    IsIso (CommRingCat.ofHom (adicFirst h G[u])) ∧
    IsIso (CommRingCat.ofHom (adicFirst h G[v])) ∧
    (mixedMap h ρ hρ).comp (adicFirst h G[u]) =
      (adicFirst h G[v]).comp (adicFirstMap h ρ hρ) := by
  intro ρ hρ
  obtain ⟨ru, fu, au⟩ := sw340_n02_pres_bij M u _smoothR _surjU
  obtain ⟨rv, fv, av⟩ := sw340_n02_pres_bij M v _smoothR' _surjV
  exact ⟨fun m _ ↦ ⟨sw340_n02_isIso _ (ru m), sw340_n02_isIso _ (rv m),
      RingHom.ext (sw340_n02_red_nat h ρ hρ m)⟩,
    sw340_n02_isIso _ fu, sw340_n02_isIso _ fv, sw340_n02_factorial_nat h ρ hρ,
    sw340_n02_isIso _ au, sw340_n02_isIso _ av, sw340_n02_adic_nat h ρ hρ⟩

end Presentations

section

local notation "B" => 𝓞 ℚ
local notation "S" => PowerSeries B
local notation "P" => MvPolynomial (Fin 2) S
local notation "v" => (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) B)
local notation "K" => RingHom.ker (presentationMap ℚ v)

private theorem sw340_n02_poly_surj (ι : Type) :
    Function.Surjective (presentationMap ℚ (MvPolynomial.X : ι → MvPolynomial ι B)) := by
  rw [presentationMap, MvPolynomial.algebraMap_eq, ← MvPolynomial.map_eq_eval₂Hom_C_comp]
  exact MvPolynomial.map_surjective _ (fun b ↦ ⟨PowerSeries.C b, PowerSeries.constantCoeff_C b⟩)

variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} (M : IntegralModel c)

-- Evaluation at (0, 1) separates the variables in the rational order-one quotient.
private theorem sw340_n02_variables_ne :
    evalOrderMap M K (presentationMap_ker_mem_h v) 1 (algebraMap P _ (MvPolynomial.X 0)) ≠
      evalOrderMap M K (presentationMap_ker_mem_h v) 1 (algebraMap P _ (MvPolynomial.X 1)) := by
  let π : P →ₐ[B] MvPolynomial (Fin 2) B :=
    { __ := presentationMap ℚ v
      commutes' := by
        intro b
        have he : presentationMap ℚ v (MvPolynomial.C (PowerSeries.C b)) =
            algebraMap B (MvPolynomial (Fin 2) B) b := by
          rw [presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, PowerSeries.constantCoeff_C]
        exact he }
  let q := Ideal.Quotient.liftₐ (K ^ 1) π (fun a ha ↦ RingHom.mem_ker.mp (by rwa [pow_one] at ha))
  let w : Fin 2 → ℚ := ![0, 1]
  let l := (MvPolynomial.aeval w).comp q
  let ev := Algebra.TensorProduct.lift l (AlgHom.id B ℚ) (fun _ _ ↦ Commute.all _ _)
  have hx (i : Fin 2) :
      ev (evalOrderMap M K (presentationMap_ker_mem_h v) 1
        (algebraMap P _ (MvPolynomial.X i))) = w i := by
    rw [evalOrderMap_algebraMap, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.lift_tmul, map_one, mul_one, AlgHom.comp_apply]
    have hq : q (Ideal.Quotient.mk _ (MvPolynomial.X i)) = v i :=
      MvPolynomial.eval₂Hom_X' _ _ _
    rw [hq, MvPolynomial.aeval_X]
  intro he
  exact zero_ne_one (α := ℚ) ((hx 0).symm.trans ((congrArg ev he).trans (hx 1)))

private theorem sw340_n02_mixed_le_order :
    (mixed (PowerSeries.X : S)
      (hFactorialSystem M K (presentationMap_ker_mem_h v)) 1).level 1 ≤
      orderIdeal M K (presentationMap_ker_mem_h v) 1 := by
  apply sup_le
  · rw [pow_one, Ideal.span_singleton_le_iff_mem, orderIdeal, RingHom.mem_ker]
    have he : algebraMap S (adamsEnvelope M K) PowerSeries.X =
        algebraMap P _ (MvPolynomial.C PowerSeries.X) := rfl
    have hm : MvPolynomial.C PowerSeries.X ∈ K ^ 1 := by
      rw [pow_one]
      exact presentationMap_ker_mem_h v
    rw [he, evalOrderMap_algebraMap, Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero]
  · rw [hFactorialSystem_level, hFactorialFiltration]
    exact Ideal.mul_le_right

end

/-- A nondegenerate change of presentation over the rational integers. The substitution of the
line into the two-variable polynomial algebra sends the line variable to the first variable.
Its image in the mixed tower already differs from the second variable at `(m,r) = (1,1)`. -/
theorem completionComparisons_nonvacuity :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c),
      let u : Unit → MvPolynomial Unit (𝓞 ℚ) := MvPolynomial.X
      let v : Fin 2 → MvPolynomial (Fin 2) (𝓞 ℚ) := MvPolynomial.X
      let φ : Unit → Fin 2 := fun _ ↦ 0
      let f := MvPolynomial.rename (R := 𝓞 ℚ) φ
      let ρ := presentationEnvelopeMap M u v f φ (by intro i; exact MvPolynomial.rename_X φ i)
      let hρ := presentationEnvelopeMap_filtered M u v f φ (by intro i; exact MvPolynomial.rename_X φ i)
      let T := hFactorialSystem M (RingHom.ker (presentationMap ℚ u)) (presentationMap_ker_mem_h u)
      let U := hFactorialSystem M (RingHom.ker (presentationMap ℚ v)) (presentationMap_ker_mem_h v)
      let h := (PowerSeries.X : PowerSeries (𝓞 ℚ))
      let x := algebraMap (MvPolynomial Unit (PowerSeries (𝓞 ℚ))) _ (MvPolynomial.X ())
      let y := algebraMap (MvPolynomial (Fin 2) (PowerSeries (𝓞 ℚ))) _ (MvPolynomial.X 1)
      Algebra.Smooth (𝓞 ℚ) (MvPolynomial Unit (𝓞 ℚ)) ∧
      Algebra.Smooth (𝓞 ℚ) (MvPolynomial (Fin 2) (𝓞 ℚ)) ∧
      Function.Surjective (presentationMap ℚ u) ∧ Function.Surjective (presentationMap ℚ v) ∧
      (mixedRowMap h ρ hρ 1 ((mixed h T 1).of x)).val 1 ≠ ((mixed h U 1).of y).val 1 := by
  obtain ⟨g, c, _⟩ := rationalExample
  obtain ⟨M⟩ := globalRelativeFormalModule c
  refine ⟨g, c, M, ?_⟩
  intro u v φ f ρ hρ T U h x y
  refine ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩,
    sw340_n02_poly_surj _, sw340_n02_poly_surj _, ?_⟩
  have hx : ρ x = algebraMap (MvPolynomial (Fin 2) (PowerSeries (𝓞 ℚ))) _
      (MvPolynomial.X 0) := by
    have he := LTCrystals.envelopeMap_algebraMap M φ
      (sw328_64_presentationMap_ker_le u v f φ (fun i ↦ MvPolynomial.rename_X φ i))
      (MvPolynomial.X ())
    rw [MvPolynomial.rename_X] at he
    exact he
  intro he
  have he' : Ideal.Quotient.mk ((mixed h U 1).level 1) (ρ x) =
      Ideal.Quotient.mk _ y := he
  rw [hx] at he'
  have hz := sw340_n02_mixed_le_order M (Ideal.Quotient.eq.mp he')
  rw [orderIdeal, RingHom.sub_mem_ker_iff] at hz
  exact sw340_n02_variables_ne M hz

end Masullo.ADIII.CompletionComparison
