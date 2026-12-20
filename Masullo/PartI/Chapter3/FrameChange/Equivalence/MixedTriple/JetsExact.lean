module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Envelope
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.PowerSeries.Trunc
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.JetsExact_Imports

/-!
# Ordinary evaluation for a finite list of frames

Complete (2026-12-13), Lemma I.3.5.7.1, p. 112. A frame is indexed by its position in the
list. A map of positions can select a factor more than once or leave it out.
The formal ambient ring uses the indeterminate h, so its q is 1 + h.
-/

public section

noncomputable section

namespace Masullo.ADII.Scholze.MixedFrameJets

open TauCeti
open scoped BigOperators

local notation "pIdeal(" p "," A ")" => Ideal.span {((p : ℕ) : A)}
local notation "pComplete(" p "," A ")" => AdicCompletion (pIdeal(p, A)) A
local notation "tensor(" n "," R ")" => PiTensorProduct ℤ (fun _ : Fin n ↦ R)
local notation "coefficients(" p "," n "," R ")" => pComplete(p, tensor(n, R))
local notation "cut(" A "," m ")" => AdjoinRoot ((Polynomial.X : Polynomial A) ^ (m : ℕ))

section Tensor

variable {n k p : ℕ} {R B : Type} [CommRing R] [CommRing B]

/-- An indexed family of substitutions on the factors induces a ring map
out of their tensor product over the integers. -/
private def jet335_tensorMap (f : Fin n → R →+* B) : tensor(n, R) →+* B :=
  let a := (MultilinearMap.mkPiAlgebra ℤ (Fin n) B).compLinearMap
    (fun i ↦ (f i).toIntAlgHom.toLinearMap)
  have ha (x : Fin n → R) : a x = ∏ i, f i (x i) := rfl
  (PiTensorProduct.liftAlgHom a
    (by simp only [ha, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun x y ↦ by simp only [ha, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])).toRingHom

/-- Substitution on one factor of the completed tensor product. -/
@[expose] def factor (p : ℕ) (i : Fin n) : R →+* coefficients(p, n, R) :=
  (algebraMap (tensor(n, R)) _).comp (PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : Fin n ↦ R) i).toRingHom

private def jet335_completedMap (p : ℕ) [IsAdicComplete (pIdeal(p, B)) B]
    (f : Fin n → R →+* B) : coefficients(p, n, R) →+* B :=
  AdicCompletion.liftOfComplete (J := pIdeal(p, B)) (jet335_tensorMap f)
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])

/-- Multiplication from the completed tensor product to the completed base. -/
def multiply (p n : ℕ) (R : Type) [CommRing R] :
    coefficients(p, n, R) →+* pComplete(p, R) :=
  letI := MixedJets.padic_complete p R
  jet335_completedMap p (fun _ ↦ algebraMap R _)


/-- The ordinary substitution on completed coefficients associated to a map
of positions. -/
def reindexCoefficients (p : ℕ) (u : Fin n → Fin k) :
    coefficients(p, n, R) →+* coefficients(p, k, R) :=
  letI := MixedJets.padic_complete p (tensor(k, R))
  jet335_completedMap p (fun i ↦ factor p (R := R) (u i))

private theorem jet335_completedMap_factor (p : ℕ) [IsAdicComplete (pIdeal(p, B)) B]
    (f : Fin n → R →+* B) (i : Fin n) (x : R) :
    jet335_completedMap p f (factor p i x) = f i x := by
  change AdicCompletion.liftOfComplete (J := pIdeal(p, B)) (jet335_tensorMap f) _
    (algebraMap (tensor(n, R)) _ (PiTensorProduct.singleAlgHom
      (R := ℤ) (A := fun _ : Fin n ↦ R) i x)) = _
  rw [AdicCompletion.liftOfComplete_algebraMap]
  unfold jet335_tensorMap
  change PiTensorProduct.lift _ (PiTensorProduct.tprod ℤ (MonoidHom.mulSingle (fun _ : Fin n ↦ R) i x)) = _
  rw [PiTensorProduct.lift.tprod]
  change (∏ j, f j (MonoidHom.mulSingle (fun _ : Fin n ↦ R) i x j)) = _
  rw [Finset.prod_eq_single i]
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

/-- Multiplication restricts to the completion map on each factor. -/
theorem multiply_factor (p : ℕ) (i : Fin n) (x : R) :
    multiply p n R (factor p i x) = algebraMap R (pComplete(p, R)) x := by
  let := MixedJets.padic_complete p R
  exact jet335_completedMap_factor p _ i x

/-- The ordinary reindexing sends a factor into its assigned position. -/
theorem reindexCoefficients_factor (p : ℕ) (u : Fin n → Fin k) (i : Fin n) (x : R) :
    reindexCoefficients p u (factor p i x) = factor p (u i) x := by
  let := MixedJets.padic_complete p (tensor(k, R))
  exact jet335_completedMap_factor p _ i x

end Tensor

section CoefficientExtensionality

private theorem je342_coefficients_ext {n p : ℕ} {R B : Type} [CommRing R] [CommRing B]
    [IsHausdorff (pIdeal(p, B)) B] {f g : coefficients(p, n, R) →+* B}
    (h : ∀ i x, f (factor p i x) = g (factor p i x)) : f = g := by
  apply AdicCompletion.ringHom_ext (J := pIdeal(p, B)) (Submodule.fg_span_singleton _)
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
  · let a : tensor(n, R) →+* coefficients(p, n, R) := algebraMap _ _
    let f' : tensor(n, R) →ₐ[ℤ] B :=
      { f.comp a with commutes' := fun z ↦
          RingHom.congr_fun (RingHom.ext_int ((f.comp a).comp (algebraMap ℤ _)) (algebraMap ℤ B)) z }
    let g' : tensor(n, R) →ₐ[ℤ] B :=
      { g.comp a with commutes' := fun z ↦
          RingHom.congr_fun (RingHom.ext_int ((g.comp a).comp (algebraMap ℤ _)) (algebraMap ℤ B)) z }
    have he : f' = g' := by
      apply PiTensorProduct.algHom_ext (R := ℤ) (A := fun _ : Fin n ↦ R)
      exact fun i ↦ AlgHom.ext (h i)
    exact congrArg AlgHom.toRingHom he

end CoefficientExtensionality

section Multiplication

variable {n k p : ℕ} {R : Type} [CommRing R]

/-- Reindexing preserves multiplication to the completed base. -/
theorem multiply_reindex (u : Fin n → Fin k) :
    (multiply p k R).comp (reindexCoefficients p u) = multiply p n R := by
  have := MixedJets.padic_complete p R
  apply je342_coefficients_ext
  intro i x
  rw [RingHom.comp_apply, reindexCoefficients_factor, multiply_factor, multiply_factor]

private theorem jet335_multiply_surjective (p : ℕ) (i : Fin n) :
    Function.Surjective (multiply p n R) := by
  let := MixedJets.padic_complete p R
  let := MixedJets.padic_complete p (tensor(n, R))
  let lift : pComplete(p, R) →+* coefficients(p, n, R) :=
    AdicCompletion.liftOfComplete (J := pIdeal(p, coefficients(p, n, R))) (factor p i)
      (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
  have split : (multiply p n R).comp lift = RingHom.id _ := by
    apply AdicCompletion.ringHom_ext (J := pIdeal(p, pComplete(p, R)))
      (Submodule.fg_span_singleton _)
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton,
        map_natCast]
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton,
        map_natCast]
    · apply RingHom.ext
      intro x
      dsimp only [lift, RingHom.comp_apply, RingHom.id_apply]
      rw [AdicCompletion.liftOfComplete_algebraMap, multiply_factor]
  exact fun x ↦ ⟨lift x, RingHom.congr_fun split x⟩

end Multiplication

local notation "diagonalIdeal(" p "," n "," R ")" => RingHom.ker (multiply p n R)
local notation "neighborhood(" p "," n "," R "," s ")" =>
  coefficients(p, n, R) ⧸ (diagonalIdeal(p, n, R) ^ ((s : ℕ) + 1))
local notation "lattice(" p "," n "," R "," s "," m ")" => cut(neighborhood(p, n, R, s), m)
local notation "inverted(" p "," A ")" => Localization.Away (p : A)
local notation "jets(" p "," n "," R "," s "," m ")" =>
  cut(inverted(p, neighborhood(p, n, R, s)), m)
local notation "ambient(" p "," n "," R ")" => PowerSeries (coefficients(p, n, R))
local notation "q" => (1 + PowerSeries.X)

section OrdinaryMaps

variable {A B : Type} [CommRing A] [CommRing B]

/-- Map the coefficients of a parameter jet and, when requested, lower its
parameter precision. The root of the polynomial is the class of h. -/
@[expose] def parameterMap (f : A →+* B) {m m' : ℕ} (hm : m' ≤ m) : cut(A, m) →+* cut(B, m') :=
  AdjoinRoot.map f _ _ (by
    rw [Polynomial.map_pow, Polynomial.map_X]
    exact pow_dvd_pow _ hm)

private def jet335_invertMap (p : ℕ) (f : A →+* B) : inverted(p, A) →+* inverted(p, B) :=
  IsLocalization.map (M := Submonoid.powers (p : A)) (T := Submonoid.powers (p : B))
    (inverted(p, B)) f (by
      rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers, map_natCast])

private def jet335_quotientMap (I : Ideal A) (J : Ideal B) (f : A →+* B)
    (hf : I ≤ J.comap f) : A ⧸ I →+* B ⧸ J :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp f) (fun _ hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (hf hx))

private theorem jet335_cut_mk_eq {m : ℕ} {x y : Polynomial A}
    (h : ∀ i < m, x.coeff i = y.coeff i) :
    AdjoinRoot.mk (Polynomial.X ^ m) x = AdjoinRoot.mk (Polynomial.X ^ m) y := by
  rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero, Polynomial.X_pow_dvd_iff]
  simpa only [Polynomial.coeff_sub, sub_eq_zero] using h

/-- Truncation of a formal series is a ring map after quotienting by h^m. -/
private def jet335_seriesTrunc (m : ℕ) : PowerSeries A →+* cut(A, m) where
  toFun f := AdjoinRoot.mk _ (PowerSeries.trunc m f)
  map_zero' := by rw [map_zero, map_zero]
  map_add' f g := by rw [map_add, map_add]
  map_one' := by
    rw [← map_one (AdjoinRoot.mk (Polynomial.X ^ m))]
    apply jet335_cut_mk_eq
    intro i hi
    rw [PowerSeries.coeff_trunc, ite_eq_left hi, ← Polynomial.coe_one, Polynomial.coeff_coe]
  map_mul' f g := by
    rw [← map_mul]
    apply jet335_cut_mk_eq
    intro i hi
    have h := congrArg (fun a : Polynomial A ↦ a.coeff i)
      (PowerSeries.trunc_trunc_mul_trunc (n := m) f g)
    simpa only [← Polynomial.coe_mul, PowerSeries.coeff_trunc, ite_eq_left hi,
      Polynomial.coeff_coe] using h.symm

private theorem jet335_quotientKerPowOne_bijective (f : A →+* B) (hf : Function.Surjective f) :
    Function.Bijective (Ideal.Quotient.lift (RingHom.ker f ^ (0 + 1)) f
      (by intro x hx; simpa only [zero_add, pow_one, RingHom.mem_ker] using hx)) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, zero_add, pow_one, RingHom.mem_ker,
      map_sub, sub_eq_zero]
    exact hxy
  · intro y
    obtain ⟨a, rfl⟩ := hf y
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩

private theorem jet335_invertParameter_bijective (p m : ℕ) (f : A →+* B)
    (hf : Function.Bijective f) :
    Function.Bijective (parameterMap (jet335_invertMap p f) (le_refl m)) := by
  let eqv := RingEquiv.ofBijective f hf
  have hPowers : (Submonoid.powers (p : A)).map eqv.toMonoidHom =
      Submonoid.powers (p : B) := by
    rw [Submonoid.map_powers]
    change Submonoid.powers (eqv (p : A)) = Submonoid.powers (p : B)
    rw [map_natCast]
  let locEqv := IsLocalization.ringEquivOfRingEquiv
    (inverted(p, A)) (inverted(p, B)) eqv hPowers
  have hloc : jet335_invertMap p f = locEqv.toRingHom :=
    (IsLocalization.ringEquivOfRingEquiv_eq_map (S := inverted(p, A))
      (Q := inverted(p, B)) hPowers).symm
  let cutEqv := AdjoinRoot.mapRingEquiv locEqv (Polynomial.X ^ m) (Polynomial.X ^ m)
    (by rw [Polynomial.map_pow, Polynomial.map_X])
  rw [hloc]
  exact cutEqv.bijective

end OrdinaryMaps

section ParameterComposition

private theorem je342_parameterMap_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) {m l t : ℕ} (hl : l ≤ m) (ht : t ≤ l) :
    (parameterMap g ht).comp (parameterMap f hl) = parameterMap (g.comp f) (ht.trans hl) := by
  exact AdjoinRoot.map_comp_map f g _ _ _ _ _

private theorem je342_parameterMap_mk {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) {l m : ℕ} (hm : m ≤ l) (a : Polynomial A) :
    parameterMap f hm (AdjoinRoot.mk _ a) = AdjoinRoot.mk _ (a.map f) := by
  have he : (parameterMap f hm).comp (AdjoinRoot.mk (Polynomial.X ^ l)) =
      (AdjoinRoot.mk (Polynomial.X ^ m)).comp (Polynomial.mapRingHom f) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, AdjoinRoot.mk_C, Polynomial.coe_mapRingHom,
        Polynomial.map_C, parameterMap, AdjoinRoot.map_of]
    · simp only [RingHom.comp_apply, AdjoinRoot.mk_X, Polynomial.coe_mapRingHom,
        Polynomial.map_X, parameterMap, AdjoinRoot.map_root]
  exact RingHom.congr_fun he a

private theorem je342_parameterMap_seriesTrunc {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) {l m : ℕ} (hm : m ≤ l) (a : PowerSeries A) :
    parameterMap f hm (jet335_seriesTrunc l a) = jet335_seriesTrunc m (PowerSeries.map f a) := by
  change parameterMap f hm (AdjoinRoot.mk _ (PowerSeries.trunc l a)) =
    AdjoinRoot.mk _ (PowerSeries.trunc m (PowerSeries.map f a))
  rw [je342_parameterMap_mk, PowerSeries.trunc_map]
  apply jet335_cut_mk_eq
  intro i hi
  rw [Polynomial.coeff_map, Polynomial.coeff_map, PowerSeries.coeff_trunc,
    PowerSeries.coeff_trunc, if_pos hi, if_pos (hi.trans_le hm)]

end ParameterComposition

section OrdinaryJets

variable {p n k : ℕ} {R : Type} [CommRing R]

/-- The integral lattice maps to the printed target Jₛ[1/p][h]/h^m. -/
@[expose] def latticeInclusion (p n : ℕ) (R : Type) [CommRing R] (s m : ℕ) :
    lattice(p, n, R, s, m) →+* jets(p, n, R, s, m) :=
  parameterMap (algebraMap (neighborhood(p, n, R, s)) _) (le_refl m)

/-- Ordinary images of all formal ambient functions. -/
def ordinary (p n : ℕ) (R : Type) [CommRing R] (s m : ℕ) :
    ambient(p, n, R) →+* jets(p, n, R, s, m) :=
  (latticeInclusion p n R s m).comp
    ((jet335_seriesTrunc m).comp (PowerSeries.map (Ideal.Quotient.mk _)))

/-- The coefficient reduction, followed by discarding terms of h-degree
at least m, computes the ordinary image of a formal function. -/
theorem ordinary_apply (p n : ℕ) (R : Type) [CommRing R] (s m : ℕ) (a : ambient(p, n, R)) :
    ordinary p n R s m a =
      latticeInclusion p n R s m
        (AdjoinRoot.mk _ (PowerSeries.trunc m (PowerSeries.map (Ideal.Quotient.mk _) a))) := by
  rfl

/-- Reindex the ordinary jet by the same map of positions, leaving h fixed. -/
def reindexJet (u : Fin n → Fin k) (s m : ℕ) :
    jets(p, n, R, s, m) →+* jets(p, k, R, s, m) :=
  let f := reindexCoefficients p (R := R) u
  let g := jet335_quotientMap (diagonalIdeal(p, n, R) ^ (s + 1))
    (diagonalIdeal(p, k, R) ^ (s + 1)) f (by
      have h : diagonalIdeal(p, n, R) ≤ (diagonalIdeal(p, k, R)).comap f := by
        intro x hx
        change multiply p k R (f x) = 0
        exact (RingHom.congr_fun (multiply_reindex (p := p) (R := R) u) x).trans hx
      exact (Ideal.pow_right_mono h _).trans (Ideal.le_comap_pow f (s + 1)))
  parameterMap (jet335_invertMap p g) (le_refl m)

/-- The transition of ordinary jets reduces both diagonal and parameter
precision. -/
def truncateJet {s t m l : ℕ} (hs : s ≤ t) (hm : m ≤ l) :
    jets(p, n, R, t, l) →+* jets(p, n, R, s, m) :=
  let g := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ hs) :
    diagonalIdeal(p, n, R) ^ (t + 1) ≤ diagonalIdeal(p, n, R) ^ (s + 1))
  parameterMap (jet335_invertMap p g) hm

/-- The order-zero coefficient quotient maps to the completed base. -/
@[expose] def diagonalCoefficients (p n : ℕ) (R : Type) [CommRing R] :
    neighborhood(p, n, R, 0) →+* pComplete(p, R) :=
  Ideal.Quotient.lift _ (multiply p n R)
    (by intro x hx; simpa only [zero_add, pow_one, RingHom.mem_ker] using hx)

/-- At diagonal order zero, completed multiplication induces the map to
the jet with coefficients in the completed base. -/
def toDiagonal (p n : ℕ) (R : Type) [CommRing R] (m : ℕ) :
    jets(p, n, R, 0, m) →+* cut(inverted(p, pComplete(p, R)), m) :=
  parameterMap (jet335_invertMap p (diagonalCoefficients p n R)) (le_refl m)

/-- For a nonempty list, the order-zero jet target is identified with
the printed target over the completed base by completed multiplication. -/
theorem toDiagonal_bijective (i : Fin n) (m : ℕ) :
    Function.Bijective (toDiagonal p n R m) := by
  exact jet335_invertParameter_bijective p m _
    (jet335_quotientKerPowOne_bijective _ (jet335_multiply_surjective p i))

/-- The lattice on the ordinary diagonal is the polynomial quotient over Rₚ. -/
@[expose] def diagonalInclusion (p : ℕ) (R : Type) [CommRing R] (m : ℕ) :
    cut(pComplete(p, R), m) →+* cut(inverted(p, pComplete(p, R)), m) :=
  parameterMap (algebraMap (pComplete(p, R)) _) (le_refl m)

/-- The zero-order diagonal map sends integral jets to their images over
the completed base. -/
theorem toDiagonal_lattice (m : ℕ) :
    (toDiagonal p n R m).comp (latticeInclusion p n R 0 m) =
      (diagonalInclusion p R m).comp
        (parameterMap (diagonalCoefficients p n R) (le_refl m)) := by
  unfold toDiagonal latticeInclusion diagonalInclusion jet335_invertMap
  rw [je342_parameterMap_comp, je342_parameterMap_comp, IsLocalization.map_comp]

/-- Reindexing an ordinary image amounts to reindexing its formal
coefficients before passing to the jet. -/
theorem reindexJet_ordinary (u : Fin n → Fin k) (s m : ℕ) :
    (reindexJet u s m).comp (ordinary p n R s m) =
      (ordinary p k R s m).comp (PowerSeries.map (reindexCoefficients p u)) := by
  let f := reindexCoefficients p (R := R) u
  let g := jet335_quotientMap (diagonalIdeal(p, n, R) ^ (s + 1))
    (diagonalIdeal(p, k, R) ^ (s + 1)) f (by
      have h : diagonalIdeal(p, n, R) ≤ (diagonalIdeal(p, k, R)).comap f := by
        intro x hx
        exact (RingHom.congr_fun (multiply_reindex (p := p) (R := R) u) x).trans hx
      exact (Ideal.pow_right_mono h _).trans (Ideal.le_comap_pow f (s + 1)))
  have hg : g.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp f := by
    rfl
  have he : (reindexJet u s m).comp (latticeInclusion p n R s m) =
      (latticeInclusion p k R s m).comp (parameterMap g (le_refl m)) := by
    change (parameterMap (jet335_invertMap p g) (le_refl m)).comp (latticeInclusion p n R s m) = _
    unfold latticeInclusion jet335_invertMap
    rw [je342_parameterMap_comp, je342_parameterMap_comp, IsLocalization.map_comp]
  ext1 a
  rw [RingHom.comp_apply, ordinary_apply, ← RingHom.comp_apply (reindexJet u s m), he]
  change latticeInclusion p k R s m
    (parameterMap g (le_refl m) (jet335_seriesTrunc m (PowerSeries.map (Ideal.Quotient.mk _) a))) =
      ordinary p k R s m (PowerSeries.map f a)
  rw [je342_parameterMap_seriesTrunc, ← RingHom.comp_apply (PowerSeries.map g),
    ← PowerSeries.map_comp, hg, PowerSeries.map_comp, RingHom.comp_apply]
  rfl

/-- Truncation sends each formal function to its ordinary image at the
lower pair of precisions. -/
theorem truncateJet_ordinary {s t m l : ℕ} (hs : s ≤ t) (hm : m ≤ l) :
    (truncateJet hs hm).comp (ordinary p n R t l) = ordinary p n R s m := by
  let g := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ hs) :
    diagonalIdeal(p, n, R) ^ (t + 1) ≤ diagonalIdeal(p, n, R) ^ (s + 1))
  have hg : g.comp (Ideal.Quotient.mk _) = Ideal.Quotient.mk _ := by
    rfl
  have he : (truncateJet hs hm).comp (latticeInclusion p n R t l) =
      (latticeInclusion p n R s m).comp (parameterMap g hm) := by
    change (parameterMap (jet335_invertMap p g) hm).comp (latticeInclusion p n R t l) = _
    unfold latticeInclusion jet335_invertMap
    rw [je342_parameterMap_comp, je342_parameterMap_comp, IsLocalization.map_comp]
  ext1 a
  rw [RingHom.comp_apply, ordinary_apply, ← RingHom.comp_apply (truncateJet hs hm), he]
  change latticeInclusion p n R s m
    (parameterMap g hm (jet335_seriesTrunc l (PowerSeries.map (Ideal.Quotient.mk _) a))) =
      ordinary p n R s m a
  rw [je342_parameterMap_seriesTrunc, ← RingHom.comp_apply (PowerSeries.map g),
    ← PowerSeries.map_comp, hg]
  rfl

end OrdinaryJets

section ToricLifts

private theorem je342_frame_frobenius {p d : ℕ} [Fact p.Prime] {R B : Type}
    [CommRing R] [CommRing B] [IsAdicComplete (pIdeal(p, B)) B]
    (F : ZFrame d R) (a : R →+* B) :
    ∃ f : R →+* B, (∀ i, f (F.x (MvPolynomial.X i)) = a (F.x (MvPolynomial.X i)) ^ p) ∧
      ∀ x, Ideal.Quotient.mk (pIdeal(p, B)) (f x) = Ideal.Quotient.mk _ (a x ^ p) := by
  let P := MvPolynomial (Fin d) ℤ
  let r := (Ideal.Quotient.powMk p (Ideal.mem_span_singleton_self (p : B))).comp a
  let b : P →+* B := (MvPolynomial.aeval fun i ↦ a (F.x (MvPolynomial.X i)) ^ p).toRingHom
  let π := Ideal.Quotient.mk (pIdeal(p, B))
  have he : π.comp b = r.comp F.x.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [show (MvPolynomial.C z : P) = (z : P) from map_intCast MvPolynomial.C z,
        map_intCast, map_intCast]
    · intro i
      simp only [RingHom.comp_apply, b, r, π, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, Ideal.Quotient.powMk_apply]
  let : Algebra P R := F.x.toRingHom.toAlgebra
  let : Algebra P B := b.toAlgebra
  have : Algebra.Etale P R := F.etale
  let s : R →ₐ[P] B ⧸ pIdeal(p, B) := { r with commutes' := fun z ↦ (RingHom.congr_fun he z).symm }
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete s
  exact ⟨f.toRingHom, fun i ↦ (f.commutes (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ i),
    fun x ↦ (AlgHom.congr_fun hf x).trans (Ideal.Quotient.powMk_apply _ _ _)⟩

private theorem je342_coefficients_regular {n p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    {d : Fin n → ℕ} (F : (i : Fin n) → ZFrame (d i) R) :
    IsRegular (p : coefficients(p, n, R)) := by
  have hflat : ∀ i : Fin n, Module.Flat ℤ R := fun i ↦ by
    let : Algebra (MvPolynomial (Fin (d i)) ℤ) R := (F i).x.toRingHom.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin (d i)) ℤ) R := (F i).etale
    exact Module.Flat.trans ℤ (MvPolynomial (Fin (d i)) ℤ) R
  have : Module.Flat ℤ (tensor(n, R)) := by
    induction n with
    | zero => exact Module.Flat.of_linearEquiv (PiTensorProduct.isEmptyEquiv (Fin 0))
    | succ n ih =>
      have := hflat (Fin.last n)
      have := ih (fun i ↦ F i.castSucc) (fun i ↦ hflat i.castSucc)
      exact Module.Flat.of_linearEquiv
        (PiTensorProduct.finSnocEquiv ℤ (fun _ : Fin (n + 1) ↦ R)).symm
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht := Module.Flat.isSMulRegular_of_isRegular
    (M := tensor(n, R)) (IsRegular.of_ne_zero hp)
  apply MixedTest.regular_p
  apply (Commute.isRegular_iff (Commute.all _)).mpr
  intro x y he
  apply ht
  simpa only [Algebra.smul_def, map_natCast] using he

private theorem je342_coefficients_delta {n p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    {d : Fin n → ℕ} (F : (i : Fin n) → ZFrame (d i) R) :
    ∃ δ : DeltaRing p (coefficients(p, n, R)),
      ∀ i j, @DeltaRing.delta p _ _ δ (factor p i ((F i).x (MvPolynomial.X j))) = 0 := by
  classical
  let A := coefficients(p, n, R)
  have := MixedJets.padic_complete p (tensor(n, R))
  choose f hf hfmod using fun i ↦ je342_frame_frobenius (p := p) (F i) (factor p i)
  let φ := jet335_completedMap p f
  let π := Ideal.Quotient.mk (pIdeal(p, A))
  let ψ := Ideal.Quotient.powMk p (Ideal.mem_span_singleton_self (p : A))
  have : IsHausdorff (pIdeal(p, A ⧸ pIdeal(p, A))) (A ⧸ pIdeal(p, A)) := by
    have hzero : (p : A ⧸ pIdeal(p, A)) = 0 := by
      rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    rw [hzero, Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  have he : π.comp φ = ψ := by
    apply je342_coefficients_ext
    intro i x
    rw [RingHom.comp_apply, show φ (factor p i x) = f i x from jet335_completedMap_factor p f i x,
      Ideal.Quotient.powMk_apply]
    exact hfmod i x
  have hφ : DeltaRing.IsFrobeniusLift p φ := (DeltaRing.isFrobeniusLift_iff_mk_eq _).mpr
    fun x ↦ (RingHom.congr_fun he x).trans (Ideal.Quotient.powMk_apply _ _ _)
  let hp := je342_coefficients_regular (p := p) F
  refine ⟨DeltaRing.ofFrobeniusLift hp φ hφ, fun i j ↦ hp.left ?_⟩
  beta_reduce
  rw [DeltaRing.natCast_mul_delta_ofFrobeniusLift, mul_zero,
    show φ (factor p i ((F i).x (MvPolynomial.X j))) = f i ((F i).x (MvPolynomial.X j))
      from jet335_completedMap_factor p f i _, hf i j, sub_self]

private theorem je342_formal_delta {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [DeltaRing p A]
    (hp : IsRegular (p : A)) :
    ∃ δ : DeltaRing p (PowerSeries A),
      @DeltaRing.IsDeltaMap p A _ _ _ inferInstance δ PowerSeries.C ∧
      @DeltaRing.delta p _ _ δ (1 + PowerSeries.X) = 0 := by
  let z : PowerSeries A := (1 + PowerSeries.X) ^ p - 1
  have hs : PowerSeries.HasSubst z := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    simp only [z, map_sub, map_pow, map_add, map_one, PowerSeries.constantCoeff_X,
      add_zero, one_pow, sub_self])
  let φ := (PowerSeries.substAlgHom hs).toRingHom.comp (PowerSeries.map (DeltaRing.frobenius p A))
  have hφ : DeltaRing.IsFrobeniusLift p φ := by
    by_cases hu : IsUnit (p : A)
    · exact ⟨fun x ↦ (map_natCast (PowerSeries.C (R := A)) p ▸ hu.map PowerSeries.C).dvd⟩
    have := CharP.quotient A p hu
    let π := Ideal.Quotient.mk (pIdeal(p, A))
    have hπ : π.comp (DeltaRing.frobenius p A) = (_root_.frobenius _ p).comp π := by
      exact RingHom.ext fun a ↦ (DeltaRing.isFrobeniusLift_frobenius p A).mk_eq a
    apply DeltaRing.isFrobeniusLift_of_map_mk_eq_pow
    intro f
    have h' : PowerSeries.map π z = PowerSeries.X ^ p := by
      dsimp only [z]
      have hz : (p : PowerSeries (A ⧸ pIdeal(p, A))) = 0 := by
        rw [← map_natCast PowerSeries.C, CharP.cast_eq_zero (A ⧸ pIdeal(p, A)) p, map_zero]
      obtain ⟨y, hy⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime)
        (1 : PowerSeries (A ⧸ pIdeal(p, A))) PowerSeries.X
      simp only [map_sub, map_pow, map_add, map_one, PowerSeries.map_X, hy, hz, zero_mul,
        add_zero, one_pow, add_sub_cancel_left]
    change PowerSeries.map π (PowerSeries.substAlgHom hs
      (PowerSeries.map (DeltaRing.frobenius p A) f)) = _
    have hmap := PowerSeries.map_subst hs (h := π) (PowerSeries.map (DeltaRing.frobenius p A) f)
    change PowerSeries.map π _ = PowerSeries.subst (PowerSeries.map π z) _ at hmap
    rw [PowerSeries.coe_substAlgHom, hmap, h',
      ← RingHom.comp_apply (PowerSeries.map π), ← PowerSeries.map_comp, hπ,
      PowerSeries.map_comp, RingHom.comp_apply, ← PowerSeries.expand_apply p
        (Fact.out : p.Prime).ne_zero, ← PowerSeries.map_expand, PowerSeries.map_frobenius_expand]
  let hr := (PowerSeries.isRegular_natCast_iff (R := A) (n := p)).mpr hp
  let δ := DeltaRing.ofFrobeniusLift hr φ hφ
  refine ⟨δ, ?_, ?_⟩
  · rw [DeltaRing.isDeltaMap_iff_comp_frobenius hr, DeltaRing.frobenius_ofFrobeniusLift]
    apply RingHom.ext
    intro a
    simp only [φ, RingHom.comp_apply, PowerSeries.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact ((PowerSeries.substAlgHom hs).commutes _).symm
  · apply hr.left
    beta_reduce
    rw [DeltaRing.natCast_mul_delta_ofFrobeniusLift, mul_zero, sub_eq_zero]
    simp only [φ, RingHom.comp_apply, map_add, map_one, PowerSeries.map_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.substAlgHom_X, z]
    rw [add_comm (1 : PowerSeries A), sub_add_cancel]

end ToricLifts

section ToricMaps

private theorem je342_toric_frame_map {p d : ℕ} [Fact p.Prime] {R A B : Type}
    [CommRing R] [CommRing A] [CommRing B] [DeltaRing p A] [DeltaRing p B]
    [IsHausdorff (pIdeal(p, B)) B] (F : ZFrame d R) (a : R →+* A) (f : A →+* B)
    (ha : ∀ i, DeltaRing.delta p (a (F.x (MvPolynomial.X i))) = 0)
    (hf : ∀ i, DeltaRing.delta p (f (a (F.x (MvPolynomial.X i)))) = 0) (x : R) :
    f (DeltaRing.frobenius p A (a x)) = DeltaRing.frobenius p B (f (a x)) := by
  let P := MvPolynomial (Fin d) ℤ
  let u := (f.comp (DeltaRing.frobenius p A)).comp a
  let v := (DeltaRing.frobenius p B).comp (f.comp a)
  have he : u.comp F.x.toRingHom = v.comp F.x.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [show (MvPolynomial.C z : P) = (z : P) from map_intCast MvPolynomial.C z,
        map_intCast, map_intCast]
    · intro i
      simp only [u, v, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        DeltaRing.frobenius_apply_of_delta_eq_zero (ha i),
        DeltaRing.frobenius_apply_of_delta_eq_zero (hf i), map_pow]
  let : Algebra P R := F.x.toRingHom.toAlgebra
  let : Algebra P B := (v.comp F.x.toRingHom).toAlgebra
  have : Algebra.Etale P R := F.etale
  let u' : R →ₐ[P] B := { u with commutes' := RingHom.congr_fun he }
  let v' : R →ₐ[P] B := { v with commutes' := fun _ ↦ rfl }
  have hsep : (⨅ j : ℕ, pIdeal(p, B) ^ j) = ⊥ := by
    simpa only [smul_eq_mul, Ideal.mul_top] using
      (IsHausdorff.iInf_pow_smul (I := pIdeal(p, B)) (M := B) inferInstance)
  have huv : u' = v' := Algebra.FormallyUnramified.ext_of_iInf _ hsep fun y ↦ by
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    have hu := map_dvd f ((DeltaRing.isFrobeniusLift_frobenius p A).dvd_sub_pow (a y))
    rw [map_natCast, map_sub, map_pow] at hu
    have hv := (DeltaRing.isFrobeniusLift_frobenius p B).dvd_sub_pow (f (a y))
    change (p : B) ∣ f (DeltaRing.frobenius p A (a y)) -
      DeltaRing.frobenius p B (f (a y))
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hu hv
  exact AlgHom.congr_fun huv x

private theorem je342_formal_delta_map {p : ℕ} [Fact p.Prime] {A : Type}
    [CommRing A] [DeltaRing p A] [DeltaRing p (PowerSeries A)] (T : PDTest p)
    (f : PowerSeries A →+* T.B) (hC : DeltaRing.IsDeltaMap p (PowerSeries.C (R := A)))
    (hf : DeltaRing.IsDeltaMap p (f.comp PowerSeries.C))
    (hq : f (1 + PowerSeries.X) = T.q) (ht : DeltaRing.delta p (1 + PowerSeries.X : PowerSeries A) = 0) :
    DeltaRing.IsDeltaMap p f := by
  let I := Ideal.span {(p : T.B), T.q - 1}
  have := T.complete
  have hX (g : PowerSeries A →+* T.B) : g PowerSeries.X = g (1 + PowerSeries.X) - 1 := by
    rw [map_add, map_one, add_sub_cancel_left]
  rw [DeltaRing.isDeltaMap_iff_comp_frobenius T.preg]
  have he : (f.comp (DeltaRing.frobenius p (PowerSeries A))) (1 + PowerSeries.X) =
      T.q ^ p := by
    rw [RingHom.comp_apply, DeltaRing.frobenius_apply_of_delta_eq_zero ht, map_pow, hq]
  have he' : ((DeltaRing.frobenius p T.B).comp f) (1 + PowerSeries.X) = T.q ^ p := by
    rw [RingHom.comp_apply, hq, DeltaRing.frobenius_apply_of_delta_eq_zero T.toric]
  apply RingHom.ext_powerSeries_of_isHausdorff (I := I)
  · intro x
    simpa only [RingHom.comp_apply, ← hC.map_frobenius x] using hf.map_frobenius x
  · rw [hX, hX, he, he']
  · rw [hX, he, ← QCrys.qInteger_mul_sub_one]
    exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

end ToricMaps

section Envelope

variable {n k : ℕ} {R : Type} [CommRing R]

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. The completed q-PD envelope
of (h,I) in P⁰[[h]], with its ambient map and the toric δ-structure determined
by the individual frames. -/
structure Envelope (p : ℕ) [Fact p.Prime] {d : Fin n → ℕ}
    (F : (i : Fin n) → ZFrame (d i) R) where
  coefficientsDelta : DeltaRing p (coefficients(p, n, R))
  ambientDelta : DeltaRing p (ambient(p, n, R))
  test : PDTest p
  incl : ambient(p, n, R) →+* test.B
  coefficient_map : @DeltaRing.IsDeltaMap p (coefficients(p, n, R)) _
    (ambient(p, n, R)) _ coefficientsDelta ambientDelta PowerSeries.C
  toric_factors : ∀ i j, @DeltaRing.delta p _ _ coefficientsDelta
    (factor p i ((F i).x (MvPolynomial.X j))) = 0
  toric_parameter : @DeltaRing.delta p _ _ ambientDelta q = 0
  isEnvelope : @PDTest.IsEnvelope p _ _ _ ambientDelta q
    (Ideal.span {PowerSeries.X} ⊔ (diagonalIdeal(p, n, R)).map PowerSeries.C) test incl

variable {p : ℕ} [Fact p.Prime] {d : Fin n → ℕ} {F : (i : Fin n) → ZFrame (d i) R}
  {e : Fin k → ℕ} {G : (i : Fin k) → ZFrame (e i) R}

/-- The completed mixed envelope exists for every list of étale frames. -/
theorem envelope_exists (p : ℕ) [Fact p.Prime] (F : (i : Fin n) → ZFrame (d i) R) :
    Nonempty (Envelope p F) := by
  obtain ⟨δ, hδ⟩ := je342_coefficients_delta (p := p) F
  let : DeltaRing p (coefficients(p, n, R)) := δ
  have hr : IsRegular (p : coefficients(p, n, R)) := je342_coefficients_regular F
  obtain ⟨δ', hC, hq⟩ := je342_formal_delta (p := p) (A := coefficients(p, n, R)) hr
  let : DeltaRing p (ambient(p, n, R)) := δ'
  obtain ⟨T, j, hj⟩ := PDTest.IsEnvelope.exists_envelope (A := ambient(p, n, R)) p q
    (Ideal.span {PowerSeries.X} ⊔ (diagonalIdeal(p, n, R)).map PowerSeries.C)
  exact ⟨⟨δ, δ', T, j, hC, hδ, hq, hj⟩⟩

/-- Reindexing the formal ambient ring induces a unique morphism of
completed q-PD envelopes. -/
theorem reindexEnvelope_existsUnique (u : Fin n → Fin k)
    (E : Envelope p (fun i ↦ G (u i))) (D : Envelope p G) :
    ∃! f : E.test.B →+* D.test.B, DeltaRing.IsDeltaMap p f ∧
      E.test.J ≤ D.test.J.comap f ∧
      f.comp E.incl = D.incl.comp (PowerSeries.map (reindexCoefficients p u)) := by
  let : DeltaRing p (coefficients(p, n, R)) := E.coefficientsDelta
  let : DeltaRing p (coefficients(p, k, R)) := D.coefficientsDelta
  let : DeltaRing p (ambient(p, n, R)) := E.ambientDelta
  let : DeltaRing p (ambient(p, k, R)) := D.ambientDelta
  let f := reindexCoefficients p (R := R) u
  let a := D.incl.comp (PowerSeries.map f)
  let c := D.incl.comp (PowerSeries.C (R := coefficients(p, k, R)))
  have haC (x : coefficients(p, n, R)) : a (PowerSeries.C x) = c (f x) := by
    simp only [a, c, RingHom.comp_apply, PowerSeries.map_C]
  have hq : a q = D.test.q := by
    change D.incl (PowerSeries.map f (1 + PowerSeries.X)) = _
    rw [map_add, map_one, PowerSeries.map_X, D.isEnvelope.parameter]
  have : IsAdicComplete (pIdeal(p, D.test.B)) D.test.B := MixedTest.test_complete_p D.test
  have hcD : DeltaRing.IsDeltaMap p c := D.isEnvelope.delta.comp D.coefficient_map
  have hc : DeltaRing.IsDeltaMap p (a.comp PowerSeries.C) := by
    rw [DeltaRing.isDeltaMap_iff_comp_frobenius D.test.preg]
    apply je342_coefficients_ext
    intro i x
    apply je342_toric_frame_map (G (u i)) (factor p i) (a.comp PowerSeries.C)
    · exact E.toric_factors i
    · intro j
      rw [RingHom.comp_apply, haC, reindexCoefficients_factor]
      rw [← hcD.map_delta, D.toric_factors, map_zero]
  have hδ := je342_formal_delta_map D.test a E.coefficient_map hc hq E.toric_parameter
  have hI : Ideal.span {PowerSeries.X} ⊔ (diagonalIdeal(p, n, R)).map PowerSeries.C ≤
      D.test.J.comap a := by
    rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.map_le_iff_le_comap]
    constructor
    · change a PowerSeries.X ∈ D.test.J
      have he : a q - 1 = a PowerSeries.X := by rw [map_add, map_one, add_sub_cancel_left]
      rw [← he, hq]
      exact D.test.base
    · intro x hx
      have hy : f x ∈ diagonalIdeal(p, k, R) :=
        (RingHom.congr_fun (multiply_reindex (p := p) (R := R) u) x).trans hx
      change a (PowerSeries.C x) ∈ D.test.J
      rw [haC]
      exact D.isEnvelope.ideal (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hy))
  exact E.isEnvelope.universal D.test a hδ hq hI

/-- The map omitting or repeating factors, induced by the ambient
substitution on the completed tensor product. -/
def reindexEnvelope (u : Fin n → Fin k)
    (E : Envelope p (fun i ↦ G (u i))) (D : Envelope p G) : E.test.B →+* D.test.B :=
  (reindexEnvelope_existsUnique u E D).exists.choose

/-- The induced map agrees with the formal ambient substitution. -/
theorem reindexEnvelope_incl (u : Fin n → Fin k)
    (E : Envelope p (fun i ↦ G (u i))) (D : Envelope p G) :
    (reindexEnvelope u E D).comp E.incl =
      D.incl.comp (PowerSeries.map (reindexCoefficients p u)) := by
  exact (reindexEnvelope_existsUnique u E D).exists.choose_spec.2.2

end Envelope

section LatticeProperties

open scoped TensorProduct

private theorem je342_tensor_finiteType {n : ℕ} {R : Type} [CommRing R]
    {d : Fin n → ℕ} (F : (i : Fin n) → ZFrame (d i) R) : Algebra.FiniteType ℤ (tensor(n, R)) := by
  induction n with
  | zero =>
    let e : tensor(0, R) ≃ₐ[ℤ] ℤ :=
      AlgEquiv.ofLinearEquiv (PiTensorProduct.isEmptyEquiv (Fin 0))
        ((LinearMap.map_mul_iff _).mpr (by
          apply PiTensorProduct.ext
          apply MultilinearMap.ext
          intro a
          simp only [LinearMap.compMultilinearMap_apply]
          apply PiTensorProduct.ext
          apply MultilinearMap.ext
          intro b
          change PiTensorProduct.isEmptyEquiv (Fin 0)
            (PiTensorProduct.tprod ℤ a * PiTensorProduct.tprod ℤ b) =
            PiTensorProduct.isEmptyEquiv (Fin 0) (PiTensorProduct.tprod ℤ a) *
              PiTensorProduct.isEmptyEquiv (Fin 0) (PiTensorProduct.tprod ℤ b)
          simp only [PiTensorProduct.tprod_mul_tprod, PiTensorProduct.isEmptyEquiv_apply_tprod, mul_one]))
    exact (inferInstance : Algebra.FiniteType ℤ ℤ).equiv e.symm
  | succ n ih =>
    let i := Fin.last n
    have hR : Algebra.FiniteType ℤ R := by
      let : Algebra (MvPolynomial (Fin (d i)) ℤ) R := (F i).x.toRingHom.toAlgebra
      have : Algebra.Etale (MvPolynomial (Fin (d i)) ℤ) R := (F i).etale
      exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℤ
        (MvPolynomial (Fin (d i)) ℤ)) inferInstance
    have hT := ih (fun j ↦ F j.castSucc)
    let e : tensor(n + 1, R) ≃ₐ[ℤ] (tensor(n, R) ⊗[ℤ] R) :=
      AlgEquiv.ofLinearEquiv (PiTensorProduct.finSnocEquiv ℤ (fun _ : Fin (n + 1) ↦ R)).symm
        ((LinearMap.map_mul_iff _).mpr (by
          apply PiTensorProduct.ext
          apply MultilinearMap.ext
          intro a
          simp only [LinearMap.compMultilinearMap_apply]
          apply PiTensorProduct.ext
          apply MultilinearMap.ext
          intro b
          change (PiTensorProduct.finSnocEquiv ℤ (fun _ : Fin (n + 1) ↦ R)).symm
            (PiTensorProduct.tprod ℤ a * PiTensorProduct.tprod ℤ b) =
            (PiTensorProduct.finSnocEquiv ℤ (fun _ : Fin (n + 1) ↦ R)).symm (PiTensorProduct.tprod ℤ a) *
              (PiTensorProduct.finSnocEquiv ℤ (fun _ : Fin (n + 1) ↦ R)).symm (PiTensorProduct.tprod ℤ b)
          simp only [PiTensorProduct.tprod_mul_tprod, PiTensorProduct.finSnocEquiv_symm_tprod,
            Algebra.TensorProduct.tmul_mul_tmul, Pi.mul_apply]
          rfl))
    exact (Algebra.FiniteType.trans hT (inferInstance :
      Algebra.FiniteType (tensor(n, R)) (tensor(n, R) ⊗[ℤ] R))).equiv e.symm

private theorem je342_complete_finite (p : ℕ) (A B : Type) [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsAdicComplete (pIdeal(p, A)) A] [Algebra A B] [Module.Finite A B] :
    IsAdicComplete (pIdeal(p, B)) B := by
  have h : IsAdicComplete ((pIdeal(p, A)).map (algebraMap A B)) B :=
    (IsAdicComplete.map_algebraMap_iff (pIdeal(p, A)) B).mpr
    (IsAdicComplete.of_finite (pIdeal(p, A)) B)
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

private theorem je342_lattice_complete {n p : ℕ} {R : Type} [CommRing R]
    {d : Fin n → ℕ} (F : (i : Fin n) → ZFrame (d i) R) (s m : ℕ) :
    IsNoetherianRing lattice(p, n, R, s, m) ∧
      IsAdicComplete (pIdeal(p, lattice(p, n, R, s, m))) lattice(p, n, R, s, m) := by
  have := je342_tensor_finiteType F
  have : IsNoetherianRing (tensor(n, R)) := Algebra.FiniteType.isNoetherianRing ℤ _
  have : IsNoetherianRing (coefficients(p, n, R)) :=
    (completion_noetherian _ (pIdeal(p, tensor(n, R))) inferInstance (Submodule.fg_span_singleton _)).1
  have := MixedJets.padic_complete p (tensor(n, R))
  have : Module.Finite (coefficients(p, n, R)) (neighborhood(p, n, R, s)) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (coefficients(p, n, R)) _).toLinearMap
      (Ideal.Quotient.mkₐ_surjective (coefficients(p, n, R)) _)
  have := je342_complete_finite p coefficients(p, n, R) neighborhood(p, n, R, s)
  have := (Polynomial.monic_X_pow (R := neighborhood(p, n, R, s)) m).finite_quotient
  exact ⟨inferInstance, je342_complete_finite p neighborhood(p, n, R, s) _⟩

private theorem je342_cut_root_pow {A : Type} [CommRing A] (m : ℕ) :
    AdjoinRoot.root ((Polynomial.X : Polynomial A) ^ m) ^ m = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_zero]

private theorem je342_ordinary_polynomial {p n : ℕ} {R : Type} [CommRing R]
    (s m : ℕ) (f : Polynomial (coefficients(p, n, R))) :
    ordinary p n R s m (f : PowerSeries _) =
      latticeInclusion p n R s m (AdjoinRoot.mk _ (f.map (Ideal.Quotient.mk _))) := by
  rw [ordinary_apply]
  congr 1
  apply jet335_cut_mk_eq
  intro i hi
  rw [PowerSeries.coeff_trunc, ite_eq_left hi, PowerSeries.coeff_map, Polynomial.coeff_coe,
    Polynomial.coeff_map]

private theorem je342_ordinary_parameter {p n : ℕ} {R : Type} [CommRing R] (s m : ℕ) :
    ordinary p n R s m PowerSeries.X =
      latticeInclusion p n R s m (AdjoinRoot.root (Polynomial.X ^ m)) := by
  rw [← Polynomial.coe_X, je342_ordinary_polynomial, Polynomial.map_X, AdjoinRoot.mk_X]

private theorem je342_jet_prime_unit (p n : ℕ) (R : Type) [CommRing R] (s m : ℕ) :
    IsUnit (p : jets(p, n, R, s, m)) := by
  let C := inverted(p, neighborhood(p, n, R, s))
  have hp : IsUnit (p : C) := by
    rw [← map_natCast (algebraMap (neighborhood(p, n, R, s)) C)]
    exact IsLocalization.Away.algebraMap_isUnit _
  rw [← map_natCast (AdjoinRoot.of ((Polynomial.X : Polynomial C) ^ m))]
  exact hp.map _

end LatticeProperties

section RescaledSpecialization

private theorem je342_series_eval {A B : Type} [CommRing A] [CommRing B]
    (I : Ideal B) [IsAdicComplete I B] (f : A →+* B) (x : B) (hx : x ∈ I) :
    ∃ g : PowerSeries A →+* B, g.comp PowerSeries.C = f ∧ g PowerSeries.X = x := by
  let : WithIdeal A := ⟨⊥⟩
  let : WithIdeal B := ⟨I⟩
  have hI : IsAdic I := rfl
  obtain ⟨hc, ht⟩ := hI.isAdicComplete_iff.mp (inferInstance : IsAdicComplete I B)
  have hf : Continuous f := (WithIdeal.uniformContinuous_of_map_le (f := f) (by
    change (⊥ : Ideal A).map f ≤ I
    rw [Ideal.map_bot]
    exact bot_le)).continuous
  have hxe : PowerSeries.HasEval x := WithIdeal.isTopologicallyNilpotent_of_mem hx
  refine ⟨PowerSeries.eval₂Hom hf hxe, RingHom.ext (fun r ↦ ?_), ?_⟩
  · rw [RingHom.comp_apply, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]
  · rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

private theorem je342_rescaled_specialization {n p : ℕ} [Fact p.Prime] {R B : Type}
    [CommRing R] [CommRing B] [IsAdicComplete (pIdeal(p, B)) B]
    {d : Fin n → ℕ} {F : (i : Fin n) → ZFrame (d i) R} (E : Envelope p F)
    (hp : IsRegular (p : B)) (a : coefficients(p, n, R) →+* B) (z : B)
    (ha : ∀ x ∈ diagonalIdeal(p, n, R), a x ∈ pIdeal(p, B)) :
    ∃ g : E.test.B →+* B, g E.test.q = 1 + p * (p * z) ∧
      (g.comp E.incl).comp PowerSeries.C = a := by
  let : DeltaRing p (coefficients(p, n, R)) := E.coefficientsDelta
  let : DeltaRing p (ambient(p, n, R)) := E.ambientDelta
  obtain ⟨T, f, v, hf, hJ, hv, hq⟩ := MixedTest.rescaled_test hp a z
  let I := Ideal.span {(p : T.B), T.q - 1}
  have := T.complete
  obtain ⟨b, hb, hX⟩ := je342_series_eval I f (T.q - 1) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hbq : b (1 + PowerSeries.X) = T.q := by
    rw [map_add, map_one, hX, add_comm (1 : T.B), sub_add_cancel]
  have hbδ := je342_formal_delta_map T b E.coefficient_map (hb.symm ▸ hf) hbq E.toric_parameter
  have hbI : Ideal.span {PowerSeries.X} ⊔ (diagonalIdeal(p, n, R)).map PowerSeries.C ≤ T.J.comap b := by
    rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.map_le_iff_le_comap]
    constructor
    · change b PowerSeries.X ∈ T.J
      rw [hX]
      exact T.base
    · intro x hx
      change b (PowerSeries.C x) ∈ T.J
      rw [show b (PowerSeries.C x) = f x from RingHom.congr_fun hb x]
      exact hJ x (ha x hx)
  obtain ⟨g, ⟨_, _, hg⟩, _⟩ := E.isEnvelope.universal T b hbδ hbq hbI
  refine ⟨v.comp g, ?_, ?_⟩
  · rw [RingHom.comp_apply, ← E.isEnvelope.parameter, ← RingHom.comp_apply g E.incl, hg, hbq, hq]
  · apply RingHom.ext
    intro x
    change v ((g.comp E.incl) (PowerSeries.C x)) = a x
    rw [hg, show b (PowerSeries.C x) = f x from RingHom.congr_fun hb x]
    exact RingHom.congr_fun hv x

end RescaledSpecialization

section Evaluation

variable {n k p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {d : Fin n → ℕ} {F : (i : Fin n) → ZFrame (d i) R}
  {e : Fin k → ℕ} {G : (i : Fin k) → ZFrame (e i) R}

/-- Continuity from the (p,h)-adic topology to the lattice topology.
The target neighborhoods of zero are the images of p^a times the integral
lattice in Jₛ[1/p][h]/h^m. -/
def IsContinuous (E : Envelope p F) {s m : ℕ}
    (f : E.test.B →+* jets(p, n, R, s, m)) : Prop :=
  ∀ a : ℕ, ∃ b : ℕ, ∀ z ∈ (Ideal.span {(p : E.test.B), E.test.q - 1}) ^ b,
    ∃ y, f z = latticeInclusion p n R s m ((p : lattice(p, n, R, s, m)) ^ a * y)

/-- The neighborhood criterion for continuity of an evaluation. -/
theorem isContinuous_def (E : Envelope p F) {s m : ℕ}
    (f : E.test.B →+* jets(p, n, R, s, m)) :
    IsContinuous E f ↔
      ∀ a : ℕ, ∃ b : ℕ, ∀ z ∈ (Ideal.span {(p : E.test.B), E.test.q - 1}) ^ b,
        ∃ y, f z = latticeInclusion p n R s m ((p : lattice(p, n, R, s, m)) ^ a * y) := by
  rfl

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. Clause c1. A continuous
evaluation exists at every diagonal order and every positive parameter precision. -/
theorem evaluation_exists (E : Envelope p F) (s m : ℕ) (hm : 1 ≤ m) :
    ∃ f : E.test.B →+* jets(p, n, R, s, m),
      IsContinuous E f ∧ f.comp E.incl = ordinary p n R s m := by
  let L := lattice(p, n, R, s, m)
  let C := jets(p, n, R, s, m)
  let ι := latticeInclusion p n R s m
  let : Algebra L C := ι.toAlgebra
  let : DeltaRing p (ambient(p, n, R)) := E.ambientDelta
  obtain ⟨hN, hL⟩ := je342_lattice_complete (p := p) F s m
  let t : L := AdjoinRoot.root (Polynomial.X ^ m)
  let a : coefficients(p, n, R) →+* L := (AdjoinRoot.of _).comp (Ideal.Quotient.mk _)
  let J := (diagonalIdeal(p, n, R)).map a ⊔ Ideal.span {t}
  have ht : t ^ m = 0 := je342_cut_root_pow m
  have hJ : J ^ (s + 1 + m) = ⊥ := by
    have ha : diagonalIdeal(p, n, R) ^ (s + 1) ≤ RingHom.ker a := by
      intro x hx
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    apply eq_bot_mono Ideal.sup_pow_add_le_pow_sup_pow
    rw [← Ideal.map_pow, (Ideal.map_eq_bot_iff_le_ker a).mpr ha, Ideal.span_singleton_pow,
      ht, Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq]
  obtain ⟨K, hK, hr, hmul, hbound⟩ := MixedTriple.rescale_ideal
    (L := L) (C := C) (je342_jet_prime_unit p n R s m) hJ
  let j := algebraMap L K
  obtain ⟨z, hz⟩ := hmul t (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  obtain ⟨g, hgq, hga⟩ := je342_rescaled_specialization E hr (j.comp a) z (fun x hx ↦ by
    obtain ⟨y, hy⟩ := hmul (a x) (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx))
    exact Ideal.mem_span_singleton.mpr ⟨p * y, hy⟩)
  let f := K.val.toRingHom.comp g
  have hfq : f E.test.q = 1 + ι t := by
    have heq : g E.test.q = 1 + j t := hgq.trans (congrArg (fun w : K ↦ 1 + w) hz.symm)
    change K.val (g E.test.q) = _
    rw [heq, map_add K.val, map_one K.val]
    rfl
  have hfX : f (E.test.q - 1) = ι t := by
    rw [map_sub, map_one, hfq, add_sub_cancel_left]
  have hnil : f (E.test.q - 1) ^ m = 0 := by rw [hfX, ← map_pow, ht, map_zero]
  have he : f.comp E.incl = ordinary p n R s m := by
    have hC (x : coefficients(p, n, R)) :
        (f.comp E.incl) (PowerSeries.C x) = ordinary p n R s m (PowerSeries.C x) := by
      rw [← Polynomial.coe_C, je342_ordinary_polynomial, Polynomial.map_C, AdjoinRoot.mk_C,
        Polynomial.coe_C, RingHom.comp_apply]
      change K.val (g (E.incl (PowerSeries.C x))) = ι (a x)
      rw [show g (E.incl (PowerSeries.C x)) = j (a x) from RingHom.congr_fun hga x]
      rfl
    have hX : (f.comp E.incl) PowerSeries.X = ordinary p n R s m PowerSeries.X := by
      have heq : E.incl PowerSeries.X = E.test.q - 1 := by
        rw [← E.isEnvelope.parameter, map_add, map_one, add_sub_cancel_left]
      rw [RingHom.comp_apply, heq, hfX, je342_ordinary_parameter]
    apply RingHom.ext
    intro x
    apply sub_eq_zero.mp
    rw [RingHom.powerSeries_sub_eq_pow_mul_shift hC hX x m, hX, je342_ordinary_parameter,
      ← map_pow, ht, map_zero, zero_mul]
  refine ⟨f, (isContinuous_def E f).mpr fun b ↦ ⟨b + 2 * (s + 1 + m) + m, ?_⟩, he⟩
  intro x hx
  exact MixedJets.continuous_mixed_of_bound f hnil (fun y ↦ hbound (g y)) b x hx

/-- The evaluation on the completed mixed envelope. -/
def evaluate (E : Envelope p F) (s m : ℕ) (hm : 1 ≤ m) :
    E.test.B →+* jets(p, n, R, s, m) :=
  (evaluation_exists E s m hm).choose

/-- The named evaluation is the map supplied by the existence theorem. -/
theorem evaluate_def (E : Envelope p F) (s m : ℕ) (hm : 1 ≤ m) :
    evaluate E s m hm = (evaluation_exists E s m hm).choose := by
  rfl

section EvaluationBounds

private theorem je342_continuous_bound (E : Envelope p F) {s m : ℕ}
    {f : E.test.B →+* jets(p, n, R, s, m)} (hc : IsContinuous E f) :
    ∃ b : ℕ, ∀ x, ∃ y, (p : jets(p, n, R, s, m)) ^ b * f x = latticeInclusion p n R s m y := by
  let I := Ideal.span {(p : E.test.B), E.test.q - 1}
  obtain ⟨b, hb⟩ := (isContinuous_def E f).mp hc 0
  have hp : (p : E.test.B) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  refine ⟨b, fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hb ((p : E.test.B) ^ b * x) (Ideal.mul_mem_right x (I ^ b) (Ideal.pow_mem_pow hp b))
  exact ⟨y, by simpa only [map_mul, map_pow, map_natCast, pow_zero, one_mul] using hy⟩

private theorem je342_evaluation_parameter_nil (E : Envelope p F) {s m : ℕ}
    {f : E.test.B →+* jets(p, n, R, s, m)} (ha : f.comp E.incl = ordinary p n R s m) :
    (f E.test.q - 1) ^ m = 0 := by
  let : DeltaRing p (ambient(p, n, R)) := E.ambientDelta
  have hx : E.incl PowerSeries.X = E.test.q - 1 := by
    rw [← E.isEnvelope.parameter, map_add, map_one, add_sub_cancel_left]
  rw [← map_one f, ← map_sub, ← hx, ← RingHom.comp_apply, ha, je342_ordinary_parameter,
    ← map_pow, je342_cut_root_pow, map_zero]

end EvaluationBounds

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. Clause c2. The continuous
evaluation is uniquely determined by ordinary substitution on the ambient ring. -/
theorem evaluation_unique (E : Envelope p F) (s m : ℕ) (hm : 1 ≤ m)
    (f : E.test.B →+* jets(p, n, R, s, m)) (hc : IsContinuous E f)
    (ha : f.comp E.incl = ordinary p n R s m) :
    f = evaluate E s m hm := by
  let : Algebra lattice(p, n, R, s, m) jets(p, n, R, s, m) := (latticeInclusion p n R s m).toAlgebra
  let : DeltaRing p (ambient(p, n, R)) := E.ambientDelta
  obtain ⟨_, _⟩ := je342_lattice_complete (p := p) F s m
  have hcg : IsContinuous E (evaluate E s m hm) := (evaluation_exists E s m hm).choose_spec.1
  have hag : (evaluate E s m hm).comp E.incl = ordinary p n R s m :=
    (evaluation_exists E s m hm).choose_spec.2
  obtain ⟨_, hf⟩ := je342_continuous_bound E hc
  obtain ⟨_, hg⟩ := je342_continuous_bound E hcg
  exact E.isEnvelope.bounded_ext (L := lattice(p, n, R, s, m)) (je342_jet_prime_unit p n R s m)
    ⟨m, je342_evaluation_parameter_nil E ha⟩ (ha.trans hag.symm) hf hg

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. Clause c3. The canonical
evaluation restricts to the ordinary image on the full formal ambient ring. -/
theorem evaluation_ambient (E : Envelope p F) (s m : ℕ) (hm : 1 ≤ m) :
    (evaluate E s m hm).comp E.incl = ordinary p n R s m := by
  exact (evaluation_exists E s m hm).choose_spec.2

/-- The named canonical evaluation is continuous for the lattice topology. -/
theorem evaluation_continuous (E : Envelope p F) (s m : ℕ) (hm : 1 ≤ m) :
    IsContinuous E (evaluate E s m hm) := by
  exact (evaluation_exists E s m hm).choose_spec.1

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. Clause c4. Evaluation
commutes with omitting or repeating factors, for arbitrary list lengths. -/
theorem evaluation_reindex (u : Fin n → Fin k)
    (E : Envelope p (fun i ↦ G (u i))) (D : Envelope p G) (s m : ℕ) (hm : 1 ≤ m) :
    (reindexJet u s m).comp (evaluate E s m hm) =
      (evaluate D s m hm).comp (reindexEnvelope u E D) := by
  let r := reindexJet (p := p) (R := R) u s m
  let f := r.comp (evaluate E s m hm)
  let g := (evaluate D s m hm).comp (reindexEnvelope u E D)
  let c := reindexCoefficients p (R := R) u
  let c' := jet335_quotientMap (diagonalIdeal(p, n, R) ^ (s + 1))
    (diagonalIdeal(p, k, R) ^ (s + 1)) c (by
      have h : diagonalIdeal(p, n, R) ≤ (diagonalIdeal(p, k, R)).comap c := by
        intro x hx
        exact (RingHom.congr_fun (multiply_reindex (p := p) (R := R) u) x).trans hx
      exact (Ideal.pow_right_mono h _).trans (Ideal.le_comap_pow c (s + 1)))
  have hr : r.comp (latticeInclusion p n R s m) =
      (latticeInclusion p k R s m).comp (parameterMap c' (le_refl m)) := by
    change (parameterMap (jet335_invertMap p c') (le_refl m)).comp (latticeInclusion p n R s m) = _
    unfold latticeInclusion jet335_invertMap
    rw [je342_parameterMap_comp, je342_parameterMap_comp, IsLocalization.map_comp]
  have hfg : f.comp E.incl = g.comp E.incl := by
    calc
      f.comp E.incl = r.comp ((evaluate E s m hm).comp E.incl) := by rfl
      _ = (ordinary p k R s m).comp (PowerSeries.map c) := by
        rw [evaluation_ambient]
        exact reindexJet_ordinary u s m
      _ = (evaluate D s m hm).comp (D.incl.comp (PowerSeries.map c)) := by
        rw [← evaluation_ambient D s m hm] <;> rfl
      _ = g.comp E.incl := by rw [← reindexEnvelope_incl] <;> rfl
  obtain ⟨N, hf⟩ := je342_continuous_bound E (evaluation_continuous E s m hm)
  obtain ⟨M, hg⟩ := je342_continuous_bound D (evaluation_continuous D s m hm)
  let : Algebra lattice(p, k, R, s, m) jets(p, k, R, s, m) := (latticeInclusion p k R s m).toAlgebra
  let : DeltaRing p (ambient(p, n, R)) := E.ambientDelta
  obtain ⟨_, _⟩ := je342_lattice_complete (p := p) G s m
  have hnil : IsNilpotent (f E.test.q - 1) := by
    let x := evaluate E s m hm E.test.q
    have h : (x - 1) ^ m = 0 := je342_evaluation_parameter_nil E (evaluation_ambient E s m hm)
    have h' : r (x - 1) = f E.test.q - 1 :=
      (map_sub r x 1).trans (congrArg (fun z : jets(p, k, R, s, m) ↦ r x - z) (map_one r))
    exact ⟨m, (congrArg (fun z : jets(p, k, R, s, m) ↦ z ^ m) h').symm.trans
      ((map_pow r (x - 1) m).symm.trans ((congrArg r h).trans (map_zero r)))⟩
  refine E.isEnvelope.bounded_ext (L := lattice(p, k, R, s, m))
    (je342_jet_prime_unit p k R s m) (N := N) (M := M) hnil hfg ?_
    (fun x ↦ hg (reindexEnvelope u E D x))
  intro x
  obtain ⟨y, hy⟩ := hf x
  refine ⟨parameterMap c' (le_refl m) y, ?_⟩
  have hmap := congrArg r hy
  rw [map_mul r, map_pow, map_natCast] at hmap
  exact hmap.trans (RingHom.congr_fun hr y)

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. Clause c5. Evaluation
commutes with both truncations, including truncation in either index alone. -/
theorem evaluation_truncate (E : Envelope p F) {s t m l : ℕ} (hs : s ≤ t) (hm : m ≤ l)
    (hmin : 1 ≤ m) :
    (truncateJet hs hm).comp (evaluate E t l (hmin.trans hm)) = evaluate E s m hmin := by
  let g := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ hs) :
    diagonalIdeal(p, n, R) ^ (t + 1) ≤ diagonalIdeal(p, n, R) ^ (s + 1))
  have he : (truncateJet hs hm).comp (latticeInclusion p n R t l) =
      (latticeInclusion p n R s m).comp (parameterMap g hm) := by
    change (parameterMap (jet335_invertMap p g) hm).comp (latticeInclusion p n R t l) = _
    unfold latticeInclusion jet335_invertMap
    rw [je342_parameterMap_comp, je342_parameterMap_comp, IsLocalization.map_comp]
  apply evaluation_unique E s m hmin
  · rw [isContinuous_def]
    intro a
    obtain ⟨b, hb⟩ := (isContinuous_def E _).mp (evaluation_continuous E t l (hmin.trans hm)) a
    refine ⟨b, fun x hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := hb x hx
    refine ⟨parameterMap g hm y, ?_⟩
    rw [RingHom.comp_apply, hy, ← RingHom.comp_apply, he, RingHom.comp_apply,
      map_mul, map_pow, map_natCast]
  · rw [RingHom.comp_assoc, evaluation_ambient, truncateJet_ordinary]

section IntegralDiagonal

/-- The image of the lattice is a finite, hence separated, module even
after quotienting the rational target by the parameter. -/
private theorem je347_closed_kernel {L C : Type} [CommRing L] [CommRing C]
    [IsNoetherianRing L] [IsAdicComplete (pIdeal(p, L)) L] {T : PDTest p}
    (i : L →+* C) (g : T.B →+* C)
    (hc : ∀ a : ℕ, ∃ b : ℕ, ∀ z ∈ Ideal.span {(p : T.B), T.q - 1} ^ b,
      ∃ y, g z = i ((p : L) ^ a * y)) :
    (⨅ b : ℕ, RingHom.ker g ⊔ Ideal.span {(p : T.B), T.q - 1} ^ b) ≤ RingHom.ker g := by
  intro x hx
  have h (a : ℕ) : ∃ y, g x = i ((p : L) ^ a * y) := by
    obtain ⟨b, hb⟩ := hc a
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hx b)
    rw [map_add, RingHom.mem_ker.mp hu, zero_add]
    exact hb v hv
  let : Algebra L C := i.toAlgebra
  let f := Algebra.linearMap L C
  let M := LinearMap.range f
  have hd : IsAdicComplete (pIdeal(p, L)) M := IsAdicComplete.of_finite _ _
  obtain ⟨y, hy⟩ := h 0
  let z : M := ⟨g x, _, hy.symm⟩
  suffices z = 0 from RingHom.mem_ker.mpr (congrArg Subtype.val this)
  apply IsHausdorff.haus hd.toIsHausdorff
  intro a
  obtain ⟨w, hw⟩ := h a
  have he : z = (p : L) ^ a • f.rangeRestrict w := by
    apply Subtype.ext
    exact hw.trans (map_smul f ((p : L) ^ a) w)
  rw [he]
  exact SModEq.zero.mpr (Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) a) Submodule.mem_top)

/-- At q = 1 a closed kernel containing the ambient ideal also contains
the test ideal. Intersect the two ideals and use initiality. -/
private theorem je347_ideal_le_ker {A C : Type} [CommRing A] [CommRing C] [DeltaRing p A]
    {u : A} {I : Ideal A} {T : PDTest p} {j : A →+* T.B}
    (H : PDTest.IsEnvelope p u I T j) (g : T.B →+* C) (hp : IsUnit (p : C))
    (hq : g T.q = 1) (hi : I ≤ (RingHom.ker g).comap j)
    (hc : (⨅ b : ℕ, RingHom.ker g ⊔ Ideal.span {(p : T.B), T.q - 1} ^ b) ≤ RingHom.ker g) :
    T.J ≤ RingHom.ker g := by
  let J := T.J ⊓ RingHom.ker g
  have hj : (⨅ b : ℕ, J ⊔ Ideal.span {(p : T.B), T.q - 1} ^ b) = J := by
    refine le_antisymm (le_inf ?_ ?_) (le_iInf fun _ ↦ le_sup_left)
    · exact (iInf_mono fun _ ↦ sup_le_sup_right (show J ≤ T.J from inf_le_left) _).trans
        T.closed.le
    · exact (iInf_mono fun _ ↦ sup_le_sup_right (show J ≤ RingHom.ker g from inf_le_right) _).trans
        hc
  have hγ (z : T.B) (hz : z ∈ J) : QCrys.gamma p T.q z ∈ J := by
    refine ⟨T.gamma z hz.1, RingHom.mem_ker.mpr ?_⟩
    have he := congrArg g (QCrys.pAnalog_mul_gamma (T.pre hz.1))
    rw [map_mul, QCrys.map_qInteger, hq, QCrys.qInteger_one_left, map_add,
      DeltaRing.frobenius_apply, map_add, map_pow, RingHom.mem_ker.mp hz.2,
      zero_pow (Fact.out : p.Prime).ne_zero, zero_add, map_mul, map_natCast,
      mul_add, add_eq_right] at he
    exact hp.mul_left_cancel (he.trans (mul_zero _).symm)
  have hbase : T.q - 1 ∈ RingHom.ker g := by
    rw [RingHom.mem_ker, map_sub, map_one, hq, sub_self]
  let U : PDTest p :=
    { T with
      J := J
      base := ⟨T.base, hbase⟩
      closed := hj
      pre := inf_le_left.trans T.pre
      gamma := hγ }
  have hU : I ≤ U.J.comap j := fun _ hx ↦ ⟨H.ideal hx, hi hx⟩
  obtain ⟨f, ⟨hf, hJ, he⟩, _⟩ := H.universal U j H.delta H.parameter hU
  have hid : f = RingHom.id T.B :=
    (H.universal T j H.delta H.parameter H.ideal).unique
      ⟨hf, fun _ hx ↦ (hJ hx).1, he⟩ ⟨⟨fun _ ↦ rfl⟩, le_rfl, rfl⟩
  intro x hx
  have h : f x ∈ RingHom.ker g := (hJ hx).2
  have hfx : (f x : T.B) = x := RingHom.congr_fun hid x
  exact hfx ▸ h

/-- On the ordinary diagonal the test ideal maps into the principal
ideal of h, so the m-th power of each image vanishes modulo h^m. -/
private theorem je347_diagonal_nil (E : Envelope p F) {m : ℕ} (hm : 1 ≤ m)
    (x : E.test.B) (hx : x ∈ E.test.J) : evaluate E 0 m hm x ^ m = 0 := by
  let : DeltaRing p (ambient(p, n, R)) := E.ambientDelta
  let f := evaluate E 0 m hm
  let K := Ideal.span {f E.test.q - 1}
  let π := Ideal.Quotient.mk K
  have hu : IsUnit (p : jets(p, n, R, 0, m) ⧸ K) := by
    rw [← map_natCast π]
    exact (je342_jet_prime_unit p n R 0 m).map π
  have hq : (π.comp f) E.test.q = 1 := by
    rw [RingHom.comp_apply, ← map_one π, Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton_self _
  have ha : f.comp E.incl = ordinary p n R 0 m := evaluation_ambient E 0 m hm
  have hj : E.test.J ≤ RingHom.ker (π.comp f) := by
    refine je347_ideal_le_ker E.isEnvelope _ hu hq ?_ ?_
    · rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.map_le_iff_le_comap]
      constructor
      · have hX : E.incl PowerSeries.X = E.test.q - 1 := by
          rw [← E.isEnvelope.parameter, map_add, map_one, add_sub_cancel_left]
        rw [Ideal.mem_comap, RingHom.mem_ker, hX, map_sub, map_one, hq, sub_self]
      · intro y hy
        have hy' : y ∈ diagonalIdeal(p, n, R) ^ (0 + 1) := by
          simpa only [zero_add, pow_one] using hy
        rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply,
          ← RingHom.comp_apply f E.incl, ha, ← Polynomial.coe_C, je342_ordinary_polynomial,
          Polynomial.map_C, AdjoinRoot.mk_C, Ideal.Quotient.eq_zero_iff_mem.mpr hy',
          map_zero, map_zero, map_zero]
    · obtain ⟨_, _⟩ := je342_lattice_complete (p := p) F 0 m
      apply je347_closed_kernel (T := E.test) (π.comp (latticeInclusion p n R 0 m))
      intro a
      obtain ⟨b, hb⟩ := (isContinuous_def E f).mp (evaluation_continuous E 0 m hm) a
      refine ⟨b, fun z hz ↦ ?_⟩
      obtain ⟨y, hy⟩ := hb z hz
      exact ⟨y, congrArg π hy⟩
  have hk : f x ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp (hj hx))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hk
  rw [hy, mul_pow, je342_evaluation_parameter_nil E ha, zero_mul]

end IntegralDiagonal

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. Clause c6. On the ordinary
diagonal the evaluation has image in Rₚ[h]/h^m for p > m+1. -/
theorem evaluation_integral (E : Envelope p F) {m : ℕ} (hm : 1 ≤ m) (hp : m + 1 < p) :
    Set.range (evaluate E 0 m hm) ⊆ Set.range (latticeInclusion p n R 0 m) ∧
    Set.range ((toDiagonal p n R m).comp (evaluate E 0 m hm)) ⊆
      Set.range (diagonalInclusion p R m) := by
  let : DeltaRing p (ambient(p, n, R)) := E.ambientDelta
  let f := evaluate E 0 m hm
  let i := latticeInclusion p n R 0 m
  have ha : f.comp E.incl = ordinary p n R 0 m := evaluation_ambient E 0 m hm
  have hmp : m < p := (Nat.lt_succ_self m).trans hp
  have hi (x : E.test.B) : f x ∈ i.range := by
    refine E.isEnvelope.integral_unscaled (je342_jet_prime_unit p n R 0 m) f i.range
      (je342_evaluation_parameter_nil E ha) hmp ?_ ?_ ?_ x
    · intro z
      rw [← RingHom.comp_apply, ha, ordinary_apply]
      exact ⟨_, rfl⟩
    · exact fun z hz ↦ pow_eq_zero_of_le hmp.le (je347_diagonal_nil E hm z hz)
    · intro z hz
      obtain ⟨b, hb⟩ := (isContinuous_def E f).mp (evaluation_continuous E 0 m hm) 0
      obtain ⟨y, hy, hzy⟩ := hz b
      obtain ⟨w, hw⟩ := hb _ hzy
      rw [map_sub] at hw
      have hdiff : f z - f y ∈ i.range := ⟨_, hw.symm⟩
      simpa only [sub_add_cancel] using i.range.add_mem hdiff hy
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hi x
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hi x
    refine ⟨parameterMap (diagonalCoefficients p n R) (le_refl m) y, ?_⟩
    rw [← RingHom.comp_apply, ← toDiagonal_lattice, RingHom.comp_apply, hy, RingHom.comp_apply]

section SpecialFibre

private theorem je342_range_complete {L C : Type} [CommRing L] [CommRing C] [IsNoetherianRing L]
    [IsAdicComplete (pIdeal(p, L)) L] (i : L →+* C) :
    IsAdicComplete (pIdeal(p, i.range)) i.range := by
  let : Algebra L i.range := i.rangeRestrict.toAlgebra
  have : Module.Finite L i.range := Module.Finite.of_surjective (Algebra.ofId L i.range).toLinearMap
    i.rangeRestrict_surjective
  exact je342_complete_finite p L i.range

private theorem je342_range_regular {L C : Type} [CommRing L] [CommRing C] (i : L →+* C)
    (hp : IsUnit (p : C)) : IsRegular (p : i.range) := by
  apply (Commute.isRegular_iff (Commute.all _)).mpr
  intro x y hxy
  apply Subtype.ext
  apply hp.mul_left_cancel
  change (p : C) * i.range.subtype x = (p : C) * i.range.subtype y
  simpa only [map_mul, map_natCast] using congrArg i.range.subtype hxy

private theorem je342_series_ext_at_zero {A B : Type} [CommRing A] [CommRing B]
    {f g : PowerSeries A →+* B} (hC : ∀ x, f (PowerSeries.C x) = g (PowerSeries.C x))
    (hX : f PowerSeries.X = g PowerSeries.X) (hz : f PowerSeries.X = 0) : f = g := by
  apply RingHom.ext
  intro x
  apply sub_eq_zero.mp
  rw [RingHom.powerSeries_sub_eq_pow_mul_shift hC hX x 1, hz, pow_one, zero_mul]

private theorem je342_special_fibre_image (E : Envelope p F) :
    ∀ x, evaluate E 0 1 (le_refl 1) x ∈ (latticeInclusion p n R 0 1).range := by
  let : DeltaRing p (ambient(p, n, R)) := E.ambientDelta
  let L := lattice(p, n, R, 0, 1)
  let C := jets(p, n, R, 0, 1)
  let i := latticeInclusion p n R 0 1
  let j := i.rangeRestrict
  let a : coefficients(p, n, R) →+* L := (AdjoinRoot.of _).comp (Ideal.Quotient.mk _)
  obtain ⟨_, _⟩ := je342_lattice_complete (p := p) F 0 1
  have hc := je342_range_complete (p := p) i
  have hr := je342_range_regular i (je342_jet_prime_unit p n R 0 1)
  obtain ⟨g, hg, hga⟩ := je342_rescaled_specialization E hr (j.comp a) 0 (fun x hx ↦ by
    have hx' : x ∈ diagonalIdeal(p, n, R) ^ (0 + 1) := by
      simpa only [zero_add, pow_one] using hx
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx', map_zero, map_zero]
    exact Ideal.zero_mem _)
  let f := i.range.subtype.comp g
  have hq : f E.test.q = 1 := by
    have hq' : g E.test.q = 1 := by simpa only [mul_zero, add_zero] using hg
    exact (congrArg i.range.subtype hq').trans (map_one i.range.subtype)
  have hfX : f (E.test.q - 1) = 0 := by
    rw [map_sub f, map_one f, hq, sub_self]
  have he : f.comp E.incl = ordinary p n R 0 1 := by
    have hC (x : coefficients(p, n, R)) :
        (f.comp E.incl) (PowerSeries.C x) = ordinary p n R 0 1 (PowerSeries.C x) := by
      rw [← Polynomial.coe_C, je342_ordinary_polynomial, Polynomial.map_C, AdjoinRoot.mk_C,
        Polynomial.coe_C]
      exact congrArg i.range.subtype (RingHom.congr_fun hga x)
    have ho : ordinary p n R 0 1 PowerSeries.X = 0 := by
      rw [je342_ordinary_parameter]
      exact (congrArg i (by simpa only [pow_one] using
        (je342_cut_root_pow (A := neighborhood(p, n, R, 0)) 1))).trans (map_zero i)
    have hX : (f.comp E.incl) PowerSeries.X = ordinary p n R 0 1 PowerSeries.X := by
      have h : E.incl PowerSeries.X = E.test.q - 1 := by
        rw [← E.isEnvelope.parameter, map_add, map_one, add_sub_cancel_left]
      rw [RingHom.comp_apply, h, hfX, ho]
    exact je342_series_ext_at_zero hC hX (hX.trans ho)
  let : Algebra L C := i.toAlgebra
  have hb (x : E.test.B) : ∃ y, (p : C) ^ 0 * f x = algebraMap L C y := by
    obtain ⟨y, hy⟩ := (g x).property
    exact ⟨y, ((congrArg (fun t : C ↦ t * f x) (pow_zero (p : C))).trans (one_mul _)).trans hy.symm⟩
  have hf : IsContinuous E f := (isContinuous_def E f).mpr fun a ↦
    ⟨a + 0 + 1, MixedJets.continuous_mixed_of_bound f
      ((pow_one (f (E.test.q - 1))).trans hfX) hb a⟩
  have h := evaluation_unique E 0 1 (le_refl 1) f hf he
  intro x
  rw [← h]
  exact (g x).property

end SpecialFibre

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. Clause c7. At m = 1 on the
ordinary diagonal the evaluation has integral image at every prime. -/
theorem evaluation_integral_one (E : Envelope p F) :
    Set.range (evaluate E 0 1 (le_refl 1)) ⊆ Set.range (latticeInclusion p n R 0 1) ∧
    Set.range ((toDiagonal p n R 1).comp (evaluate E 0 1 (le_refl 1))) ⊆
      Set.range (diagonalInclusion p R 1) := by
  have hi := je342_special_fibre_image E
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hi x
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hi x
    refine ⟨parameterMap (diagonalCoefficients p n R) (le_refl 1) y, ?_⟩
    rw [← RingHom.comp_apply, ← toDiagonal_lattice, RingHom.comp_apply, hy, RingHom.comp_apply]

section PolynomialWitness

private theorem je342_cut_two_kernel {A : Type} [CommRing A] :
    ∃ e : cut(A, 2) →+* A, (∀ a, e (AdjoinRoot.of _ a) = a) ∧
      e (AdjoinRoot.root _) = 0 ∧ RingHom.ker e ≤ Ideal.span {AdjoinRoot.root _} := by
  let e : cut(A, 2) →+* A := AdjoinRoot.lift (RingHom.id A) 0 (by
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  refine ⟨e, fun a ↦ AdjoinRoot.lift_of _, AdjoinRoot.lift_root _, ?_⟩
  intro x hx
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  have he := RingHom.mem_ker.mp hx
  have hP : P.coeff 0 = 0 := by
    rwa [AdjoinRoot.lift_mk, Polynomial.eval₂_at_zero, RingHom.id_apply] at he
  obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr hP
  rw [hQ, map_mul, AdjoinRoot.mk_X]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

private theorem je342_polynomial_distinct :
    let R := MvPolynomial (Fin 1) ℤ
    let x : R := MvPolynomial.X 0
    ordinary 5 4 R 1 2 PowerSeries.X ≠ 0 ∧
      ordinary 5 4 R 1 2 (PowerSeries.C (factor 5 (0 : Fin 4) x)) ≠
      ordinary 5 4 R 1 2 (PowerSeries.C (factor 5 (2 : Fin 4) x)) := by
  intro R x
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A := ℤ_[5]
  let B := cut(A, 2)
  let C := cut(ℚ_[5], 2)
  let t : B := AdjoinRoot.root (Polynomial.X ^ 2)
  let h : C := AdjoinRoot.root (Polynomial.X ^ 2)
  let a (i : Fin 4) : R →+* B :=
    (MvPolynomial.aeval (fun _ : Fin 1 ↦ if i = 0 then t else 0)).toRingHom
  let b : R →+* A := (MvPolynomial.aeval (fun _ : Fin 1 ↦ (0 : A))).toRingHom
  have : IsAdicComplete (pIdeal(5, A)) A := inferInstance
  have : IsAdicComplete (pIdeal(5, B)) B := by
    have := (Polynomial.monic_X_pow (R := A) 2).finite_quotient
    exact je342_complete_finite 5 A B
  let r := jet335_completedMap 5 a
  let v : pComplete(5, R) →+* A := AdicCompletion.liftOfComplete (J := pIdeal(5, A)) b
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
  have hr (i : Fin 4) (y : R) : r (factor 5 i y) = a i y := jet335_completedMap_factor 5 a i y
  have hv (y : R) : v (algebraMap R _ y) = b y := AdicCompletion.liftOfComplete_algebraMap _ _ y
  obtain ⟨e, _, ht, he⟩ := je342_cut_two_kernel (A := A)
  have he' (i : Fin 4) : e.comp (a i) = b := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [show (MvPolynomial.C z : R) = (z : R) from map_intCast MvPolynomial.C z,
        map_intCast, map_intCast]
    · intro j
      simp only [a, b, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X]
      split
      · exact ht
      · exact map_zero e
  have hmul : e.comp r = v.comp (multiply 5 4 R) := by
    apply je342_coefficients_ext
    intro i y
    rw [RingHom.comp_apply, hr, RingHom.comp_apply, multiply_factor, hv]
    exact RingHom.congr_fun (he' i) y
  have hI : diagonalIdeal(5, 4, R).map r ≤ Ideal.span {t} := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    apply he
    rw [RingHom.mem_ker, ← RingHom.comp_apply e r, hmul, RingHom.comp_apply, RingHom.mem_ker.mp hy,
      map_zero]
  have hn : diagonalIdeal(5, 4, R) ^ (1 + 1) ≤ RingHom.ker r := by
    rw [← Ideal.map_eq_bot_iff_le_ker r, Ideal.map_pow]
    apply eq_bot_mono (Ideal.pow_right_mono hI _)
    rw [Ideal.span_singleton_pow, show t ^ (1 + 1) = 0 from je342_cut_root_pow 2,
      Ideal.span_singleton_eq_bot.mpr rfl]
  let j : neighborhood(5, 4, R, 1) →+* B :=
    Ideal.Quotient.lift _ r (fun _ hy ↦ RingHom.mem_ker.mp (hn hy))
  let c : B →+* C := parameterMap PadicInt.Coe.ringHom (le_refl 2)
  have hpC : IsUnit (5 : C) := by
    have hp₀ : IsUnit (5 : ℚ_[5]) := isUnit_iff_ne_zero.mpr
      (Nat.cast_ne_zero.mpr (by decide : 5 ≠ (0 : ℕ)))
    change IsUnit ((5 : ℕ) : C)
    rw [← map_natCast (AdjoinRoot.of ((Polynomial.X : Polynomial ℚ_[5]) ^ 2))]
    exact hp₀.map _
  have hpj : IsUnit ((c.comp j) ((5 : ℕ) : neighborhood(5, 4, R, 1))) := by
    rw [map_natCast]
    exact hpC
  let b' : inverted((5 : ℕ), neighborhood(5, 4, R, 1)) →+* C :=
    IsLocalization.Away.lift ((5 : ℕ) : neighborhood(5, 4, R, 1)) hpj
  let w : jets(5, 4, R, 1, 2) →+* C := AdjoinRoot.lift b' h (by
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_X]
    exact je342_cut_root_pow 2)
  have hwx : w (ordinary 5 4 R 1 2 PowerSeries.X) = h := by
    rw [je342_ordinary_parameter]
    simp only [latticeInclusion, parameterMap, AdjoinRoot.map_root, w, AdjoinRoot.lift_root]
  have hwc (i : Fin 4) :
      w (ordinary 5 4 R 1 2 (PowerSeries.C (factor 5 i x))) = c (a i x) := by
    rw [← Polynomial.coe_C, je342_ordinary_polynomial, Polynomial.map_C, AdjoinRoot.mk_C]
    simp only [latticeInclusion, parameterMap, AdjoinRoot.map_of, w, AdjoinRoot.lift_of]
    calc
      _ = c (j (Ideal.Quotient.mk _ (factor 5 i x))) :=
        IsLocalization.Away.lift_eq (S := inverted((5 : ℕ), neighborhood(5, 4, R, 1)))
          ((5 : ℕ) : neighborhood(5, 4, R, 1)) hpj _
      _ = c (a i x) := congrArg c (hr i x)
  have hne : h ≠ 0 := by
    intro hz
    have hx : AdjoinRoot.mk ((Polynomial.X : Polynomial ℚ_[5]) ^ 2) Polynomial.X = h := AdjoinRoot.mk_X
    have hz' := AdjoinRoot.mk_eq_zero.mp (hx.trans hz)
    have hc := Polynomial.X_pow_dvd_iff.mp hz' 1 (by decide)
    rw [Polynomial.coeff_X_one] at hc
    exact one_ne_zero hc
  constructor
  · intro heq
    exact hne (hwx.symm.trans ((congrArg w heq).trans (map_zero w)))
  · intro heq
    have h' := (hwc 0).symm.trans ((congrArg w heq).trans (hwc 2))
    have haX (i : Fin 4) : a i x = if i = 0 then t else 0 := MvPolynomial.aeval_X _ _
    rw [haX, haX, ite_eq_left rfl, ite_eq_right (by decide : (2 : Fin 4) ≠ 0), map_zero] at h'
    have hct : c t = h := AdjoinRoot.map_root _ _ _ _
    exact hne (hct.symm.trans h')

end PolynomialWitness

/-- On the affine line at p = 5, a four-frame evaluation sees both the
parameter and a first-order difference of tensor coordinates. A three-slot
assignment can repeat one of the four positions and omit two others. -/
theorem polynomial_witness :
    let R := MvPolynomial (Fin 1) ℤ
    let F : Fin 4 → ZFrame 1 R := fun _ ↦ ZFrame.polynomial 1
    let u : Fin 3 → Fin 4 := fun j ↦ if j = 2 then 2 else 0
    let x : R := MvPolynomial.X 0
    letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ∃ (D : Envelope 5 F) (E : Envelope 5 (fun i ↦ F (u i))),
      let g := evaluate D 1 2 (by decide)
      IsContinuous D g ∧
      g (D.incl PowerSeries.X) ≠ 0 ∧
      g (D.incl (PowerSeries.C (factor 5 (0 : Fin 4) x))) ≠
        g (D.incl (PowerSeries.C (factor 5 (2 : Fin 4) x))) ∧
      (reindexJet u 1 2).comp (evaluate E 1 2 (by decide)) =
        g.comp (reindexEnvelope u E D) ∧
      Set.range ((toDiagonal 5 4 R 2).comp (evaluate D 0 2 (by decide))) ⊆
        Set.range (diagonalInclusion 5 R 2) := by
  intro R F u x
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨D⟩ := envelope_exists 5 F
  obtain ⟨E⟩ := envelope_exists 5 (fun i ↦ F (u i))
  obtain ⟨hX, hx⟩ := je342_polynomial_distinct
  have hg := evaluation_ambient D 1 2 (by decide)
  refine ⟨D, E, evaluation_continuous D 1 2 (by decide), ?_, ?_,
    evaluation_reindex u E D 1 2 (by decide), (evaluation_integral D (by decide) (by decide)).2⟩
  · exact fun he ↦ hX ((RingHom.congr_fun hg _).symm.trans he)
  · exact fun he ↦ hx ((RingHom.congr_fun hg _).symm.trans (he.trans (RingHom.congr_fun hg _)))

end Evaluation

end Masullo.ADII.Scholze.MixedFrameJets
