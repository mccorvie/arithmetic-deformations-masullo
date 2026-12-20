module

public import Masullo.PartI.Chapter2.Globalisation.ThreeValues
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.SerreComputation
import Masullo.PartI.Chapter2.Globalisation.Topologies_Line_Imports

/-! # The weight summand on the projective line (Complete I.2.3.3.2, pp. 66–67)

Work with the two standard opens and their overlap. The additive bar calculation uses
formal derivatives to extract the coefficient of the squarefree word from boundaries.
Its transition on the overlap leaves Laurent powers strictly between −2m and 0.
The connecting map of the two-open sequence realizes the injection. -/

noncomputable section
namespace Masullo.Complete.Globalisation.LineDescent
open Masullo.ADII.Hab.AdditiveBar

section Word
open MvPolynomial Finset
variable {R : Type} [CommRing R] {n : ℕ}
local notation "P[" m "]" => MvPolynomial (Fin (m)) R

/-- Exponents of z₁⋯zₙ. -/
private def wt (m : ℕ) : Fin m →₀ ℕ := Finsupp.indicator univ (fun _ _ => 1)

private theorem wt_derivative (p : P[n]) (i : Fin n)
    (hd : pderiv i p = 0 ∨ ∃ j, j ≠ i ∧ pderiv i p = pderiv j p)
    (h2 : (2 : R) = 0) : p.coeff (wt n) = 0 := by
  let d : Fin n →₀ ℕ := Finsupp.indicator (univ.erase i) (fun _ _ => 1)
  have hi : d i = 0 := Finsupp.indicator_of_notMem (notMem_erase _ _) _
  have hj (j : Fin n) (hne : j ≠ i) : d j = 1 :=
    Finsupp.indicator_of_mem (mem_erase.mpr ⟨hne, mem_univ _⟩) _
  have he : d + Finsupp.single i 1 = wt n := by
    ext j
    rw [Finsupp.add_apply, Finsupp.single_apply, wt, Finsupp.indicator_of_mem (mem_univ j)]
    by_cases h : j = i
    · subst j
      rw [hi, ite_eq_left rfl, zero_add]
    · rw [hj j h, ite_eq_right (Ne.symm h), add_zero]
  have he' : (pderiv i p).coeff d = p.coeff (wt n) := by
    rw [coeff_pderiv, he, hi, Nat.cast_zero, zero_add, mul_one]
  rw [← he']
  rcases hd with h | ⟨j, hne, h⟩
  · rw [h]; rfl
  · rw [h, coeff_pderiv, hj j hne, Nat.cast_one, one_add_one_eq_two, h2, mul_zero]

private theorem derivative_coface (i : Fin (n + 2)) (p : P[n]) :
    ∃ j : Fin (n + 1), pderiv j (coface i p) = 0 ∨
      ∃ k, k ≠ j ∧ pderiv j (coface i p) = pderiv k (coface i p) := by
  have hc (a : R) : coface i (C a : P[n]) = C a := (coface i).commutes a
  by_cases hlo : i.val = 0
  · refine ⟨0, Or.inl ?_⟩
    induction p using MvPolynomial.induction_on with
    | C a => rw [hc, pderiv_C]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p j hp =>
      have hx : coface i (X j : P[n]) = X j.succ := by
        rw [coface, aeval_X, ite_eq_left (by omega)]
      rw [map_mul, pderiv_mul, hp, hx, pderiv_X_of_ne (Fin.succ_ne_zero j),
        zero_mul, mul_zero, add_zero]
  by_cases hhi : i.val = n + 1
  · refine ⟨Fin.last n, Or.inl ?_⟩
    induction p using MvPolynomial.induction_on with
    | C a => rw [hc, pderiv_C]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p j hp =>
      have hx : coface i (X j : P[n]) = X j.castSucc := by
        rw [coface, aeval_X, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [map_mul, pderiv_mul, hp, hx, pderiv_X_of_ne (Fin.castSucc_ne_last j),
        zero_mul, mul_zero, add_zero]
  let j : Fin (n+1) := ⟨i.val - 1, by omega⟩
  let k : Fin (n+1) := ⟨i.val, by omega⟩
  have hne : k ≠ j := by simp only [j, k, ne_eq, Fin.ext_iff]; omega
  refine ⟨j, Or.inr ⟨k, hne, ?_⟩⟩
  have hx (t : Fin n) :
      pderiv j (coface i (X t : P[n])) = pderiv k (coface i (X t : P[n])) := by
    rw [coface, aeval_X]
    split
    · rw [pderiv_X_of_ne, pderiv_X_of_ne] <;>
        simp only [ne_eq, Fin.ext_iff, Fin.val_succ, j, k] <;> omega
    · split
      · have hj : t.castSucc = j := Fin.ext (by simp only [j, Fin.val_castSucc]; omega)
        have hk : t.succ = k := Fin.ext (by simp only [k, Fin.val_succ]; omega)
        rw [hj, hk, map_add, map_add, pderiv_X_self, pderiv_X_self, pderiv_X_of_ne hne,
          pderiv_X_of_ne hne.symm, zero_add, add_zero]
      · rw [pderiv_X_of_ne, pderiv_X_of_ne] <;>
          simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, j, k] <;> omega
  induction p using MvPolynomial.induction_on with
  | C a => rw [hc, pderiv_C, pderiv_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p t hp => rw [map_mul, pderiv_mul, pderiv_mul, hp, hx]

/-- No boundary has a nonzero coefficient of z₁⋯zₙ in characteristic two. -/
private theorem weight_delta (h2 : (2 : R) = 0) (p : P[n]) :
    (delta R n p).coeff (wt (n+1)) = 0 := by
  rw [delta_apply, coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨j, hj⟩ := derivative_coface i p
  change (lcoeff R (wt (n+1))) ((-1 : ℤ) ^ i.val • coface i p) = 0
  rw [map_zsmul, lcoeff_apply, wt_derivative _ j hj h2, smul_zero]

/-- The word in which each increment occurs once. -/
private def word (R : Type) [CommRing R] (n : ℕ) : MvPolynomial (Fin n) R := ∏ i, X i

private theorem word_norm : word R n ∈ normalized R n := by
  rw [mem_normalized]
  intro i
  rw [word, map_prod]
  exact Finset.prod_eq_zero (mem_univ i) (by rw [zeroAt, aeval_X, ite_eq_left rfl])

private theorem word_coeff : (word R n).coeff (wt n) = 1 := by
  simpa only [word, pow_one, wt, ite_true] using
    (coeff_prod_X_pow (R := R) (wt n) (fun _ => 1) univ)

-- The first-increment calculation of AdditiveBar.Polynomials, without divided factorials.
private theorem coface_shift (i : Fin (n + 2)) (p : P[n]) :
    coface i.succ (rename Fin.succ p) = rename Fin.succ (coface i p) := by
  have h : (coface i.succ).comp (rename Fin.succ) =
      (rename Fin.succ).comp (coface (R := R) i) := by
    ext j : 1
    simp only [AlgHom.comp_apply, rename_X, coface, aeval_X, Fin.val_succ, Nat.succ_le_succ_iff,
      Nat.succ_inj]
    split
    · rw [rename_X]
    · split <;> simp only [map_add, rename_X] <;> rfl
  exact DFunLike.congr_fun h p
private theorem delta_tail (p : P[n]) :
    delta R n p = rename Fin.succ p -
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • coface i.succ p := by
  rw [delta_apply, Fin.sum_univ_succ]
  simp only [coface_zero, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

private def put (n : ℕ) : P[n] →ₗ[R] P[n+1] :=
  (LinearMap.mulRight R (X 0)).comp (rename Fin.succ).toLinearMap

private theorem put_apply (p : P[n]) : put n p = rename Fin.succ p * X 0 := by rfl

private theorem late (i : Fin (n + 1)) (p : P[n]) :
    coface i.succ.succ (put n p) = put (n+1) (coface i.succ p) := by
  have h : coface i.succ.succ (X 0 : P[n+1]) = X 0 := by simp [coface]
  rw [put_apply, put_apply, map_mul, h, coface_shift]

private theorem first (p : P[n]) :
    coface (0 : Fin (n+2)).succ (put n p) =
      put (n+1) (rename Fin.succ p) + rename Fin.succ (put n p) := by
  have h : coface (0 : Fin (n + 2)).succ (X 0 : P[n+1]) = X 0 + X (Fin.succ 0) :=
    coface_inner (0 : Fin (n + 1))
  rw [put_apply, put_apply, map_mul, h, coface_shift, coface_zero, map_mul, rename_X, mul_add]

private theorem delta_put (p : P[n]) :
    delta R (n+1) (put n p) = -put (n+1) (delta R n p) := by
  rw [delta_tail, Fin.sum_univ_succ, first, delta_tail p, map_sub, map_sum]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, late, Finset.sum_neg_distrib, map_zsmul]
  abel

private theorem word_cycle : delta R n (word R n) = 0 := by
  induction n with
  | zero =>
    rw [delta_apply, Fin.sum_univ_two]
    simp [word]
  | succ n ih =>
    have h : word R (n+1) = put n (word R n) := by
      rw [word, Fin.prod_univ_succ, put_apply, word, map_prod, mul_comm]
      simp only [rename_X]
    rw [h, delta_put, ih, map_zero, neg_zero]

private theorem weight_split (h2 : (2 : R) = 0) (a : R) (p : P[n]) :
    a • word R (n+1) ∈ normalized R (n+1) ∧
    delta R (n+1) (a • word R (n+1)) = 0 ∧
    (a • word R (n+1) + delta R n p).coeff (wt (n+1)) = a := by
  refine ⟨Submodule.smul_mem _ _ word_norm, ?_, ?_⟩
  · rw [map_smul, word_cycle, smul_zero]
  · change (lcoeff R (wt (n+1))) (a • word R (n+1) + delta R n p) = a
    rw [map_add, map_smul, lcoeff_apply, lcoeff_apply, weight_delta h2, add_zero,
      word_coeff, smul_eq_mul, mul_one]

end Word

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab
open Stacks.ProjectiveSpace.Cohomology
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

section Laurent

variable {k : Type} [CommRing k]
local notation "B" => LaurentPolynomial k

private def exponent (d : ℤ) (i : negativeLaurentMonomials 1 d) : ℤ := i.val 0

private theorem exponent_spec {d : ℤ} (i : negativeLaurentMonomials 1 d) :
    d < exponent d i ∧ exponent d i < 0 ∧ i.val 1 = d - exponent d i := by
  obtain ⟨hi, hn⟩ := mem_negativeLaurentMonomials.mp i.property
  rw [Fin.sum_univ_two] at hi
  have h0 := hn 0
  have h1 := hn 1
  dsimp only [exponent]
  omega

private theorem exponent_injective (d : ℤ) : Function.Injective (exponent d) := by
  intro i j hij
  apply Subtype.ext
  funext k
  fin_cases k
  · exact hij
  · exact (exponent_spec i).2.2.trans ((congrArg (d - ·) hij).trans (exponent_spec j).2.2.symm)

private def laurent (d : ℤ) : negativeTwistPart k 1 d →ₗ[k] B :=
  (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap.comp
    ((Finsupp.lmapDomain k k (exponent d)).comp
      (negativeTwistPartEquivFinsupp k 1 d).toLinearMap)

/-- Detect a negative twist by the coefficients in the interval (d,0). -/
private theorem laurent_separated {d : ℤ} (x : negativeTwistPart k 1 d)
    (h : ∀ i : ℤ, d < i → i < 0 → (laurent d x).coeff i = 0) : x = 0 := by
  let e := negativeTwistPartEquivFinsupp k 1 d
  apply e.injective
  rw [map_zero]
  ext i
  obtain ⟨hl, hu, _⟩ := exponent_spec i
  rw [← Finsupp.mapDomain_apply_of_injective (exponent_injective d) (e x) i]
  exact h _ hl hu

open LaurentPolynomial in
private theorem missing_coeff (j d i : ℤ) (h : ∀ r : ℕ, d + r * j ≠ i) (p : Polynomial k) :
    (T d * Polynomial.aeval (T j : B) p).coeff i = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, zero_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, ← C_eq_algebraMap, T_pow, mul_left_comm,
      ← T_add, ← single_eq_C_mul_T]
    exact Finsupp.single_eq_of_ne (h n).symm

open MvPolynomial in
private theorem scale_coeff {R : Type} [CommRing R] {m : ℕ}
    (p : MvPolynomial (Fin m) R) (c : R) (d : Fin m →₀ ℕ) :
    (aeval (fun i => C c * X i) p).coeff d = c ^ (∑ i, d i) * p.coeff d := by
  induction p using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [aeval_C, MvPolynomial.algebraMap_eq, coeff_C]
    split
    · subst d
      simp
    · rw [mul_zero]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, mul_left_comm, coeff_C_mul, coeff_mul_X', coeff_mul_X']
    split
    · rename_i hi
      have he : ∑ j, d j = (∑ j, (d - Finsupp.single i 1 : Fin m →₀ ℕ) j) + 1 := by
        have hd : Finsupp.single i 1 ≤ d :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
        conv_lhs => rw [← tsub_add_cancel_of_le hd]
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hp, he, pow_succ', mul_assoc]
    · rw [mul_zero, mul_zero]

/-- The pullback along x ↦ xʲ with all tangent coordinates scaled by c. -/
private def pull {m : ℕ} (j : ℤ) (c : B) (p : MvPolynomial (Fin m) (Polynomial k)) :
    MvPolynomial (Fin m) B :=
  MvPolynomial.aeval (fun i => MvPolynomial.C c * MvPolynomial.X i)
    (MvPolynomial.map (Polynomial.aeval (LaurentPolynomial.T j : B)).toRingHom p)

open LaurentPolynomial in
private theorem pull_coeff {m : ℕ} (j r : ℤ) (p : MvPolynomial (Fin m) (Polynomial k)) :
    (pull j (T r : B) p).coeff (wt m) =
      T (m * r) * Polynomial.aeval (T j : B) (p.coeff (wt m)) := by
  have e : ∑ i, wt m i = m := by
    simp only [wt, Finsupp.indicator_of_mem (Finset.mem_univ _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [pull, scale_coeff, e, T_pow, MvPolynomial.coeff_map]
  rfl

open LaurentPolynomial in
private theorem chart_coeff {m : ℕ} (p q : MvPolynomial (Fin m) (Polynomial k))
    (i : ℤ) (hi : -(2 * (m : ℤ)) < i) (hi' : i < 0) :
    ((pull 1 (T 0 : B) p - pull (-1) (T (-2)) q).coeff (wt m)).coeff i = 0 := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, pull_coeff, pull_coeff, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, missing_coeff _ _ _ (by intro r; omega),
    missing_coeff _ _ _ (by intro r; omega), sub_zero]

end Laurent

section Classes

variable (k : Type) [CommRing k]
local notation "B" => LaurentPolynomial k
local notation "P[" n "]" => MvPolynomial (Fin (n)) B
local notation "Q[" n "]" => MvPolynomial (Fin (n)) (Polynomial k)

private def cycles (R : Type) [CommRing R] [Algebra k R] (m : ℕ) :
    Submodule k (MvPolynomial (Fin m) R) :=
  ((normalized R m) ⊓ LinearMap.ker (delta R m)).restrictScalars k

private def wordCycle (m : ℕ) : B →ₗ[k] cycles k B m where
  toFun a := ⟨a • word B m, Submodule.smul_mem (normalized B m ⊓ LinearMap.ker (delta B m)) a
      (Submodule.mem_inf.mpr ⟨word_norm, LinearMap.mem_ker.mpr word_cycle⟩)⟩
  map_add' x y := Subtype.ext (add_smul x y _)
  map_smul' c x := Subtype.ext (smul_assoc c x (word B m))

variable {k} {m : ℕ}

open MvPolynomial in
private theorem pull_coface (j : ℤ) (c : B) (p : Q[m]) (i : Fin (m+2)) :
    coface i (pull j c p) = pull j c (coface i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [pull, map_C, aeval_C, MvPolynomial.algebraMap_eq, coface]
  | add p q hp hq =>
    simp only [pull, map_add] at *
    rw [hp, hq]
  | mul_X p t hp =>
    have e : coface i (pull j c (X t)) = pull j c (coface i (X t)) := by
      simp only [pull, coface, map_X, aeval_X, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
      split
      · rw [map_X, aeval_X]
      · split <;> simp only [map_add, map_X, aeval_X, mul_add]
    simp only [pull, map_mul] at *
    rw [hp, e]

open MvPolynomial in
private theorem pull_zeroAt (j : ℤ) (c : B) (p : Q[m]) (i : Fin m) :
    zeroAt i (pull j c p) = pull j c (zeroAt i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [pull, map_C, aeval_C, MvPolynomial.algebraMap_eq, zeroAt]
  | add p q hp hq =>
    simp only [pull, map_add] at *
    rw [hp, hq]
  | mul_X p t hp =>
    have e : zeroAt i (pull j c (X t)) = pull j c (zeroAt i (X t)) := by
      simp only [pull, zeroAt, map_X, aeval_X, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
      split <;> simp only [map_X, aeval_X, map_zero, mul_zero]
    simp only [pull, map_mul] at *
    rw [hp, e]

private def pullCycle (j : ℤ) (c : B) (p : cycles k (Polynomial k) m) : cycles k B m := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨hn, hd⟩ := Submodule.mem_inf.mp
    (show p ∈ normalized (Polynomial k) m ⊓ LinearMap.ker (delta (Polynomial k) m) from hp)
  refine ⟨pull j c p, Submodule.mem_inf.mpr ⟨(mem_normalized _).mpr ?_, LinearMap.mem_ker.mpr ?_⟩⟩
  · intro i
    rw [pull_zeroAt, (mem_normalized p).mp hn i]
    simp only [pull, map_zero]
  · have e : delta B m (pull j c p) = pull j c (delta (Polynomial k) m p) := by
      rw [delta_apply, delta_apply]
      simp_rw [pull_coface]
      simp only [pull, map_sum, map_zsmul]
    rw [e, LinearMap.mem_ker.mp hd]
    simp only [pull, map_zero]

end Classes

section Comparison

variable {k : Type} [CommRing k]
local notation "B" => LaurentPolynomial k
open LaurentPolynomial

/-- Data from the additive tangent nerve on two polynomial charts. On their overlap
we need only that the kernel consists of boundaries. On the charts we need only
that classes admit cycle representatives compatible with the two restrictions. -/
private structure BarCharts (n : ℕ) {L R W : ModuleCat.{0} k} (f : L ⟶ W) (g : R ⟶ W) where
  cls : cycles k B (n+1) →ₗ[k] W
  boundary : ∀ q, cls q = 0 → ∃ r : MvPolynomial (Fin n) B, q.val = delta B n r
  left : ∀ u : L, ∃ p : cycles k (Polynomial k) (n+1), cls (pullCycle 1 (T 0) p) = f u
  right : ∀ v : R, ∃ q : cycles k (Polynomial k) (n+1), cls (pullCycle (-1) (T (-2)) q) = g v

variable {n : ℕ} {L R W L' R' W' : ModuleCat.{0} k} {f : L ⟶ W} {g : R ⟶ W}

private def BarCharts.transport (A : BarCharts n f g) {f' : L' ⟶ W'} {g' : R' ⟶ W'}
    (eL : L ≅ L') (eR : R ≅ R') (eW : W ≅ W')
    (hf : f ≫ eW.hom = eL.hom ≫ f') (hg : g ≫ eW.hom = eR.hom ≫ g') :
    BarCharts n f' g' where
  cls := eW.hom.hom.comp A.cls
  boundary q h := A.boundary q ((ModuleCat.mono_iff_injective eW.hom).mp inferInstance
    (h.trans (map_zero eW.hom.hom).symm))
  left u := by
    obtain ⟨p, hp⟩ := A.left (eL.inv u)
    refine ⟨p, ?_⟩
    rw [LinearMap.comp_apply, hp]
    change (eL.inv ≫ f ≫ eW.hom) u = _
    rw [hf, Iso.inv_hom_id_assoc]
  right v := by
    obtain ⟨q, hq⟩ := A.right (eR.inv v)
    refine ⟨q, ?_⟩
    rw [LinearMap.comp_apply, hq]
    change (eR.inv ≫ g ≫ eW.hom) v = _
    rw [hg, Iso.inv_hom_id_assoc]

private theorem detects (h2 : (2 : k) = 0) (A : BarCharts n f g)
    (x : negativeTwistPart k 1 (-(2 * ((n+1 : ℕ) : ℤ)))) (u : L) (v : R)
    (hy : f u - g v = A.cls (wordCycle k (n+1) (laurent _ x))) : x = 0 := by
  obtain ⟨p, hp⟩ := A.left u
  obtain ⟨q, hq⟩ := A.right v
  let a := laurent _ x
  let z := pullCycle 1 (T 0) p - pullCycle (-1) (T (-2)) q
  obtain ⟨r, hr⟩ := A.boundary (z - wordCycle k (n+1) a) (by
    rw [map_sub, map_sub, hp, hq, hy]; exact sub_self _)
  have eq : z.val = a • word B (n+1) + delta B n r :=
    (sub_eq_iff_eq_add'.mp (show z.val - a • word B (n+1) = delta B n r from hr))
  have h2' : (2 : B) = 0 := by rw [← map_ofNat (algebraMap k B) 2, h2, map_zero]
  apply laurent_separated x
  intro i hi hi'
  change a.coeff i = 0
  rw [← (weight_split h2' a r).2.2, ← eq]
  exact chart_coeff p.val q.val i hi hi'

end Comparison
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "upZ" => ComplexShape.up ℤ
local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
open Pretriangulated CochainComplex.DerivedExtensionScalars
open Masullo.ADII.Scholze.Projectivity.GlobalRational
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra
-- Restriction to the dense affine site (ThreeValues).
private theorem tv336_isIso_limitPre_dense {C E A : Type*} [Category* C] [Category* E]
    [Category* A] (J : GrothendieckTopology E) (u : C ⥤ E)
    [u.IsCoverDense J] [u.IsLocallyFull J] (F : Eᵒᵖ ⥤ A)
    (hF : Presheaf.IsSheaf J F) [HasLimit F] [HasLimit (u.op ⋙ F)] :
    IsIso (limit.pre F u.op) := by
  apply isIso_of_yoneda_map_bijective
  intro X
  let e := (limit.isLimit F).homEquiv (W := X)
  let e' := (limit.isLimit (u.op ⋙ F)).homEquiv (W := X)
  have h := u.whiskerLeft_obj_map_bijective_of_isCoverDense (K := J)
    ((Functor.const _).obj X) F hF
  have hh : (fun f => e' (f ≫ limit.pre F u.op)) =
      (fun f => Functor.whiskerLeft u.op (e f)) := by
    funext f
    apply NatTrans.ext
    funext U
    exact Category.assoc _ _ _ |>.trans (congrArg (f ≫ ·) (limit.pre_π F u.op U))
  have hcomp : Function.Bijective (e' ∘ fun f => f ≫ limit.pre F u.op) := by
    rw [Function.comp_def, hh]
    exact h.comp e.bijective
  exact (Function.Bijective.of_comp_iff' e'.bijective _).1 hcomp

section TwoOpens

variable {Y : SmSch}
local notation "J" => Scheme.AffineEtale.topology Y.obj

private def sheafModel (M : HyperModel J (chartRule Y)) :
    CochainComplex (Sheaf J ModH) ℤ where
  X n := ⟨termPresheaf M.val n, M.isSheaf n⟩
  d i j := ⟨Functor.whiskerLeft M.val (HomologicalComplex.dNatTrans ModH upZ i j)⟩
  shape i j h := Sheaf.hom_ext (NatTrans.ext (funext fun U => (M.val.obj U).shape i j h))
  d_comp_d' i j k _ _ := Sheaf.hom_ext (NatTrans.ext (funext fun U => (M.val.obj U).d_comp_d i j k))

private def fullModel (M : HyperModel J (chartRule Y)) :
    CochainComplex (Sheaf Y.obj.smallEtaleTopology ModH) ℤ :=
  let F := (Scheme.AffineEtale.sheafEquiv Y.obj ModH).functor
  have : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_full F
  (F.mapHomologicalComplex upZ).obj (sheafModel M)

private def affineIso (M : HyperModel J (chartRule Y)) :
    M.val ≅ (Scheme.AffineEtale.Spec Y.obj).op ⋙ sections (fullModel M) :=
  let e := Scheme.AffineEtale.sheafEquiv Y.obj ModH
  let R := (sheafToPresheaf J ModH).mapHomologicalComplex upZ
  let B₀ := HomologicalComplex.complexOfFunctorsToFunctorToComplex
    (T := Y.obj.AffineEtaleᵒᵖ) (V := ModH) (c := upZ)
  have : (e.functor ⋙ e.inverse).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_iso e.unitIso
  let d := B₀.mapIso (R.mapIso ((NatIso.mapHomologicalComplex e.unitIso upZ).app (sheafModel M)))
  d

private theorem dense_sections (K : CochainComplex (Sheaf Y.obj.smallEtaleTopology ModH) ℤ) :
    IsIso (limit.pre (sections K) (Scheme.AffineEtale.Spec Y.obj).op) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
  let : HasLimitsOfShape (Y.obj.AffineEtale)ᵒᵖ ModH :=
    hasLimitsOfShape_of_essentiallySmall.{0} _ _
  let ev := HomologicalComplex.eval ModH upZ n
  let u := (Scheme.AffineEtale.Spec Y.obj).op
  let V := sections K
  let F := V ⋙ ev
  let a := preservesLimitIso ev V
  let b := preservesLimitIso ev (u ⋙ V)
  have he : ev.map (limit.pre V u) ≫ b.hom = a.hom ≫ limit.pre F u := by
    apply limit.hom_ext
    intro U
    change (ev.map (limit.pre V u) ≫ b.hom) ≫ limit.π ((u ⋙ V) ⋙ ev) U =
      (a.hom ≫ limit.pre F u) ≫ limit.π (u ⋙ F) U
    rw [Category.assoc, preservesLimitIso_hom_π, ← ev.map_comp, limit.pre_π,
      Category.assoc, limit.pre_π, preservesLimitIso_hom_π]
  have := tv336_isIso_limitPre_dense Y.obj.smallEtaleTopology (Scheme.AffineEtale.Spec Y.obj)
    F (K.X n).property
  have : IsIso (ev.map (limit.pre V u) ≫ b.hom) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_right (ev.map (limit.pre V u)) b.hom

private def onOpens (M : HyperModel J (chartRule Y)) :=
  (openEtale Y.obj).op ⋙ sections (fullModel M)

private def topIso (M : HyperModel J (chartRule Y)) :
    (onOpens M).obj (op ⊤) ≅ limit M.val := by
  let V := sections (fullModel M)
  have := dense_sections (Y := Y) (fullModel M)
  exact (limitOfDiagramInitial (isTerminal_opensToEtale_top Y.obj).op V).conePointUniqueUpToIso
    (limit.isLimit V) ≪≫ asIso (limit.pre V (Scheme.AffineEtale.Spec Y.obj).op) ≪≫
      lim.mapIso (affineIso M).symm

private theorem exact_opens (M : HyperModel J (chartRule Y)) :
    ExactOnPairs (onOpens M) := by
  apply exactOnPairs_injective (fullModel M)
  intro i
  exact (Scheme.AffineEtale.sheafEquiv Y.obj ModH).functor.injective_obj_of_injective
    (M.injective i)

end TwoOpens


local notation "PZ" => (AlgebraicGeometry.Proj (polyGrading ℤ 1))

private def chart (i : Fin 2) : (PZ).Opens :=
  Proj.basicOpen (polyGrading ℤ 1) (MvPolynomial.X i)

private theorem cover : chart 0 ⊔ chart 1 = ⊤ := by
  refine le_antisymm le_top ?_
  have h : (⨆ i : Fin 2, chart i) = ⊤ := iSup_basicOpen_X_eq_top ℤ 1
  rw [← h]
  exact iSup_le fun i => by fin_cases i <;> [exact le_sup_left; exact le_sup_right]

private def basic (i : Fin 2) : (PZ).affineOpens :=
  ⟨chart i, Proj.isAffineOpen_basicOpen _ _ (X_mem_one ℤ 1 i) (by decide)⟩

private def overlap : (PZ).affineOpens :=
  ⟨chart 0 ⊓ chart 1, by
    rw [chart, chart, ← Proj.basicOpen_mul]
    exact Proj.isAffineOpen_basicOpen _ _
      (SetLike.mul_mem_graded (X_mem_one ℤ 1 0) (X_mem_one ℤ 1 1)) (by decide)⟩

private def leftMap : overlap ⟶ basic 0 := homOfLE (show chart 0 ⊓ chart 1 ≤ chart 0 from inf_le_left)
private def rightMap : overlap ⟶ basic 1 := homOfLE (show chart 0 ⊓ chart 1 ≤ chart 1 from inf_le_right)

local notation "raw" => (totalComplexFunctor habiroData ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH)

section Restrictions

variable {k : Type} [CommRing k] {Y : SmSch}

private def chartIso (T : ThreeValues Y) (F : Cx ⥤ ModuleCat.{0} k)
    (hu : ∀ U, IsIso (F.map (T.et.unit.app U)))
    (hc : ∀ A, IsIso (F.map (habiroCohomologyComplexUnit.app A))) :
    (affineCharts Y.obj).op ⋙ Descent.chartRings Y ⋙ raw ⋙ F ≅
      affineInclusion Y.obj ⋙ onOpens T.et ⋙ F := by
  let v := Functor.whiskerRight habiroCohomologyComplexUnit F
  have : IsIso v := (NatTrans.isIso_iff_isIso_app v).mpr hc
  let u := Functor.whiskerRight T.et.unit F
  have : IsIso u := (NatTrans.isIso_iff_isIso_app u).mpr hu
  let eu := asIso u
  let e := Functor.isoWhiskerLeft (Descent.chartRings Y) (asIso v) ≪≫ eu ≪≫
    Functor.isoWhiskerRight (affineIso T.et) F
  exact Functor.isoWhiskerLeft (affineCharts Y.obj).op e ≪≫
    Functor.isoWhiskerRight (affineOpenIso Y.obj) (sections (fullModel T.et) ⋙ F)

private theorem image_desc {X Y Z : Cx} (F : Cx ⥤ ModuleCat.{0} k) [F.Additive]
    (f : X ⟶ Z) (g : Y ⟶ Z) (y : F.obj (X ⊞ Y)) :
    F.map (biprod.desc f (-g)) y =
      F.map f (F.map biprod.fst y) - F.map g (F.map biprod.snd y) := by
  rw [biprod.desc_eq, Preadditive.comp_neg, ← sub_eq_add_neg, F.map_sub,
    F.map_comp, F.map_comp]
  rfl

end Restrictions

section BarComparison
open AlgebraicTopology HomologicalComplex
open Masullo.ADII.Hab.PowerDescent.Coface (cls ι_cls cls_succ_iff exists_normalized)

variable {k : Type} [CommRing k]
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat k)
local notation "BC[" R "]" => (Functor.obj Alt (Bar.diagram k R))

private theorem barCycle_closed {R : Type} [CommRing R] [Algebra k R] {m : ℕ}
    (z : cycles k R m) : (BC[R]).d m (m+1) z.val = 0 := by
  have h : delta R m z.val = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp
    (show z.val ∈ normalized R m ⊓ LinearMap.ker (delta R m) from z.property)).2
  exact (Bar.bar_d k R m z.val).trans h

private def barClass {R : Type} [CommRing R] [Algebra k R] (m : ℕ) :
    cycles k R m →ₗ[k] (BC[R]).homology m :=
  (((BC[R]).liftCycles (ModuleCat.ofHom (cycles k R m).subtype) (m+1) (by simp)
    (ModuleCat.hom_ext (LinearMap.ext fun z => barCycle_closed z))) ≫ (BC[R]).homologyπ m).hom

private theorem barClass_apply {R : Type} [CommRing R] [Algebra k R] {m : ℕ}
    (z : cycles k R m) : barClass m z = cls (BC[R]) m z.val (barCycle_closed z) := by
  apply (ModuleCat.mono_iff_injective ((BC[R]).homologyι m)).mp inferInstance
  erw [ι_cls, barClass]
  let C := BC[R]
  let i : ModuleCat.of k (cycles k R m) ⟶ C.X m := ModuleCat.ofHom (cycles k R m).subtype
  have hi : i ≫ C.d m (m+1) = 0 := ModuleCat.hom_ext (LinearMap.ext fun w => barCycle_closed w)
  let l := C.liftCycles i (m+1) (by simp) hi
  change C.homologyι m (C.homologyπ m (l z)) = C.pOpcycles m z.val
  exact (ConcreteCategory.congr_hom (homology_π_ι (K := C) m) (l z)).trans
    (congrArg (C.pOpcycles m) (ConcreteCategory.congr_hom (C.liftCycles_i i (m+1) (by simp) hi) z))

private theorem barClass_surjective {R : Type} [CommRing R] [Algebra k R] (m : ℕ) :
    Function.Surjective (barClass (k := k) (R := R) m) := by
  intro x
  obtain ⟨z, hz, hn, hc⟩ := exists_normalized (Bar.diagram k R) m x
  have hd : delta R m z = 0 := (Bar.bar_d k R m z).symm.trans hz
  let q : cycles k R m := ⟨z, Submodule.mem_inf.mpr
    ⟨Bar.bar_norm k R m z hn, LinearMap.mem_ker.mpr hd⟩⟩
  exact ⟨q, (barClass_apply q).trans hc⟩

private theorem barClass_boundary {R : Type} [CommRing R] [Algebra k R] {m : ℕ}
    (z : cycles k R (m+1)) (hz : barClass (m+1) z = 0) :
    ∃ p : MvPolynomial (Fin m) R, z.val = delta R m p := by
  obtain ⟨p, hp⟩ := (cls_succ_iff (BC[R]) (z := (show (BC[R]).X (m+1) from z.val))
    (barCycle_closed z)).mp ((barClass_apply z).symm.trans hz)
  exact ⟨p, hp.symm.trans (Bar.bar_d k R m p)⟩

private def chartPull (j : ℤ) (c : LaurentPolynomial k) : BC[Polynomial k] ⟶ BC[LaurentPolynomial k] :=
  (Alt).map (Bar.pullNat (Polynomial.aeval (LaurentPolynomial.T j : LaurentPolynomial k)) c)

private theorem chartPull_apply (j : ℤ) (c : LaurentPolynomial k) {m : ℕ}
    (p : MvPolynomial (Fin m) (Polynomial k)) : (chartPull j c).f m p = pull j c p := by
  rfl

private theorem barClass_pull (j : ℤ) (c : LaurentPolynomial k) {m : ℕ}
    (p : cycles k (Polynomial k) m) :
    homologyMap (chartPull j c) m (barClass m p) = barClass m (pullCycle j c p) := by
  apply (ModuleCat.mono_iff_injective ((BC[LaurentPolynomial k]).homologyι m)).mp inferInstance
  erw [← ModuleCat.comp_apply, homologyι_naturality, ModuleCat.comp_apply,
    barClass_apply, barClass_apply, ι_cls, ι_cls, ← ModuleCat.comp_apply, p_opcyclesMap,
    ModuleCat.comp_apply]

/-- A comparison of the full alternating complexes. The overlap needs a
retraction of the bar inclusion and the two restrictions agree up to homotopy. -/
private structure BarComplexComparison {P W : CochainComplex (ModuleCat.{0} k) ℕ}
    (f g : P ⟶ W) where
  poly : BC[Polynomial k] ≅ P
  incl : BC[LaurentPolynomial k] ⟶ W
  retr : W ⟶ BC[LaurentPolynomial k]
  split : incl ≫ retr = 𝟙 _
  left : Nonempty (Homotopy (poly.hom ≫ f) (chartPull 1 (LaurentPolynomial.T 0) ≫ incl))
  right : Nonempty (Homotopy (poly.hom ≫ g) (chartPull (-1) (LaurentPolynomial.T (-2)) ≫ incl))

private theorem barCharts_of_complex {P W : CochainComplex (ModuleCat.{0} k) ℕ}
    {f g : P ⟶ W} (C : BarComplexComparison f g) (n : ℕ) :
    Nonempty (BarCharts n (homologyMap f (n+1)) (homologyMap g (n+1))) := by
  let m := n+1
  let F := homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) m
  have hi : Function.Injective (F.map C.incl) := by
    apply Function.HasLeftInverse.injective
    refine ⟨F.map C.retr, fun x => ?_⟩
    exact ConcreteCategory.congr_hom ((F.map_comp _ _).symm.trans
      ((congrArg F.map C.split).trans (F.map_id _))) x
  let e := F.mapIso C.poly
  let a : cycles k (LaurentPolynomial k) m →ₗ[k] W.homology m :=
    (F.map C.incl).hom.comp (barClass m)
  have rep (u : P.homology m) : ∃ p : cycles k (Polynomial k) m, e.hom (barClass m p) = u := by
    obtain ⟨p, hp⟩ := barClass_surjective m (e.inv u)
    refine ⟨p, ?_⟩
    rw [hp]
    exact ConcreteCategory.congr_hom e.inv_hom_id u
  have compatible (j : ℤ) (c : LaurentPolynomial k) (h : P ⟶ W)
      (hH : Nonempty (Homotopy (C.poly.hom ≫ h) (chartPull j c ≫ C.incl)))
      (u : P.homology m) : ∃ p : cycles k (Polynomial k) m,
        a (pullCycle j c p) = F.map h u := by
    obtain ⟨p, hp⟩ := rep u
    refine ⟨p, ?_⟩
    have eq := hH.some.homologyMap_eq m
    change F.map (C.poly.hom ≫ h) = F.map (chartPull j c ≫ C.incl) at eq
    rw [F.map_comp, F.map_comp] at eq
    calc
      _ = F.map C.incl (F.map (chartPull j c) (barClass m p)) :=
        congrArg (F.map C.incl) (barClass_pull j c p).symm
      _ = F.map h (e.hom (barClass m p)) := ConcreteCategory.congr_hom eq.symm _
      _ = _ := congrArg (F.map h) hp
  exact ⟨⟨a, fun q hq => barClass_boundary q (hi (hq.trans (map_zero _).symm)),
    compatible _ _ f C.left, compatible _ _ g C.right⟩⟩

end BarComparison

section StandardCoordinates

local notation "SmoothZ" => smoothRings.FullSubcategory

private def polynomialChart : SmoothZ :=
  ⟨CommRingCat.of (Polynomial ℤ),
    show Algebra.Smooth ℤ (Polynomial ℤ) from ⟨inferInstance, inferInstance⟩⟩

private def torusChart : SmoothZ := ⟨CommRingCat.of (LaurentPolynomial ℤ), by
  have : Algebra.Smooth (Polynomial ℤ) (LaurentPolynomial ℤ) :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial ℤ)
  have : Algebra.Smooth ℤ (Polynomial ℤ) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp ℤ (Polynomial ℤ) (LaurentPolynomial ℤ)⟩

private def substitution (j : ℤ) : polynomialChart ⟶ torusChart :=
  ObjectProperty.homMk (CommRingCat.ofHom
    (Polynomial.aeval (LaurentPolynomial.T j : LaurentPolynomial ℤ)).toRingHom)

private theorem chartTransport (hY : Descent.smoothSchemes PZ)
    {k : Type} [CommRing k] (F : SmoothZ ⥤ ModuleCat.{0} k) (n : ℕ)
    (M : BarCharts n (F.map (substitution 1)) (F.map (substitution (-1)))) :
    let A := (affineCharts PZ).op ⋙ Descent.chartRings (⟨PZ, hY⟩ : SmSch)
    Nonempty (BarCharts n ((A ⋙ F).map leftMap.op) ((A ⋙ F).map rightMap.op)) := by
  intro A
  obtain ⟨l, r, b, hl, hr⟩ := coordinates (chart 0 ⊓ chart 1) rfl inf_le_left inf_le_right
  let eL : polynomialChart ≅ A.obj (op (basic 0)) := ObjectProperty.isoMk _ l.toCommRingCatIso
  let eR : polynomialChart ≅ A.obj (op (basic 1)) := ObjectProperty.isoMk _ r.toCommRingCatIso
  let eW : torusChart ≅ A.obj (op overlap) := ObjectProperty.isoMk _ b.toCommRingCatIso
  have eqL : substitution 1 ≫ eW.hom = eL.hom ≫ A.map leftMap.op := by
    apply ObjectProperty.hom_ext
    apply CommRingCat.hom_ext
    exact hl.symm
  have eqR : substitution (-1) ≫ eW.hom = eR.hom ≫ A.map rightMap.op := by
    apply ObjectProperty.hom_ext
    apply CommRingCat.hom_ext
    exact hr.symm
  refine ⟨M.transport (F.mapIso eL) (F.mapIso eR) (F.mapIso eW) ?_ ?_⟩
  · change F.map _ ≫ F.map eW.hom = F.map eL.hom ≫ F.map (A.map leftMap.op)
    rw [← F.map_comp, eqL, F.map_comp]
  · change F.map _ ≫ F.map eW.hom = F.map eR.hom ≫ F.map (A.map rightMap.op)
    rw [← F.map_comp, eqR, F.map_comp]

end StandardCoordinates

section MayerVietoris
local instance lineLimits : HasLimitsOfShape ((PZ).AffineEtale)ᵒᵖ Cx :=
  haveI : HasLimitsOfSize.{0, 0} Cx := ⟨fun _ _ => inferInstance⟩
  hasLimitsOfShape_of_essentiallySmall.{0} _ _

variable {k : Type} [CommRing k] (ρ : Habiro →+* k)

local notation "DF" => (DerivedCategory (ModuleCat k) : Type 1)
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat k : Type 1)
local notation "ι" => algebraMap (Polynomial ℤ) Habiro

private def mvTriangle (hY : Descent.smoothSchemes PZ)
    (T : ThreeValues (⟨PZ, hY⟩ : SmSch)) : Triangle DF :=
  (derivedExtensionScalarsGeneral.{0, 0, 0} ρ).functor.mapTriangle.obj (DerivedCategory.triangleOfSES (exact_opens T.et (chart 0) (chart 1)))

private theorem mv_distinguished (hY : Descent.smoothSchemes PZ)
    (T : ThreeValues (⟨PZ, hY⟩ : SmSch)) :
    mvTriangle ρ hY T ∈ distTriang DF :=
  (derivedExtensionScalarsGeneral.{0, 0, 0} ρ).functor.map_distinguished _ (DerivedCategory.triangleOfSES_distinguished
    (exact_opens T.et (chart 0) (chart 1)))

private def mv_iso (hY : Descent.smoothSchemes PZ)
    (T : ThreeValues (⟨PZ, hY⟩ : SmSch)) :
    (mvTriangle ρ hY T).obj₁ ≅ derivedBaseChange ρ T.et.sections :=
  (derivedExtensionScalarsGeneral.{0, 0, 0} ρ).functor.mapIso (DerivedCategory.Q.mapIso
    ((onOpens T.et).mapIso (eqToIso (congrArg op cover)) ≪≫ topIso T.et))

open PowerDescent.NormalCone
local notation "U₃" => completeBase 3 3
local notation "L₃" => (U₃ ⧸ Ideal.span {algebraMap (Polynomial ℤ) U₃ (cycl 3)})

private theorem normalComparison (A : smoothRings.FullSubcategory) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (normalPoint 3 3)).comparison.app ((raw).obj A)) := by
  obtain ⟨g, hg, he⟩ := normalPoint_flat_factor 3 3 (by decide) ⟨1, pow_one _⟩
  rw [← he]
  apply isIso_baseChange_comparison_comp_flat _ g hg
  have ht := isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨3, by decide, rfl⟩)
  exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl ht _
    (habiro_nerve_regular A (by decide : 1 < 3) (isCyclOrQInt_cycl 3))

/-- First specialize the nerve term by term over the integral normal bundle
ring. Derived extension from this ring gives the required fibre. -/
private def normalFibreIso (g : L₃ →+* k) (he : g.comp (normalPoint 3 3) = ρ) :
    normalNerve 3 3 ⋙ DerivedCategory.Q ⋙ (derivedExtensionScalarsGeneral.{0, 0, 0} g).functor ≅
      raw ⋙ DerivedCategory.Q ⋙ (derivedExtensionScalarsGeneral.{0, 0, 0} ρ).functor := by
  let c := Functor.whiskerLeft raw (derivedExtensionScalarsGeneral.{0, 0, 0} (normalPoint 3 3)).comparison
  have : IsIso c := (NatTrans.isIso_iff_isIso_app c).mpr normalComparison
  let d := StacksDraft.DerivedExtensionScalarsComp.derivedExtensionScalarsCompIso
    (normalPoint 3 3) g ≪≫ eqToIso (congrArg (fun u => (derivedExtensionScalarsGeneral.{0, 0, 0} u).functor) he)
  exact Functor.isoWhiskerRight (asIso c).symm (derivedExtensionScalarsGeneral.{0, 0, 0} g).functor ≪≫
    Functor.isoWhiskerLeft (raw ⋙ DerivedCategory.Q) d

open LaurentPolynomial

private def polynomialLabels : generatingSets polynomialChart.obj :=
  ⟨({Polynomial.X} : Finset (Polynomial ℤ)), by
    change Algebra.adjoin ℤ (↑({Polynomial.X} : Finset (Polynomial ℤ)) : Set (Polynomial ℤ)) = ⊤
    rw [Finset.coe_singleton]
    exact Polynomial.adjoin_X⟩

private theorem generates_laurent :
    Algebra.adjoin ℤ ({T 1, T (-1)} : Set (LaurentPolynomial ℤ)) = ⊤ := by
  let R := Algebra.adjoin ℤ ({T 1, T (-1)} : Set (LaurentPolynomial ℤ))
  have h₁ : T 1 ∈ R := Algebra.subset_adjoin (Set.mem_insert _ _)
  have h₂ : T (-1) ∈ R := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  apply top_unique
  intro p hp
  clear hp
  induction p using LaurentPolynomial.induction_on' with
  | add _ _ ha hb => exact R.add_mem ha hb
  | C_mul_T z a =>
    apply R.mul_mem
    · have h : C a = (a : LaurentPolynomial ℤ) := by
        simpa only [Int.cast_id] using (map_intCast (C : ℤ →+* LaurentPolynomial ℤ) a)
      rw [h]
      exact R.intCast_mem _
    · cases z with
      | ofNat i =>
        simpa only [T_pow, mul_one, Int.ofNat_eq_natCast] using R.pow_mem h₁ i
      | negSucc i =>
        have h : Int.negSucc i = ((i+1 : ℕ) : ℤ) * (-1) := by omega
        rw [h, ← T_pow]
        exact R.pow_mem h₂ _

private def torusLabels : generatingSets torusChart.obj :=
  ⟨({T 1, T (-1)} : Finset (LaurentPolynomial ℤ)), by
    change Algebra.adjoin ℤ (↑({T 1, T (-1)} : Finset (LaurentPolynomial ℤ)) : Set (LaurentPolynomial ℤ)) = ⊤
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact generates_laurent⟩

private theorem labels_substitution {j : ℤ} (h : j = 1 ∨ j = -1) :
    ∀ x ∈ polynomialLabels.val, (substitution j).hom.hom x ∈ torusLabels.val := by
  intro x hx
  change x ∈ ({Polynomial.X} : Finset (Polynomial ℤ)) at hx
  obtain rfl := Finset.mem_singleton.mp hx
  change Polynomial.aeval (T j : LaurentPolynomial ℤ) Polynomial.X ∈
    ({T 1, T (-1)} : Finset (LaurentPolynomial ℤ))
  rw [Polynomial.aeval_X, Finset.mem_insert, Finset.mem_singleton]
  exact h.imp (congrArg T) (congrArg T)

private def fibreFunctor (g : L₃ →+* k) (n : ℕ) :
    CochainComplex (ModuleCat.{0} L₃) ℤ ⥤ ModuleCat.{0} k :=
  DerivedCategory.Q ⋙ (derivedExtensionScalarsGeneral.{0, 0, 0} g).functor ⋙ H ((n+1 : ℕ) : ℤ)

local notation "ψ[" j "," h "]" => (AffineDescent.finiteMap 3 3 (substitution j)
  polynomialLabels torusLabels (labels_substitution h))

private def ordinaryFibre (g : L₃ →+* k) (n : ℕ) :
    CochainComplex (ModuleCat.{0} L₃) ℤ ⥤ ModuleCat.{0} k :=
  (ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℤ) ((n+1 : ℕ) : ℤ)

section OrdinaryCoordinates
open CategoryTheory AlgebraicTopology HomologicalComplex
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat k)
local notation "BC[" R "]" => (Functor.obj Alt (Bar.diagram k R))
local notation "NC" => (Functor.obj Alt (Bar.normalDiagram (k := k) (LaurentPolynomial k)))
local notation "E" => ComplexShape.embeddingUpNat

/-- Termwise ordinary extension before placing the complex in integral degrees. -/
private def finiteFibre (g : L₃ →+* k) (A : smoothRings.FullSubcategory)
    (V : generatingSets A.obj) : CochainComplex (ModuleCat.{0} k) ℕ :=
  ((ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (Normal.model 3 3 none A V)

private def finiteFibreMap (g : L₃ →+* k) {j : ℤ} (h : j = 1 ∨ j = -1) :
    finiteFibre g polynomialChart polynomialLabels ⟶ finiteFibre g torusChart torusLabels :=
  ((ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.up ℕ)).map
    (Normal.changeLabels 3 3 (substitution j) polynomialLabels torusLabels none (labels_substitution h))

/-- The normal model of the two explicit presentations. The extra normal
coordinate at vertex i of the Laurent chart is the linear function
`dy_i + T⁻² dx_i` after specializing to characteristic two. -/
private structure LineCoordinates (g : L₃ →+* k) where
  poly : finiteFibre g polynomialChart polynomialLabels ≅ BC[Polynomial k]
  torus : finiteFibre g torusChart torusLabels ≅ NC
  left : finiteFibreMap g (Or.inl rfl) ≫ torus.hom =
    poly.hom ≫ (Alt).map (Bar.along (Polynomial.aeval (LaurentPolynomial.T 1 : LaurentPolynomial k))
      (LaurentPolynomial.T 0) false)
  right : finiteFibreMap g (Or.inr rfl) ≫ torus.hom =
    poly.hom ≫ (Alt).map (Bar.along (Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial k))
      (LaurentPolynomial.T (-2)) true)

open PowerDescent.NormalCone.LineCone
open Masullo.ADII.Affine (labelMap)
open scoped TensorProduct

private theorem poly_label_mem : (Polynomial.X : polynomialChart.obj) ∈ polynomialLabels.val :=
  Finset.mem_singleton_self _

private theorem torus_pos_mem : (LaurentPolynomial.T 1 : torusChart.obj) ∈ torusLabels.val :=
  Finset.mem_insert_self _ _

private theorem torus_neg_mem : (LaurentPolynomial.T (-1) : torusChart.obj) ∈ torusLabels.val :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private def concretePolynomial : PolynomialPresentation 3 3 polynomialChart polynomialLabels where
  idx := polynomialLabels.val.equivFin ⟨Polynomial.X, poly_label_mem⟩
  unique i := by
    apply polynomialLabels.val.equivFin.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    exact Finset.mem_singleton.mp (polynomialLabels.val.equivFin.symm i).property
  base := tensorMonoidEquiv ℤ (ResidueRing 3 3) ℕ
  label_eq := by
    rw [Masullo.ADII.Hab.TangentNerve.label, Equiv.symm_apply_apply]
    exact tensorMonoidEquiv_single ℤ (ResidueRing 3 3) ℕ 1

private theorem torus_labels_distinct : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ≠ LaurentPolynomial.T (-1) := by
  intro h
  have e := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 1) h
  change Finsupp.single (1 : ℤ) (1 : ℤ) 1 = Finsupp.single (-1 : ℤ) (1 : ℤ) 1 at e
  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (1 : ℤ) ≠ -1 by decide)] at e
  exact one_ne_zero e

private def concreteLaurent : LaurentPresentation 3 3 torusChart torusLabels where
  pos := torusLabels.val.equivFin ⟨LaurentPolynomial.T 1, torus_pos_mem⟩
  neg := torusLabels.val.equivFin ⟨LaurentPolynomial.T (-1), torus_neg_mem⟩
  distinct h := by
    apply torus_labels_distinct
    have he := congrArg (fun i => (torusLabels.val.equivFin.symm i).val) h
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at he
    exact he
  cover i := by
    have hi : (torusLabels.val.equivFin.symm i).val = LaurentPolynomial.T 1 ∨
        (torusLabels.val.equivFin.symm i).val = LaurentPolynomial.T (-1) := by
      have h := (torusLabels.val.equivFin.symm i).property
      change (torusLabels.val.equivFin.symm i).val ∈
        ({LaurentPolynomial.T 1, LaurentPolynomial.T (-1)} : Finset (LaurentPolynomial ℤ)) at h
      exact (Finset.mem_insert (α := LaurentPolynomial ℤ)).mp h |>.imp id Finset.mem_singleton.mp
    rcases hi with h | h
    · left
      apply torusLabels.val.equivFin.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Subtype.ext h
    · right
      apply torusLabels.val.equivFin.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Subtype.ext h
  base := tensorMonoidEquiv ℤ (ResidueRing 3 3) ℤ
  label_pos := by
    rw [Masullo.ADII.Hab.TangentNerve.label, Equiv.symm_apply_apply]
    exact tensorMonoidEquiv_single ℤ (ResidueRing 3 3) ℤ 1
  label_neg := by
    rw [Masullo.ADII.Hab.TangentNerve.label, Equiv.symm_apply_apply]
    exact tensorMonoidEquiv_single ℤ (ResidueRing 3 3) ℤ (-1)
  inverse := by
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (LaurentPolynomial.T_add 1 (-1)).symm.trans LaurentPolynomial.T_zero

private theorem concrete_pos : labelMap (substitution 1) polynomialLabels torusLabels
    (labels_substitution (Or.inl rfl)) concretePolynomial.idx = concreteLaurent.pos := by
  rw [labelMap]
  apply congrArg torusLabels.val.equivFin
  apply Subtype.ext
  change Polynomial.aeval (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) _ = _
  rw [show (polynomialLabels.val.equivFin.symm concretePolynomial.idx).val = Polynomial.X from
    congrArg Subtype.val (polynomialLabels.val.equivFin.symm_apply_apply ⟨Polynomial.X, poly_label_mem⟩), Polynomial.aeval_X]

private theorem concrete_neg : labelMap (substitution (-1)) polynomialLabels torusLabels
    (labels_substitution (Or.inr rfl)) concretePolynomial.idx = concreteLaurent.neg := by
  rw [labelMap]
  apply congrArg torusLabels.val.equivFin
  apply Subtype.ext
  change Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) _ = _
  rw [show (polynomialLabels.val.equivFin.symm concretePolynomial.idx).val = Polynomial.X from
    congrArg Subtype.val (polynomialLabels.val.equivFin.symm_apply_apply ⟨Polynomial.X, poly_label_mem⟩), Polynomial.aeval_X]

/-- Paper: Complete Proposition I.2.3.3.2, pp. 66–67. The normal-cone
coordinates in the singleton and inverse-pair presentations, before taking
cohomology. All vertex maps act by selection; the two restrictions on edge
coordinates are dx and T⁻² dx plus the difference of the normal vertices. -/
private theorem finite_line_coordinates (g : L₃ →+* k) (h2 : (2 : k) = 0) :
    Nonempty (LineCoordinates g) := by
  let g' : ResidueRing 3 3 →+* k := g
  let : Algebra (ResidueRing 3 3) k := g'.toAlgebra
  refine ⟨{
    poly := polynomialComplexIso 3 3 k concretePolynomial
    torus := laurentComplexIso 3 3 k concreteLaurent
    left := ?_
    right := ?_ }⟩
  · exact polynomialComplexIso_left 3 3 k concretePolynomial concreteLaurent (substitution 1)
      (labels_substitution (Or.inl rfl)) concrete_pos
  · exact polynomialComplexIso_right 3 3 k concretePolynomial concreteLaurent (substitution (-1))
      (labels_substitution (Or.inr rfl)) concrete_neg h2

private def comparisonOfCoordinates {g : L₃ →+* k} (D : LineCoordinates g) :
    BarComplexComparison (finiteFibreMap g (Or.inl rfl)) (finiteFibreMap g (Or.inr rfl)) where
  poly := D.poly.symm
  incl := (Alt).map (Bar.normalIncl (k := k) (LaurentPolynomial k)) ≫ D.torus.inv
  retr := D.torus.hom ≫ (Alt).map (Bar.normalRetr (k := k) (LaurentPolynomial k))
  split := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← (Alt).map_comp, Bar.normalSplit, (Alt).map_id]
  left := by
    refine ⟨Homotopy.ofEq ?_⟩
    change D.poly.inv ≫ finiteFibreMap g (Or.inl rfl) =
      chartPull 1 (LaurentPolynomial.T 0) ≫ ((Alt).map (Bar.normalIncl (k := k) (LaurentPolynomial k)) ≫ D.torus.inv)
    rw [← cancel_mono D.torus.hom, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, D.left, Bar.along_false, (Alt).map_comp, Iso.inv_hom_id_assoc]
    rfl
  right := by
    let f : Polynomial k →ₐ[k] LaurentPolynomial k := Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial k)
    let c := LaurentPolynomial.T (-2) (R := k)
    have e : D.poly.inv ≫ finiteFibreMap g (Or.inr rfl) =
        (Alt).map (Bar.along f c true) ≫ D.torus.inv := by
      rw [← cancel_mono D.torus.hom, Category.assoc, D.right, Iso.inv_hom_id_assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine ⟨(Homotopy.ofEq e).trans (((Bar.homotopic f c true false).compRight D.torus.inv).trans
      (Homotopy.ofEq ?_))⟩
    rw [Bar.along_false, (Alt).map_comp, Category.assoc]
    rfl

private def ordinaryFibreIso (g : L₃ →+* k) (A : smoothRings.FullSubcategory)
    (V : generatingSets A.obj) (n : ℕ) :
    (finiteFibre g A V).homology (n+1) ≅ (ordinaryFibre g n).obj (AffineDescent.finiteChart 3 3 A V) :=
  ((finiteFibre g A V).extendHomologyIso E (j := n+1) (j' := ((n+1 : ℕ) : ℤ)) rfl).symm ≪≫
    HomologicalComplex.homologyMapIso
      (HomologicalComplex.mapHomologicalComplexExtendIso (ModuleCat.extendScalars g)
        (Normal.model 3 3 none A V) E) ((n+1 : ℕ) : ℤ)

private theorem ordinaryFibreIso_natural (g : L₃ →+* k) {j : ℤ} (h : j = 1 ∨ j = -1) (n : ℕ) :
    homologyMap (finiteFibreMap g h) (n+1) ≫ (ordinaryFibreIso g torusChart torusLabels n).hom =
    (ordinaryFibreIso g polynomialChart polynomialLabels n).hom ≫ (ordinaryFibre g n).map ψ[j,h] := by
  -- Compatibility of cohomology with extension by zero in negative degrees.
  let F := ModuleCat.extendScalars g
  let P := Normal.model 3 3 none polynomialChart polynomialLabels
  let T := Normal.model 3 3 none torusChart torusLabels
  let a := Normal.changeLabels 3 3 (substitution j) polynomialLabels torusLabels none (labels_substitution h)
  let b := (F.mapHomologicalComplex (.up ℕ)).map a
  let d := ((n+1 : ℕ) : ℤ)
  let HN := homologyFunctor (ModuleCat.{0} k) (.up ℕ) (n+1)
  let HZ := homologyFunctor (ModuleCat.{0} k) (.up ℤ) d
  let eP := ((F.mapHomologicalComplex (.up ℕ)).obj P).extendHomologyIso E
    (j := n+1) (j' := d) rfl
  let eT := ((F.mapHomologicalComplex (.up ℕ)).obj T).extendHomologyIso E
    (j := n+1) (j' := d) rfl
  let u := HomologicalComplex.mapHomologicalComplexExtendIso F P E
  let v := HomologicalComplex.mapHomologicalComplexExtendIso F T E
  have h₁ : HZ.map (extendMap b E) ≫ eT.hom = eP.hom ≫ HN.map b :=
    HomologicalComplex.extendHomologyIso_hom_naturality b E rfl
  have h₁' : HN.map b ≫ eT.inv = eP.inv ≫ HZ.map (extendMap b E) := by
    rw [← cancel_mono eT.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h₁,
      Iso.inv_hom_id_assoc]
  have h₂ : extendMap b E ≫ v.hom = u.hom ≫ (F.mapHomologicalComplex (.up ℤ)).map (extendMap a E) := by
    rw [← cancel_mono v.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc,
      mapHomologicalComplexExtendIso_inv_naturality, Iso.hom_inv_id_assoc]
  have h₂' := congrArg HZ.map h₂
  rw [HZ.map_comp, HZ.map_comp] at h₂'
  change HN.map b ≫ eT.inv ≫ HZ.map v.hom = (eP.inv ≫ HZ.map u.hom) ≫
    HZ.map ((F.mapHomologicalComplex (.up ℤ)).map (extendMap a E))
  rw [← Category.assoc, h₁', Category.assoc, h₂', ← Category.assoc]

end OrdinaryCoordinates

/-- Paper: Complete Proposition I.2.3.3.2, pp. 66–67. For the finite normal
charts with labels {X} and {T,T⁻¹} the ordinary order-three fibre in
characteristic two admits normalized additive bar representatives.
The tangent coordinate at the inverse transforms by T⁻². -/
private theorem polynomial_tangent_charts (g : L₃ →+* k) (h2 : (2 : k) = 0) (n : ℕ) :
    Nonempty (BarCharts n ((ordinaryFibre g n).map ψ[1,Or.inl rfl])
      ((ordinaryFibre g n).map ψ[(-1),Or.inr rfl])) := by
  obtain ⟨D⟩ := finite_line_coordinates g h2
  obtain ⟨B⟩ := barCharts_of_complex (comparisonOfCoordinates D) n
  let a := ordinaryFibreIso g polynomialChart polynomialLabels n
  let b := ordinaryFibreIso g torusChart torusLabels n
  exact ⟨B.transport a a b (ordinaryFibreIso_natural g (Or.inl rfl) n)
    (ordinaryFibreIso_natural g (Or.inr rfl) n)⟩

local notation "R₃" => ((Polynomial ℤ) ⧸ (Ideal.span {(2 : Polynomial ℤ), cycl 3} : Ideal (Polynomial ℤ)))

private def fibreComparison (g : L₃ →+* k) (n : ℕ) : fibreFunctor g n ⟶ ordinaryFibre g n :=
  Functor.whiskerRight (derivedExtensionScalarsGeneral.{0, 0, 0} g).comparison
      (H ((n+1 : ℕ) : ℤ)) ≫
    Functor.whiskerLeft ((ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} k) ((n+1 : ℕ) : ℤ)).hom

private theorem fibreComparison_iso [Nontrivial k] (hF : IsField R₃)
    (g : L₃ →+* k) (h2 : (2 : k) = 0) (n : ℕ)
    (A : smoothRings.FullSubcategory) (V : generatingSets A.obj) :
    IsIso ((fibreComparison g n).app (AffineDescent.finiteChart 3 3 A V)) := by
  let K := AffineDescent.finiteChart 3 3 A V
  have : IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} g).comparison.app K) :=
    finite_comparison g h2 hF A V
  let a := ((ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let e := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} k) ((n+1 : ℕ) : ℤ)).app a
  exact IsIso.comp_isIso' ((H ((n+1 : ℕ) : ℤ)).map_isIso
    ((derivedExtensionScalarsGeneral.{0, 0, 0} g).comparison.app K)) e.isIso_hom

private theorem square_inv {X Y Z W : ModuleCat.{0} k} {a : X ≅ Y} {b : Z ≅ W}
    {u : Y ⟶ W} {v : X ⟶ Z} (h : v ≫ b.hom = a.hom ≫ u) :
    u ≫ b.inv = a.inv ≫ v :=
  a.eq_inv_comp.mpr (by rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id])

private theorem derived_tangent_charts [Nontrivial k] (hF : IsField R₃)
    (g : L₃ →+* k) (h2 : (2 : k) = 0) (n : ℕ) :
    Nonempty (BarCharts n ((fibreFunctor g n).map ψ[1,Or.inl rfl])
      ((fibreFunctor g n).map ψ[(-1),Or.inr rfl])) := by
  obtain ⟨B⟩ := polynomial_tangent_charts g h2 n
  have := fibreComparison_iso hF g h2 n polynomialChart polynomialLabels
  have := fibreComparison_iso hF g h2 n torusChart torusLabels
  let a := asIso ((fibreComparison g n).app (AffineDescent.finiteChart 3 3 polynomialChart polynomialLabels))
  let b := asIso ((fibreComparison g n).app (AffineDescent.finiteChart 3 3 torusChart torusLabels))
  refine ⟨B.transport a.symm a.symm b.symm ?_ ?_⟩
  · exact square_inv (a := a) (b := b) ((fibreComparison g n).naturality _)
  · exact square_inv (a := a) (b := b) ((fibreComparison g n).naturality _)

private theorem common_tangent_charts [Nontrivial k] (hF : IsField R₃)
    {C : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} L₃) ℤ}
    (D : Normal.Diagram 3 3 C) (g : L₃ →+* k) (h2 : (2 : k) = 0) (n : ℕ) :
    let F := C ⋙ (fibreFunctor g n)
    Nonempty (BarCharts n (F.map (substitution 1)) (F.map (substitution (-1)))) := by
  intro F
  obtain ⟨B⟩ := derived_tangent_charts hF g h2 n
  let P := AffineDescent.stageMap D polynomialChart polynomialLabels
  let T := AffineDescent.stageMap D torusChart torusLabels
  have hp : QuasiIso P := AffineDescent.stageMap_quasiIso D (by decide) ⟨1, pow_one _⟩ _ _
  have ht : QuasiIso T := AffineDescent.stageMap_quasiIso D (by decide) ⟨1, pow_one _⟩ _ _
  let W := (derivedExtensionScalarsGeneral.{0, 0, 0} g).functor ⋙ H ((n+1 : ℕ) : ℤ)
  have : IsIso ((fibreFunctor g n).map P) := W.map_isIso (DerivedCategory.Q.map P)
  have : IsIso ((fibreFunctor g n).map T) := W.map_isIso (DerivedCategory.Q.map T)
  refine ⟨B.transport (asIso ((fibreFunctor g n).map P)) (asIso ((fibreFunctor g n).map P)) (asIso ((fibreFunctor g n).map T)) ?_ ?_⟩
  · exact ((fibreFunctor g n).map_comp _ T).symm.trans ((congrArg (fibreFunctor g n).map
      (AffineDescent.stageMap_natural D (substitution 1) polynomialLabels torusLabels
        (labels_substitution (Or.inl rfl))).symm).trans ((fibreFunctor g n).map_comp P _))
  · exact ((fibreFunctor g n).map_comp _ T).symm.trans ((congrArg (fibreFunctor g n).map
      (AffineDescent.stageMap_natural D (substitution (-1)) polynomialLabels torusLabels
        (labels_substitution (Or.inr rfl))).symm).trans ((fibreFunctor g n).map_comp P _))

private theorem affine_tangent_charts [Nontrivial k] (hF : IsField R₃) (hY : Descent.smoothSchemes PZ)
    (h2 : (2 : k) = 0) (hρ : ρ (ι (cycl 3)) = 0) (n : ℕ) :
    let F := (affineCharts PZ).op ⋙ Descent.chartRings (⟨PZ, hY⟩ : SmSch) ⋙ raw ⋙ DerivedCategory.Q ⋙
      (derivedExtensionScalarsGeneral.{0, 0, 0} ρ).functor ⋙ H ((n+1 : ℕ) : ℤ)
    Nonempty (BarCharts n (F.map leftMap.op) (F.map rightMap.op)) := by
  obtain ⟨g, he⟩ := point_of_three ρ h2 hρ
  obtain ⟨D⟩ := Normal.normal_charts 3 3 (by decide) ⟨1, pow_one _⟩
  obtain ⟨M⟩ := common_tangent_charts hF D g h2 n
  let e := Functor.isoWhiskerRight (normalFibreIso ρ g he) (H ((n+1 : ℕ) : ℤ))
  exact chartTransport hY (raw ⋙ DerivedCategory.Q ⋙ (derivedExtensionScalarsGeneral.{0, 0, 0} ρ).functor ⋙ H ((n+1 : ℕ) : ℤ)) n
    (M.transport (e.app polynomialChart) (e.app polynomialChart) (e.app torusChart)
      (e.hom.naturality (substitution 1)) (e.hom.naturality (substitution (-1))))

private theorem inject_of_charts (hY : Descent.smoothSchemes PZ)
    (T : ThreeValues (⟨PZ, hY⟩ : SmSch)) (h2 : (2 : k) = 0) (n : ℕ)
    (hA : let F := onOpens T.et ⋙ DerivedCategory.Q ⋙ (derivedExtensionScalarsGeneral.{0, 0, 0} ρ).functor ⋙ H ((n+1 : ℕ) : ℤ)
          Nonempty (BarCharts n
            (F.map (homOfLE (inf_le_left : chart 0 ⊓ chart 1 ≤ chart 0)).op)
            (F.map (homOfLE (inf_le_right : chart 0 ⊓ chart 1 ≤ chart 1)).op))) :
    ∃ f : twistCohomology k 1 (-(2 * ((n+1 : ℕ) : ℤ))) 1 ⟶
        (H (((n+1 : ℕ) : ℤ) + 1)).obj (derivedBaseChange ρ T.et.sections),
      Function.Injective f.hom := by
  obtain ⟨A⟩ := hA
  let d := ((n+1 : ℕ) : ℤ)
  let Δ := mvTriangle ρ hY T
  let b := twistCohomologyIsoNegative k 1 (-(2 * d)) (by dsimp only [d]; omega)
  let δ := DerivedCategory.HomologySequence.δ Δ d (d + 1) rfl
  let s : ModuleCat.of k (negativeTwistPart k 1 (-(2 * d))) ⟶ (H d).obj Δ.obj₃ :=
    ModuleCat.ofHom (A.cls.comp ((wordCycle k (n+1)).comp (laurent _)))
  have hi : Mono (s ≫ δ) := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (DerivedCategory.HomologySequence.exact₃ Δ (mv_distinguished ρ hY T) d (d + 1) rfl) (s x) hx
    let F := DerivedCategory.Q ⋙ (derivedExtensionScalarsGeneral.{0, 0, 0} ρ).functor ⋙ H d
    let f := (onOpens T.et).map (homOfLE (inf_le_left : chart 0 ⊓ chart 1 ≤ chart 0)).op
    let g := (onOpens T.et).map (homOfLE (inf_le_right : chart 0 ⊓ chart 1 ≤ chart 1)).op
    exact detects h2 A x _ _ ((image_desc F f g y).symm.trans hy)
  refine ⟨b.hom ≫ (s ≫ δ) ≫ (H (d+1)).map (mv_iso ρ hY T).hom, ?_⟩
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

/-- Paper: Complete Proposition I.2.3.3.2, pp. 66–67. Apply the two-open sequence
to the étale resolution, using its unit on affines after base change. -/
public theorem injection [Nontrivial k] (hF : IsField R₃) (hY : Descent.smoothSchemes PZ)
    (T : ThreeValues (⟨PZ, hY⟩ : SmSch)) (h2 : (2 : k) = 0) (hρ : ρ (ι (cycl 3)) = 0)
    (hu : ∀ U, IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} ρ).functor.map
      (DerivedCategory.Q.map (T.et.unit.app U))))
    (hc : ∀ A, IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} ρ).functor.map
      (DerivedCategory.Q.map (habiroCohomologyComplexUnit.app A))))
    (m : ℕ) (hm : 1 ≤ m) :
    letI := instHasLimitsAffineEtaleGlobalisation (⟨PZ, hY⟩ : SmSch)
    ∃ f : twistCohomology k 1 (-(2 * (m : ℤ))) 1 ⟶
        (H (m + 1)).obj (derivedBaseChange ρ T.et.sections), Function.Injective f.hom := by
  cases m with
  | zero => omega
  | succ n =>
    apply inject_of_charts ρ hY T h2 n
    let F := DerivedCategory.Q ⋙ (derivedExtensionScalarsGeneral.{0, 0, 0} ρ).functor ⋙ H ((n+1 : ℕ) : ℤ)
    have hU (U) : IsIso (F.map (T.et.unit.app U)) := by
      have := hu U
      exact Functor.map_isIso (H ((n+1 : ℕ) : ℤ)) _
    have hC (A) : IsIso (F.map (habiroCohomologyComplexUnit.app A)) := by
      have := hc A
      exact Functor.map_isIso (H ((n+1 : ℕ) : ℤ)) _
    let e := chartIso T F hU hC
    obtain ⟨A⟩ := affine_tangent_charts ρ hF hY h2 hρ n
    exact ⟨A.transport (e.app (op (basic 0))) (e.app (op (basic 1))) (e.app (op overlap))
      (e.hom.naturality leftMap.op) (e.hom.naturality rightMap.op)⟩

end MayerVietoris

end Masullo.Complete.Globalisation.LineDescent
