module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Evaluation
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Motion
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Lifts
import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence

/-! # Coordinate substitutions on the completed PD envelope

A section of the smooth residue algebra supplies the other endpoint of the
homotopy. The chain rule on the completed two-vertex envelope and the
cocycle identity for the stratification give the coefficient integrals.
-/

noncomputable section

namespace Masullo.ADIV.UncompletedCoefficientComparison.First
open AlgebraicGeometry CategoryTheory Opposite Masullo.PartII.Chapter2 CompletionBridge
open SimplexCategory Crystalline DividedPowers
open scoped Classical Simplicial TensorProduct
attribute [local instance] dpMorphismRingHomClass
universe u
open PDCoordinate
open scoped Pointwise
namespace Pair

section
variable {T : Type u} [CommRing T] {J : Ideal T} (γ : DividedPowers J)
local notation "F" => pdSystem γ
local notation "δ" => completedDividedPowers γ
private def proj (n : ℕ) : (F).limit →+* T ⧸ (F).level n :=
  (Pi.evalRingHom (fun k => T ⧸ (F).level k) n).comp (F).limit.subtype

private theorem proj_ext {x y : (F).limit} (h : ∀ n, proj γ n x = proj γ n y) : x = y :=
  Subtype.ext (funext h)

private theorem proj_word (n : ℕ) (l : List (ℕ × (F).limit))
    (hl : ∀ p ∈ l, p.2 ∈ completedPDIdeal γ) :
    proj γ n (l.map fun p => (δ).dpow p.1 p.2).prod ∈
      (γ.pdFiltration (l.map Prod.fst).sum).map (Ideal.Quotient.mk ((F).level n)) := by
  induction l with
  | nil => simp [Ideal.map_top]
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    obtain ⟨y,hy,he⟩ := (mem_completedPDIdeal_iff γ _).mp hp n
    obtain ⟨z,hz,hze⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp
      (ih fun a ha => hl _ (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul]
    refine (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mpr
      ⟨γ.dpow p.1 y * z, γ.pdFiltration_mul_le _ _ (Ideal.mul_mem_mul
        (γ.dpow_mem_pdFiltration hy) hz), ?_⟩
    rw [map_mul, hze]
    exact congrArg (· * _) (completedDividedPowers_apply γ _ _ hp n y hy he).symm

private theorem proj_level (n : ℕ) (x : (F).limit) (hx : x ∈ (pdSystem (δ)).level n) :
    proj γ n x = 0 := by
  obtain ⟨y,hy,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  have h : proj γ n y ∈ (γ.pdFiltration n).map (Ideal.Quotient.mk ((F).level n)) := by
    obtain ⟨k,c,l,hl,hn,rfl⟩ := (δ).mem_pdFiltration_iff.mp hy
    rw [map_sum]
    apply Ideal.sum_mem
    intro i _
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.map_mono (γ.pdFiltration_antitone (hn i))
      (proj_word γ n _ (hl i)))
  obtain ⟨z,hz,he⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h
  rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← he, ← map_nsmul, Ideal.Quotient.eq_zero_iff_mem,
    ← Nat.cast_smul_eq_nsmul T]
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_,hz,rfl⟩

variable {U : Type u} [CommRing U] {I : Ideal U} (β : DividedPowers I)
local notation "H" => pdSystem β

private theorem extendHom (t : DPMorphism β (δ)) :
    ∃ g : (H).limit →+* (F).limit, ∀ x n u,
      x.val n = Ideal.Quotient.mk _ u → proj γ n (g x) = proj γ n (t u) := by
  choose l hl using fun (x : (H).limit) n => Ideal.Quotient.mk_surjective (x.val n)
  let v (x) (n) := proj γ n (t (l x n))
  have hv (x : (H).limit) (n : ℕ) (z) (h : x.val n = Ideal.Quotient.mk _ z) :
      v x n = proj γ n (t z) := by
    have he := proj_level γ n _ (pd_le t.isDPMorphism n (Ideal.Quotient.eq.mp ((hl x n).trans h)))
    change proj γ n (t (l x n - z)) = 0 at he
    rw [map_sub, map_sub, sub_eq_zero] at he
    exact he
  have hc (x : (H).limit) : v x ∈ (F).limit := by
    unfold System.limit
    rw [TauCeti.mem_ringTowerLimit]
    intro n
    rw [hv x n (l x (n+1)) (by rw [← (H).compat x (Nat.le_succ n), ← hl x (n+1),
      Ideal.Quotient.factor_mk])]
    exact (F).compat _ (Nat.le_succ n)
  refine ⟨{ toFun := fun x => ⟨v x,hc x⟩
            map_zero' := ?_
            map_one' := ?_
            map_add' := ?_
            map_mul' := ?_ }, hv⟩
  · apply Subtype.ext
    funext n
    exact (hv 1 n 1 (map_one _).symm).trans (by rw [map_one, map_one]; rfl)
  · intro x y
    apply Subtype.ext
    funext n
    refine (hv (x*y) n (l x n * l y n) (by rw [map_mul, hl, hl]; rfl)).trans ?_
    rw [map_mul, map_mul]
    rfl
  · apply Subtype.ext
    funext n
    exact (hv 0 n 0 (map_zero _).symm).trans (by rw [map_zero, map_zero]; rfl)
  · intro x y
    apply Subtype.ext
    funext n
    refine (hv (x+y) n (l x n + l y n) (by rw [map_add, hl, hl]; rfl)).trans ?_
    rw [map_add, map_add]
    rfl
end
section
variable {A : DividedPowerRing.{u}} {ι : Type u} [Fintype ι] {J : Ideal (MvPolynomial ι A)}
  {hJ : A.ideal.map (algebraMap A (MvPolynomial ι A)) ≤ J}
  (E : DividedPowerEnvelope A (algebraMap A (MvPolynomial ι A)) J hJ)
local notation "γ" => E.object.dividedPowers
local notation "F" => pdSystem (γ)
local notation "δ" => completedDividedPowers (γ)
local notation "targetPD" => DividedPowerRing.of (System.limit (pdSystem E.object.dividedPowers))
  (completedPDIdeal E.object.dividedPowers) (completedDividedPowers E.object.dividedPowers)
local notation "inc" => DPMorphism.mk' (isDPMorphism_completedDividedPowers (γ))

/-- Differentiation of divided powers commutes with passage to the limit. -/
public theorem deriv_dpow (i : ι) (k : ℕ) (hk : 0 < k) (x : (F).limit)
    (hx : x ∈ completedPDIdeal (γ)) :
    PDCoordinate.deriv E i ((δ).dpow k x) = (δ).dpow (k-1) x * PDCoordinate.deriv E i x := by
  obtain ⟨D,hD,-⟩ := delta_spec E i
  apply Subtype.ext
  funext n
  obtain ⟨a,ha,he⟩ := (mem_completedPDIdeal_iff _ _).mp hx (n+1)
  have he' : Ideal.Quotient.mk ((F).level n) a = x.val n := by
    rw [← (F).compat x (Nat.le_succ n), ← he, Ideal.Quotient.factor_mk]
  rw [deriv_val E i _ n _ (completedDividedPowers_apply _ _ _ hx _ a ha he),
    ← hD, D.map_dpow k hk a ha, smul_eq_mul, hD, map_mul,
    ← completedDividedPowers_apply _ _ _ hx _ a ha he', ← deriv_val E i x n a he.symm]
  rfl

variable {κ : Type u} [Fintype κ] {L : Ideal (MvPolynomial κ A)}
  {hL : A.ideal.map (algebraMap A (MvPolynomial κ A)) ≤ L}
  (W : DividedPowerEnvelope A (algebraMap A (MvPolynomial κ A)) L hL)
local notation "H" => pdSystem W.object.dividedPowers
private theorem completed_derivation (i : ι) (q : DPMorphism W.object.dividedPowers (δ))
    (hq : q.comp W.structureMap = (inc).comp E.structureMap) :
    ∃ D : DividedPowerDerivation A (targetPD) (q.comp W.structureMap).toRingHom (targetPD),
      ∀ x, D x = PDCoordinate.deriv E i x := by
  have he : PDCoordinate.deriv E i 1 = 0 := by
    have h := deriv_mul E i 1 1
    rw [mul_one, one_mul, eq_comm, add_eq_left] at h
    exact h
  refine ⟨{ toFun := PDCoordinate.deriv E i
            map_add' := map_add _
            map_smul' := map_zsmul _
            map_one_eq_zero' := he
            leibniz' := deriv_mul E i
            map_dpow' := deriv_dpow E i
            map_ringHom' := ?_ }, fun _ => rfl⟩
  intro r
  change PDCoordinate.deriv E i ((q.comp W.structureMap) r) = 0
  rw [hq]
  change PDCoordinate.deriv E i ((F).of (E.structureMap r)) = 0
  simpa only [mul_one, he, mul_zero] using deriv_scalar E i r 1

private theorem chain (i : ι) (q : DPMorphism W.object.dividedPowers (δ))
    (hq : q.comp W.structureMap = (inc).comp E.structureMap)
    (t : (H).limit →+* (F).limit)
    (ht : ∀ x n a, x.val n = Ideal.Quotient.mk _ a → proj (γ) n (t x) = proj (γ) n (q a))
    (x : (H).limit) :
    PDCoordinate.deriv E i (t x) =
      ∑ j, t (PDCoordinate.deriv W j x) * PDCoordinate.deriv E i (q (envelopeCoord W j)) := by
  obtain ⟨D,hD⟩ := completed_derivation E W i q hq
  apply proj_ext (γ)
  intro n
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective ((q a).val (n+1))
  have hi : (t x).val (n+1) = Ideal.Quotient.mk _ b := (ht x _ a ha.symm).trans hb.symm
  have he : proj (γ) n (PDCoordinate.deriv E i (t x)) = proj (γ) n (D (q a)) :=
    (deriv_val E i _ n b hi).trans ((deriv_val E i _ n b hb.symm).symm.trans
      (congrArg (proj (γ) n) (hD _).symm))
  rw [he, envelopeTaylor_derivation W (targetPD) q (targetPD) D, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change proj (γ) n (q _ * D _) = _
  rw [map_mul, map_mul, hD, ht _ _ _ (deriv_val W j x n a ha.symm)]

private theorem independent (i : κ) (q r : DPMorphism W.object.dividedPowers (δ))
    (hq : q.comp W.structureMap = (inc).comp E.structureMap)
    (hr : r.comp W.structureMap = (inc).comp E.structureMap)
    (hv : ∀ j, j ≠ i → r (envelopeCoord W j) = q (envelopeCoord W j))
    (hm : ∀ j, r (envelopeCoord W j) - q (envelopeCoord W j) ∈ completedPDIdeal (γ))
    (t u : (H).limit →+* (F).limit)
    (ht : ∀ x n a, x.val n = Ideal.Quotient.mk _ a → proj (γ) n (t x) = proj (γ) n (q a))
    (hu : ∀ x n a, x.val n = Ideal.Quotient.mk _ a → proj (γ) n (u x) = proj (γ) n (r a))
    (x : (H).limit) (hx : PDCoordinate.deriv W i x = 0) : u x = t x := by
  obtain ⟨L,hL,_,he,_⟩ := integral_data W i (B := targetPD) q r (hr.trans hq.symm) hv hm
  apply proj_ext (γ)
  intro n
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
  have h : x.val n = Ideal.Quotient.mk _ a := by
    rw [← (H).compat x (Nat.le_succ n), ← ha, Ideal.Quotient.factor_mk]
  have hz := deriv_val W i x n a ha.symm
  rw [hx] at hz
  rw [ht _ _ a h, hu _ _ a h, he, map_add, proj_level (γ) n _
    (hL n _ (Ideal.Quotient.eq_zero_iff_mem.mp hz.symm)), add_zero]

private theorem compare (m : DPMorphism E.object.dividedPowers W.object.dividedPowers)
    (q : DPMorphism W.object.dividedPowers (δ))
    (t : (H).limit →+* (F).limit)
    (ht : ∀ x n a, x.val n = Ideal.Quotient.mk _ a → proj (γ) n (t x) = proj (γ) n (q a))
    (x : (F).limit) (n : ℕ) (z : E.object) (hz : x.val n = Ideal.Quotient.mk _ z) :
    proj (γ) n (t (pdMap m.isDPMorphism x)) = proj (γ) n (q (m z)) := by
  apply ht
  change Ideal.quotientMap ((H).level n) m.toRingHom (pd_le m.isDPMorphism n) (x.val n) = _
  rw [hz, Ideal.quotientMap_mk]
  rfl

private theorem of_eq (x : (F).limit) (a : E.object)
    (h : x.val 1 = Ideal.Quotient.mk _ a) : x - (F).of a ∈ completedPDIdeal (γ) := by
  rw [mem_completedPDIdeal_iff]
  intro n
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
  have he : (F).level 1 = E.object.ideal := by
    change (Nat.factorial 1 : E.object) • (γ).pdFiltration 1 = _
    rw [Nat.factorial_one, Nat.cast_one, one_smul, (γ).pdFiltration_one]
  refine ⟨b-a, ?_, ?_⟩
  · rw [← he, ← Ideal.Quotient.eq, ← h, ← (F).compat x (Nat.succ_pos n), ← hb,
      Ideal.Quotient.factor_mk]
  rw [map_sub, show Ideal.Quotient.mk ((F).level n) b = x.val n by
    rw [← (F).compat x (Nat.le_succ n), ← hb, Ideal.Quotient.factor_mk]]
  rfl

private theorem killed_dp (U : (F).limit →+* (F).limit)
    (hk : ∀ x ∈ completedPDIdeal (γ), U x = 0) :
    (δ).IsDPMorphism (δ) U := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun x hx => ?_), fun k h x hx => ?_⟩
  · rw [Ideal.mem_comap, hk _ hx]; exact Ideal.zero_mem _
  rw [hk _ hx, (δ).dpow_eval_zero h, hk _ ((δ).dpow_mem h hx)]

private theorem kills (U : (F).limit →+* (F).limit)
    (hk : ∀ x ∈ completedPDIdeal (γ), U x = 0)
    {x y : (F).limit} (h : proj (γ) 1 x = proj (γ) 1 y) : U x = U y := by
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (y.val 1)
  have t := hk _ (of_eq E x z (h.trans hz.symm))
  have u := hk _ (of_eq E y z hz.symm)
  rw [map_sub, sub_eq_zero] at t u
  exact t.trans u.symm

private theorem identical (m : DPMorphism E.object.dividedPowers W.object.dividedPowers)
    (q : DPMorphism W.object.dividedPowers (δ))
    (t : (H).limit →+* (F).limit)
    (ht : ∀ x n a, x.val n = Ideal.Quotient.mk _ a → proj (γ) n (t x) = proj (γ) n (q a))
    (h : q.comp m = inc) (x : (F).limit) : t (pdMap m.isDPMorphism x) = x := by
  apply proj_ext (γ)
  intro n
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (x.val n)
  exact (compare E W m q t ht x n z hz.symm).trans
    ((congrArg (proj (γ) n) (DFunLike.congr_fun h z)).trans hz)

private theorem coord_deriv (i j : ι) :
    PDCoordinate.deriv E i ((F).of (envelopeCoord E j)) = if i = j then 1 else 0 := by
  apply Subtype.ext
  funext n
  rw [deriv_val E i _ n (envelopeCoord E j) rfl, envelopeDelta_coord]
  split
  · rw [map_one]; rfl
  · rw [map_zero]; rfl

end

section
variable {A : DividedPowerRing.{u}} {ι : Type u} [Fintype ι]
  {J : Ideal (MvPolynomial (Fin 1 × ι) A)}
  {hJ : A.ideal.map (algebraMap A (MvPolynomial (Fin 1 × ι) A)) ≤ J}
  (E : DividedPowerEnvelope A (algebraMap A (MvPolynomial (Fin 1 × ι) A)) J hJ)
  {L : Ideal (MvPolynomial (Fin 2 × ι) A)}
  {hL : A.ideal.map (algebraMap A (MvPolynomial (Fin 2 × ι) A)) ≤ L}
  (W : DividedPowerEnvelope A (algebraMap A (MvPolynomial (Fin 2 × ι) A)) L hL)
local notation "γ" => E.object.dividedPowers
local notation "F" => pdSystem (γ)
local notation "H" => pdSystem W.object.dividedPowers
local notation "δ" => completedDividedPowers (γ)
local notation "targetPD" => DividedPowerRing.of (System.limit (pdSystem E.object.dividedPowers))
  (completedPDIdeal E.object.dividedPowers) (completedDividedPowers E.object.dividedPowers)
local notation "inc" => DPMorphism.mk' (isDPMorphism_completedDividedPowers (γ))
local notation "Y" => (fun j : ι => System.of (pdSystem E.object.dividedPowers) (envelopeCoord E (0,j)))
local notation "D" => fun i => PDCoordinate.deriv E (0,i)
local notation "D₀" => fun i => PDCoordinate.deriv W (0,i)
local notation "D₁" => fun i => PDCoordinate.deriv W (1,i)
private theorem path (m l : DPMorphism E.object.dividedPowers W.object.dividedPowers)
  (d : DPMorphism W.object.dividedPowers E.object.dividedPowers)

    (hm : m.comp E.structureMap = W.structureMap)
    (hl : l.comp E.structureMap = W.structureMap)
    (hd : d.comp W.structureMap = E.structureMap)
    (vm : ∀ j, m (envelopeCoord E j) = envelopeCoord W (0,j.2))
    (vl : ∀ j, l (envelopeCoord E j) = envelopeCoord W (1,j.2))
    (vd : ∀ j, d (envelopeCoord W j) = envelopeCoord E (0,j.2))
    (U : (F).limit →+* (F).limit)
    (ha : ∀ r, U ((F).of (E.structureMap r)) = (F).of (E.structureMap r))
    (hk : ∀ x ∈ completedPDIdeal (γ), U x = 0)
    (hu : ∀ x, U x - x ∈ completedPDIdeal (γ)) :
    Nonempty (Substitutions (ι := ι) (P := (F).limit) (Q := (H).limit)
      (pdMap m.isDPMorphism) (pdMap l.isDPMorphism) (pdMap d.isDPMorphism)
      U (Y) (D) (D₀) (D₁)) := by
  let z := fun (S : Finset ι) j => if j ∈ S then U ((Y) j) else (Y) j
  let v (S : Finset ι) (j : Fin 2 × ι) := if j.1 = 0 then z S j.2 else (Y) j.2
  have hv (S j) : v S j - ((inc).comp d) (envelopeCoord W j) ∈ completedPDIdeal (γ) := by
    change v S j - (F).of (d _) ∈ _
    rw [vd]
    unfold v z
    split_ifs
    · exact hu _
    all_goals rw [sub_self]; exact Ideal.zero_mem _
  choose q hq hqv using fun S => exists_envelope_dpMorphism W (targetPD)
    (((inc).comp d).comp W.structureMap) (v S)
    (envelope_eval₂Hom_map_le_of_sub_mem W (targetPD) ((inc).comp d) (v S) (hv S))
  have hbase S : (q S).comp W.structureMap = (inc).comp E.structureMap :=
    (hq S).trans (congrArg ((inc).comp ·) hd)
  choose t ht using fun S => extendHom (γ) W.object.dividedPowers (q S)
  have he : q ∅ = (inc).comp d := by
    apply envelope_dpMorphism_ext W _ _ (hq _)
    intro j
    rw [hqv]
    change v ∅ j = (F).of (d _)
    rw [vd]
    simp only [v, z, Finset.notMem_empty, ite_false, ite_self]
  let u := DPMorphism.mk' (killed_dp E U hk)
  have hvu (S j) : U (v S j) = U ((Y) j.2) := by
    have h := hk _ (hv S j)
    change U (v S j - (F).of (d _)) = 0 at h
    rwa [map_sub, vd, sub_eq_zero] at h
  refine ⟨⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    apply Subtype.ext
    funext n
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
    refine (ht ∅ x n a ha.symm).trans ?_
    rw [he]
    change _ = Ideal.quotientMap ((F).level n) d.toRingHom (pd_le d.isDPMorphism n) (x.val n)
    rw [← ha, Ideal.quotientMap_mk]
    rfl
  · intro S
    apply identical E W l _ _ (ht S)
    apply envelope_dpMorphism_ext E (C := targetPD)
    · exact (congrArg ((q S).comp ·) hl).trans (hbase S)
    · rintro ⟨j,i⟩
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change q S (l _) = _
      rw [vl, hqv]
      rfl
  · have h : (q Finset.univ).comp m = u.comp (inc) := by
      apply envelope_dpMorphism_ext E
      · refine (congrArg ((q Finset.univ).comp ·) hm).trans ((hbase _).trans ?_)
        exact DPMorphism.ext (funext fun r => (ha r).symm)
      · rintro ⟨j,i⟩
        obtain rfl : j = 0 := Subsingleton.elim _ _
        change q _ (m _) = _
        rw [vm,hqv]
        exact ite_eq_left (Finset.mem_univ _)
    intro x
    apply proj_ext (γ)
    intro n
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
    have rep (k : ℕ) (h : k ≤ n+1) : x.val k = Ideal.Quotient.mk _ a := by
      rw [← (F).compat x h, ← ha, Ideal.Quotient.factor_mk]
    refine (compare E W m _ _ (ht Finset.univ) x n a (rep n (Nat.le_succ n))).trans ?_
    exact congrArg (proj (γ) n) ((DFunLike.congr_fun h a).trans
      (kills E U hk (rep 1 (Nat.succ_pos n)).symm))
  · intro S x
    have h : u.comp (q S) = u.comp ((inc).comp d) := by
      apply envelope_dpMorphism_ext W (C := targetPD)
      · exact congrArg (u.comp ·) (hq _)
      · intro j
        change U (q S _) = U ((F).of (d _))
        rw [hqv, vd]
        exact hvu S j
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x.val 1)
    refine (kills E U hk (ht S x 1 a ha.symm)).trans ((DFunLike.congr_fun h a).trans ?_)
    apply kills E U hk
    change _ = Ideal.quotientMap ((F).level 1) d.toRingHom (pd_le d.isDPMorphism 1) (x.val 1)
    rw [← ha, Ideal.quotientMap_mk]
    rfl
  · intro _ S x k
    rw [chain E W (0,k) (q S) (hbase _) (t S) (ht S), Fintype.sum_prod_type, Fin.sum_univ_two]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [hqv]
      rfl
    simp only [hqv, v, one_ne_zero, ite_false, coord_deriv, Prod.mk.injEq, true_and, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · intro S i x hx
    apply independent E W (0,i) _ _ (hbase S) (hbase (insert i S)) _ _ _ _ (ht S) (ht _) x hx
    · rintro ⟨j,k⟩ hj
      rw [hqv,hqv]
      by_cases h : j = 0
      · subst j
        have hki : k ≠ i := fun e => hj (by rw [e])
        simp only [v,z,Finset.mem_insert,hki,false_or]
      · simp only [v,h,ite_false]
    · intro j
      rw [hqv,hqv,← sub_sub_sub_cancel_right _ _ (((inc).comp d) (envelopeCoord W j))]
      exact Ideal.sub_mem _ (hv _ _) (hv _ _)
end

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
local notation "R₀" => A ⧸ G.I
section
local notation "Env" C:arg n:arg => diagonalPD (etaleKernel f (C,SimplexCategory.mk n))
variable {C D : Chart f} {a b : SimplexCategory}

private theorem description (g : C ⟶ D) (θ : a ⟶ b) :
    let P := Env C a.len
    let Q := Env D b.len
    ∃ φ : DPMorphism P.object.dividedPowers Q.object.dividedPowers,
      φ.comp P.structureMap = Q.structureMap ∧
      (∀ i : Fin (a.len+1) × C.V,
        φ (P.algebraMap.toRingHom (MvPolynomial.X i)) =
          Q.algebraMap.toRingHom (MvPolynomial.X (θ.toOrderHom i.1, labels f g i.2))) ∧
      subst f g θ = pdMap φ.isDPMorphism := by
  intro P Q
  obtain ⟨k,hk,hc,hv,he⟩ := (etalePDMap_exists f (CategoryTheory.Prod.mkHom g θ)).choose_spec
  refine ⟨DPMorphism.mk' hk, ?_, hv, he⟩
  apply DPMorphism.ext
  funext x
  exact (congrArg k (RingHom.congr_fun P.algebraMap_comp x).symm).trans
    ((hc x).trans (RingHom.congr_fun Q.algebraMap_comp x))
end
variable (T : EtaleStratified N f) (C : Chart f)
local notation "P" => etalePDRing f (C,⦋0⦌)
local notation "Q" => etalePDRing f (C,⦋1⦌)
local notation "v₀" => subst f (𝟙 C) (δ (1 : Fin 2))
local notation "v₁" => subst f (𝟙 C) (δ (0 : Fin 2))
local notation "diag" => subst f (𝟙 C) (σ (0 : Fin 1))
local notation "Env" n:arg => diagonalPD (etaleKernel f (C,SimplexCategory.mk n))

private def right (i : C.V) : (Q) →+ (Q) :=
  PDCoordinate.deriv (A := botDPRing R₀) (ι := Fin 2 × C.V) (Env 1) (1,i)

private theorem right_constant (i : C.V) (x : P) : right f C i ((v₀) x) = 0 := by
  obtain ⟨m,hm,hv,he⟩ := description f (𝟙 C) (δ (1 : Fin 2))
  rw [he]
  change PDCoordinate.deriv (A := botDPRing R₀) (ι := Fin 2 × C.V) (Env 1) (1,i) _ = 0
  refine (deriv_rename (A := botDPRing R₀) (ι := Fin 1 × C.V) (κ := Fin 2 × C.V)
    (Env 0) (Env 1) m (fun j => (0,j.2)) hm
    (fun ⟨k,j⟩ => by obtain rfl : k = 0 := Subsingleton.elim _ _; exact hv (0,j)) (1,i) x).trans ?_
  exact Finset.sum_eq_zero (fun _ _ => ite_eq_right (fun h => zero_ne_one (congrArg Prod.fst h)))

private theorem right_mul (i : C.V) (x y : Q) :
    right f C i (x*y) = x * right f C i y + y * right f C i x :=
  deriv_mul (A := botDPRing R₀) (ι := Fin 2 × C.V) (Env 1) (1,i) x y

private theorem right_comm (k i : C.V) (x : Q) :
    right f C k (First.deriv f C 1 i x) = First.deriv f C 1 i (right f C k x) :=
  deriv_comm (A := botDPRing R₀) (ι := Fin 2 × C.V) (Env 1) (1,k) (0,i) x

@[expose] public def variableAt (j : C.V) : P :=
  (pdSystem (Env 0).object.dividedPowers).of ((Env 0).algebraMap.toRingHom (MvPolynomial.X (0,j)))

public theorem variable_d (k j : C.V) :
    First.deriv f C 0 k (variableAt f C j) = if k = j then 1 else 0 := by
  have h := coord_deriv (A := botDPRing R₀) (ι := Fin 1 × C.V) (Env 0) (0,k) (0,j)
  simp only [Prod.mk.injEq, true_and] at h
  exact h

public theorem variable_residue (j : C.V) : residue f C (variableAt f C j) = j.val :=
  ((residue_exists f C).choose_spec.2.1 _ (MvPolynomial.X (0,j)) rfl).trans
    (MvPolynomial.eval₂Hom_X' _ _ _)

public theorem section_exists [Smooth f] :
    ∃ g : C.U.left.unop →+* (P),
      (∀ r, g (chartScalars f C.U r) = completedPDScalars f (C,⦋0⦌) r) ∧
      ∀ x, residue f C (g x) = x := by
  let := (chartScalars f C.U).toAlgebra
  have : Algebra.Smooth R₀ C.U.left.unop := etaleAlgebra_smooth f C.U
  let π : MvPolynomial (Fin (0+1) × C.V) R₀ →ₐ[R₀] C.U.left.unop := MvPolynomial.aeval fun i => i.2.val
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨z,hz⟩ := C.generates x
    exact ⟨MvPolynomial.rename (fun v : C.V => (0,v)) z,
      (MvPolynomial.eval₂Hom_rename _ _ _ _).trans hz⟩
  obtain ⟨g,hg,hr⟩ := smooth_section π (Env 0) hπ
  refine ⟨g,hg,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := hπ x
  exact (residue_exists f C).choose_spec.2.1 _ z (hr z)

private theorem substitutions (g : C.U.left.unop →+* (P))
    (hg : ∀ r, g (chartScalars f C.U r) = completedPDScalars f (C,⦋0⦌) r)
    (hr : ∀ x, residue f C (g x) = x) :
    Nonempty (Substitutions (v₀) (v₁) (diag) (g.comp (residue f C))
      (variableAt f C) (First.deriv f C 0) (First.deriv f C 1) (right f C)) := by
  obtain ⟨m,hm,vm,em⟩ := description f (𝟙 C) (δ (1 : Fin 2))
  obtain ⟨l,hl,vl,el⟩ := description f (𝟙 C) (δ (0 : Fin 2))
  obtain ⟨d,hd,vd,ed⟩ := description f (𝟙 C) (σ (0 : Fin 1))
  rw [em,el,ed]
  have hk := (residue_exists f C).choose_spec.2.2.1
  refine path (A := botDPRing R₀) (ι := C.V) (Env 0) (Env 1) m l d hm hl hd
    (fun ⟨k,j⟩ => by obtain rfl : k = 0 := Subsingleton.elim _ _; exact vm (0,j))
    (fun ⟨k,j⟩ => by obtain rfl : k = 0 := Subsingleton.elim _ _; exact vl (0,j))
    (fun j => (vd j).trans (congrArg (fun t : Fin 1 =>
      (Env 0).algebraMap.toRingHom (MvPolynomial.X (t,j.2))) (Subsingleton.elim _ _)))
    (g.comp (residue f C)) ?_ ?_ ?_
  · intro r
    exact (congrArg g (residue_scalar f C r)).trans (hg r)
  · intro x hx
    exact (congrArg g (RingHom.mem_ker.mp (hk.symm ▸ hx))).trans (map_zero g)
  · intro x
    rw [← hk]
    apply RingHom.mem_ker.mpr
    change residue f C (g (residue f C x) - (show (P) from x)) = 0
    rw [map_sub,hr,sub_self]

end Pair
end Masullo.ADIV.UncompletedCoefficientComparison.First

/-! ## Differentiating the pullbacks of a section -/

namespace Masullo.ADIV.UncompletedCoefficientComparison.First
open AlgebraicGeometry CategoryTheory Opposite Masullo.PartII.Chapter2 CompletionBridge
open SimplexCategory Crystalline DividedPowers
open scoped Classical Simplicial TensorProduct
attribute [local instance] dpMorphismRingHomClass
universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
local notation "R₀" => A ⧸ G.I
variable (T : EtaleStratified N f) (C : Chart f)
local notation "Pₜ" => etalePDRing f (C,⦋0⦌)
local notation "Qₜ" => etalePDRing f (C,⦋1⦌)
local notation "v₀" => subst f (𝟙 C) (δ (1 : Fin 2))
local notation "v₁" => subst f (𝟙 C) (δ (0 : Fin 2))
local notation "diagₜ" => subst f (𝟙 C) (σ (0 : Fin 1))
local notation "m₀" => CategoryTheory.Prod.mkHom (𝟙 C) (δ (1 : Fin 2))
local notation "m₁" => CategoryTheory.Prod.mkHom (𝟙 C) (δ (0 : Fin 2))
local notation "πₜ" => CategoryTheory.Prod.mkHom (𝟙 C) (σ (0 : Fin 1))
local notation "F" => CategoryTheory.Functor.obj (Adic.pdDiagram f N) T
local notation "Eₜ" => partials f N T C 0
local notation "Dₜ" => connection f N T C

private theorem skip (j : Fin 2) (i : C.V) (x : (((Adic.pdDiagram f N).obj T).obj (C,⦋1⦌))) :
    let t := CategoryTheory.Prod.mkHom (𝟙 C) (δ j.succ)
    partials f N T C 1 i ((F).map t x) = (F).map t ((Eₜ) i x) := by
  intro t
  let l := CategoryTheory.Prod.mkHom (𝟙 C) (δ j)
  have h := transport f N (T := T) (S := T) (𝟙 C) (δ j.succ)
    (fun _ => Fin.succAbove_eq_zero_iff (Fin.succ_ne_zero j)) ((F).map t) ((F).map l)
    (transportChart f N T (𝟙 C) _ (δ j) (δ_comp_δ (Fin.zero_le j))) i x
  refine h.trans ?_
  rw [Finset.sum_eq_single i,ite_eq_left (show labels f (𝟙 C) i = i from rfl)]
  · intro k _ hk
    exact ite_eq_right (show labels f (𝟙 C) k ≠ i from hk)
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The cocycle lets the connection be computed before identifying the vertices. -/
private theorem face (i : C.V) (x : (((Adic.pdDiagram f N).obj T).obj (C,⦋0⦌))) :
    (Eₜ) i ((F).map (m₀) x) = (F).map (m₀) ((Dₜ) i x) := by
  let t : Fin 2 → ((C,⦋1⦌) ⟶ (C,⦋2⦌)) := fun j => CategoryTheory.Prod.mkHom (𝟙 C) (δ j.succ)
  let l := CategoryTheory.Prod.mkHom (𝟙 C) (σ (0 : Fin 2))
  let y := (Eₜ) i ((F).map (m₀) x)
  have hc : (m₀) ≫ t 0 = (m₀) ≫ t 1 := Prod.ext rfl (δ_comp_δ_self (i := (1 : Fin 2)))
  have h : (F).map (t 0) y = (F).map (t 1) y := by
    refine (skip f N T C 0 i _).symm.trans (Eq.trans ?_ (skip f N T C 1 i _))
    rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,hc]
  have h0 : t 0 ≫ l = 𝟙 _ := Prod.ext (Category.id_comp _) (δ_comp_σ_succ (i := (0 : Fin 2)))
  have h1 : t 1 ≫ l = (πₜ) ≫ (m₀) := Prod.ext rfl
    (δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := 0) (by decide))
  have he := congrArg ((F).map l) h
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,
    h0,h1,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_comp] at he
  exact he

private theorem scalarProduct (i : C.V) (r : Qₜ) (y : (((Adic.pdDiagram f N).obj T).obj (C,⦋1⦌))) :
    (Eₜ) i (mult f N T C 1 r y) = mult f N T C 1 (deriv f C 1 i r) y +
      mult f N T C 1 r ((Eₜ) i y) := by
  let W : ModuleCat.{u} (Qₜ) := T.obj.obj (op (op (C,⦋1⦌)))
  have hadd (s : Qₜ) (y z : (((Adic.pdDiagram f N).obj T).obj (C,⦋1⦌))) : mult f N T C 1 s (y + z) =
      mult f N T C 1 s y + mult f N T C 1 s z := smul_add s (show W from y) (show W from z)
  induction y using First.induction f N T C 0 with
  | ha _ _ h g => simp only [hadd,map_add,h,g]; abel
  | hg t x =>
    have he (s t : Qₜ) : mult f N T C 1 s (gen f N T C 0 t x) =
        gen f N T C 0 (s*t) x := (mul_smul s t (show W from (F).map (m₁) x)).symm
    rw [he,on_gen,mul,on_gen,he,he,mul_comm t,add_comm (r * deriv f C 1 i t)]
    exact add_smul _ _ (show W from (F).map (m₁) x)

private theorem diag_vertex (j : Fin 2) :
    let t := CategoryTheory.Prod.mkHom (𝟙 C) (δ j)
    t ≫ (πₜ) = 𝟙 (C,⦋0⦌) := by
  intro t
  exact Prod.ext (Category.id_comp _) (Subsingleton.elim _ _)

private theorem diag_apply (j : Fin 2) (x : (((Adic.pdDiagram f N).obj T).obj (C,⦋0⦌))) :
    (F).map (πₜ) ((F).map (CategoryTheory.Prod.mkHom (𝟙 C) (δ j)) x) = x := by
  rw [← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,diag_vertex,CategoryTheory.Functor.map_id]
  rfl

public theorem left_d (i : C.V) (r : Pₜ) :
    deriv f C 1 i ((v₀) r) = (v₀) (deriv f C 0 i r) := by
  rw [natural f (𝟙 C) (δ (1 : Fin 2)) (fun _ => Fin.succAbove_eq_zero_iff (one_ne_zero)),
    Finset.sum_eq_single i,ite_eq_left (show labels f (𝟙 C) i = i from rfl)]
  · intro k _ hk
    exact ite_eq_right (show labels f (𝟙 C) k ≠ i from hk)
  · exact fun h => (h (Finset.mem_univ _)).elim

public theorem leibniz (i : C.V) (r : Pₜ) (x : (((Adic.pdDiagram f N).obj T).obj (C,⦋0⦌))) :
    (Dₜ) i (mult f N T C 0 r x) = mult f N T C 0 (deriv f C 0 i r) x +
      mult f N T C 0 r ((Dₜ) i x) := by
  have he (s : Pₜ) (y : (((Adic.pdDiagram f N).obj T).obj (C,⦋0⦌))) :
      (F).map (m₀) (mult f N T C 0 s y) =
        mult f N T C 1 ((v₀) s) ((F).map (m₀) y) := T.obj.map_smul (m₀).op.op s y
  apply (Function.LeftInverse.injective (diag_apply f N T C 1))
  refine (face f N T C i _).symm.trans ((congrArg ((Eₜ) i) (he r x)).trans ?_)
  refine (scalarProduct f N T C i ((v₀) r) ((F).map (m₀) x)).trans ?_
  refine Eq.trans ?_ (map_add ((F).map (m₀)).hom _ _).symm
  refine congrArg₂ (· + ·) (Eq.trans ?_ (he _ _).symm) (Eq.trans ?_ (he _ _).symm)
  · exact congrArg (fun s => mult f N T C 1 s ((F).map (m₀) x)) (left_d f C i r)
  · exact congrArg (mult f N T C 1 ((v₀) r)) (face f N T C i x)

private theorem spans (i : Fin 2) :
    let V : ModuleCat.{u} (Pₜ) := T.obj.obj (op (op (C,⦋0⦌)))
    let W : ModuleCat.{u} (Qₜ) := T.obj.obj (op (op (C,⦋1⦌)))
    Motion.Spans (M := V) (L := W) (subst f (𝟙 C) (δ i))
      ((F).map (CategoryTheory.Prod.mkHom (𝟙 C) (δ i))) := by
  intro V W
  let := (subst f (𝟙 C) (δ i)).toAlgebra
  let t := CategoryTheory.Prod.mkHom (𝟙 C) (δ i)
  have h := T.property.2 t.op.op
  rw [chartPullback_eq] at h
  obtain ⟨e,he⟩ := DiagonalChart.scalar_extension_tmul (subst f (𝟙 C) (δ i))
    (P := V) (Q := W) (T.obj.map t.op.op) h
  have : Module.Finite (Pₜ) V := (T.property.1 (op (op (C,⦋0⦌)))).1
  have : Module.Projective (Pₜ) V := (T.property.1 (op (op (C,⦋0⦌)))).2
  exact coordinates (R := Pₜ) (S := Qₜ) (M := V) (N := W) (fun x => (F).map t x) e he

private def data :
    let V : ModuleCat.{u} (Pₜ) := T.obj.obj (op (op (C,⦋0⦌)))
    let W : ModuleCat.{u} (Qₜ) := T.obj.obj (op (op (C,⦋1⦌)))
    Motion.PairData (Pₜ) (Qₜ) V W C.V := by
  intro V W
  refine
    { a := v₀
      b := v₁
      diag := diagₜ
      c := ((F).map (m₀)).hom.toAddMonoidHom
      l := ((F).map (m₁)).hom.toAddMonoidHom
      π := ((F).map (πₜ)).hom.toAddMonoidHom
      ca := T.obj.map_smul (m₀).op.op
      pd := T.obj.map_smul (πₜ).op.op
      pc := diag_apply f N T C 1
      pl := diag_apply f N T C 0
      spansC := spans f N T C 1
      spansL := spans f N T C 0
      D := deriv f C 0
      D₀ := deriv f C 1
      D₁ := Pair.right f C
      mul := Pair.right_mul f C
      hmul := ?_
      const := Pair.right_constant f C
      comm := Pair.right_comm f C
      E := fun i => ((Eₜ) i).toAddMonoidHom
      conn := fun i => ((Dₜ) i).toAddMonoidHom
      product := scalarProduct f N T C
      commute := (commute f N T C 0).choose_spec.2.1
      constL := constGen f N T C 0
      face := face f N T C
      fixed := ?_
      leibniz := leibniz f N T C }
  · intro i t r
    rw [mul,constant f 0 C i,mul_zero,zero_add,mul_comm]
  · intro y h
    exact (ConcreteCategory.congr_hom ((F).map_comp (πₜ) (m₁)).symm y).trans
      ((commute f N T C 0).choose_spec.2.2.2 y h)

public theorem reduce_smul (r : Pₜ) (x : (((Adic.pdDiagram f N).obj T).obj (C,⦋0⦌))) :
    reduce f N T C (mult f N T C 0 r x) = residue f C r • reduce f N T C x := by
  let := (residue f C).toAlgebra
  let V : ModuleCat.{u} (Pₜ) := T.obj.obj (op (op (C,⦋0⦌)))
  change (1 : C.U.left.unop) ⊗ₜ[Pₜ] (r • (show V from x)) =
    residue f C r • ((1 : C.U.left.unop) ⊗ₜ[Pₜ] (show V from x))
  rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one,TensorProduct.smul_tmul',smul_eq_mul,
    mul_one]
  rfl

/-- Transport of the smooth section through the stratification, with its
coordinate integrals on the module of coefficients at a single vertex. -/
public theorem integrals (g : C.U.left.unop →+* (Pₜ))
    (hg : ∀ r, g (chartScalars f C.U r) = completedPDScalars f (C,⦋0⦌) r)
    (hr : ∀ x, residue f C (g x) = x) :
    let V : ModuleCat.{u} (Pₜ) := T.obj.obj (op (op (C,⦋0⦌)))
    letI : Module R₀ V := Module.compHom V (completedPDScalars f (C,⦋0⦌))
    Nonempty (Motion.Integrals R₀ (P := Pₜ) (M := V) (deriv f C 0)
      (fun i => ((Dₜ) i).toAddMonoidHom) (Pair.variableAt f C)
      (g.comp (residue f C)) (fun x => reduce f N T C x = 0)) := by
  intro V
  let W : ModuleCat.{u} (Qₜ) := T.obj.obj (op (op (C,⦋1⦌)))
  let := (completedPDScalars f (C,⦋0⦌)).toAlgebra
  let : Module R₀ V := Module.compHom V (completedPDScalars f (C,⦋0⦌))
  let : IsScalarTower R₀ (Pₜ) V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module R₀ W := Module.compHom W (completedPDScalars f (C,⦋1⦌))
  obtain ⟨s⟩ := Pair.substitutions f C g hg hr
  refine Motion.integrals (R := R₀) (P := Pₜ) (Q := Qₜ) (M := V) (L := W) (data f N T C) (Pair.variableAt f C)
    (g.comp (residue f C)) s (fun k j => (Pair.variable_d f C k j).trans (by split <;> rfl)) (residue f C)
    (fun x => hr _) (V := reduced f N T C) (reduce f N T C) (reduce_smul f N T C) ?_ ?_ ?_
  · intro t y
    exact congrArg (fun s : (Qₜ) => s • (show W from y)) (Adic.scalar_map f (m₁) t).symm
  · exact fun t x => map_smul ((F).map (m₀)).hom t x
  · intro i
    obtain ⟨H,hH,-⟩ := (commute f N T C 0).choose_spec.2.2.1 i
    exact ⟨H,hH⟩

end Masullo.ADIV.UncompletedCoefficientComparison.First
