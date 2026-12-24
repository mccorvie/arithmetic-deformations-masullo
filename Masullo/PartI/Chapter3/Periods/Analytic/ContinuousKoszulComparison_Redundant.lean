module

public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Kummer

/-!
# A redundant Kummer label is not a framing coordinate

BMS §9 uses a formally étale frame. The normalized tower here also permits
the label 1. For p = 2 the two choices of its square root give complementary
idempotents. Their exchange by γ rules out a splitting of the kind used
for the framed calculation in that direction.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open Ideal KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued nonZeroDivisors

section Idempotent

private theorem half_root {R : Type} [CommRing R] (h : IsUnit (2 : R)) (x : R)
    (hx : x^2 = 1) : ∃ e : R, IsIdempotentElem e ∧ 2 * e = 1 + x := by
  obtain ⟨e, he⟩ : (2 : R) ∣ 1+x := h.dvd
  refine ⟨e, h.mul_left_cancel (h.mul_left_cancel ?_), he.symm⟩
  calc
    (2 : R) * (2 * (e * e)) = (2*e)^2 := by ring
    _ = 2 * (2 * e) := by rw [← he, add_sq, hx]; ring

private theorem trace_obstruction {M N : Type} [CommRing M] [CommRing N]
    (π : N →+* M) (hp : ¬IsUnit (2 : M)) (f : N →+* N) (x y : N)
    (h : f x + x - 1 = 2*y) (P : N →+ N) (h₁ : P 1 = 1)
    (he : π (P (f x)) = π (P x)) : False := by
  have e := congrArg (fun z => π (P z)) h
  simp only [two_mul, map_sub, map_add, h₁, map_one, he] at e
  apply hp
  apply isUnit_of_dvd_one
  refine ⟨π (P x) - π (P y), ?_⟩
  rw [two_mul]
  linear_combination -e

end Idempotent

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "T" => Completed c b U
local notation "L" => GenericLimit c b U
local notation "W" => WittVector q (PreTilt T q)

private theorem redundant_idempotent (h₂ : q = 2) (i : Fin d) (hi : U i = 1) :
    ∃ e : T, IsIdempotentElem e ∧ completedAction c b U (direction c d i) e + e = 1 := by
  let x := unitRoot c b U 1 i
  have hx : x^2 = 1 := by
    have h := unitRoot_pow c b U 1 i
    rw [pow_one, hi, Units.val_one, map_one] at h
    exact (congrArg (x ^ ·) h₂.symm).trans h
  have hp' : IsUnit (2 : L) := by
    have h := prime_unit c b U
    rwa [h₂, Nat.cast_ofNat] at h
  obtain ⟨e, he, h⟩ := half_root hp' (modelToK c b U 1 x)
    (by rw [← map_pow, hx, map_one])
  have hint : IsIntegral A e := by
    refine ⟨_, Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1), ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, map_one, mul_sub,
      show e * e = e from he, mul_one, sub_self]
  let a : plus c b U := ⟨e, hint⟩
  have ha : (2 : plus c b U) * a = 1 + toPlus c b U 1 x := by
    apply Subtype.ext
    change (2 : L) * e = 1 + (toPlus c b U 1 x).val
    rw [toPlus_val, h]
  have ht : (2 : T) * finish c b U a = 1 + toCompleted c b U 1 x := by
    rw [toCompleted_apply, ← map_one (finish c b U), ← map_add, ← ha, map_mul, map_ofNat]
  have hz : ((direction c d i).val 1 i).val.val = -1 := by
    rw [direction_apply, ite_eq_left rfl]
    apply IsPrimitiveRoot.eq_neg_one_of_two_right
    exact (show q^1 = 2 by rw [pow_one, h₂]) ▸ primitive c 1
  have ht' := congrArg (completedAction c b U (direction c d i)) ht
  rw [map_mul, map_ofNat, map_add, map_one, completedAction_stage] at ht'
  have hneg : finiteTwist c b U 1 ((direction c d i).val 1) x = -x := by
    rw [finiteTwist_root, hz, map_neg, map_one, map_neg, map_one, neg_one_mul]
  rw [hneg, map_neg] at ht'
  have hr : (2 : T) ∈ T⁰ := by
    have hq := completedRegular c b U
    rwa [h₂, Nat.cast_ofNat] at hq
  refine ⟨finish c b U a, IsIdempotentElem.map (show IsIdempotentElem a from
    Subtype.ext he) _, (isRegular_iff_mem_nonZeroDivisors.mpr hr).left ?_⟩
  dsimp only
  rw [mul_add, ht', ht, mul_one]
  ring

variable [Fact ¬IsUnit (p.val : Completed c b U)]

/-- A trace-one class modulo 2 for the redundant direction on the actual
normalized Witt ring. -/
public theorem redundant_trace (h₂ : q = 2) (i : Fin d) (hi : U i = 1) :
    ∃ x y : W, wittAction c b U (direction c d i) x + x - 1 = 2*y := by
  obtain ⟨e, he, ha⟩ := redundant_idempotent c b U h₂ i hi
  let x := WittVector.teichmuller q (PreTilt.constOfIdempotent q he)
  refine ⟨x, ?_⟩
  change (2 : W) ∣ _
  have eq : (q : W) = 2 := (congrArg (fun n : ℕ => (n : W)) h₂).trans (by norm_num)
  rw [← eq, ← mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
    WittVector.sub_coeff_zero, WittVector.add_coeff_zero, WittVector.one_coeff_zero, sub_eq_zero]
  apply PreTilt.ext
  intro n
  rw [map_add, map_one, wittAction_coeff]
  simp only [x, WittVector.teichmuller_coeff_zero, PreTilt.coeff_constOfIdempotent,
    ModP.map_mk, ← map_add]
  exact (congrArg (Ideal.Quotient.mk (span {(q : T)})) ha).trans (map_one _)

/-- A γ-equivariant additive projection fixing 1 cannot have image on
which γ is trivial modulo μ, for the extra direction labelled by 1.
In fact even triviality after applying θ is impossible. -/
public theorem no_redundant_projection (h₂ : q = 2) (i : Fin d) (hi : U i = 1)
    (P : W →+ W) (h₁ : P 1 = 1)
    (he : ∀ x, P (wittAction c b U (direction c d i) x) =
      wittAction c b U (direction c d i) (P x))
    (ht : ∀ x, WittVector.fontaineTheta T q (towerDiff c b U i (P x)) = 0) : False := by
  obtain ⟨x,y,h⟩ := redundant_trace c b U h₂ i hi
  have hu : ¬IsUnit (2 : T) := by
    have hq : ¬IsUnit (q : T) := Fact.out
    rwa [h₂, Nat.cast_ofNat] at hq
  apply trace_obstruction (WittVector.fontaineTheta T q) hu _ _ _ h P h₁
  have e := ht x
  rw [towerDiff_apply, map_sub, sub_eq_zero] at e
  rw [he, e]

/-- In particular the integral summand cannot be a γ-stable retract
containing 1 on which γ acts trivially modulo the cyclotomic element. -/
public theorem no_redundant_integral_splitting (h₂ : q = 2) (i : Fin d) (hi : U i = 1)
    (P : W →+ W) (h₁ : P 1 = 1)
    (he : ∀ x, P (wittAction c b U (direction c d i) x) =
      wittAction c b U (direction c d i) (P x))
    (ht : ∀ x, periodMap q (towerBase c b U) (WittVector.teichmuller q c.ε - 1) ∣
      towerDiff c b U i (P x)) : False := by
  refine no_redundant_projection c b U h₂ i hi P h₁ he fun x => ?_
  obtain ⟨y, hy⟩ := ht x
  rw [hy, map_mul, map_sub, periodMap_teich, map_one, map_sub, map_one,
    WittVector.fontaineTheta_teichmuller, PreTilt.untilt_natural, c.roots.1, map_one,
    sub_self, zero_mul]

section Adjoin

local notation "V" => (Fin.cons (α := fun _ => Aˣ) 1 U)

private def specializeAt (n : ℕ) : Aux(q, c, b, V, n) →+* Aux(q, c, b, U, n) :=
  liftRoots c b V n (base c b U n)
    (Fin.cons 1 fun i => (unitRoot_unit c b U n i).unit) (by
      intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero, Units.val_one, one_pow, map_one]
      | succ i => exact unitRoot_pow c b U n i)

private theorem specialize_base (n : ℕ) (a : A) :
    specializeAt c b U n (base c b V n a) = base c b U n a :=
  liftRoots_base c b V n _ _ _ _

private theorem specialize_root (n : ℕ) (i : Fin (d+1)) :
    specializeAt c b U n (unitRoot c b V n i) =
      Fin.cons (α := fun _ => Aux(q, c, b, U, n)) 1 (unitRoot c b U n) i := by
  rw [specializeAt, liftRoots_root]
  cases i using Fin.cases <;> rfl

private def specializeOne : TowerMap c b V U where
  app n := specializeAt c b U n
  over n := specialize_base c b U n
  natural {m n} l x := by
    induction l with
    | refl => rw [advance_id, advance_id]
    | @step n l ih =>
      have e : (specializeAt c b U (n+1)).comp (advance c b V n.le_succ) =
          (advance c b U n.le_succ).comp (specializeAt c b U n) := by
        apply aux_ext c b V n
        · intro a
          rw [RingHom.comp_apply, advance_base, specialize_base, RingHom.comp_apply,
            specialize_base, advance_base]
        · intro i
          rw [RingHom.comp_apply, advance_root, map_pow, specialize_root, RingHom.comp_apply,
            specialize_root]
          cases i using Fin.cases with
          | zero => rw [Fin.cons_zero, Fin.cons_zero, one_pow, map_one]
          | succ i => rw [Fin.cons_succ, Fin.cons_succ, advance_root]
      rw [← advance_comp c b V l n.le_succ, ← advance_comp c b U l n.le_succ,
        ← RingHom.comp_apply, e, RingHom.comp_apply, ih]

/-- Adjoining the redundant label preserves the nonempty special fibre.
Specialize all of its roots compatibly to 1. -/
public theorem nonunit_cons_one : ¬IsUnit (q : Completed c b V) := by
  intro hu
  have h := hu.map (specializeOne c b U).completed
  rw [map_natCast] at h
  exact (Fact.out : ¬IsUnit (q : T)) h

end Adjoin

section Frame

variable [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

/-- Every admissible list admits an enlargement in the actual frame
index set with the redundant unit and nonempty special fibre. Thus the
trace obstruction occurs already among the permitted enlargements. -/
public theorem exists_redundant_enlargement :
    ∃ t : Set.Ici (F.completedUnits (.period c)), s ≤ t ∧
      ¬IsUnit (q : Completed c (coeff c F) (periodUnits c F t)) ∧
      ∃ i, periodUnits c F t i = 1 := by
  classical
  let t : Set.Ici (F.completedUnits (.period c)) :=
    ⟨insert 1 s.val, Finset.Subset.trans s.property (Finset.subset_insert _ _)⟩
  have h : s ≤ t := Finset.subset_insert _ _
  have one : ∃ i, periodUnits c F t i = 1 := by
    let u : t.val := ⟨1,Finset.mem_insert_self _ _⟩
    refine ⟨t.val.equivFin u, Units.ext ((formalEquiv c F).injective ?_)⟩
    rw [periodUnits_val, Equiv.symm_apply_apply]
    change 1 = (formalEquiv c F) 1
    exact (map_one _).symm
  refine ⟨t,h,?_,one⟩
  let V := Fin.cons (α := fun _ => _) 1 (periodUnits c F s)
  have ex (i : Fin t.val.card) : ∃ j, V j = periodUnits c F t i := by
    have hm : (t.val.equivFin.symm i).val ∈ insert 1 s.val := (t.val.equivFin.symm i).property
    rcases Finset.mem_insert.mp hm with hi | hi
    · refine ⟨0, ?_⟩
      change 1 = periodUnits c F t i
      apply Units.ext
      apply (formalEquiv c F).injective
      rw [Units.val_one, map_one, periodUnits_val, hi, Units.val_one]
    · let u : s.val := ⟨_,hi⟩
      refine ⟨(s.val.equivFin u).succ, ?_⟩
      change periodUnits c F s (s.val.equivFin u) = periodUnits c F t i
      apply Units.ext
      apply (formalEquiv c F).injective
      rw [periodUnits_val, Equiv.symm_apply_apply, periodUnits_val]
  choose j hj using ex
  intro hu
  have he := hu.map (reindex c (coeff c F) (periodUnits c F t) V j hj).completed
  rw [map_natCast] at he
  exact nonunit_cons_one c (coeff c F) (periodUnits c F s) he

end Frame

end Masullo.Foundations.PrismaticSite.AOmega
