module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Closed
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Pairs
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension_Closure

/-!
# Generic fibres and completed localizations of finite products

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5 and Proposition 9.14. The finite levels of the Čech
powers of a Kummer tower are finite products of copies of a level. We show that finite products are
compatible with `p`-completeness, with inverting `p`, with completed localization at a constant
element, and with integral closedness in the generic fibre.

* `splitEquiv`: a criterion for a ring with orthogonal idempotents to be a finite product.
* `pi_complete`, `pi_regular`: completeness and regularity of `p`.
* `genericPi`, `awayPi`: inverting `p` and completed localization.
* `pi_closed`: integral closedness.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open Ideal EnlargedKummer KummerTorus EtaleKummerTower TauCeti TauCeti.Huber LocalizedTower
open scoped nonZeroDivisors

local notation "Done(" p "," T ")" => IsAdicComplete (span {((p : ℕ) : T)}) T

section Criterion

variable {J S S' B : Type} [Finite J] [CommRing S] [CommRing S'] [CommRing B]
  (i : S →+* S') (j : (J → S) →+* B) (d : S' →+* B) (φ : J → B →+* S')

open scoped Classical in
private def glue [Fintype J] (j : (J → S) →+* B) (d : S' →+* B) (x : J → S') : B :=
  ∑ a, j (Pi.single a 1) * d (x a)

open scoped Classical in
private theorem glue_eval [Fintype J] (hd : ∀ a x, φ a (d x) = x)
    (hj : ∀ a x, φ a (j x) = i (x a)) (x : J → S') (a : J) : φ a (glue j d x) = x a := by
  rw [glue, map_sum, Finset.sum_eq_single a]
  · rw [map_mul, hj, hd, Pi.single_eq_same, map_one, one_mul]
  · intro b _ h
    rw [map_mul, hj, Pi.single_eq_of_ne h.symm, map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

open scoped Classical in
private theorem glue_mul [Fintype J] (x y : J → S') : glue j d (x * y) = glue j d x * glue j d y := by
  rw [glue, glue, glue, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [mul_mul_mul_comm, ← map_mul, ← Pi.single_mul, one_mul, ← map_mul, Pi.mul_apply]
  · intro b _ h
    have e : Pi.single a (1 : S) * Pi.single b (1 : S) = (0 : J → S) := by
      funext t
      rcases eq_or_ne t a with rfl | ht
      · rw [Pi.mul_apply, Pi.single_eq_of_ne h.symm, mul_zero, Pi.zero_apply]
      · rw [Pi.mul_apply, Pi.single_eq_of_ne ht, zero_mul, Pi.zero_apply]
    rw [mul_mul_mul_comm, ← map_mul, e, map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

open scoped Classical in
private theorem glue_diag [Fintype J] (hdj : ∀ x, d (i x) = j (fun _ => x)) (x : J → S) :
    glue j d (fun a => i (x a)) = j x := by
  rw [glue]
  refine (Finset.sum_congr rfl fun a _ => ?_).trans ((map_sum j (fun a => Pi.single a (x a)) _).symm.trans
    (congrArg j (Finset.univ_sum_single x)))
  rw [hdj, ← map_mul]
  congr 1
  funext t
  rcases eq_or_ne t a with rfl | ht
  · rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same, one_mul]
  · rw [Pi.mul_apply, Pi.single_eq_of_ne ht, Pi.single_eq_of_ne ht, zero_mul]

/-- A ring `B` under a finite product `J → S`, with a diagonal map from `S'` and with evaluations in
`S'`, is the product `J → S'` if its endomorphisms are determined on `J → S`. -/
def splitEquiv (hd : ∀ a x, φ a (d x) = x) (hj : ∀ a x, φ a (j x) = i (x a))
    (hdj : ∀ x, d (i x) = j (fun _ => x))
    (ext : ∀ u : B →+* B, (∀ x, u (j x) = j x) → u = RingHom.id B) : B ≃+* (J → S') := by
  classical
  let := Fintype.ofFinite J
  let ψ : (J → S') →+* B :=
    { toFun := glue j d
      map_one' := by
        have e := glue_diag i j d hdj 1
        simp only [Pi.one_apply, map_one] at e
        exact e
      map_zero' := by simp only [glue, Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero]
      map_add' := fun x y => by
        simp only [glue, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
      map_mul' := glue_mul j d }
  refine RingEquiv.ofRingHom (RingHom.pi φ) ψ (RingHom.ext fun x => funext fun a =>
    glue_eval i j d φ hd hj x a) (ext _ fun x => ?_)
  have e : RingHom.pi φ (j x) = fun a => i (x a) := funext fun a => hj a x
  exact (congrArg ψ e).trans (glue_diag i j d hdj x)

theorem splitEquiv_apply (hd : ∀ a x, φ a (d x) = x) (hj : ∀ a x, φ a (j x) = i (x a))
    (hdj : ∀ x, d (i x) = j (fun _ => x))
    (ext : ∀ u : B →+* B, (∀ x, u (j x) = j x) → u = RingHom.id B) (x : B) (a : J) :
    splitEquiv i j d φ hd hj hdj ext x a = φ a x := by rfl

end Criterion

section Products

variable (p : ℕ) (J : Type) [Finite J] {S : Type} [CommRing S]

private theorem pi_dvd (n : ℕ) (x : J → S) : (p : J → S) ^ n ∣ x ↔ ∀ a, (p : S) ^ n ∣ x a := by
  constructor
  · rintro ⟨y, rfl⟩ a
    exact ⟨y a, rfl⟩
  · intro h
    choose y hy using h
    exact ⟨y, funext hy⟩

private theorem mem_pow {T : Type} [CommRing T] (n : ℕ) (x y : T) :
    x ≡ y [SMOD (span {(p : T)} ^ n • ⊤ : Submodule T T)] ↔ (p : T) ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton]

/-- A finite product of `p`-complete rings is `p`-complete. -/
theorem pi_complete [Done(p, S)] : Done(p, J → S) where
  haus' x h := funext fun a => by
    refine IsHausdorff.haus (I := span {(p : S)}) inferInstance (x a) fun n => ?_
    have := (pi_dvd p J n _).mp ((mem_pow p n x 0).mp (h n)) a
    exact (mem_pow p n _ _).mpr this
  prec' f h := by
    have h' (a : J) : ∃ L : S, ∀ n, f n a ≡ L [SMOD (span {(p : S)} ^ n • ⊤ : Submodule S S)] :=
      IsPrecomplete.prec (I := span {(p : S)}) inferInstance fun {m _} e =>
        (mem_pow p m _ _).mpr ((pi_dvd p J m _).mp ((mem_pow p m _ _).mp (h e)) a)
    choose L hL using h'
    exact ⟨L, fun n => (mem_pow p n _ _).mpr ((pi_dvd p J n _).mpr fun a =>
      (mem_pow p n _ _).mp (hL a n))⟩

/-- Regularity of `p` passes to products. -/
theorem pi_regular (hS : (p : S) ∈ S⁰) : (p : J → S) ∈ (J → S)⁰ :=
  mem_nonZeroDivisors_iff_left.mpr fun _ h => funext fun a =>
    mem_nonZeroDivisors_iff_left.mp hS _ (congrFun h a)

/-- Inverting `p` commutes with finite products. -/
def genericPi : GenericRing p (J → S) ≃+* (J → GenericRing p S) :=
  splitEquiv (algebraMap S (GenericRing p S)) (algebraMap (J → S) (GenericRing p (J → S)))
    (localMap p _ _ (Pi.constRingHom J S)) (fun a => localMap p _ _ (Pi.evalRingHom (fun _ => S) a))
    (fun a x => DFunLike.congr_fun (f := (localMap p _ _ (Pi.evalRingHom (fun _ => S) a)).comp
      (localMap p (GenericRing p S) (GenericRing p (J → S)) (Pi.constRingHom J S)))
        (g := RingHom.id _) (generic_ext p fun y => by
          rw [RingHom.comp_apply, localMap_apply, localMap_apply]; rfl) x)
    (fun a x => localMap_apply p _ _ _ x) (fun x => localMap_apply p _ _ _ x)
    (fun u h => generic_ext p h)

theorem genericPi_apply (x : GenericRing p (J → S)) (a : J) :
    genericPi p J x a = localMap p _ _ (Pi.evalRingHom (fun _ => S) a) x := by rfl

theorem genericPi_of (x : J → S) (a : J) :
    genericPi p J (algebraMap _ _ x) a = algebraMap S (GenericRing p S) (x a) :=
  localMap_apply p _ _ _ x

/-- Integral closedness in the generic fibre passes to finite products. -/
theorem pi_closed [IsIntegrallyClosedIn S (GenericRing p S)] (hS : (p : S) ∈ S⁰) :
    IsIntegrallyClosedIn (J → S) (GenericRing p (J → S)) := by
  refine isIntegrallyClosedIn_iff.mpr ⟨away_injective _ (pi_regular p J hS), fun {x} hx => ?_⟩
  have h (a : J) : ∃ y : S, algebraMap S (GenericRing p S) y = genericPi p J x a := by
    refine isIntegrallyClosedIn_iff.mp inferInstance |>.2 ?_
    exact hx.map_of_comp_eq (Pi.evalRingHom (fun _ => S) a)
      ((Pi.evalRingHom (fun _ => GenericRing p S) a).comp (genericPi p J).toRingHom)
      (RingHom.ext fun y => (genericPi_of p J y a).symm)
  choose y hy using h
  exact ⟨y, (genericPi p J).injective (funext fun a => (genericPi_of p J y a).trans (hy a))⟩

private def awayDiag (s : S) : AwayRing p s →+* AwayRing p (fun _ : J => s) :=
  awayChange (Pi.constRingHom J S) (toAway_map_unit rfl)

private def awayEval (s : S) (a : J) : AwayRing p (fun _ : J => s) →+* AwayRing p s :=
  awayChange (Pi.evalRingHom (fun _ => S) a) (toAway_map_unit rfl)

private theorem awayDiag_apply (s x : S) :
    awayDiag p J s (toAway p s x) = toAway p _ (fun _ => x) := awayChange_apply _ _ x

private theorem awayEval_apply (s : S) (a : J) (x : J → S) :
    awayEval p J s a (toAway p _ x) = toAway p s (x a) := awayChange_apply _ _ x

/-- Completed localization at a constant element commutes with finite products. -/
def awayPi (s : S) : AwayRing p (fun _ : J => s) ≃+* (J → AwayRing p s) :=
  splitEquiv (toAway p s) (toAway p fun _ : J => s) (awayDiag p J s) (awayEval p J s)
    (fun a x => DFunLike.congr_fun (f := (awayEval p J s a).comp (awayDiag p J s))
      (g := RingHom.id _) (away_ext fun y => by
        rw [RingHom.comp_apply, awayDiag_apply, awayEval_apply, RingHom.id_apply]) x)
    (awayEval_apply p J s) (awayDiag_apply p J s) (fun _ h => away_ext h)

theorem awayPi_of (s : S) (x : J → S) (a : J) :
    awayPi p J s (toAway p _ x) a = toAway p s (x a) := awayEval_apply p J s a x

end Products

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
