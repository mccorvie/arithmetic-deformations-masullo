module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreFlat
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreWitt
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreTower
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Solving the Witt equation for one monic polynomial

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary construction for the André
flatness argument (BS §§7, 10). Each new polynomial variable supplies one
Witt coordinate. Evaluation in the localization at the parameter witnesses
that every stage and the direct limit have characteristic `p`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open Polynomial Ideal WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

section Localization

private theorem transferChar [CharP A p] {t : A} (ht : IsRegular t)
    {B : Type} [CommRing B] (a : A →+* B) (l : B →+* Localization.Away t) :
    CharP B p := by
  have hi : Function.Injective (algebraMap A (Localization.Away t)) := by
    apply IsLocalization.injectiveₛ (M := Submonoid.powers t)
    rintro _ ⟨n, rfl⟩
    exact ht.pow n
  constructor
  intro m
  rw [← CharP.cast_eq_zero_iff A p]
  constructor
  · intro h
    apply hi
    rw [map_natCast, map_zero, ← map_natCast l, h, map_zero]
  · intro h
    rw [← map_natCast a, h, map_zero]

-- Evaluate the new variable at the image of g divided by the image of r^m.
private theorem extendEval {B L : Type} [CommRing B] [CommRing L] (l : B →+* L)
    (r g : B) (m : ℕ) (hr : IsUnit (l r)) :
    ∃ v : (B[X] ⧸ span {C r ^ m * X - C g}) →+* L,
      ∀ z, v (Ideal.Quotient.mk _ (C z)) = l z := by
  obtain ⟨u, hu⟩ := (hr.pow m).dvd (a := l g)
  have h : span {C r ^ m * X - C g} ≤ RingHom.ker (eval₂RingHom l u) := by
    rw [span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, map_mul, map_pow,
      coe_eval₂RingHom, eval₂_C, eval₂_X, eval₂_C, ← hu, sub_self]
  refine ⟨Ideal.Quotient.lift _ (eval₂RingHom l u) (fun _ hz ↦ RingHom.mem_ker.mp (h hz)),
    fun z ↦ ?_⟩
  rw [Ideal.Quotient.lift_mk, coe_eval₂RingHom, eval₂_C]

private theorem limitEval {R : ℕ → Type} [∀ n, CommRing (R n)]
    (s : ∀ n, R n →+* R (n + 1)) {L : Type} [CommRing L] (l : ∀ n, R n →+* L)
    (hl : ∀ n x, l (n + 1) (s n x) = l n x) :
    Nonempty (DirectLimit R (along s) →+* L) := by
  refine ⟨DirectLimit.Ring.lift _ _ _ l ?_⟩
  intro i j h x
  induction h with
  | refl => rw [alongSelf]; rfl
  | step h ih => rw [alongSucc s h, RingHom.comp_apply, hl, ih]

end Localization

section Construction

private structure Stage (p : ℕ) [Fact p.Prime] (t : A) (n : ℕ) where
  R : Type
  [ring : CommRing R]
  a : A →+* R
  x : R
  y : WittVector p R
  tail : ∀ k ≥ n, y.coeff k = 0
  loc : R →+* Localization.Away t
  unit : IsUnit (loc (a t))

attribute [local instance] Stage.ring

private def initial (p : ℕ) [Fact p.Prime] (t : A) : Stage p t 0 where
  R := A[X]
  a := C
  x := X
  y := 0
  tail := fun k _ ↦ WittVector.zero_coeff p _ k
  loc := eval₂RingHom (algebraMap A _) 0
  unit := by
    rw [coe_eval₂RingHom, eval₂_C]
    exact IsLocalization.Away.algebraMap_isUnit t

variable (F : (WittVector p A)[X]) {t : A} {n : ℕ}

private def rhs (S : Stage p t n) : WittVector p S.R :=
  F.eval₂ (WittVector.map S.a) (teichmuller p S.x) + p * S.y

private def relationIdeal (S : Stage p t n) : Ideal S.R[X] :=
  span {C (S.a t) ^ (p ^ n) * X - C ((rhs F S).coeff n)}

private def advance (S : Stage p t n) : Stage p t (n + 1) :=
  let π := Ideal.Quotient.mk (relationIdeal F S)
  let e := extendEval S.loc (S.a t) ((rhs F S).coeff n) (p ^ n) S.unit
  { R := S.R[X] ⧸ relationIdeal F S
    a := (π.comp C).comp S.a
    x := π (C S.x)
    y := wittInsert (π.comp C) S.y n (π X)
    tail := by
      intro k hk
      rw [wittInsert_apply, ite_eq_right (by omega), ite_eq_right (by omega)]
    loc := e.choose
    unit := (e.choose_spec (S.a t)).symm ▸ S.unit }

private def stages (t : A) : (n : ℕ) → Stage p t n :=
  Nat.rec (initial p t) (fun _ S ↦ advance F S)

private def project (t : A) (n : ℕ) :
    (stages F t n).R[X] →+* (stages F t (n + 1)).R :=
  Ideal.Quotient.mk (relationIdeal F (stages F t n))

variable (t : A)

local notation "S" => stages F t
local notation "D" => (fun n ↦ Stage.R (S n))
local notation "π" => project F t
local notation "s" => (fun n ↦ RingHom.comp (π n) C)

private theorem projectKer (n : ℕ) :
    RingHom.ker (π n) =
      span {C ((S n).a t) ^ (p ^ n) * X - C ((rhs F (S n)).coeff n)} :=
  Ideal.mk_ker (I := relationIdeal F (S n))

private theorem projectLoc (n : ℕ) (x : D n) :
    (S (n + 1)).loc (s n x) = (S n).loc x :=
  (extendEval (S n).loc ((S n).a t) ((rhs F (S n)).coeff n) (p ^ n) (S n).unit).choose_spec x

private theorem projectEquation (n : ℕ) :
    s n ((S n).a t) ^ (p ^ n) * π n X = s n ((rhs F (S n)).coeff n) := by
  have h := (span_singleton_le_iff_mem _).mp (projectKer F t n).ge
  rw [RingHom.mem_ker, map_sub, map_mul, map_pow, sub_eq_zero] at h
  exact h

private theorem nextEquation [CharP A p] (ht : IsRegular t) (n : ℕ) :
    π n (X ^ p + C ((rhs F (S n)).coeff (n + 1))) =
      (rhs F (S (n + 1))).coeff (n + 1) := by
  have : CharP (D (n + 1)) p :=
    transferChar ht (S (n + 1)).a (S (n + 1)).loc
  rw [map_add, map_pow, add_comm (π n X ^ p)]
  exact (wittEvalStep (S n).a (s n) F (S n).x (S n).y n (π n X) (S n).tail).2.symm

end Construction

section Assembly

-- Work with abstract carriers here so the direct limit need not unfold
-- the recursive sequence of quotient rings.
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (π : (n : ℕ) → (R n)[X] →+* R (n + 1))

local notation "s" => (fun n ↦ RingHom.comp (π n) C)
local notation "ι" => DirectLimit.Ring.of R (along s)
local notation "L" => DirectLimit R (along s)

private theorem assemble [CharP A p] (F : (WittVector p A)[X]) (t : A) (ht : IsRegular t)
    (hm : F.Monic) (hd : 0 < F.natDegree) [Nontrivial A]
    (a : ∀ n, A →+* R n) (x : ∀ n, R n) (y : ∀ n, WittVector p (R n))
    (g b : ∀ n, R n) (l : ∀ n, R n →+* Localization.Away t)
    (j : A[X] →+* R 0) (hj : Function.Bijective j) (ha0 : j.comp C = a 0)
    (hg0 : j (F.map WittVector.constantCoeff) = g 0) (hy0 : y 0 = 0)
    (hs : ∀ n, Function.Surjective (π n))
    (hk : ∀ n, RingHom.ker (π n) = span {C (a n t) ^ (p ^ n) * X - C (g n)})
    (ha : ∀ n, a (n + 1) = (s n).comp (a n))
    (hx : ∀ n, x (n + 1) = s n (x n))
    (hy : ∀ n, y (n + 1) = wittInsert (s n) (y n) n (π n X))
    (hl : ∀ n z, l (n + 1) (s n z) = l n z)
    (hg : ∀ n, π n (X ^ p + C (b n)) = g (n + 1))
    (hu : ∀ n, s n (a n t) ^ (p ^ n) * π n X =
      s n ((F.eval₂ (WittVector.map (a n)) (teichmuller p (x n)) + p * y n).coeff n)) :
    ∃ (D : Type) (_ : CommRing D) (_ : CharP D p) (f : A →+* D),
      IsRegular (f t) ∧ (reduction f t).FaithfullyFlat ∧
        ∃ (z : D) (Y : WittVector p D),
          teichmuller p (f t) * Y = F.eval₂ (WittVector.map f) (teichmuller p z) + p * Y := by
  have hd0 : 0 < (F.map WittVector.constantCoeff).natDegree := by
    rw [hm.natDegree_map]
    exact hd
  obtain ⟨hr, w, hw, he⟩ := andreTower p t (F.map WittVector.constantCoeff)
    (fun n ↦ a n t) g b j π ht (hm.map _) (fun _ ↦ hd0) hj
    (DFunLike.congr_fun ha0 t) hg0 hs hk (fun n ↦ (DFunLike.congr_fun (ha n) t).symm) hg
  obtain ⟨v⟩ := limitEval s l hl
  let f := (ι 0).comp (j.comp C)
  refine ⟨L, inferInstance, transferChar ht f v, f, hr, ?_, ι 0 (x 0), ?_⟩
  · have hwf : reduction f t = w :=
      Ideal.Quotient.ringHom_ext (RingHom.ext fun z ↦ (he z).symm)
    exact hwf.symm ▸ hw
  · have : ∀ n, CharP (R n) p := fun n ↦ transferChar ht (a n) (l n)
    refine ⟨WittVector.mk p (fun k ↦ ι (k + 1) (π k X)), ?_⟩
    dsimp only [f]
    rw [ha0]
    exact wittTowerSolution F t a s ha x hx y (fun n ↦ π n X) hy0 hy hu ι
      (fun n ↦ RingHom.ext (ofStep s n))

end Assembly

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary step for adjoining a monic
root. There is a characteristic-`p` extension solving the Witt equation in which
the parameter remains regular and reduction modulo it is faithfully flat. -/
theorem andreSolution [CharP A p] (t : A) (ht : IsRegular t) (hn : ¬ IsUnit t)
    (F : (WittVector p A)[X]) (hm : F.Monic) (hd : 0 < F.natDegree) :
    ∃ (D : Type) (_ : CommRing D) (_ : CharP D p) (f : A →+* D),
      IsRegular (f t) ∧ (reduction f t).FaithfullyFlat ∧
        ∃ (x : D) (Y : WittVector p D),
          teichmuller p (f t) * Y = F.eval₂ (WittVector.map f) (teichmuller p x) + p * Y := by
  have : Nontrivial A := ⟨t, 1, fun h ↦ hn (h.symm ▸ isUnit_one)⟩
  let S := stages F t
  let rings : ∀ n, CommRing (S n).R := fun n ↦ (S n).ring
  exact assemble (R := fun n ↦ (S n).R) (project F t) F t ht hm hd
    (fun n ↦ (S n).a) (fun n ↦ (S n).x) (fun n ↦ (S n).y)
    (fun n ↦ (rhs F (S n)).coeff n) (fun n ↦ (rhs F (S n)).coeff (n + 1))
    (fun n ↦ (S n).loc) (RingHom.id _) Function.bijective_id rfl (wittBase F).symm rfl
    (fun n ↦ Ideal.Quotient.mk_surjective (I := relationIdeal F (S n))) (projectKer F t)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (projectLoc F t) (nextEquation F t ht)
    (projectEquation F t)

end Masullo.Foundations.PrismaticSite.AOmega.Andre
