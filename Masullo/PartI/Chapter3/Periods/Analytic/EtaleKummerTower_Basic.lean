module

public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Frobenius
import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Basic_Imports

/-!
# Completed pushouts of rings

The universal property is expressed with ring homomorphisms. This avoids
competing scalar structures when two different levels have the same type.
For p = 0 every target is complete and the square is an ordinary pushout.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EtaleKummerTower

open Ideal KummerTorus
open scoped TensorProduct nonZeroDivisors

variable {D A R B T : Type} [CommRing D] [CommRing A] [CommRing R] [CommRing B] [CommRing T]

local notation "Done(" p "," T ")" => IsAdicComplete (span {((p : ℕ) : T)}) T

theorem nil_complete {p k : ℕ} (h : (p : T) ^ k = 0) : Done(p,T) :=
  TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := k) (by
    rw [span_singleton_pow, h, Ideal.span_singleton_eq_bot.mpr rfl, Submodule.bot_smul])

theorem zero_complete (T : Type) [CommRing T] : Done(0,T) :=
  nil_complete (k := 1) (by rw [pow_one, Nat.cast_zero])

section Extension

variable (p : ℕ) [Done(p,T)]

private theorem image_p (u : A →+* T) : (span {(p : A)}).map u = span {(p : T)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

def extendTo (u : A →+* T) : PComp(p, A) →+* T :=
  AdicCompletion.liftOfComplete u (image_p p u).le

theorem extendTo_apply (u : A →+* T) (a : A) :
    extendTo p u (algebraMap A _ a) = u a :=
  AdicCompletion.liftOfComplete_algebraMap u (image_p p u).le a

theorem completion_ext {u v : PComp(p, A) →+* T}
    (h : ∀ a, u (algebraMap A _ a) = v (algebraMap A _ a)) : u = v := by
  refine AdicCompletion.ringHom_ext (J := span {(p : T)})
    (Submodule.fg_span_singleton _) ?_ ?_ (RingHom.ext h)
  all_goals rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, map_natCast,
    image_p]

end Extension

/-- A pushout tested on all p-complete rings. -/
structure Square (p : ℕ) (f : D →+* A) (g : D →+* R) (l : A →+* B) (r : R →+* B) : Prop where
  comm : ∀ x, l (f x) = r (g x)
  lift : ∀ {C : Type} [CommRing C] [Done(p,C)] (u : A →+* C) (v : R →+* C),
    (∀ x, u (f x) = v (g x)) → ∃ w : B →+* C, (∀ a, w (l a) = u a) ∧ ∀ b, w (r b) = v b
  ext : ∀ {C : Type} [CommRing C] [Done(p,C)] {u v : B →+* C},
    (∀ a, u (l a) = v (l a)) → (∀ b, u (r b) = v (r b)) → u = v

namespace Square

variable {p : ℕ} {f : D →+* A} {g : D →+* R} {l : A →+* B} {r : R →+* B}

section Desc

variable [Done(p,T)]

/-- The unique extension of two compatible ring maps. -/
def desc (s : Square p f g l r) (u : A →+* T) (v : R →+* T)
    (h : ∀ x, u (f x) = v (g x)) : B →+* T := (s.lift u v h).choose

theorem left (s : Square p f g l r) (u : A →+* T) (v : R →+* T)
    (h : ∀ x, u (f x) = v (g x)) (a : A) : s.desc u v h (l a) = u a :=
  (s.lift u v h).choose_spec.1 a

theorem right (s : Square p f g l r) (u : A →+* T) (v : R →+* T)
    (h : ∀ x, u (f x) = v (g x)) (b : R) : s.desc u v h (r b) = v b :=
  (s.lift u v h).choose_spec.2 b

end Desc

theorem flip (s : Square p f g l r) : Square p g f r l where
  comm x := (s.comm x).symm
  lift u v h := by
    obtain ⟨w, hw, hw'⟩ := s.lift v u fun x => (h x).symm
    exact ⟨w, hw', hw⟩
  ext hu hv := s.ext hv hu

/-- Cancel the first of two successive completed pushouts. -/
theorem cancel (s : Square p f g l r) {C E : Type} [CommRing C] [CommRing E]
    {i : A →+* C} {j : B →+* E} {a : C →+* E} {b : R →+* E}
    (t : Square p (i.comp f) g a b) (hj : ∀ x, j (l x) = a (i x))
    (hj' : ∀ x, j (r x) = b x) : Square p i l a j where
  comm x := (hj x).symm
  lift u v h := by
    have e (x) : u ((i.comp f) x) = (v.comp r) (g x) := (h (f x)).trans (congrArg v (s.comm x))
    obtain ⟨w, hw, hw'⟩ := t.lift u (v.comp r) e
    refine ⟨w, hw, fun y => DFunLike.congr_fun (show w.comp j = v from s.ext ?_ ?_) y⟩
    · intro x
      rw [RingHom.comp_apply, hj, hw, h]
    · intro x
      rw [RingHom.comp_apply, hj', hw', RingHom.comp_apply]
  ext hu hv := t.ext hu fun x => by rw [← hj', hv]

section Tensor

open Algebra.TensorProduct

variable (p : ℕ) (D A R : Type) [CommRing D] [CommRing A] [CommRing R]
  [Algebra D A] [Algebra D R]

theorem tensor : Square p (algebraMap D A) (algebraMap D R)
    (includeLeftRingHom : A →+* A ⊗[D] R) includeRight.toRingHom where
  comm := by
    intro x
    change algebraMap D A x ⊗ₜ[D] (1 : R) = (1 : A) ⊗ₜ[D] algebraMap D R x
    simpa only [Algebra.smul_def, mul_one] using TensorProduct.smul_tmul (R := D) x (1 : A) (1 : R)
  ext hu hv := ringHom_ext (RingHom.ext hu) (RingHom.ext hv)
  lift := by
    intro C _ _ u v h
    let := (u.comp (algebraMap D A)).toAlgebra
    let u' : A →ₐ[D] C := { u with commutes' := fun _ => rfl }
    let v' : R →ₐ[D] C := { v with commutes' := fun x => (h x).symm }
    refine ⟨(Algebra.TensorProduct.lift u' v' fun _ _ => Commute.all _ _).toRingHom, ?_, ?_⟩
    · intro a
      change Algebra.TensorProduct.lift u' v' _ (a ⊗ₜ[D] 1) = u a
      rw [lift_tmul, map_one, mul_one]
      rfl
    · intro b
      change Algebra.TensorProduct.lift u' v' _ (1 ⊗ₜ[D] b) = v b
      rw [lift_tmul, map_one, one_mul]
      rfl

end Tensor

theorem completed (s : Square p f g l r) : Square p f g ((algebraMap B PComp(p, B)).comp l)
    ((algebraMap B PComp(p, B)).comp r) where
  comm x := congrArg (algebraMap B _) (s.comm x)
  lift u v h := by
    obtain ⟨w, hw, hw'⟩ := s.lift u v h
    exact ⟨extendTo p w, fun a => (extendTo_apply p w _).trans (hw a),
      fun b => (extendTo_apply p w _).trans (hw' b)⟩
  ext := by
    intro C _ _ u v hu hv
    exact completion_ext p (fun x => DFunLike.congr_fun
      (s.ext (u := u.comp (algebraMap B _)) (v := v.comp (algebraMap B _)) hu hv) x)

section Unique

variable [Done(p,B)] [Done(p,T)] {l' : A →+* T} {r' : R →+* T}

def equiv (s : Square p f g l r) (t : Square p f g l' r') : B ≃+* T :=
  RingEquiv.ofRingHom (s.desc l' r' t.comm) (t.desc l r s.comm)
    (t.ext (fun a => by rw [RingHom.comp_apply, left, left, RingHom.id_apply])
      (fun b => by rw [RingHom.comp_apply, right, right, RingHom.id_apply]))
    (s.ext (fun a => by rw [RingHom.comp_apply, left, left, RingHom.id_apply])
      (fun b => by rw [RingHom.comp_apply, right, right, RingHom.id_apply]))

theorem equiv_left (s : Square p f g l r) (t : Square p f g l' r') (a : A) : s.equiv t (l a) = l' a := s.left _ _ _ a
theorem equiv_right (s : Square p f g l r) (t : Square p f g l' r') (b : R) : s.equiv t (r b) = r' b := s.right _ _ _ b

end Unique

end Square

section Tensor

open Algebra.TensorProduct

variable (p : ℕ) (D A R : Type) [CommRing D] [CommRing A] [CommRing R]
  [Algebra D A] [Algebra D R] {l : A →+* B} {r : R →+* B}

theorem Square.finite [Module.Finite D R] [Module.Free D R] [Done(p,A)] [Done(p,B)]
    (s : Square p (algebraMap D A) (algebraMap D R) l r) :
    Square 0 (algebraMap D A) (algebraMap D R) l r := by
  have hc := IsAdicComplete.tensorProduct_of_finite_projective (A := D) (span {(p : A)}) R
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at hc
  let t := Square.tensor p D A R
  let e := t.equiv s
  have el (x) : e (includeLeftRingHom x) = l x := t.equiv_left s x
  have er (y) : e (includeRight y) = r y := t.equiv_right s y
  refine ⟨s.comm, ?_, ?_⟩
  · intro C _ _ u v h
    obtain ⟨w, hw, hw'⟩ := (Square.tensor 0 D A R).lift u v h
    exact ⟨w.comp e.symm.toRingHom,
      fun x => (congrArg w (e.symm_apply_eq.mpr (el x).symm)).trans (hw x),
      fun y => (congrArg w (e.symm_apply_eq.mpr (er y).symm)).trans (hw' y)⟩
  · intro C _ _ u v hu hv
    have he : u.comp e.toRingHom = v.comp e.toRingHom := by
      apply (Square.tensor 0 D A R).ext
      · intro x
        exact (congrArg u (el x)).trans ((hu x).trans (congrArg v (el x).symm))
      · intro y
        exact (congrArg u (er y)).trans ((hv y).trans (congrArg v (er y).symm))
    apply RingHom.ext
    intro b
    obtain ⟨a,rfl⟩ := e.surjective b
    exact DFunLike.congr_fun he a

theorem Square.isPushout [Algebra A B] [Algebra R B] [Algebra D B]
    [IsScalarTower D A B] [IsScalarTower D R B]
    (s : Square 0 (algebraMap D A) (algebraMap D R) (algebraMap A B) (algebraMap R B)) :
    Algebra.IsPushout D A R B := by
  let := zero_complete B
  let := zero_complete (A ⊗[D] R)
  let t := Square.tensor 0 D A R
  let e : A ⊗[D] R ≃ₐ[A] B := AlgEquiv.ofCommutes (t.equiv s) (t.equiv_left s)
  let : Algebra R (A ⊗[D] R) := rightAlgebra
  exact Algebra.IsPushout.of_equiv e (RingHom.ext (t.equiv_right s))

end Tensor

section Chart

variable (p : ℕ) (f : D →+* A) (g : D →+* R)

/-- The p-completion of A ⊗[D] R, with scalar maps f and g. -/
@[expose] def ChartRing : Type :=
  letI := f.toAlgebra
  letI := g.toAlgebra
  PComp(p, A ⊗[D] R)

instance instChartRing : CommRing (ChartRing p f g) :=
  inferInstanceAs (CommRing (letI := f.toAlgebra; letI := g.toAlgebra; PComp(p, A ⊗[D] R)))

instance instChartComplete : Done(p,ChartRing p f g) := by
  let := f.toAlgebra
  let := g.toAlgebra
  exact complete p (A ⊗[D] R)

/-- Structural map from the torus. -/
def toric : A →+* ChartRing p f g :=
  letI := f.toAlgebra
  letI := g.toAlgebra
  (algebraMap (A ⊗[D] R) PComp(p, A ⊗[D] R)).comp Algebra.TensorProduct.includeLeftRingHom

/-- Structural map from the framed algebra. -/
def functions : R →+* ChartRing p f g :=
  letI := f.toAlgebra
  letI := g.toAlgebra
  (algebraMap (A ⊗[D] R) PComp(p, A ⊗[D] R)).comp Algebra.TensorProduct.includeRight.toRingHom

theorem chart : Square p f g (toric p f g) (functions p f g) := by
  let := f.toAlgebra
  let := g.toAlgebra
  exact (Square.tensor p D A R).completed

theorem chart_regular [Fact p.Prime] (hg : g.Etale) (hr : (p : A) ∈ A⁰) :
    (p : ChartRing p f g) ∈ (ChartRing p f g)⁰ := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : Algebra.Etale D R := hg
  exact completion_regular (etale_regular (algebraMap A (A ⊗[D] R))
    (RingHom.etale_algebraMap.mpr inferInstance) hr)

open TauCeti.Perfectoid in
theorem chart_perfectoid [Fact p.Prime] [IsIntegralPerfectoid p A] [Done(p,A)]
    (hg : g.Etale) (hr : (p : A) ∈ A⁰) (a : A) (ha : a ^ p = p) :
    IsIntegralPerfectoid p (ChartRing p f g) := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : Algebra.Etale D R := hg
  exact etale_perfectoid hr a ha (algebraMap A (A ⊗[D] R))
    (RingHom.etale_algebraMap.mpr inferInstance)

/-- Integral tensors span a dense subring, expressed without a topology. -/
theorem chart_induction {P : ChartRing p f g → Prop} (k : ℕ)
    (add : ∀ x y, P x → P y → P (x + y))
    (mul : ∀ a r, P (toric p f g a * functions p f g r))
    (close : ∀ x y, (p : ChartRing p f g) ^ k ∣ x - y → P y → P x) (x) : P x := by
  let := f.toAlgebra
  let := g.toAlgebra
  obtain ⟨y, hy⟩ := approx (S := A ⊗[D] R) p k x
  apply close _ _ hy
  clear hy
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | tmul a r =>
    have e : (a ⊗ₜ[D] (1 : R)) * ((1 : A) ⊗ₜ[D] r) = a ⊗ₜ[D] r := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← e, map_mul]
    exact mul a r

end Chart

section Reduction

scoped notation "ModK(" p ", " k ", " A ")" => A ⧸ Ideal.span {((p : ℕ) : A) ^ (k : ℕ)}

variable (p k : ℕ)

def modMap (f : A →+* B) : ModK(p, k, A) →+* ModK(p, k, B) :=
  Ideal.quotientMap _ f (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, map_pow, map_natCast])

theorem modMap_apply (f : A →+* B) (x : A) : modMap p k f (Ideal.Quotient.mk _ x) =
    Ideal.Quotient.mk _ (f x) := Ideal.quotientMap_mk

private theorem mod_zero (A : Type) [CommRing A] : (p : ModK(p, k, A)) ^ k = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact mem_span_singleton_self _

private def modLift (u : B →+* T) (h : (p : T) ^ k = 0) : ModK(p, k, B) →+* T :=
  Ideal.Quotient.lift _ u (by
    intro b hb
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hb
    rw [map_mul, map_pow, map_natCast, h, zero_mul])

variable {p} {f : D →+* A} {g : D →+* R} {l : A →+* B} {r : R →+* B}

/-- At every finite precision a completed pushout is an ordinary pushout. -/
theorem Square.modulo (s : Square p f g l r) :
    Square 0 (modMap p k f) (modMap p k g) (modMap p k l) (modMap p k r) where
  comm x := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [modMap_apply, s.comm]
  lift := by
    intro C _ _ u v h
    have hz : (p : C) ^ k = 0 := by
      simpa only [map_pow, map_natCast, map_zero] using congrArg u (mod_zero p k A)
    have := nil_complete hz
    obtain ⟨w, hw, hw'⟩ := s.lift (u.comp (Ideal.Quotient.mk _))
      (v.comp (Ideal.Quotient.mk _)) (fun x => h (Ideal.Quotient.mk _ x))
    refine ⟨modLift p k w hz, ?_, ?_⟩
    · intro a
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
      exact hw x
    · intro a
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
      exact hw' x
  ext := by
    intro C _ _ u v hu hv
    have hz : (p : C) ^ k = 0 := by
      simpa only [map_pow, map_natCast, map_zero] using congrArg u (mod_zero p k B)
    have := nil_complete hz
    exact Ideal.Quotient.ringHom_ext (s.ext (fun x => hu (Ideal.Quotient.mk _ x))
      (fun x => hv (Ideal.Quotient.mk _ x)))

/-- Change the presentation of the right-hand algebra and of the common base. -/
theorem Square.reindex {D' R' : Type} [CommRing D'] [CommRing R']
    (s : Square p f g l r) (e : D ≃+* D') (i : R ≃+* R') :
    Square p (f.comp e.symm.toRingHom) ((i.toRingHom.comp g).comp e.symm.toRingHom)
      l (r.comp i.symm.toRingHom) where
  comm x := by simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, i.symm_apply_apply, s.comm]
  lift u v h := by
    obtain ⟨w, hw, hw'⟩ := s.lift u (v.comp i.toRingHom) (fun x => by
      simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e.symm_apply_apply] using h (e x))
    refine ⟨w, hw, fun y => ?_⟩
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hw', i.apply_symm_apply]
  ext hu hv := s.ext hu fun x => by
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, i.symm_apply_apply] using hv (i x)

open Algebra.TensorProduct in
/-- Tensor description of an ordinary pushout. -/
def Square.asTensor (s : Square 0 f g l r) :
    letI := f.toAlgebra
    letI := g.toAlgebra
    B ≃+* A ⊗[D] R :=
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := zero_complete B
  letI := zero_complete (A ⊗[D] R)
  s.equiv (Square.tensor 0 D A R)

/-- On a product from the two factors the finite-precision comparison is
the pure tensor of the reductions, in the indicated presentations. -/
theorem Square.reduction_tmul {D' R' : Type} [CommRing D'] [CommRing R']
    (s : Square p f g l r) (e : ModK(p, k, D) ≃+* D') (i : ModK(p, k, R) ≃+* R')
    (a : A) (b : R) :
    letI := ((modMap p k f).comp e.symm.toRingHom).toAlgebra
    letI := ((i.toRingHom.comp (modMap p k g)).comp e.symm.toRingHom).toAlgebra
    (((s.modulo k).reindex e i).asTensor) (Ideal.Quotient.mk _ (l a * r b)) =
      Ideal.Quotient.mk _ a ⊗ₜ[D'] i (Ideal.Quotient.mk _ b) := by
  let := ((modMap p k f).comp e.symm.toRingHom).toAlgebra
  let := ((i.toRingHom.comp (modMap p k g)).comp e.symm.toRingHom).toAlgebra
  let t := (s.modulo k).reindex e i
  let u := Square.tensor 0 D' ModK(p, k, A) R'
  have := zero_complete ModK(p, k, B)
  have := zero_complete (ModK(p, k, A) ⊗[D'] R')
  have hl : t.asTensor (Ideal.Quotient.mk _ (l a)) =
      Ideal.Quotient.mk _ a ⊗ₜ[D'] (1 : R') := by
    rw [← modMap_apply p k]
    exact t.equiv_left u _
  have hr : t.asTensor (Ideal.Quotient.mk _ (r b)) =
      (1 : ModK(p, k, A)) ⊗ₜ[D'] i (Ideal.Quotient.mk _ b) := by
    have h := t.equiv_right u (i (Ideal.Quotient.mk _ b))
    change t.equiv u (modMap p k r (i.symm (i (Ideal.Quotient.mk _ b)))) = _ at h
    rw [i.symm_apply_apply, modMap_apply] at h
    exact h
  rw [map_mul, map_mul, hl, hr, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end Reduction

end Masullo.Foundations.PrismaticSite.EtaleKummerTower
