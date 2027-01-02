module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.PrismaticNerve
public import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# Pointed tests of an affine over an arbitrary bounded prism

Complete, Theorem II.3.8.2.1 and Equation (II.3.8.2.4), p. 208, used in Theorem II.3.8.4.1, p. 211;
BS, arXiv:1905.08229v4, Construction 4.17, p. 42. Let `(T, H)` be a bounded prism and `R` an algebra
over `T/H`. A pointed test of the formal target of `Spec R` is a compatible system of points modulo
all powers of `p`. Since the residue ring of a bounded prism is `p`-adically complete, this is the same
as a relative mark, and the relative Čech–Alexander diagram is the nerve of a weakly initial test.

The ideal `H` need not contain `p`, so the result applies in mixed characteristic.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.BoundedPoints

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Simplicial
open Masullo.Foundations.PrismaticSite PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] (P : BP.{u} p.val)

local notation "T" => P.obj.carrier
local notation "H" => P.obj.prism.ideal

section Residue

variable {P} (U : Under P)

theorem extended_ideal : Ideal.map (algebraMap T (alg P U)) H = U.right.obj.prism.ideal :=
  U.hom.hom.map_ideal_eq

/-- The residue ring of a test, as an algebra over the base. -/
@[expose] def residueRing : Type u := alg P U ⧸ Ideal.map (algebraMap T (alg P U)) H

instance instCommRingResidueRing : CommRing (residueRing U) :=
  inferInstanceAs (CommRing (alg P U ⧸ Ideal.map (algebraMap T (alg P U)) H))

/-- The residue ring of a bounded prism is complete for the powers of `p`. -/
theorem residueRing_complete :
    IsAdicComplete (Ideal.span {((p.val : ℕ) : residueRing U)}) (residueRing U) := by
  have h := residue_complete U.right.obj.prism U.right.property
  have key : ∀ I : Ideal U.right.obj.carrier, I = U.right.obj.prism.ideal →
      IsAdicComplete (Ideal.span {((p.val : ℕ) : U.right.obj.carrier ⧸ I)})
        (U.right.obj.carrier ⧸ I) := by
    rintro I rfl
    exact h
  exact key _ (extended_ideal U)

/-- The identity of the underlying ring of a test, as a map out of its algebra over the base. -/
@[expose] def forgetAlg : alg P U →+* U.right.obj.carrier := RingHom.id U.right.obj.carrier

/-- The quotient map onto the residue ring. -/
@[expose] def toResidue : alg P U →+* residueRing U :=
  Ideal.Quotient.mk (Ideal.map (algebraMap T (alg P U)) H)

/-- Reduction of the residue ring at precision `n`. -/
@[expose] def red (n : ℕ) : residueRing U →+* U.right.obj.carrier ⧸ testIdeal U.right n :=
  Ideal.Quotient.lift (Ideal.map (algebraMap T (alg P U)) H)
    ((Ideal.Quotient.mk (testIdeal U.right n)).comp (forgetAlg U)) fun y hy => (Ideal.Quotient.eq_zero_iff_mem
      (I := testIdeal U.right n) (a := forgetAlg U y)).mpr
        (((le_of_eq (extended_ideal U)).trans le_sup_left) hy)

theorem red_mk (n : ℕ) (y : alg P U) :
    red U n (toResidue U y) = Ideal.Quotient.mk (testIdeal U.right n) y := by rfl

private theorem mk_mem (n : ℕ) (y : alg P U) (hy : (y : U.right.obj.carrier) ∈ testIdeal U.right n) :
    toResidue U y ∈ Ideal.span {((p.val : ℕ) : residueRing U)} ^ (n + 1) := by
  let q : U.right.obj.carrier →+* residueRing U :=
    Ideal.Quotient.mk (Ideal.map (algebraMap T (alg P U)) H)
  have h : testIdeal U.right n ≤ Ideal.comap q (Ideal.span {((p.val : ℕ) : residueRing U)} ^ (n + 1)) := by
    refine sup_le ?_ ?_
    · intro z hz
      have hz' : q z = 0 := (Ideal.Quotient.eq_zero_iff_mem
        (I := Ideal.map (algebraMap T (alg P U)) H) (a := (z : alg P U))).mpr
          ((le_of_eq (extended_ideal U).symm) hz)
      rw [Ideal.mem_comap, hz']
      exact zero_mem _
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast]
  exact h hy

/-- The reductions of the residue ring separate its elements. -/
theorem red_ext {a b : residueRing U} (h : ∀ n, red U n a = red U n b) : a = b := by
  have := (residueRing_complete U).toIsHausdorff
  refine (IsHausdorff.eq_iff_smodEq (I := Ideal.span {((p.val : ℕ) : residueRing U)})).mpr fun n => ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (a - b)
  have hy : toResidue U y = a - b := hy
  have hz : red U n (toResidue U y) = 0 := by
    rw [hy]
    exact (map_sub (red U n) a b).trans (sub_eq_zero.mpr (h n))
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  refine Ideal.pow_le_pow_right (Nat.le_succ n) ?_
  have hm := mk_mem U n y ((Ideal.Quotient.eq_zero_iff_mem
    (I := testIdeal U.right n) (a := forgetAlg U y)).mp hz)
  exact (congrArg (· ∈ Ideal.span {((p.val : ℕ) : residueRing U)} ^ (n + 1)) hy).mp hm

/-- From the reduction at precision `n` to the quotient by the power of `p`. -/
private def corner (n : ℕ) : U.right.obj.carrier ⧸ testIdeal U.right n →+*
    residueRing U ⧸ Ideal.span {((p.val : ℕ) : residueRing U)} ^ (n + 1) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp
    (Ideal.Quotient.mk (Ideal.map (algebraMap T (alg P U)) H)))
    (fun y hy => Ideal.Quotient.eq_zero_iff_mem.mpr (mk_mem U n y hy))

private theorem corner_red (n : ℕ) (a : residueRing U) :
    corner U n (red U n a) = Ideal.Quotient.mk _ a := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

private theorem corner_injective (n : ℕ) : Function.Injective (corner U n) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
  let b : residueRing U := Ideal.Quotient.mk (Ideal.map (algebraMap T (alg P U)) H) y
  have hb : b ∈ Ideal.span {((p.val : ℕ) : residueRing U)} ^ (n + 1) :=
    Ideal.Quotient.eq_zero_iff_mem.mp ha
  have hk : Ideal.span {((p.val : ℕ) : residueRing U)} ^ (n + 1) ≤ RingHom.ker (red U n) := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow, map_natCast]
    change Ideal.Quotient.mk (testIdeal U.right n) (((p.val : ℕ) : U.right.obj.carrier) ^ (n + 1)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact le_sup_right (a := U.right.obj.prism.ideal)
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)
  exact hk hb

end Residue

section Mark

variable {P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

private theorem exists_mark {U : Under P} (x : testPoint P (target P R) U) :
    ∃ f : R →+* residueRing U, ∀ n r, red U n (f r) = residue P R x n r := by
  have := residueRing_complete U
  let I := Ideal.span {((p.val : ℕ) : residueRing U)}
  let F (n : ℕ) : R →+* residueRing U ⧸ I ^ n :=
    (Ideal.Quotient.factorPow I (Nat.le_succ n)).comp ((corner U n).comp (residue P R x n))
  have step (n : ℕ) (r : R) : Ideal.Quotient.factorPow I (Nat.le_succ (n + 1))
      (corner U (n + 1) (residue P R x (n + 1) r)) = corner U n (residue P R x n r) := by
    rw [← residue_step P x n r]
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (residue P R x (n + 1) r)
    rw [← hy]
    rfl
  have hF {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow I hmn).comp (F n) = F m := by
    induction n, hmn using Nat.le_induction with
    | base =>
      refine RingHom.ext fun r => ?_
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (F m r)
      rw [RingHom.comp_apply, ← hy]
      rfl
    | succ n hmn ih =>
      rw [← ih]
      refine RingHom.ext fun r => ?_
      have e := step n r
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (corner U (n + 1) (residue P R x (n + 1) r))
      change Ideal.Quotient.factorPow I (hmn.trans (Nat.le_succ n))
          (Ideal.Quotient.factorPow I (Nat.le_succ (n + 1))
            (corner U (n + 1) (residue P R x (n + 1) r))) =
        Ideal.Quotient.factorPow I hmn (Ideal.Quotient.factorPow I (Nat.le_succ n)
          (corner U n (residue P R x n r)))
      rw [← e, ← hy]
      rfl
  refine ⟨IsAdicComplete.liftRingHom I F hF, fun n r => corner_injective U n ?_⟩
  rw [corner_red]
  refine (IsAdicComplete.mk_liftRingHom I F hF (n + 1) r).trans ?_
  exact step n r

variable (P R) in
/-- The residue map of a pointed test, with values in the complete residue ring. -/
def markHom {U : Under P} (x : testPoint P (target P R) U) :
    R →+* (alg P U ⧸ Ideal.map (algebraMap T (alg P U)) H) :=
  (exists_mark x).choose

theorem red_markHom {U : Under P} (x : testPoint P (target P R) U) (n : ℕ) (r : R) :
    red U n (markHom P R x r) = residue P R x n r :=
  (exists_mark x).choose_spec n r

theorem markHom_eq_of {U : Under P} (x : testPoint P (target P R) U) (r : R) (y : alg P U)
    (h : ∀ n, residue P R x n r = Ideal.Quotient.mk (testIdeal U.right n) y) :
    markHom P R x r = Ideal.Quotient.mk _ y :=
  red_ext U fun n => (red_markHom x n r).trans (h n)

variable (P)

/-- A pointed test is determined by its residue map. -/
theorem mark_point_ext {U : Under P} {x y : testPoint P (target P R) U}
    (h : markHom P R x = markHom P R y) : x = y := by
  refine testPoint.ext (funext fun n => target_hom_ext P ?_ ((x.over n).trans (y.over n).symm))
  refine (residue_spec P R x n).symm.trans (Eq.trans ?_ (residue_spec P R y n))
  refine congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun r => ?_)
  exact (red_markHom x n r).symm.trans ((congrArg (red U n) (DFunLike.congr_fun h r)).trans
    (red_markHom y n r))

private theorem spec_injective {A B : Type u} [CommRing A] [CommRing B] {f g : A →+* B}
    (h : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem spec_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : Spec.map (CommRingCat.ofHom (g.comp f)) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

/-- Maps of tests act on residue maps by reduction. -/
theorem markHom_map {U W : Under P} (f : U ⟶ W) (x : testPoint P (target P R) U) (r : R)
    (y : alg P U) (h : markHom P R x r = Ideal.Quotient.mk _ y) :
    markHom P R ((points P (target P R)).map f x) r =
      Ideal.Quotient.mk (Ideal.map (algebraMap T (alg P W)) H) (f.right.hom.toRingHom y) := by
  refine markHom_eq_of _ r _ fun n => ?_
  have e : residue P R ((points P (target P R)).map f x) n =
      (Ideal.quotientMap (testIdeal W.right n) f.right.hom.toRingHom
        (I := testIdeal U.right n) (Ideal.map_le_iff_le_comap.mp (by
          unfold testIdeal
          rw [Ideal.map_sup, f.right.hom.map_ideal_eq, Ideal.map_pow, Ideal.map_span,
            Set.image_singleton, map_natCast]))).comp (residue P R x n) := by
    refine spec_injective ((residue_spec P R _ n).trans ?_)
    refine (Category.assoc (testMap f.right n) (x.app n) (toSpec P R n)).trans ?_
    exact (congrArg (testMap f.right n ≫ ·) (residue_spec P R x n).symm).trans (spec_comp _ _).symm
  have h' : residue P R x n r = Ideal.Quotient.mk (testIdeal U.right n) y :=
    (red_markHom x n r).symm.trans (congrArg (red U n) h)
  rw [e, RingHom.comp_apply]
  exact congrArg _ h'

/-- The relative mark of a pointed test. -/
@[expose] def markOf {U : Under P} (x : testPoint P (target P R) U) : RelativeMark p R (alg P U) where
  delta := U.right.obj.deltaRing
  prism := U.right.obj.prism
  bounded := U.right.property
  ideal_eq := U.hom.hom.map_ideal_eq.symm
  delta_base t := (U.hom.hom.isDeltaMap.map_delta t).symm
  mark := markHom P R x
  over_base t := markHom_eq_of x _ _ fun n => residue_over P x n t

variable {Q : CommAlgCat.{u} P.obj.carrier} (Z : RelativeMark p R Q)

private theorem residueOf_mk (n : ℕ) {r : R} {y : Q} (h : Z.mark r = Ideal.Quotient.mk _ y) :
    residueOf P Z n r = reduce P Z n y := by
  unfold residueOf
  rw [RingHom.comp_apply, h]
  rfl

theorem markHom_pointOf {r : R} {y : Q} (h : Z.mark r = Ideal.Quotient.mk _ y) :
    markHom P R (pointOf P Z) r =
      Ideal.Quotient.mk (Ideal.map (algebraMap T (alg P (testOf P Z))) H) y := by
  refine markHom_eq_of _ r _ fun n => ?_
  have e : residue P R (pointOf P Z) n = residueOf P Z n :=
    spec_injective ((residue_spec P R (pointOf P Z) n).trans (pullback.lift_fst _ _ _))
  rw [e]
  exact residueOf_mk P Z n h

variable {U : Under P} (g : Q →+* U.right.obj.carrier)

theorem homOf_point
    (hb : ∀ t, g (algebraMap P.obj.carrier Q t) = U.hom.hom.toRingHom t)
    (hδ : ∀ y, g (Z.delta.delta y) = U.right.obj.deltaRing.delta (g y)) (x : testPoint P (target P R) U)
    (hm : ∀ (r : R) (y : Q), Z.mark r = Ideal.Quotient.mk _ y →
      markHom P R x r = Ideal.Quotient.mk (Ideal.map (algebraMap T (alg P U)) H) (g y)) :
    (points P (target P R)).map (homOf P Z g hb hδ) (pointOf P Z) = x := by
  refine mark_point_ext P (RingHom.ext fun r => ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Z.mark r)
  exact (markHom_map P (homOf P Z g hb hδ) _ r y (markHom_pointOf P Z hy.symm)).trans (hm r y hy.symm).symm

end Mark

section Nerve

variable {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} (E : RelativeCech p R)

/-- The operators preserve the points. -/
theorem testMapOf_point
    {a b : SimplexCategory} (θ : a ⟶ b) :
    (points P (target P R)).map (testMapOf P E θ) (pointOf P (E.point a)) =
      pointOf P (E.point b) :=
  homOf_point P _ _ _ _ _ fun r y h => markHom_pointOf P (E.point b) (mark_natural P E θ r y h)

/-- The nerve of the Čech–Alexander diagram in pointed tests. -/
@[expose] def nerve :
    SimplexCategory ⥤ Pointed P R where
  obj a := AsSmall.up.{u, u + 1, u + 1}.obj
    ((points P (target P R)).elementsMk (testOf P (E.point a)) (pointOf P (E.point a)))
  map θ := ULift.up (Functor.Elements.homMk (testMapOf P E θ) (testMapOf_point P E θ))
  map_id a := ULift.ext (Functor.Elements.hom_ext ((testDiag P E).map_id a))
  map_comp θ ψ := ULift.ext (Functor.Elements.hom_ext ((testDiag P E).map_comp θ ψ))

/-- Maps out of the nerve are the choices of lifts of the generators. -/
theorem exists_test_hom
    (a : SimplexCategory) (U : Under P) (x : testPoint P (target P R) U)
    (v : Fin (a.len + 1) × E.generators → alg P U)
    (hv : ∀ i, Ideal.Quotient.mk _ (v i) = (markOf P x).mark i.2.val) :
    ∃ f : testOf P (E.point a) ⟶ U,
      (points P (target P R)).map f (pointOf P (E.point a)) = x ∧
      ∀ i, f.right.hom.toRingHom (E.lifts a i) = v i := by
  obtain ⟨g, ⟨hδ, hg, hm⟩, -⟩ := E.universal a (alg P U) (markOf P x) v hv
  exact ⟨homOf P (E.point a) g.hom.toRingHom g.hom.commutes hδ,
    homOf_point P _ _ _ _ x fun r y h => hm r y h, hg⟩

/-- A map out of the nerve is determined by the images of the lifts. -/
theorem test_hom_unique
    (a : SimplexCategory) {U : Under P} {x : testPoint P (target P R) U}
    {f f' : testOf P (E.point a) ⟶ U}
    (hf : (points P (target P R)).map f (pointOf P (E.point a)) = x)
    (hf' : (points P (target P R)).map f' (pointOf P (E.point a)) = x)
    (h : ∀ i, f.right.hom.toRingHom (E.lifts a i) = f'.right.hom.toRingHom (E.lifts a i)) :
    f = f' := by
  have hm (f : testOf P (E.point a) ⟶ U)
      (hf : (points P (target P R)).map f (pointOf P (E.point a)) = x) (r : R)
      (y : E.rings.obj a) (hy : (E.point a).mark r = Ideal.Quotient.mk _ y) :
      (markOf P x).mark r = Ideal.Quotient.mk _ ((algHomOf P E f).hom y) := by
    subst hf
    exact markHom_map P f _ r y (markHom_pointOf P _ hy)
  have hδ (f : testOf P (E.point a) ⟶ U) (y : E.rings.obj a) :
      (algHomOf P E f).hom ((E.point a).delta.delta y) =
        (markOf P x).delta.delta ((algHomOf P E f).hom y) := f.right.hom.isDeltaMap.map_delta y
  have hv (i : Fin (a.len + 1) × E.generators) :
      Ideal.Quotient.mk _ ((algHomOf P E f').hom (E.lifts a i)) = (markOf P x).mark i.2.val :=
    (hm f' hf' _ _ (E.residue a i).symm).symm
  have e : algHomOf P E f = algHomOf P E f' :=
    (E.universal a (alg P U) (markOf P x) (fun i => (algHomOf P E f').hom (E.lifts a i)) hv).unique
      ⟨hδ f, h, hm f hf⟩ ⟨hδ f', fun _ => rfl, hm f' hf'⟩
  exact test_hom_ext P _ fun y => congrArg (fun g => g.hom y) e

/-- The Čech–Alexander diagram is the nerve of a weakly initial pointed test. -/
theorem nerve_isNerve :
    ChaoticNerve.IsNerve (nerve P E) where
  weak c := by
    let c' := ULift.down c
    let x : testPoint P (target P R) c'.obj := c'.val
    choose w hw using fun r : R => Ideal.Quotient.mk_surjective ((markOf P x).mark r)
    obtain ⟨f, hf, -⟩ := exists_test_hom P E ⦋0⦌ c'.obj x (fun i => w i.2.val) fun i => hw _
    exact ⟨ULift.up (Functor.Elements.homMk f hf)⟩
  glue a c v := by
    let c' := ULift.down c
    let x : testPoint P (target P R) c'.obj := c'.val
    let w (i : Fin (a.len + 1)) : testOf P (E.point ⦋0⦌) ⟶ c'.obj := (ULift.down (v i)).hom
    have hwx (i) : (points P (target P R)).map (w i) (pointOf P (E.point ⦋0⦌)) = x :=
      (ULift.down (v i)).map_val
    have hl (i : Fin (a.len + 1)) (r : E.generators) :
        (testMapOf P E (ChaoticNerve.vertex a i)).right.hom.toRingHom (E.lifts ⦋0⦌ (0, r)) =
          E.lifts a (i, r) := E.substitution (ChaoticNerve.vertex a i) (0, r)
    have hcomp (i) (f : testOf P (E.point a) ⟶ c'.obj) (y : E.rings.obj ⦋0⦌) :
        (testMapOf P E (ChaoticNerve.vertex a i) ≫ f).right.hom.toRingHom y =
          f.right.hom.toRingHom
            ((testMapOf P E (ChaoticNerve.vertex a i)).right.hom.toRingHom y) :=
      Prism.Hom.comp_apply f.right.hom (testMapOf P E (ChaoticNerve.vertex a i)).right.hom y
    obtain ⟨f, hf, hfl⟩ := exists_test_hom P E a c'.obj x
      (fun i => (w i.1).right.hom.toRingHom (E.lifts ⦋0⦌ (0, i.2))) fun i =>
        (markHom_map P (w i.1) (pointOf P (E.point ⦋0⦌)) i.2.val _
          (markHom_pointOf P _ (E.residue ⦋0⦌ (0, i.2)).symm)).symm.trans
            (congrArg (fun z => markHom P R z i.2.val) (hwx i.1))
    refine ⟨ULift.up (Functor.Elements.homMk f hf), fun i => ?_, fun g hg => ?_⟩
    · refine ULift.ext (Functor.Elements.hom_ext ?_)
      change testMapOf P E (ChaoticNerve.vertex a i) ≫ f = w i
      refine test_hom_unique P E ⦋0⦌ (x := x) ?_ (hwx i) fun j => ?_
      · exact (Functor.map_comp_apply (points P (target P R)) _ f _).trans
          ((congrArg ((points P (target P R)).map f) (testMapOf_point P E _)).trans hf)
      · obtain ⟨j, r⟩ := j
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact (hcomp i f _).trans ((congrArg f.right.hom.toRingHom (hl i r)).trans (hfl (i, r)))
    · refine ULift.ext (Functor.Elements.hom_ext ?_)
      refine test_hom_unique P E a (x := x) (ULift.down g).map_val hf fun j => ?_
      obtain ⟨i, r⟩ := j
      have h : testMapOf P E (ChaoticNerve.vertex a i) ≫ (ULift.down g).hom = w i :=
        congrArg (fun z => (ULift.down z).hom) (hg i)
      refine Eq.trans ?_ (hfl (i, r)).symm
      refine (congrArg (ULift.down g).hom.right.hom.toRingHom (hl i r)).symm.trans ?_
      exact (hcomp i _ _).symm.trans (congrArg (fun z => z.right.hom.toRingHom (E.lifts ⦋0⦌ (0, r))) h)

end Nerve

end Masullo.ADIV.PrimeComparison.BoundedPoints
