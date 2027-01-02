module

public import Masullo.Foundations.PrismaticSite.Basic
public import Masullo.PartII.Chapter3.Comparisons.Classical

/-! Complete Theorem II.3.8.2.1, p. 208, and BS Definition 4.1, p. 36. Over a bounded prism
(T,(p)) a pointed test of the formal target of Spec R is the same as a relative mark of R. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.PrismaticPoints

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti
open Masullo.Foundations.PrismaticSite

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] (P : BP.{u} p.val)

local notation "T" => P.obj.carrier
local notation "H" => P.obj.prism.ideal

/-- The algebra of a test. -/
@[expose] def alg (U : Under P) : CommAlgCat.{u} T := (underAlgebras P).obj U

theorem algebraMap_alg (U : Under P) :
    algebraMap T (alg P U) = U.hom.hom.toRingHom := by rfl

variable {P} in
/-- Every reduction of a test over a crystalline prism is its quotient by p. -/
theorem testIdeal_eq (hc : H = Ideal.span {(p.val : T)}) (U : Under P) (n : ℕ) :
    testIdeal U.right n = Ideal.map U.hom.hom.toRingHom H := by
  have hI : U.right.obj.prism.ideal = Ideal.map U.hom.hom.toRingHom H :=
    U.hom.hom.map_ideal_eq.symm
  unfold testIdeal
  rw [hI]
  refine sup_eq_left.mpr ((Ideal.pow_le_self (Nat.succ_ne_zero n)).trans ?_)
  rw [hc, Ideal.map_span, Set.image_singleton, map_natCast]

variable {P} in
/-- The reductions of a test, as quotients of its algebra. -/
@[expose] def quot (hc : H = Ideal.span {(p.val : T)}) (U : Under P) (n : ℕ) :
    (U.right.obj.carrier ⧸ testIdeal U.right n) ≃+*
      (alg P U ⧸ Ideal.map (algebraMap T (alg P U)) H) :=
  show (U.right.obj.carrier ⧸ testIdeal U.right n) ≃+*
    (U.right.obj.carrier ⧸ Ideal.map U.hom.hom.toRingHom H) from
      Ideal.quotEquivOfEq (testIdeal_eq hc U n)

variable {P} in
theorem quot_mk (hc : H = Ideal.span {(p.val : T)}) (U : Under P) (n : ℕ)
    (y : U.right.obj.carrier) :
    quot hc U n (Ideal.Quotient.mk _ y) =
      Ideal.Quotient.mk (Ideal.map (algebraMap T (alg P U)) H) (y : alg P U) := by rfl

variable (R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))

/-- The structure map of Spec R. -/
@[expose] def structureMap : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (T ⧸ H)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (T ⧸ H) R))

/-- The formal target of Spec R. -/
@[expose] def target : PadicFormalTarget P := PadicFormalTarget.ofScheme P (structureMap P R)

/-- The projection of each precision to Spec R. -/
@[expose] def toSpec (n : ℕ) : (target P R).level n ⟶ Spec (CommRingCat.of R) :=
  pullback.fst (structureMap P R) (baseMap P n)

theorem toSpec_over (n : ℕ) :
    toSpec P R n ≫ structureMap P R = (target P R).proj n ≫ baseMap P n :=
  pullback.condition

theorem toSpec_step (n : ℕ) : (target P R).step n ≫ toSpec P R (n + 1) = toSpec P R n :=
  pullback.lift_fst _ _ _

variable {R} in
theorem target_hom_ext {Z : Scheme.{u}} {n : ℕ} {a b : Z ⟶ (target P R).level n}
    (h : a ≫ toSpec P R n = b ≫ toSpec P R n)
    (h' : a ≫ (target P R).proj n = b ≫ (target P R).proj n) : a = b :=
  pullback.hom_ext h h'

/-- The ring map underlying a point at precision n. -/
@[expose] def residue {U : Under P} (x : testPoint P (target P R) U) (n : ℕ) :
    R →+* U.right.obj.carrier ⧸ testIdeal U.right n :=
  (Spec.preimage (x.app n ≫ toSpec P R n)).hom

theorem residue_spec {U : Under P} (x : testPoint P (target P R) U) (n : ℕ) :
    Spec.map (CommRingCat.ofHom (residue P R x n)) = x.app n ≫ toSpec P R n :=
  Spec.map_preimage _

variable {R}

private theorem spec_injective {A B : Type u} [CommRing A] [CommRing B] {f g : A →+* B}
    (h : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem spec_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : Spec.map (CommRingCat.ofHom (g.comp f)) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

theorem residue_over {U : Under P} (x : testPoint P (target P R) U) (n : ℕ) (t : T) :
    residue P R x n (algebraMap (T ⧸ H) R (Ideal.Quotient.mk _ t)) =
      Ideal.Quotient.mk (testIdeal U.right n) (U.hom.hom.toRingHom t) := by
  let q : (T ⧸ H) →+* U.right.obj.carrier ⧸ testIdeal U.right n :=
    ((Ideal.quotientMap (testIdeal U.right n) U.hom.hom.toRingHom
      (I := testIdeal P n) (Ideal.map_le_iff_le_comap.mp (by
        unfold testIdeal
        rw [Ideal.map_sup, U.hom.hom.map_ideal_eq, Ideal.map_pow, Ideal.map_span,
          Set.image_singleton, map_natCast]))).comp
      (Ideal.Quotient.lift _ (Ideal.Quotient.factor (show H ≤ testIdeal P n from le_sup_left))
        (fun _ hx => killsPower P n hx))).comp (Ideal.Quotient.mk _)
  have h : (residue P R x n).comp (algebraMap (T ⧸ H) R) = q := by
    refine spec_injective ((spec_comp _ _).trans ?_)
    refine (congrArg (· ≫ structureMap P R) (residue_spec P R x n)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (x.app n ≫ ·) (toSpec_over P R n)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ baseMap P n) (x.over n)).trans ?_)
    exact ((spec_comp _ _).trans (congrArg (· ≫ baseMap P n) (spec_comp _ _))).symm
  exact DFunLike.congr_fun h (Ideal.Quotient.mk _ t)

theorem residue_step {U : Under P} (x : testPoint P (target P R) U) (n : ℕ) (r : R) :
    Ideal.Quotient.factor (show testIdeal U.right (n + 1) ≤ testIdeal U.right n from
      sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ _)) _) (residue P R x (n + 1) r) =
      residue P R x n r := by
  have h : (Ideal.Quotient.factor (show testIdeal U.right (n + 1) ≤ testIdeal U.right n from
      sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ _)) _)).comp (residue P R x (n + 1)) =
      residue P R x n := by
    refine spec_injective ((spec_comp _ _).trans ?_)
    refine (congrArg (testStep U.right n ≫ ·) (residue_spec P R x (n + 1))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (x.naturality n)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (x.app n ≫ ·) (toSpec_step P R n)).trans ?_)
    exact (residue_spec P R x n).symm
  exact DFunLike.congr_fun h r

variable (R) in
/-- The residue map of a point, on the quotient by the extended ideal. -/
@[expose] def markHom (hc : H = Ideal.span {(p.val : T)}) {U : Under P}
    (x : testPoint P (target P R) U) :
    R →+* (alg P U ⧸ Ideal.map (algebraMap T (alg P U)) H) :=
  (quot hc U 0).toRingHom.comp (residue P R x 0)

theorem markHom_eq (hc : H = Ideal.span {(p.val : T)}) {U : Under P}
    (x : testPoint P (target P R) U) (n : ℕ) (r : R) :
    markHom P R hc x r = quot hc U n (residue P R x n r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih, ← residue_step P x n r]
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (residue P R x (n + 1) r)
    rw [← hy]
    rfl

/-- A point is determined by its residue map. -/
theorem point_ext (hc : H = Ideal.span {(p.val : T)}) {U : Under P}
    {x y : testPoint P (target P R) U} (h : markHom P R hc x = markHom P R hc y) : x = y := by
  refine testPoint.ext (funext fun n => target_hom_ext P ?_ ((x.over n).trans (y.over n).symm))
  refine (residue_spec P R x n).symm.trans (Eq.trans ?_ (residue_spec P R y n))
  refine congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun r => ?_)
  exact (quot hc U n).injective
    ((markHom_eq P hc x n r).symm.trans ((DFunLike.congr_fun h r).trans (markHom_eq P hc y n r)))

/-- A map of tests acts on the residue map by reduction. -/
theorem markHom_map (hc : H = Ideal.span {(p.val : T)}) {U W : Under P} (f : U ⟶ W)
    (x : testPoint P (target P R) U) (r : R) (y : U.right.obj.carrier)
    (h : markHom P R hc x r = quot hc U 0 (Ideal.Quotient.mk _ y)) :
    markHom P R hc ((points P (target P R)).map f x) r =
      quot hc W 0 (Ideal.Quotient.mk _ (f.right.hom.toRingHom y)) := by
  have e : residue P R ((points P (target P R)).map f x) 0 =
      (Ideal.quotientMap (testIdeal W.right 0) f.right.hom.toRingHom
        (I := testIdeal U.right 0) (Ideal.map_le_iff_le_comap.mp (by
          unfold testIdeal
          rw [Ideal.map_sup, f.right.hom.map_ideal_eq, Ideal.map_pow, Ideal.map_span,
            Set.image_singleton, map_natCast]))).comp (residue P R x 0) := by
    refine spec_injective ((residue_spec P R _ 0).trans ?_)
    refine (Category.assoc (testMap f.right 0) (x.app 0) (toSpec P R 0)).trans ?_
    exact (congrArg (testMap f.right 0 ≫ ·) (residue_spec P R x 0).symm).trans (spec_comp _ _).symm
  have h' : residue P R x 0 r = Ideal.Quotient.mk (testIdeal U.right 0) y :=
    (quot hc U 0).injective h
  change quot hc W 0 (residue P R _ 0 r) = _
  rw [e, RingHom.comp_apply, h']
  rfl

/-- The relative mark of a pointed test. -/
@[expose] def markOf (hc : H = Ideal.span {(p.val : T)}) {U : Under P}
    (x : testPoint P (target P R) U) : RelativeMark p R (alg P U) where
  delta := U.right.obj.deltaRing
  prism := U.right.obj.prism
  bounded := U.right.property
  ideal_eq := U.hom.hom.map_ideal_eq.symm
  delta_base t := (U.hom.hom.isDeltaMap.map_delta t).symm
  mark := markHom P R hc x
  over_base t := (congrArg (quot hc U 0) (residue_over P x 0 t)).trans (quot_mk hc U 0 _)

end Masullo.ADIV.PrimeComparison.PrismaticPoints
