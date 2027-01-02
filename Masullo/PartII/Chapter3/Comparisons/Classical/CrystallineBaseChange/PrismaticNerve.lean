module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.PrismaticPoints
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.ChaoticNerve

/-! Complete Theorem II.3.8.2.1, p. 208, and BS Construction 4.17, p. 42. Over a bounded prism
(T,(p)) the relative Čech–Alexander diagram of R is the nerve of a weakly initial object in
the category of pointed tests of the formal target of Spec R. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.PrismaticPoints

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Simplicial
open Masullo.Foundations.PrismaticSite

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] (P : BP.{u} p.val)
variable {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

local notation "T" => P.obj.carrier
local notation "H" => P.obj.prism.ideal

section Test

variable {Q : CommAlgCat.{u} P.obj.carrier} (Z : RelativeMark p R Q)

/-- The bounded prism of a relative mark. -/
@[expose] def prismOf : BP.{u} p.val :=
  letI := Z.delta
  ⟨PrismCat.of Z.prism, Z.bounded⟩

/-- The test underlying a relative mark. -/
@[expose] def testOf : Under P :=
  Under.mk (Y := prismOf P Z) (ObjectProperty.homMk
    (letI := Z.delta
     ({ toRingHom := algebraMap T Q
        isDeltaMap := ⟨fun t => (Z.delta_base t).symm⟩
        map_ideal_le := le_of_eq Z.ideal_eq.symm } : Prism.Hom P.obj.prism Z.prism)))

theorem testOf_hom (t : T) : (testOf P Z).hom.hom.toRingHom t = algebraMap T Q t := by rfl

/-- Reduction of a mark at precision n. -/
@[expose] def reduce (n : ℕ) :
    Q →+* (testOf P Z).right.obj.carrier ⧸ testIdeal (testOf P Z).right n :=
  show (testOf P Z).right.obj.carrier →+* _ from Ideal.Quotient.mk (testIdeal (testOf P Z).right n)

theorem reduce_zero (n : ℕ) (x : Q) (hx : x ∈ Ideal.map (algebraMap T Q) H) :
    reduce P Z n x = 0 := by
  let := Z.delta
  have h : x ∈ Z.prism.ideal := (le_of_eq Z.ideal_eq.symm) hx
  exact (Ideal.Quotient.eq_zero_iff_mem (I := testIdeal (testOf P Z).right n)
    (a := (show (testOf P Z).right.obj.carrier from x))).mpr
      ((le_sup_left (a := (testOf P Z).right.obj.prism.ideal)) h)

/-- The residue map of a mark at precision n. -/
@[expose] def residueOf (n : ℕ) :
    R →+* (testOf P Z).right.obj.carrier ⧸ testIdeal (testOf P Z).right n :=
  (Ideal.Quotient.lift (Ideal.map (algebraMap T Q) H) (reduce P Z n) (reduce_zero P Z n)).comp Z.mark

private theorem residueOf_mk (n : ℕ) {r : R} {y : Q} (h : Z.mark r = Ideal.Quotient.mk _ y) :
    residueOf P Z n r = reduce P Z n y := by
  unfold residueOf
  rw [RingHom.comp_apply, h]
  rfl

private theorem spec_comp' {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : Spec.map (CommRingCat.ofHom (g.comp f)) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

theorem residueOf_over (n : ℕ) :
    Spec.map (CommRingCat.ofHom (residueOf P Z n)) ≫ structureMap P R =
      (testMap (testOf P Z).hom n ≫ testProjection P n) ≫ baseMap P n := by
  refine Eq.trans (spec_comp' _ _).symm (Eq.trans ?_
    ((spec_comp' _ _).trans (congrArg (· ≫ baseMap P n) (spec_comp' _ _))))
  refine congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun t => ?_))
  exact residueOf_mk P Z n (Z.over_base t)

/-- The point of the test underlying a relative mark. -/
@[expose] def pointOf : testPoint P (target P R) (testOf P Z) where
  app n := pullback.lift (Spec.map (CommRingCat.ofHom (residueOf P Z n)))
    (testMap (testOf P Z).hom n ≫ testProjection P n) (residueOf_over P Z n)
  over n := pullback.lift_snd _ _ _
  naturality n := by
    refine target_hom_ext P ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (testStep _ n ≫ ·)
        (pullback.lift_fst _ _ _)).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (toSpec_step P R n)).symm
      refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
      refine (spec_comp' _ _).symm.trans
        (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun r => ?_))
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Z.mark r)
      rw [RingHom.comp_apply, residueOf_mk P Z (n + 1) hy.symm, residueOf_mk P Z n hy.symm]
      rfl
    · refine (Category.assoc _ _ _).trans ((congrArg (testStep _ n ≫ ·)
        (pullback.lift_snd _ _ _)).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) ((target P R).cartesian n).w).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ baseStep P n) (pullback.lift_snd _ _ _)).symm
      rw [← Category.assoc, testMap_step, Category.assoc, testProjection_step, Category.assoc]

theorem markHom_pointOf (hc : H = Ideal.span {(p.val : T)}) {r : R} {y : Q}
    (h : Z.mark r = Ideal.Quotient.mk _ y) :
    markHom P R hc (pointOf P Z) r = quot hc (testOf P Z) 0 (Ideal.Quotient.mk _ y) := by
  have e : residue P R (pointOf P Z) 0 = residueOf P Z 0 := by
    refine congrArg CommRingCat.Hom.hom (Spec.map_injective ?_)
    exact (residue_spec P R (pointOf P Z) 0).trans (pullback.lift_fst _ _ _)
  change quot hc _ 0 (residue P R (pointOf P Z) 0 r) = _
  rw [e, residueOf_mk P Z 0 h]
  rfl

variable {U : Under P} (g : Q →+* U.right.obj.carrier)

/-- A map of δ-algebras out of a mark is a map of tests. -/
@[expose] def homOf
    (hb : ∀ t, g (algebraMap P.obj.carrier Q t) = U.hom.hom.toRingHom t)
    (hδ : ∀ y, g (Z.delta.delta y) = U.right.obj.deltaRing.delta (g y)) :
    testOf P Z ⟶ U :=
  Under.homMk (ObjectProperty.homMk
    (letI := Z.delta
     ({ toRingHom := g
        isDeltaMap := ⟨hδ⟩
        map_ideal_le := by
          rw [Z.ideal_eq, Ideal.map_map]
          exact le_of_eq ((congrArg (Ideal.map · H) (RingHom.ext hb)).trans
            U.hom.hom.map_ideal_eq) } : Prism.Hom Z.prism U.right.obj.prism)))
    (by
      apply ObjectProperty.hom_ext
      exact Prism.Hom.ext (RingHom.ext fun t => (Prism.Hom.comp_apply _ _ t).trans (hb t)))

theorem homOf_ring
    (hb : ∀ t, g (algebraMap P.obj.carrier Q t) = U.hom.hom.toRingHom t)
    (hδ : ∀ y, g (Z.delta.delta y) = U.right.obj.deltaRing.delta (g y)) :
    (homOf P Z g hb hδ).right.hom.toRingHom = g := by rfl

theorem homOf_point
    (hb : ∀ t, g (algebraMap P.obj.carrier Q t) = U.hom.hom.toRingHom t)
    (hδ : ∀ y, g (Z.delta.delta y) = U.right.obj.deltaRing.delta (g y))
    (hc : H = Ideal.span {(p.val : T)}) (x : testPoint P (target P R) U)
    (hm : ∀ (r : R) (y : Q), Z.mark r = Ideal.Quotient.mk _ y →
      markHom P R hc x r = quot hc U 0 (Ideal.Quotient.mk _ (g y))) :
    (points P (target P R)).map (homOf P Z g hb hδ) (pointOf P Z) = x := by
  refine point_ext P hc (RingHom.ext fun r => ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Z.mark r)
  exact (markHom_map P hc _ _ r y (markHom_pointOf P Z hc hy.symm)).trans (hm r y hy.symm).symm

theorem test_hom_ext {U : Under P} {a b : testOf P Z ⟶ U}
    (h : ∀ y : Q, a.right.hom.toRingHom y = b.right.hom.toRingHom y) : a = b := by
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext (RingHom.ext h)

end Test

section Nerve

variable (E : RelativeCech p R)

/-- The point of the coefficients in degree a is compatible with all operators. -/
theorem mark_natural {a b : SimplexCategory} (θ : a ⟶ b) (r : R) (y : E.rings.obj a)
    (h : (E.point a).mark r = Ideal.Quotient.mk _ y) :
    (E.point b).mark r = Ideal.Quotient.mk _ ((E.rings.map θ).hom y) := by
  let f := (E.rings.map θ).hom
  let I (c : SimplexCategory) := Ideal.map (algebraMap T (E.rings.obj c)) H
  have hI : I a ≤ (I b).comap f.toRingHom := by
    refine Ideal.map_le_iff_le_comap.mp ?_
    rw [Ideal.map_map]
    exact le_of_eq (congrArg (Ideal.map · H) (RingHom.ext f.commutes))
  let q : (E.rings.obj a ⧸ I a) →+* (E.rings.obj b ⧸ I b) := Ideal.quotientMap (I b) f.toRingHom hI
  let α (t : T ⧸ H) : q ((E.point a).mark (algebraMap (T ⧸ H) R t)) =
      (E.point b).mark (algebraMap (T ⧸ H) R t) := by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    refine (congrArg q ((E.point a).over_base t)).trans (Eq.trans ?_ ((E.point b).over_base t).symm)
    exact congrArg (Ideal.Quotient.mk (I b)) (f.commutes t)
  have hall : ∀ r : R, q ((E.point a).mark r) = (E.point b).mark r := by
    intro r
    have hr : r ∈ Algebra.adjoin (T ⧸ H) (E.generators : Set R) := by
      rw [E.generates]; exact Algebra.mem_top
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      let i : Fin (a.len + 1) × E.generators := (0, ⟨x, hx⟩)
      refine (congrArg q (E.residue a i).symm).trans (Eq.trans ?_ (E.residue b (θ.toOrderHom 0, ⟨x, hx⟩)))
      exact congrArg (Ideal.Quotient.mk (I b)) (E.substitution θ i)
    | algebraMap t => exact α t
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  exact (hall r).symm.trans (congrArg q h)

/-- The operators of the Čech–Alexander diagram, as maps of tests. -/
@[expose] def testMapOf {a b : SimplexCategory} (θ : a ⟶ b) :
    testOf P (E.point a) ⟶ testOf P (E.point b) :=
  homOf P (E.point a) (U := testOf P (E.point b)) (E.rings.map θ).hom.toRingHom
    (E.rings.map θ).hom.commutes (E.natural_delta θ)

/-- The Čech–Alexander diagram as a diagram of tests. -/
@[expose] def testDiag : SimplexCategory ⥤ Under P where
  obj a := testOf P (E.point a)
  map θ := testMapOf P E θ
  map_id a := test_hom_ext P _ fun y => by
    refine (congrArg (fun f => f.hom y) (E.rings.map_id a)).trans ?_
    exact (Prism.Hom.id_apply (testOf P (E.point a)).right.obj.prism y).symm
  map_comp {a b c} θ ψ := test_hom_ext P _ fun y => by
    refine (congrArg (fun f => f.hom y) (E.rings.map_comp θ ψ)).trans ?_
    exact (Prism.Hom.comp_apply (testMapOf P E ψ).right.hom (testMapOf P E θ).right.hom y).symm

/-- The operators preserve the points. -/
theorem testMapOf_point (hc : H = Ideal.span {(p.val : T)})
    {a b : SimplexCategory} (θ : a ⟶ b) :
    (points P (target P R)).map (testMapOf P E θ) (pointOf P (E.point a)) =
      pointOf P (E.point b) :=
  homOf_point P _ _ _ _ hc _ fun r y h => markHom_pointOf P (E.point b) hc (mark_natural P E θ r y h)

/-- Pointed tests, with the variance of ring maps. -/
@[expose] def Pointed (R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) : Type (u + 1) :=
  AsSmall.{u + 1} (points P (target P R)).Elements

instance instSmallCategoryPointed (R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) :
    SmallCategory (Pointed P R) :=
  inferInstanceAs (SmallCategory (AsSmall.{u + 1} (points P (target P R)).Elements))

/-- The nerve of the Čech–Alexander diagram in pointed tests. -/
@[expose] def nerve (hc : H = Ideal.span {(p.val : T)}) :
    SimplexCategory ⥤ Pointed P R where
  obj a := AsSmall.up.{u, u + 1, u + 1}.obj
    ((points P (target P R)).elementsMk (testOf P (E.point a)) (pointOf P (E.point a)))
  map θ := ULift.up (Functor.Elements.homMk (testMapOf P E θ) (testMapOf_point P E hc θ))
  map_id a := ULift.ext (Functor.Elements.hom_ext ((testDiag P E).map_id a))
  map_comp θ ψ := ULift.ext (Functor.Elements.hom_ext ((testDiag P E).map_comp θ ψ))

/-- Maps out of the nerve are the choices of lifts of the generators. -/
theorem exists_test_hom (hc : H = Ideal.span {(p.val : T)})
    (a : SimplexCategory) (U : Under P) (x : testPoint P (target P R) U)
    (v : Fin (a.len + 1) × E.generators → alg P U)
    (hv : ∀ i, Ideal.Quotient.mk _ (v i) = (markOf P hc x).mark i.2.val) :
    ∃ f : testOf P (E.point a) ⟶ U,
      (points P (target P R)).map f (pointOf P (E.point a)) = x ∧
      ∀ i, f.right.hom.toRingHom (E.lifts a i) = v i := by
  obtain ⟨g, ⟨hδ, hg, hm⟩, -⟩ := E.universal a (alg P U) (markOf P hc x) v hv
  exact ⟨homOf P (E.point a) g.hom.toRingHom g.hom.commutes hδ,
    homOf_point P _ _ _ _ hc x fun r y h => hm r y h, hg⟩

/-- The algebra map underlying a map out of the nerve. -/
@[expose] def algHomOf {a : SimplexCategory} {U : Under P} (f : testOf P (E.point a) ⟶ U) :
    E.rings.obj a ⟶ alg P U :=
  let g : E.rings.obj a →ₐ[T] alg P U :=
    { toRingHom := show E.rings.obj a →+* alg P U from f.right.hom.toRingHom
      commutes' := fun t => (Prism.Hom.comp_apply f.right.hom (testOf P (E.point a)).hom.hom t).symm.trans
        (congrArg (fun k : P ⟶ U.right => k.hom.toRingHom t) (Under.w f)) }
  @CommAlgCat.ofHom T _ (E.rings.obj a) (alg P U) _ _ _ _ g

theorem algHomOf_apply {a : SimplexCategory} {U : Under P} (f : testOf P (E.point a) ⟶ U)
    (y : E.rings.obj a) : (algHomOf P E f).hom y = f.right.hom.toRingHom y := by rfl

/-- A map out of the nerve is determined by the images of the lifts. -/
theorem test_hom_unique (hc : H = Ideal.span {(p.val : T)})
    (a : SimplexCategory) {U : Under P} {x : testPoint P (target P R) U}
    {f f' : testOf P (E.point a) ⟶ U}
    (hf : (points P (target P R)).map f (pointOf P (E.point a)) = x)
    (hf' : (points P (target P R)).map f' (pointOf P (E.point a)) = x)
    (h : ∀ i, f.right.hom.toRingHom (E.lifts a i) = f'.right.hom.toRingHom (E.lifts a i)) :
    f = f' := by
  have hm (f : testOf P (E.point a) ⟶ U)
      (hf : (points P (target P R)).map f (pointOf P (E.point a)) = x) (r : R)
      (y : E.rings.obj a) (hy : (E.point a).mark r = Ideal.Quotient.mk _ y) :
      (markOf P hc x).mark r = Ideal.Quotient.mk _ ((algHomOf P E f).hom y) := by
    subst hf
    exact markHom_map P hc f _ r y (markHom_pointOf P _ hc hy)
  have hδ (f : testOf P (E.point a) ⟶ U) (y : E.rings.obj a) :
      (algHomOf P E f).hom ((E.point a).delta.delta y) =
        (markOf P hc x).delta.delta ((algHomOf P E f).hom y) := f.right.hom.isDeltaMap.map_delta y
  have hv (i : Fin (a.len + 1) × E.generators) :
      Ideal.Quotient.mk _ ((algHomOf P E f').hom (E.lifts a i)) = (markOf P hc x).mark i.2.val :=
    (hm f' hf' _ _ (E.residue a i).symm).symm
  have e : algHomOf P E f = algHomOf P E f' :=
    (E.universal a (alg P U) (markOf P hc x) (fun i => (algHomOf P E f').hom (E.lifts a i)) hv).unique
      ⟨hδ f, h, hm f hf⟩ ⟨hδ f', fun _ => rfl, hm f' hf'⟩
  exact test_hom_ext P _ fun y => congrArg (fun g => g.hom y) e

/-- The Čech–Alexander diagram is the nerve of a weakly initial pointed test. -/
theorem nerve_isNerve (hc : H = Ideal.span {(p.val : T)}) :
    ChaoticNerve.IsNerve (nerve P E hc) where
  weak c := by
    let c' := ULift.down c
    let x : testPoint P (target P R) c'.obj := c'.val
    choose w hw using fun r : R => Ideal.Quotient.mk_surjective ((markOf P hc x).mark r)
    obtain ⟨f, hf, -⟩ := exists_test_hom P E hc ⦋0⦌ c'.obj x (fun i => w i.2.val) fun i => hw _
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
    obtain ⟨f, hf, hfl⟩ := exists_test_hom P E hc a c'.obj x
      (fun i => (w i.1).right.hom.toRingHom (E.lifts ⦋0⦌ (0, i.2))) fun i =>
        (markHom_map P hc (w i.1) (pointOf P (E.point ⦋0⦌)) i.2.val _
          (markHom_pointOf P _ hc (E.residue ⦋0⦌ (0, i.2)).symm)).symm.trans
            (congrArg (fun z => markHom P R hc z i.2.val) (hwx i.1))
    refine ⟨ULift.up (Functor.Elements.homMk f hf), fun i => ?_, fun g hg => ?_⟩
    · refine ULift.ext (Functor.Elements.hom_ext ?_)
      change testMapOf P E (ChaoticNerve.vertex a i) ≫ f = w i
      refine test_hom_unique P E hc ⦋0⦌ (x := x) ?_ (hwx i) fun j => ?_
      · exact (Functor.map_comp_apply (points P (target P R)) _ f _).trans
          ((congrArg ((points P (target P R)).map f) (testMapOf_point P E hc _)).trans hf)
      · obtain ⟨j, r⟩ := j
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact (hcomp i f _).trans ((congrArg f.right.hom.toRingHom (hl i r)).trans (hfl (i, r)))
    · refine ULift.ext (Functor.Elements.hom_ext ?_)
      refine test_hom_unique P E hc a (x := x) (ULift.down g).map_val hf fun j => ?_
      obtain ⟨i, r⟩ := j
      have h : testMapOf P E (ChaoticNerve.vertex a i) ≫ (ULift.down g).hom = w i :=
        congrArg (fun z => (ULift.down z).hom) (hg i)
      refine Eq.trans ?_ (hfl (i, r)).symm
      refine (congrArg (ULift.down g).hom.right.hom.toRingHom (hl i r)).symm.trans ?_
      exact (hcomp i _ _).symm.trans (congrArg (fun z => z.right.hom.toRingHom (E.lifts ⦋0⦌ (0, r))) h)

end Nerve

end Masullo.ADIV.PrimeComparison.PrismaticPoints
