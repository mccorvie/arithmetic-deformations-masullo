module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.PointSections
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.SequentialPoints_Imports

/-! # Point cochains for a union of representable functors

A positive cocycle has a primitive at each finite stage. Correct each new
primitive by a cocycle so that the primitives agree on restriction. For
degree zero corrections this uses surjectivity of the projections of the
given limit. In higher degrees one can extend a primitive of the correction
arbitrarily and apply the differential.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.SequentialPoints

open CategoryTheory Limits Opposite
section
open AlgebraicTopology
open scoped Simplicial

variable {T : Type 1} [Category.{0} T] {h : T ⥤ Type} {A : T}
  {F : T ⥤ ModuleCat.{0} ℤ}

-- The contraction in DeRham.Representable, here applied at each finite stage.
private def prependPoint (u : h.obj A) (r : ∀ B, h.obj B → (A ⟶ B))
    {n : ℕ} (x : PointCochain h F ⦋n + 1⦌) : PointCochain h F ⦋n⦌ :=
  fun σ y => x (σ.precomp (r _ y)) u

private theorem prependChain_face {n : ℕ} (σ : ComposableArrows T (n + 1)) (g : A ⟶ σ.obj 0)
    (i : Fin (n + 2)) :
    chainMap (SimplexCategory.δ i.succ) (σ.precomp g) =
      (chainMap (SimplexCategory.δ i) σ).precomp (g ≫ chainFirst (SimplexCategory.δ i) σ) := by
  change (SimplexCategory.δ i.succ).toOrderHom.monotone.functor ⋙ σ.precomp g = _
  rw [Masullo.Roos.δ_succ_fin, ← Masullo.Roos.precomp_comp_functor]
  have e : (σ.precomp g).map (homOfLE (Fin.zero_le
      ((SimplexCategory.δ i).toOrderHom 0).succ)) =
      (σ.precomp g).map (homOfLE (Fin.zero_le 1)) ≫
        (σ.precomp g).map (homOfLE (Fin.succ_le_succ_iff.mpr
          (Fin.zero_le ((SimplexCategory.δ i).toOrderHom 0)))) := by
    rw [← CategoryTheory.Functor.map_comp]
    rfl
  exact congrArg (ComposableArrows.precomp (chainMap (SimplexCategory.δ i) σ)) e

private theorem pointValue_congr {n : ℕ} (x : PointCochain h F ⦋n⦌)
    {σ τ : ComposableArrows T n} (e : σ = τ) {B : T}
    (f : σ.obj (Fin.last n) ⟶ B) (g : τ.obj (Fin.last n) ⟶ B) (ef : HEq f g)
    (y : h.obj (σ.obj 0)) (z : h.obj (τ.obj 0)) (ey : HEq y z) :
    F.map f (x σ y) = F.map g (x τ z) := by
  subst τ
  cases ef
  cases ey
  rfl

private theorem pointFace_zero (u : h.obj A) (r : ∀ B, h.obj B → (A ⟶ B))
    (hr : ∀ B y, h.map (r B y) u = y) {n : ℕ} (x : PointCochain h F ⦋n⦌)
    (σ : ComposableArrows T n) (y : h.obj (σ.obj 0)) :
    (show PointCochain h F ⦋n + 1⦌ from (pointCochains h F).δ 0 x)
      (σ.precomp (r _ y)) u = x σ y := by
  let P := σ.precomp (r _ y)
  change F.map (P.map (𝟙 (Fin.last (n+1)))) (x σ (h.map (r _ y) u)) = _
  rw [P.map_id, F.map_id, hr]
  rfl

private theorem pointFace_succ (u : h.obj A) (r : ∀ B, h.obj B → (A ⟶ B))
    (hn : ∀ {B C} (f : B ⟶ C) y, r C (h.map f y) = r B y ≫ f)
    {n : ℕ} (x : PointCochain h F ⦋n + 1⦌)
    (σ : ComposableArrows T (n + 1)) (y : h.obj (σ.obj 0)) (i : Fin (n + 2)) :
    (show PointCochain h F ⦋n + 2⦌ from (pointCochains h F).δ i.succ x)
      (σ.precomp (r _ y)) u =
    (show PointCochain h F ⦋n + 1⦌ from (pointCochains h F).δ i (prependPoint u r x)) σ y := by
  let P := σ.precomp (r _ y)
  let θ := SimplexCategory.δ i
  let φ := SimplexCategory.δ i.succ
  have e := (prependChain_face σ (r _ y) i).trans
    (congrArg (ComposableArrows.precomp (chainMap θ σ)) (hn (chainFirst θ σ) y).symm)
  refine pointValue_congr x e (chainLast φ P) (chainLast θ σ) ?_
    (h.map (chainFirst φ P) u) u ?_
  · have he {a a' b : Fin (n + 3)} (e : a = a') (l : a ≤ b) (l' : a' ≤ b) :
        HEq (P.map (homOfLE l)) (P.map (homOfLE l')) := by
      subst a'
      rfl
    exact he (Fin.succ_succAbove_succ i (Fin.last n)) (Fin.le_last _)
      (Fin.succ_le_succ_iff.mpr (Fin.le_last _))
  · apply heq_of_eq
    change h.map (𝟙 A) u = u
    rw [h.map_id]
    rfl

private theorem pointFace_one (u : h.obj A) (x : PointCochain h F ⦋0⦌)
    (σ : ComposableArrows T 0) (g : A ⟶ σ.obj 0) :
    (show PointCochain h F ⦋1⦌ from (pointCochains h F).δ 1 x) (σ.precomp g) u =
      F.map g (x (ComposableArrows.mk₀ A) u) := by
  have e : chainMap (SimplexCategory.δ 1) (σ.precomp g) = ComposableArrows.mk₀ A :=
    ComposableArrows.ext₀ rfl
  refine pointValue_congr x e (chainLast (SimplexCategory.δ 1) (σ.precomp g)) g
    (heq_of_eq rfl) (h.map (𝟙 A) u) u (heq_of_eq ?_)
  rw [h.map_id]
  rfl

private theorem pointDifferential {n : ℕ} (x : PointCochain h F ⦋n⦌)
    (σ : ComposableArrows T (n + 1)) (y : h.obj (σ.obj 0)) :
    (show PointCochain h F ⦋n + 1⦌ from ((pointComplex h).obj F).d n (n+1) x) σ y =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (show PointCochain h F ⦋n + 1⦌ from (pointCochains h F).δ i x) σ y := by
  let E := pointCochains h F
  let ev : (E.obj ⦋n⦌ ⟶ E.obj ⦋n+1⦌) →+ F.obj (σ.obj (Fin.last (n+1))) :=
    { toFun := fun f => (show PointCochain h F ⦋n+1⦌ from f x) σ y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have e : ((pointComplex h).obj F).d n (n+1) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • E.δ i :=
    CochainComplex.of_d (fun k => E.obj ⦋k⦌) (AlternatingCofaceMapComplex.objD E) n
  refine (congrArg ev e).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_zsmul ev _ _

private theorem pointExact_succ (u : h.obj A) (r : ∀ B, h.obj B → (A ⟶ B))
    (hr : ∀ B y, h.map (r B y) u = y)
    (hn : ∀ {B C} (f : B ⟶ C) y, r C (h.map f y) = r B y ≫ f)
    {n : ℕ} (x : PointCochain h F ⦋n + 1⦌)
    (hx : ((pointComplex h).obj F).d (n+1) (n+2) x = 0) :
    ((pointComplex h).obj F).d n (n+1) (prependPoint u r x) = x := by
  refine funext fun σ => funext fun y => ?_
  let P := σ.precomp (r _ y)
  have hv := (pointDifferential x P u).symm.trans (congrFun (congrFun hx P) u)
  rw [Fin.sum_univ_succ] at hv
  have h₀ := pointFace_zero u r hr x σ y
  have hs := pointFace_succ u r hn x σ y
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ, mul_neg_one,
    neg_zsmul, Finset.sum_neg_distrib, ← sub_eq_add_neg] at hv
  refine (pointDifferential (prependPoint u r x) σ y).trans ?_
  refine Eq.trans ?_ ((sub_eq_zero.mp hv).symm.trans h₀)
  exact Finset.sum_congr rfl fun i _ => congrArg (fun t => (-1 : ℤ) ^ i.val • t) (hs i).symm

private theorem pointExact_zero (u : h.obj A) (r : ∀ B, h.obj B → (A ⟶ B))
    (hr : ∀ B y, h.map (r B y) u = y) (x : PointCochain h F ⦋0⦌)
    (hx : ((pointComplex h).obj F).d 0 1 x = 0)
    (σ : ComposableArrows T 0) (y : h.obj (σ.obj 0)) :
    F.map (r _ y) (x (ComposableArrows.mk₀ A) u) = x σ y := by
  let P := σ.precomp (r _ y)
  have hv := (pointDifferential x P u).symm.trans (congrFun (congrFun hx P) u)
  rw [Fin.sum_univ_two] at hv
  have h₀ := pointFace_zero u r hr x σ y
  have h₁ := pointFace_one u x σ (r _ y)
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    ← sub_eq_add_neg] at hv
  exact h₁.symm.trans ((sub_eq_zero.mp hv).symm.trans h₀)

end

open AlgebraicTopology
open scoped Simplicial
variable {T : Type 1} [Category.{0} T] {h : T ⥤ Type} {F : T ⥤ ModuleCat.{0} ℤ}

/-- An increasing sequence of representable subfunctors exhausting the test points. -/
public structure Stages (h : T ⥤ Type) where
  X : ℕ → T
  u : ∀ n, h.obj (X n)
  inj : ∀ n B, Function.Injective (fun f : X n ⟶ B => h.map f (u n))
  step : ∀ n, X (n+1) ⟶ X n
  fac : ∀ n, h.map (step n) (u (n+1)) = u n
  covers : ∀ B (y : h.obj B), ∃ n, ∃ f : X n ⟶ B, h.map f (u n) = y

namespace Stages
variable (s : Stages h) (F)
local notation "R(" n ")" => coyoneda.obj (op (s.X n))
local notation "C(" P ")" => Functor.obj (pointComplex P) F
local notation "K(" n ")" => Functor.obj (pointComplex (R(n))) F

private def incl (n : ℕ) : R(n) ⟶ h where
  app B := ↾fun f => h.map f (s.u n)
  naturality B D f := by
    apply ConcreteCategory.hom_ext
    intro g
    exact ConcreteCategory.congr_hom (h.map_comp g f) (s.u n)

private def res (n : ℕ) : C(h) ⟶ K(n) := (pointComplexPullback (s.incl n)).app F

private def red (n : ℕ) : K(n+1) ⟶ K(n) :=
  (pointComplexPullback (coyoneda.map (s.step n).op)).app F

private theorem factor (n : ℕ) : s.res F (n+1) ≫ s.red F n = s.res F n := by
  refine HomologicalComplex.Hom.ext (funext fun q => ModuleCat.hom_ext (LinearMap.ext
    fun x => funext fun σ => funext fun f => ?_))
  exact congrArg (x σ) ((ConcreteCategory.congr_hom (h.map_comp (s.step n) f)
    (s.u (n+1))).trans (congrArg (h.map f) (s.fac n)))

private theorem onto (n q : ℕ) : Function.Surjective ((s.res F n).f q) := by
  classical
  intro z
  let y : PointCochain h F ⦋q⦌ := fun σ =>
    Function.extend ((s.incl n).app (σ.obj 0)) (z σ) (fun _ => 0)
  exact ⟨y, funext fun σ => funext fun f =>
    (s.inj n _).extend_apply (z σ) (fun _ => 0) f⟩

private theorem determine (q : ℕ) {x y : (C(h)).X q}
    (e : ∀ n, (s.res F n).f q x = (s.res F n).f q y) : x = y := by
  refine funext fun σ => funext fun p => ?_
  obtain ⟨n, f, rfl⟩ := s.covers _ p
  exact congrFun (congrFun (e n) σ) f

private theorem glue (q : ℕ) (x : ∀ n, (K(n)).X q)
    (hx : ∀ n, (s.red F n).f q (x (n+1)) = x n) :
    ∃ y : (C(h)).X q, ∀ n, (s.res F n).f q y = x n := by
  choose z hz using fun n => s.onto F n q (x n)
  have eq (n m : ℕ) (le : n ≤ m) : (s.res F n).f q (z m) = x n := by
    induction le with
    | refl => exact hz _
    | @step m _ ih =>
      have E (w : (C(h)).X q) :
          (s.res F m).f q w = (s.red F m).f q ((s.res F (m+1)).f q w) :=
        ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (s.factor F m).symm q) w
      have a : (s.res F m).f q (z (m+1)) = (s.res F m).f q (z m) := by
        rw [E, hz, hx, hz]
      suffices ∀ k, k ≤ m → (s.res F k).f q (z (m+1)) = (s.res F k).f q (z m) from
        (this n ‹n ≤ m›).trans ih
      intro k hk
      induction hk using Nat.decreasingInduction with
      | self => exact a
      | of_succ k _ h =>
        rw [← s.factor F k, HomologicalComplex.comp_f]
        exact congrArg ((s.red F k).f q) h
  choose N f hf using s.covers
  let y : PointCochain h F ⦋q⦌ := fun σ p => (z (N _ p)) σ p
  refine ⟨y, fun n => funext fun σ => funext fun g => ?_⟩
  let p := h.map g (s.u n)
  let k := N _ p
  have a := congrFun (congrFun (eq k (max k n) (le_max_left _ _)) σ) (f _ p)
  have b := congrFun (congrFun (hz k) σ) (f _ p)
  have e : (z k) σ p = (z (max k n)) σ p := by
    rw [← hf _ p]
    exact b.trans a.symm
  exact e.trans (congrFun (congrFun (eq n (max k n) (le_max_right _ _)) σ) g)

private theorem at_succ (n q : ℕ) (x : (K(n)).X (q+1)) (hx : (K(n)).d (q+1) (q+2) x = 0) :
    ∃ y, (K(n)).d q (q+1) y = x := by
  refine ⟨_, pointExact_succ (h := R(n)) (A := s.X n) (F := F) (𝟙 _) (fun _ y => y)
    (fun _ y => Category.id_comp y) (fun _ _ => rfl) (n := q) x hx⟩

private def ev (n : ℕ) (x : (K(n)).X 0) : F.obj (s.X n) :=
  x (ComposableArrows.mk₀ (s.X n)) (𝟙 _)

private theorem at_zero (n : ℕ) (x : (K(n)).X 0) (hx : (K(n)).d 0 1 x = 0)
    (σ : ComposableArrows T 0) (f : s.X n ⟶ σ.obj 0) :
    F.map f (s.ev F n x) = x σ f :=
  pointExact_zero (h := R(n)) (A := s.X n) (F := F) (𝟙 _) (fun _ y => y)
    (fun _ y => Category.id_comp y) x hx σ f

private theorem res_d (n q : ℕ) (x : (C(h)).X q) :
    (K(n)).d q (q+1) ((s.res F n).f q x) =
      (s.res F n).f (q+1) ((C(h)).d q (q+1) x) :=
  ConcreteCategory.congr_hom ((s.res F n).comm q (q+1)) x

private theorem red_d (n q : ℕ) (x : (K(n+1)).X q) :
    (K(n)).d q (q+1) ((s.red F n).f q x) =
      (s.red F n).f (q+1) ((K(n+1)).d q (q+1) x) :=
  ConcreteCategory.congr_hom ((s.red F n).comm q (q+1)) x

private theorem red_onto (n q : ℕ) (x : (K(n)).X q) :
    ∃ y, (s.red F n).f q y = x := by
  obtain ⟨y, rfl⟩ := s.onto F n q x
  exact ⟨(s.res F (n+1)).f q y, ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (s.factor F n) q) y⟩

private theorem lift_cycle
    (h0 : ∀ n (x : (K(n)).X 0), (K(n)).d 0 1 x = 0 →
      ∃ y, (C(h)).d 0 1 y = 0 ∧ (s.res F n).f 0 y = x)
    (n q : ℕ) (x : (K(n)).X q) (hx : (K(n)).d q (q+1) x = 0) :
    ∃ y, (K(n+1)).d q (q+1) y = 0 ∧ (s.red F n).f q y = x := by
  cases q with
  | zero =>
    obtain ⟨z, hz, rfl⟩ := h0 n x hx
    refine ⟨(s.res F (n+1)).f 0 z, ?_, ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (s.factor F n) 0) z⟩
    rw [s.res_d F _ 0, hz, map_zero]
  | succ q =>
    obtain ⟨y, rfl⟩ := s.at_succ F n q x hx
    obtain ⟨z, rfl⟩ := s.red_onto F n q y
    exact ⟨(K(n+1)).d q (q+1) z,
      ConcreteCategory.congr_hom ((K(n+1)).d_comp_d q (q+1) (q+2)) z, (s.red_d F n q z).symm⟩

private theorem exact_succ
    (h0 : ∀ n (x : (K(n)).X 0), (K(n)).d 0 1 x = 0 →
      ∃ y, (C(h)).d 0 1 y = 0 ∧ (s.res F n).f 0 y = x)
    (q : ℕ) (x : (C(h)).X (q+1)) (hx : (C(h)).d (q+1) (q+2) x = 0) :
    ∃ y, (C(h)).d q (q+1) y = x := by
  let z := fun n => (s.res F n).f (q+1) x
  have exists_y (n : ℕ) : ∃ y, (K(n)).d q (q+1) y = z n := by
    apply s.at_succ F
    rw [show z n = _ from rfl, s.res_d, hx, map_zero]
  let B := fun n => {y : (K(n)).X q // (K(n)).d q (q+1) y = z n}
  have lift (n : ℕ) (b : B n) : ∃ c : B (n+1), (s.red F n).f q c.val = b.val := by
    obtain ⟨y, hy⟩ := exists_y (n+1)
    have hfac : (s.red F n).f (q+1) (z (n+1)) = z n :=
      ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (s.factor F n) (q+1)) x
    obtain ⟨v, hv, he⟩ := s.lift_cycle F h0 n q (b.val - (s.red F n).f q y)
      (by rw [map_sub, b.property, s.red_d, hy, hfac, sub_self])
    refine ⟨⟨v + y, by rw [map_add, hv, zero_add, hy]⟩, ?_⟩
    exact (map_add ((s.red F n).f q).hom v y).trans ((congrArg (· + _) he).trans (sub_add_cancel _ _))
  choose f hf using lift
  obtain ⟨w, hw⟩ := exists_y 0
  let g : ∀ n, B n := Nat.rec (motive := B) ⟨w, hw⟩ f
  obtain ⟨y, hy⟩ := s.glue F q (fun n => (g n).val) (fun n => hf n (g n))
  refine ⟨y, s.determine F (q+1) (fun n => ?_)⟩
  rw [← s.res_d, hy]
  exact (g n).property

private def value (x : (C(h)).X 0) (n : ℕ) : F.obj (s.X n) :=
  s.ev F n ((s.res F n).f 0 x)

private theorem value_eq (x : (C(h)).X 0) (n : ℕ) :
    s.value F x n = x (ComposableArrows.mk₀ (s.X n)) (s.u n) :=
  congrArg (x (ComposableArrows.mk₀ (s.X n))) (ConcreteCategory.congr_hom
    (h.map_id (s.X n)) (s.u n))

private theorem compatibility (x : (C(h)).X 0) (hx : (C(h)).d 0 1 x = 0) (n : ℕ) :
    F.map (s.step n) (s.value F x (n+1)) = s.value F x n := by
  have hz : (K(n+1)).d 0 1 ((s.res F (n+1)).f 0 x) = 0 := by
    rw [s.res_d F _ 0, hx, map_zero]
  refine (s.at_zero F (n+1) _ hz (ComposableArrows.mk₀ (s.X n)) (s.step n)).trans ?_
  exact (congrArg (x (ComposableArrows.mk₀ (s.X n))) (s.fac n)).trans (s.value_eq F x n).symm

private theorem eq_res (n : ℕ) (x : (C(h)).X 0) (hx : (C(h)).d 0 1 x = 0)
    (y : (K(n)).X 0) (hy : (K(n)).d 0 1 y = 0) (e : s.value F x n = s.ev F n y) :
    (s.res F n).f 0 x = y := by
  have hz : (K(n)).d 0 1 ((s.res F n).f 0 x) = 0 := by rw [s.res_d F n 0, hx, map_zero]
  refine funext fun σ => funext fun f => ?_
  exact (s.at_zero F n _ hz σ f).symm.trans
    ((congrArg (F.map f) e).trans (s.at_zero F n _ hy σ f))

/-- A map from the ordinary limit is a quasi-isomorphism if the projections
are onto and the map reads off these projections at the universal points. -/
public theorem quasiIso {M : ModuleCat.{0} ℤ}
    (a : (CochainComplex.single₀ _).obj (liftModules.obj M) ⟶ C(h))
    (p : ∀ n, M → F.obj (s.X n))
    (sur : ∀ n, Function.Surjective (p n))
    (sep : ∀ x y, (∀ n, p n x = p n y) → x = y)
    (gl : ∀ x : ∀ n, F.obj (s.X n), (∀ n, F.map (s.step n) (x (n+1)) = x n) →
      ∃ z, ∀ n, p n z = x n)
    (ha : ∀ (x : ULift.{1} M) n, (show PointCochain h F ⦋0⦌ from a.f 0 x)
      (ComposableArrows.mk₀ (s.X n)) (s.u n) = p n x.down) :
    QuasiIso a := by
  have hv (x : ULift.{1} M) (n : ℕ) : s.value F (a.f 0 x) n = p n x.down :=
    (s.value_eq F _ n).trans (ha x n)
  have hz (x : ULift.{1} M) : (C(h)).d 0 1 (a.f 0 x) = 0 := by
    have he : a.f 0 ≫ (C(h)).d 0 1 = 0 :=
      (a.comm 0 1).trans ((congrArg (· ≫ a.f 1)
        (HomologicalComplex.single_obj_d (.up ℕ) 0 _ 0 1)).trans zero_comp)
    exact ConcreteCategory.congr_hom he x
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _
      (HomologicalComplex.single_obj_d (.up ℕ) 0 _ 0 0)
      (HomologicalComplex.single_obj_d (.up ℕ) 0 _ 0 1) ((C(h)).shape _ _ (by decide))]
    constructor
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      change (C(h)).d 0 1 x = 0 at hx
      obtain ⟨z, hzz⟩ := gl _ (s.compatibility F x hx)
      refine ⟨ULift.up z, s.determine F 0 (fun m =>
        s.eq_res F m _ (hz _) _ ?_ ((hv _ m).trans (hzz m)))⟩
      rw [s.res_d F m 0, hx, map_zero]
    · apply (ModuleCat.mono_iff_injective (a.f 0)).mpr
      intro x y e
      exact ULift.ext (sep _ _ fun m => (hv x m).symm.trans
        ((congrArg (fun z => s.value F z m) e).trans (hv y m)))
  | succ n =>
    apply (quasiIsoAt_iff_exactAt a (n+1) (CochainComplex.exactAt_succ_single_obj _ _)).mpr
    apply (HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)).mpr
    rw [ShortComplex.moduleCat_exact_iff]
    apply s.exact_succ F _ n
    intro m y hy
    obtain ⟨z, hz'⟩ := sur m (s.ev F m y)
    exact ⟨_, hz (ULift.up z), s.eq_res F m _ (hz _) _ hy ((hv _ m).trans hz')⟩

end Stages

end Masullo.Complete.UncompletedCrystalline.SequentialPoints
