module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTrace_Analytic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Algebra.Polynomial.Lifts
import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Affinoid
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Sheafy
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.FiniteAlgebra
import TauCeti.RingTheory.Huber.TensorProduct.Finite.Etale
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-!
# Generic fibres of the uncompleted trace square

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.10, pp. 36–37.
We work before completion. A finite list of coefficients and a single
equality suffice to descend an integral equation.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity TowerGeometry
open TensorProduct

section Localization

variable {A S : Type} [CommRing A] [CommRing S] (p : ℕ)
local notation "Loc" R:max => Localization.Away (p : R)

private theorem unitLoc (A : Type) [CommRing A] : IsUnit (p : Loc A) := by
  rw [← map_natCast (algebraMap A (Loc A))]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- The homomorphism on generic fibres induced by an integral restriction. -/
def genericMap (f : A →+* S) : Loc A →+* Loc S :=
  IsLocalization.Away.lift (p : A) (g := (algebraMap S (Loc S)).comp f)
    (by rw [map_natCast]; exact unitLoc p S)

/-- Compatibility with both localization maps. -/
theorem genericMap_apply (f : A →+* S) (x : A) :
    genericMap p f (algebraMap A (Loc A) x) = algebraMap S (Loc S) (f x) :=
  IsLocalization.Away.lift_eq _ _ _

end Localization

section Systems

open Polynomial

variable {I : Type} [SmallCategory I] [IsCofiltered I] {p : ℕ}
  {A : Type} [CommRing A]

local notation "Loc" R:max => Localization.Away (p : R)

private structure Levels (I : Type) [SmallCategory I] (p : ℕ) (A : Type) [CommRing A] where
  O : I → CommRingCat.{0}
  K : I → CommRingCat.{0}
  inc (i : I) : O i →+* K i
  inj (i : I) : Function.Injective (inc i)
  unit (i : I) : IsUnit (p : K i)
  clear (i : I) (x : K i) : ∃ (n : ℕ) (y : O i), x * (p : K i) ^ n = inc i y
  closed (i : I) (x : K i) : (inc i).IsIntegralElem x → ∃ y, inc i y = x
  toLimit (i : I) : O i →+* A
  res {i j : I} (r : j ⟶ i) : O i →+* O j
  pull {i j : I} (r : j ⟶ i) : K i →+* K j
  comm {i j : I} (r : j ⟶ i) (y : O i) : pull r (inc i y) = inc j (res r y)
  compat {i j : I} (r : j ⟶ i) (y : O i) : toLimit j (res r y) = toLimit i y
  rep (x : A) : ∃ i, x ∈ Set.range (toLimit i)
  later {i : I} (x y : O i) : toLimit i x = toLimit i y → ∃ (j : I) (r : j ⟶ i), res r x = res r y

namespace Levels


private theorem injective (F : Levels I p A) : Function.Injective (algebraMap A (Loc A)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (p : A)) (Loc A) x).mp hx
  obtain ⟨i, y, rfl⟩ := F.rep x
  obtain ⟨j, r, hr⟩ := F.later ((p : F.O i) ^ n * y) 0 (by
    rw [map_mul, map_pow, map_natCast, map_zero]; exact hn)
  rw [← F.compat r, ← map_zero (F.toLimit j)]
  apply congrArg
  apply F.inj j
  apply ((F.unit j).pow n).mul_right_inj.mp
  have h := congrArg (F.inc j) hr
  simpa only [map_mul, map_pow, map_natCast, map_zero, mul_zero] using h

private theorem loc (F : Levels I p A) (i : I) :
    letI := (F.inc i).toAlgebra
    IsLocalization.Away (p : F.O i) (F.K i) := by
  let := (F.inc i).toAlgebra
  apply IsLocalization.Away.mk
  · rw [map_natCast]; exact F.unit i
  · rw [map_natCast]; exact F.clear i
  · intro a b h
    exact ⟨0, congrArg _ (F.inj i h)⟩

private def send (F : Levels I p A) (i : I) : F.K i →+* Loc A :=
  letI := (F.inc i).toAlgebra
  letI := F.loc i
  IsLocalization.Away.lift (p : F.O i) (g := (algebraMap A (Loc A)).comp (F.toLimit i))
    (by rw [map_natCast]; exact unitLoc p A)

private theorem onInc (F : Levels I p A) (i : I) (x : F.O i) :
    F.send i (F.inc i x) = algebraMap A (Loc A) (F.toLimit i x) := by
  let := (F.inc i).toAlgebra
  let := F.loc i
  exact IsLocalization.Away.lift_eq (S := F.K i) (p : F.O i)
    (g := (algebraMap A (Loc A)).comp (F.toLimit i)) (by rw [map_natCast]; exact unitLoc p A) x

private theorem ext (F : Levels I p A) {T : Type} [CommRing T] (i : I) {f g : F.K i →+* T}
    (h : ∀ x, f (F.inc i x) = g (F.inc i x)) : f = g := by
  let := (F.inc i).toAlgebra
  let := F.loc i
  exact IsLocalization.ringHom_ext (Submonoid.powers (p : F.O i)) (RingHom.ext h)

private theorem send_pull (F : Levels I p A) {i j : I} (r : j ⟶ i) (z : F.K i) :
    F.send j (F.pull r z) = F.send i z := by
  have h : (F.send j).comp (F.pull r) = F.send i := F.ext i fun x => by
    rw [RingHom.comp_apply, F.comm, F.onInc, F.compat, F.onInc]
  exact DFunLike.congr_fun h z

private theorem liftElem (F : Levels I p A) (z : Loc A) : ∃ i, z ∈ Set.range (F.send i) := by
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (p : A) z
  rw [map_natCast] at hx
  obtain ⟨i, y, rfl⟩ := F.rep x
  let u := ((F.unit i).pow n).unit
  refine ⟨i, F.inc i y * ↑u⁻¹, ((unitLoc p A).pow n).mul_left_inj.mp ?_⟩
  rw [hx, ← F.onInc, ← map_natCast (F.send i), ← map_pow, ← map_mul, mul_assoc]
  change F.send i (F.inc i y * (↑u⁻¹ * ↑u)) = _
  rw [Units.inv_mul, mul_one]

private theorem kill (F : Levels I p A) {i : I} (z : F.K i) (hz : F.send i z = 0) :
    ∃ (j : I) (r : j ⟶ i), F.pull r z = 0 := by
  obtain ⟨n, y, hy⟩ := F.clear i z
  obtain ⟨j, r, hr⟩ := F.later y 0 (F.injective (by
    rw [← F.onInc, ← hy, map_mul, hz, zero_mul, map_zero, map_zero]))
  refine ⟨j, r, ((F.unit j).pow n).mul_left_inj.mp ?_⟩
  rw [zero_mul, ← map_natCast (F.pull r), ← map_pow, ← map_mul, hy, F.comm, hr, map_zero, map_zero]

private theorem collect {T : Type} [CommRing T] {D : I → CommRingCat.{0}}
    (f : ∀ i, D i →+* T) (h : ∀ x, ∃ i, x ∈ Set.range (f i))
    (k : ∀ {i j}, (j ⟶ i) → Set.range (f i) ⊆ Set.range (f j)) (s : Finset T) (i : I) :
    ∃ (j : I) (_ : j ⟶ i), (s : Set T) ⊆ Set.range (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨i, 𝟙 _, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨j, r, hj⟩ := ih
    obtain ⟨l, hl⟩ := h a
    refine ⟨IsCofiltered.min j l, IsCofiltered.minToLeft j l ≫ r, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨k (IsCofiltered.minToRight j l) hl, hj.trans (k (IsCofiltered.minToLeft j l))⟩

private theorem integrallyClosed (F : Levels I p A) (z : Loc A) (hz : IsIntegral A z) :
    ∃ x, algebraMap A (Loc A) x = z := by
  classical
  obtain ⟨i, y, rfl⟩ := F.liftElem z
  obtain ⟨P, hm, he⟩ := hz
  obtain ⟨j, r, hj⟩ := collect F.toLimit F.rep (fun {_ _} t _ ⟨x, hx⟩ =>
    ⟨F.res t x, (F.compat t x).trans hx⟩) P.coeffs i
  obtain ⟨Q, rfl, _, hQ⟩ := lifts_and_natDegree_eq_and_monic
    ((P.lifts_iff_coeffs_subset_range (f := F.toLimit j)).mpr hj) hm
  have hh : (F.send j).comp (F.inc j) = (algebraMap A (Loc A)).comp (F.toLimit j) :=
    RingHom.ext (F.onInc j)
  obtain ⟨k, t, ht⟩ := F.kill (Q.eval₂ (F.inc j) (F.pull r y)) (by
    rw [hom_eval₂, hh, F.send_pull, ← eval₂_map]; exact he)
  have hw : (F.pull t).comp (F.inc j) = (F.inc k).comp (F.res t) := RingHom.ext (F.comm t)
  rw [hom_eval₂, hw, ← eval₂_map] at ht
  obtain ⟨x, hx⟩ := F.closed k _ ⟨Q.map (F.res t), hQ.map _, ht⟩
  exact ⟨F.toLimit k x, by rw [← F.onInc, hx, F.send_pull, F.send_pull]⟩

end Levels
end Systems

section Tensor

variable {R B T D : Type} [CommRing R] [CommRing B] [CommRing T] [CommRing D]

private def Cartesian (f : R →+* B) (g : R →+* T) (h : T →+* D) (k : B →+* D) : Prop :=
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := h.toAlgebra
  ∃ e : T ⊗[R] B ≃ₐ[T] D, ∀ b, e (1 ⊗ₜ[R] b) = k b

private theorem pure [Algebra R T] [Algebra R B] [Algebra T D]
    (e : T ⊗[R] B ≃ₐ[T] D) (x : T) (y : B) :
    e (x ⊗ₜ[R] y) = algebraMap T D x * e (1 ⊗ₜ[R] y) := by
  rw [← e.commutes, ← map_mul]
  change _ = e ((x ⊗ₜ[R] 1) * _)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem Cartesian.span {f : R →+* B} {g : R →+* T} {h : T →+* D} {k : B →+* D}
    (c : Cartesian f g h k) (P : D → Prop)
    (ha : ∀ x y, P x → P y → P (x + y)) (ht : ∀ x y, P (h x * k y)) (z : D) : P z := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := h.toAlgebra
  obtain ⟨e, he⟩ := c
  obtain ⟨w, rfl⟩ := e.surjective z
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | tmul x y => rw [pure, he]; exact ht x y

private theorem Cartesian.back {f : R →+* B} {g : R →+* T} {h : T →+* D} {k : B →+* D}
    (c : Cartesian f g h k) {L : Type} [CommRing L] [Algebra R L]
    (l : T →+* L) (hl : ∀ a, l (g a) = algebraMap R L a) :
    letI := f.toAlgebra
    ∃ v : D →+* L ⊗[R] B, ∀ x y, v (h x * k y) = l x ⊗ₜ[R] y := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := h.toAlgebra
  obtain ⟨e, he⟩ := c
  let u : T →ₐ[R] L := { l with commutes' := hl }
  let a := Algebra.TensorProduct.map u (AlgHom.id R B)
  refine ⟨a.toRingHom.comp e.symm.toRingEquiv.toRingHom, fun x y => ?_⟩
  have eq : e (x ⊗ₜ[R] y) = h x * k y := by rw [pure, he]; rfl
  change a (e.symm (h x * k y)) = _
  rw [← eq, e.symm_apply_apply, Algebra.TensorProduct.map_tmul]
  rfl

private theorem makeMap [Algebra R B] [Algebra R T] [Algebra T D] (k : B →+* D)
    (hk : ∀ x, k (algebraMap R B x) = algebraMap T D (algebraMap R T x)) :
    ∃ m : T ⊗[R] B →ₐ[T] D, ∀ x y, m (x ⊗ₜ[R] y) = algebraMap T D x * k y := by
  let := ((algebraMap T D).comp (algebraMap R T)).toAlgebra
  have : IsScalarTower R T D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a : B →ₐ[R] D := { k with commutes' := hk }
  exact ⟨AlgHom.liftEquiv R T B D a, fun x y => Algebra.smul_def x (a y)⟩

private theorem properties [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
    [Module.FaithfullyFlat R B] [Algebra R T] [Algebra T D] (e : T ⊗[R] B ≃ₐ[T] D) :
    Module.Finite T D ∧ Algebra.Etale T D ∧ Module.FaithfullyFlat T D :=
  ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, Algebra.Etale.of_equiv e,
   Module.FaithfullyFlat.of_linearEquiv _ _ e.symm.toLinearEquiv⟩

end Tensor

section Comparison

variable {I : Type} [SmallCategory I] [IsCofiltered I] {p : ℕ}
  {A S : Type} [CommRing A] [CommRing S]

local notation "Loc" R:max => Localization.Away (p : R)

private theorem onGeneric {F : Levels I p A} {G : Levels I p S} (u : A →+* S)
    (i : I) (v : F.K i →+* G.K i) (f : F.O i →+* G.O i)
    (hv : ∀ y, v (F.inc i y) = G.inc i (f y))
    (hf : ∀ y, G.toLimit i (f y) = u (F.toLimit i y)) (x : F.K i) :
    G.send i (v x) = genericMap p u (F.send i x) := by
  have he : (G.send i).comp v = (genericMap p u).comp (F.send i) := by
    apply F.ext i
    intro y
    rw [RingHom.comp_apply, hv, G.onInc, hf, RingHom.comp_apply, F.onInc, genericMap_apply]
  exact DFunLike.congr_fun he x

private structure Diagram (F : Levels I p A) (G : Levels I p S) (u : A →+* S) where
  vert (i : I) : F.K i →+* G.K i
  limit (i : I) (x : F.K i) : G.send i (vert i x) = genericMap p u (F.send i x)
  square {i j : I} (r : j ⟶ i) : Cartesian (vert i) (F.pull r) (vert j) (G.pull r)
  natural {i j : I} (r : j ⟶ i) (x : F.K i) : G.pull r (vert i x) = vert j (F.pull r x)
  comp {i j k : I} (r : j ⟶ i) (t : k ⟶ j) (y : G.K i) :
    G.pull t (G.pull r y) = G.pull (t ≫ r) y

private theorem onto {F : Levels I p A} {G : Levels I p S} {u : A →+* S}
    (d : Diagram F G u) (i : I) [Algebra (F.K i) (G.K i)] [Algebra (F.K i) (Loc A)]
    [Algebra (Loc A) (Loc S)] (m : Loc A ⊗[F.K i] G.K i →ₐ[Loc A] Loc S)
    (hm : ∀ x y, m (x ⊗ₜ[F.K i] y) = genericMap p u x * G.send i y) :
    Function.Surjective m := by
  intro z
  obtain ⟨l, y, rfl⟩ := G.liftElem z
  let j := IsCofiltered.min i l
  let r : j ⟶ i := IsCofiltered.minToLeft i l
  rw [← G.send_pull (IsCofiltered.minToRight i l)]
  refine (d.square r).span (fun x => ∃ w, m w = G.send j x)
    ?_ ?_ _
  · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  · intro x y
    exact ⟨F.send j x ⊗ₜ[F.K i] y, by rw [hm, map_mul, d.limit, G.send_pull]⟩

-- A tensor involves only finitely many left factors. Once they lift, it
-- has a representative that maps back to that tensor at every refinement.
private theorem supportLift {F : Levels I p A} {G : Levels I p S} {u : A →+* S}
    (d : Diagram F G u) (i : I) [Algebra (F.K i) (G.K i)] [Algebra (F.K i) (Loc A)]
    [Algebra (Loc A) (Loc S)] (m : Loc A ⊗[F.K i] G.K i →ₐ[Loc A] Loc S)
    (hm : ∀ x y, m (x ⊗ₜ[F.K i] y) = genericMap p u x * G.send i y)
    (z : Loc A ⊗[F.K i] G.K i) :
    ∃ s : Finset (Loc A), ∀ j (r : j ⟶ i), (s : Set (Loc A)) ⊆ Set.range (F.send j) →
      ∃ w : G.K j, G.send j w = m z ∧ ∀ k (t : k ⟶ j) (v : G.K k →+* Loc A ⊗[F.K i] G.K i),
        (∀ x y, v (d.vert k x * G.pull (t ≫ r) y) = F.send k x ⊗ₜ[F.K i] y) →
        v (G.pull t w) = z := by
  classical
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨{a}, fun j r h => ?_⟩
    obtain ⟨x, rfl⟩ := h (show a ∈ (↑({a} : Finset (Loc A)) : Set (Loc A)) by simp)
    refine ⟨d.vert j x * G.pull r b, by rw [hm, map_mul, d.limit, G.send_pull], ?_⟩
    intro k t v hv
    rw [map_mul (G.pull t), d.natural, d.comp, hv, F.send_pull]
  | add a b ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    refine ⟨s ∪ t, fun j r h => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at h
    obtain ⟨x, hx, hxw⟩ := hs j r h.1
    obtain ⟨y, hy, hyw⟩ := ht j r h.2
    exact ⟨x + y, by rw [map_add, hx, hy, map_add], fun k t v hv => by
      rw [map_add, map_add, hxw k t v hv, hyw k t v hv]⟩

private theorem cartesian {F : Levels I p A} {G : Levels I p S} {u : A →+* S}
    (d : Diagram F G u) (i : I) :
    Cartesian (d.vert i) (F.send i) (genericMap p u) (G.send i) := by
  let := (d.vert i).toAlgebra
  let := (F.send i).toAlgebra
  let := (genericMap p u).toAlgebra
  obtain ⟨m, hm⟩ := makeMap (R := F.K i) (T := Loc A) (G.send i) (d.limit i)
  have hi : Function.Injective m := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨s, hs⟩ := supportLift d i m hm z
    obtain ⟨j, r, hj⟩ := Levels.collect F.send F.liftElem (fun {_ _} t _ ⟨x, hx⟩ =>
      ⟨F.pull t x, (F.send_pull t x).trans hx⟩) s i
    obtain ⟨w, hw, hwv⟩ := hs j r hj
    obtain ⟨k, t, ht⟩ := G.kill w (hw.trans hz)
    obtain ⟨v, hv⟩ := (d.square (t ≫ r)).back (L := Loc A) (F.send k) (F.send_pull _)
    rw [← hwv k t v hv, ht, map_zero]
  refine ⟨AlgEquiv.ofBijective m ⟨hi, onto d i m hm⟩, fun y => ?_⟩
  change m (1 ⊗ₜ[F.K i] y) = _
  rw [hm, map_one, one_mul]

end Comparison

open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open AnalyticSite AnalyticEtale Analytification

section Charts

-- The ordinary trace API exports the trace identity. Here we also need
-- its underlying tensor equivalence, with the map on the second factor.
variable {A B C D : TateChart.{0}}
private def chartIso (e : B.space ≅ A.space) : A.R ≃+* B.R where
  __ := coord e.hom
  invFun := coord e.inv
  left_inv x := by
    erw [coord_comp, e.inv_hom_id, coord, ofPairHomEquiv_id, Pair.Hom.toRingHom_id]
    rfl
  right_inv x := by
    change coord e.hom (coord e.inv x) = x
    erw [coord_comp, e.hom_inv_id, coord, ofPairHomEquiv_id, Pair.Hom.toRingHom_id]
    rfl

attribute [local instance] CompletedTensor.leftAlgebra in
private theorem chartTensor {p : D.space ⟶ C.space} {q : D.space ⟶ B.space}
    {f : C.space ⟶ A.space} {g : B.space ⟶ A.space}
    (s : IsPullback p q f g) [IsStronglyNoetherian C.R] (hg : FiniteChart g) :
    letI := (coord f).toAlgebra
    letI := (coord g).toAlgebra
    letI := (coord p).toAlgebra
    ∃ e : C.R ⊗[A.R] B.R ≃ₐ[C.R] D.R, ∀ z, e (1 ⊗ₜ[A.R] z) = coord q z := by
  let φ := ofPairHomEquiv A.sheaf C.sheaf f
  let ψ := ofPairHomEquiv A.sheaf B.sheaf g
  let := φ.toRingHom.toAlgebra
  let := ψ.toRingHom.toAlgebra
  let := (coord p).toAlgebra
  have hf : φ.toRingHom = algebraMap A.R C.R := rfl
  have he : ψ.toRingHom = algebraMap A.R B.R := rfl
  have : IsAdicHom (algebraMap A.R C.R) :=
    IsAdicHom.of_isTateRing (f := φ.toRingHom) φ.continuous_toRingHom
  have ht : IsTopologicallyFiniteType (algebraMap A.R B.R) :=
    (Pair.Hom.IsFiniteEtale.isFinite hg).isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom
  have := ht.isAdicHom
  let U := C.pair.completedTensor A.R B.pair
  have hU := isSheafyForEveryPresentation_completedTensor_of_isStablySheafyRing_left
    C.pair B.pair isStablySheafyRing_of_isStronglyNoetherian ht
  have : IsTateRing (CompletedTensor A.R C.R B.R) :=
    IsTateRing.of_continuous (φ := (Pair.completedTensor.inl A.R C.pair B.pair).toRingHom)
      (Pair.completedTensor.inl A.R C.pair B.pair).continuous_toRingHom
  let W : TateChart.{0} := { R := CompletedTensor A.R C.R B.R, pair := U, sheaf := hU }
  let l := comapOfPair C.sheaf hU (Pair.completedTensor.inl A.R C.pair B.pair)
  let r := comapOfPair B.sheaf hU (Pair.completedTensor.inr A.R C.pair B.pair)
  have h : IsPullback l r f g := by
    simpa only [φ, ψ, comapOfPair_ofPairHomEquiv A.sheaf C.sheaf f,
      comapOfPair_ofPairHomEquiv A.sheaf B.sheaf g] using!
      affinoid_isPullback A.sheaf C.sheaf B.sheaf hU φ ψ hf he
  have : Module.Finite A.R B.R := Pair.Hom.IsFiniteEtale.finite hg
  have : Algebra.Etale A.R B.R := Pair.Hom.IsFiniteEtale.etale hg
  have : Module.FinitePresentation A.R B.R := .of_finite_of_finitePresentation A.R B.R
  have : Module.Projective A.R B.R := Module.Flat.projective_of_finitePresentation
  have : IsModuleTopology A.R B.R := Pair.Hom.IsFiniteEtale.isModuleTopology hg
  have hn : IsNaturallyComplete C.R (C.R ⊗[A.R] B.R) := IsNaturallyComplete.of_projective
  let e := CompletedTensor.baseChangeEquiv A.R C.R B.R hn
  let j : D.space ≅ W.space := s.isoIsPullback _ _ h
  let a := chartIso (A := W) (B := D) j
  have hl (x : C.R) : e (x ⊗ₜ[A.R] 1) = coord (A := C) (B := W) l x := by
    change _ = (ofPairHomEquiv C.sheaf hU l).toRingHom x
    unfold l
    rw [ofPairHomEquiv_comapOfPair, Pair.completedTensor.toRingHom_inl]
    exact e.eq_symm_apply.mp (CompletedTensor.baseChangeEquiv_symm_inl _ _ _ hn x).symm
  have hr (z : B.R) : e (1 ⊗ₜ[A.R] z) = coord (A := B) (B := W) r z := by
    change _ = (ofPairHomEquiv B.sheaf hU r).toRingHom z
    unfold r
    rw [ofPairHomEquiv_comapOfPair, Pair.completedTensor.toRingHom_inr]
    exact e.eq_symm_apply.mp (CompletedTensor.baseChangeEquiv_symm_inr _ _ _ hn z).symm
  refine ⟨AlgEquiv.ofCommutes (e.toRingEquiv.trans a) ?_, ?_⟩
  · intro x
    change coord (A := W) (B := D) j.hom (e (x ⊗ₜ[A.R] 1)) = coord p x
    erw [hl, coord_comp, IsPullback.isoIsPullback_hom_fst]
  · intro z
    change coord (A := W) (B := D) j.hom (e (1 ⊗ₜ[A.R] z)) = coord q z
    erw [hr, coord_comp, IsPullback.isoIsPullback_hom_snd]

private theorem faithful {g : B.space ⟶ A.space} (hg : FiniteChart g)
    (hs : Function.Surjective g.hom.base) :
    letI := (coord g).toAlgebra
    Module.FaithfullyFlat A.R B.R := by
  let := (coord g).toAlgebra
  apply RingHom.faithfullyFlat_algebraMap_iff.mp
  apply (Pair.Hom.IsFiniteEtale.surjective_spaComap_iff hg).mp
  intro x
  obtain ⟨y, hy⟩ := (ofPairHomeomorph A.pair A.sheaf).surjective x
  obtain ⟨z, rfl⟩ := hs y
  refine ⟨ofPairHomeomorph B.pair B.sheaf z, ?_⟩
  have h := ofPairHomeomorph_comapOfPair_apply A.sheaf B.sheaf
    (ofPairHomEquiv A.sheaf B.sheaf g) z
  erw [comapOfPair_ofPairHomEquiv A.sheaf B.sheaf g] at h
  exact h.symm.trans hy

private theorem placeClosed {X : AdicSpace.{0}} (a : A.space ≅ X) (x : A.R)
    (h : (place a).IsIntegralElem x) : ∃ y, place a y = x := by
  let f := (place a).codRestrict A.pair.plus (place_mem a)
  have he : place a = A.pair.plus.subtype.comp f := rfl
  rw [he] at h
  exact place_surj a _ (Subring.isIntegrallyClosedIn_iff.mp
    A.pair.isRingOfIntegralElements.isIntegrallyClosedIn h.of_comp)

private theorem placeIntegral {X Y : AdicSpace.{0}} (a : A.space ≅ X) (b : B.space ≅ Y)
    {g : B.space ⟶ A.space} (hg : FiniteChart g) (x : adicPlus.obj (op Y)) :
    ((coord g).comp (place a)).IsIntegralElem (place b x) := by
  let Q := A.pair.plus.map (coord g)
  let f := ((coord g).comp (place a)).codRestrict Q
    (fun z => ⟨_, place_mem a z, rfl⟩)
  have hf : Function.Surjective f := by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := place_surj a y hy
    exact ⟨z, rfl⟩
  have h := place_mem b x
  rw [Pair.Hom.IsFiniteEtale.plus_eq hg, Subalgebra.mem_toSubring, mem_integralClosure_iff] at h
  obtain ⟨P, hp, he⟩ := (show Q.subtype.IsIntegralElem (place b x) from h)
  obtain ⟨U, rfl, _, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective hf P) hp
  rw [Polynomial.eval₂_map] at he
  exact ⟨U, hm, he⟩

end Charts

section Presentation

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {A : Set C}
variable {X Y : C} {d : X ⟶ Y} {U V : (objects S).FullSubcategory} {a : V ⟶ (ν S).obj X} {q : V ⟶ U}
  {b : U ⟶ (ν S).obj Y}
private def fixedStages (X : C) (I : Type) [SmallCategory I] [IsCofiltered I] :
    Stages ((constPro C).obj X) I where
  F := (Functor.const I).obj X
  π := (Functor.constComp I X (constPro C)).inv
  lim := by
    have : CategoryTheory.IsConnected I := IsCofiltered.isConnected _
    exact IsLimit.ofIsoLimit
      ((IsLimit.postcomposeHomEquiv (Functor.constComp I X (constPro C)).symm
        (constCone I ((constPro C).obj X))).symm (isLimitConstCone I _))
      (Cone.ext (Iso.refl _) (fun _ => rfl))

private structure Common {C : Type 1} [Category.{0} C] [HasFiniteLimits C]
    {S : Data C} {X Y : C} {U V : (objects S).FullSubcategory}
    (A₀ : Set C) (d₀ : X ⟶ Y) (a₀ : V ⟶ (ν S).obj X) (q₀ : V ⟶ U)
    (b₀ : U ⟶ (ν S).obj Y) (I : Type) [SmallCategory I] : Type 1 where
  stepD : S.transition d₀
  B : Stages U.obj I
  T : Stages V.obj I
  mem (i : I) : B.F.obj i ∈ A₀
  g : B.F ⟶ (Functor.const I).obj Y
  l : T.F ⟶ (Functor.const I).obj X
  f : T.F ⟶ B.F
  base (i : I) : leg S (U := U) B i ≫ (ν S).map (g.app i) = b₀
  top (i : I) : leg S (U := V) T i ≫ (ν S).map (l.app i) = a₀
  side (i : I) : leg S (U := V) T i ≫ (ν S).map (f.app i) = q₀ ≫ leg S (U := U) B i
  pb (i : I) : IsPullback (l.app i) (f.app i) d₀ (g.app i)

private theorem common (s : Square S A d a q b) :
    ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I), Nonempty (Common (S := S) A d a q b I) := by
  obtain ⟨I, _, _, B, _, hb⟩ := s.chart
  obtain ⟨i, e, he⟩ := factor S B b
  let D := B.reindex (Over.forget i)
  let g : D.F ⟶ (Functor.const (Over i)).obj Y := {
    app j := B.F.map j.hom ≫ e
    naturality j k f := by
      change B.F.map f.left ≫ B.F.map k.hom ≫ e = (B.F.map j.hom ≫ e) ≫ 𝟙 _
      rw [← Category.assoc, ← Functor.map_comp, Over.w, Category.comp_id] }
  have hg (j : Over i) : leg S (U := U) D j ≫ (ν S).map (g.app j) = b := by
    change leg S (U := U) B j.left ≫ (ν S).map (B.F.map j.hom ≫ e) = b
    rw [Functor.map_comp, ← Category.assoc, leg_comp, he]
  have hd : (fixedStages X (Over i)).Represents (fixedStages Y (Over i))
      ((constPro C).map d) ((Functor.const (Over i)).map d) :=
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
  have hr : D.Represents (fixedStages Y (Over i)) b.hom g :=
    fun j => (Category.comp_id _).trans (congrArg (fun t => (objects S).ι.map t) (hg j).symm)
  obtain ⟨T, l, f, hl, hf, hs⟩ := Stages.fibreStages hd hr
  let u : V.obj ≅ pullback ((constPro C).map d) b.hom := s.pb.isoPullback
  let E : Stages V.obj (Over i) :=
    ⟨T.F, ((Cone.mk _ T.π).extend u.hom).π, IsLimit.extendIso (s := Cone.mk _ T.π) u.hom T.lim⟩
  refine ⟨Over i, inferInstance, inferInstance, ⟨⟨s.trans, D, E, fun j => hb j.left, g, l, f,
    hg, ?_, ?_, hs⟩⟩⟩
  · intro j
    apply (objects S).hom_ext
    change (u.hom ≫ T.π.app j) ≫ (constPro C).map (l.app j) = a.hom
    erw [Category.assoc, ← hl j, ← Category.assoc]
    erw [IsPullback.isoPullback_hom_fst, Category.comp_id]
  · intro j
    apply (objects S).hom_ext
    change (u.hom ≫ T.π.app j) ≫ (constPro C).map (f.app j) = q.hom ≫ D.π.app j
    erw [Category.assoc, ← hf j, ← Category.assoc]
    erw [IsPullback.isoPullback_hom_snd]

variable {I : Type} [SmallCategory I] [IsCofiltered I]

private theorem Common.step (m : Common (S := S) A d a q b I) (G : Geometry S) (i : I) :
    S.transition (m.f.app i) := by
  have := G.products.closure.base
  exact MorphismProperty.of_isPullback (m.pb i) m.stepD

private theorem Common.pullback (m : Common (S := S) A d a q b I) {i j : I} (r : j ⟶ i) :
    IsPullback (m.T.F.map r) (m.f.app j) (m.f.app i) (m.B.F.map r) := by
  have sq : IsPullback (m.T.F.map r ≫ m.l.app i) (m.f.app j) d
      (m.B.F.map r ≫ m.g.app i) := by
    erw [m.l.naturality, m.g.naturality, Functor.const_obj_map, Functor.const_obj_map,
      Category.comp_id, Category.comp_id]
    exact m.pb j
  exact sq.of_right (m.f.naturality r) (m.pb i)
end Presentation

section Analytic

variable {X : AdicSpace.{0}}
  {I : Type} [SmallCategory I] [IsCofiltered I]

local notation "DataX" h:max => ProEtale.analyticData X h
local notation "O" => analyticPlus X
local notation "Plus" h:max => integralPresheaf (DataX h) (O)
local notation "Site" h:max => ObjectProperty.FullSubcategory (objects (DataX h))

private structure Chart {Y Z : AnalyticEtale X} (f : Y ⟶ Z) where
  A : TateChart.{0}
  B : TateChart.{0}
  a : A.space ≅ (toAdic X).obj Z
  b : B.space ≅ (toAdic X).obj Y
  g : B.space ⟶ A.space
  strong : IsStronglyNoetherian A.R
  fin : FiniteChart g
  comm : g ≫ a.hom = b.hom ≫ (toAdic X).map f
  surj : Function.Surjective g.hom.base

private theorem chartExists {hX : X.IsLocallyNoetherianAnalytic} {Y Z : AnalyticEtale X} {f : Y ⟶ Z}
    (hf : (DataX hX).transition f) (hz : Z ∈ affinoids X) : Nonempty (Chart f) := by
  obtain ⟨A, ha, ⟨a⟩⟩ := hz
  obtain ⟨B, g, b, sq, hg⟩ := hf.1 A ha a.hom
  have := sq.isIso_snd_of_isIso
  refine ⟨⟨A, B, a, asIso b, g, ha, hg, sq.w, ?_⟩⟩
  have hs : Function.Surjective ((toAdic X).map f).hom.base := hf.2
  intro x
  obtain ⟨y, hy⟩ := hs (a.hom.hom.base x)
  obtain ⟨z, rfl⟩ := (isHomeomorph_hom_base_of_isIso b).surjective y
  refine ⟨z, (isHomeomorph_hom_base_of_isIso a.hom).injective ?_⟩
  rw [← comp_hom_base_apply, sq.w, comp_hom_base_apply, hy]

private def across {Y Z : AnalyticEtale X} {A B : TateChart.{0}}
    (a : A.space ≅ (toAdic X).obj Z) (b : B.space ≅ (toAdic X).obj Y) (f : Y ⟶ Z) :
    B.space ⟶ A.space := b.hom ≫ (toAdic X).map f ≫ a.inv

private theorem across_comm {Y Z : AnalyticEtale X} {A B : TateChart.{0}}
    (a : A.space ≅ (toAdic X).obj Z) (b : B.space ≅ (toAdic X).obj Y) (f : Y ⟶ Z) :
    across a b f ≫ a.hom = b.hom ≫ (toAdic X).map f := by
  simp only [across, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem chartSquare (hx : X.IsLocallyNoetherianAnalytic)
    {Y Z W T : AnalyticEtale X} {f : Y ⟶ Z} {q : W ⟶ T}
    (c : Chart f) (e : Chart q) {l : W ⟶ Y} {g : T ⟶ Z} (sq : IsPullback l q f g) :
    IsPullback (across c.b e.b l) e.g c.g (across c.a e.a g) := by
  have := toAdic_preservesPullbacks hx
  exact (sq.map (toAdic X)).of_iso e.b.symm c.b.symm e.a.symm c.a.symm
    (by simp only [across, Iso.symm_hom, Iso.inv_hom_id_assoc])
    (by rw [Iso.symm_hom, Iso.symm_hom, ← cancel_mono e.a.hom, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.assoc, e.comm, Iso.inv_hom_id_assoc])
    (by rw [Iso.symm_hom, Iso.symm_hom, ← cancel_mono c.a.hom, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.assoc, c.comm, Iso.inv_hom_id_assoc])
    (by simp only [across, Iso.symm_hom, Iso.inv_hom_id_assoc])

variable {p : Nat.Primes} [Fact p.val.Prime]
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

private theorem chartPseudo (c : Cyclo p) (u : X ⟶ (ground c.C).space)
    {Z : AnalyticEtale X} {A : TateChart.{0}} (a : A.space ≅ (toAdic X).obj Z) :
    IsPseudoUniformizer (p.val : A.R) := by
  let φ := ofPairHomEquiv (ground c.C).sheaf A.sheaf (a.hom ≫ Z.π ≫ u)
  have h : IsPseudoUniformizer (p.val : (ground c.C).R) := by
    change IsPseudoUniformizer (p.val : c.C)
    rw [isPseudoUniformizer_iff_norm_lt_one, ← map_natCast (algebraMap ℚ_[p.val] c.C),
      norm_algebraMap']
    exact ⟨(map_ne_zero _).mpr (Nat.cast_ne_zero.mpr p.property.ne_zero), Padic.norm_p_lt_one⟩
  rw [← map_natCast φ.toRingHom]
  exact h.map φ.continuous_toRingHom

variable [HasFiniteLimits (AnalyticEtale X)]

private def levels {hX : X.IsLocallyNoetherianAnalytic}
    (c : Cyclo p) (u : X ⟶ (ground c.C).space)
    {U : (Site hX)} (D : Stages U.obj I) (K : I → TateChart.{0})
    (a : ∀ i, (K i).space ≅ (toAdic X).obj (D.F.obj i)) :
    Levels I p.val ((Plus hX).obj (op U)) where
  «O» i := (O).obj (op (D.F.obj i))
  K i := CommRingCat.of (K i).R
  inc i := place (a i)
  inj i := place_inj (a i)
  unit i := (chartPseudo c u (a i)).isUnit
  clear i x := by
    obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent
      (chartPseudo c u (a i)).isTopologicallyNilpotent
      ((K i).pair.isRingOfIntegralElements.isOpen.mem_nhds (K i).pair.plus.zero_mem) x
    obtain ⟨z, hz⟩ := place_surj (a i) _ hn
    exact ⟨n, z, hz.symm⟩
  closed i := placeClosed (a i)
  toLimit i := (stageMap (DataX hX) (O) (leg (DataX hX) (U := U) D i)).hom
  res r := ((O).map (D.F.map r).op).hom
  pull {i j} r := coord (across (a i) (a j) (D.F.map r))
  comm {i j} r y := (place_map (a i) (a j) _ _ (across_comm _ _ (D.F.map r)) y).symm
  compat {i j} r y := by
    exact ConcreteCategory.congr_hom (show
      (O).map (D.F.map r).op ≫ stageMap (DataX hX) (O) (leg (DataX hX) (U := U) D j) =
        stageMap (DataX hX) (O) (leg (DataX hX) (U := U) D i) by rw [stageMap_target, leg_comp]) y
  rep := stage_exists (DataX hX) (O) D
  later := stage_eventually (DataX hX) (O) D

variable {Y Z : AnalyticEtale X} {d : Y ⟶ Z}
  (c : Cyclo p) (u : X ⟶ (ground c.C).space)

local notation "Model" h:max x:max y:max z:max => Common (S := (DataX h)) (affinoids X) d x y z I
local notation "Base" W:max m:max w:max =>
  levels c u (U := W) (Common.B m) (fun i => Chart.A (w i)) (fun i => Chart.a (w i))
local notation "Top" W:max m:max w:max =>
  levels c u (U := W) (Common.T m) (fun i => Chart.B (w i)) (fun i => Chart.b (w i))
local notation "resMap" h:max f:max => CommRingCat.Hom.hom (CategoryTheory.Functor.map (Plus h) (Quiver.Hom.op f))

private theorem compatible {hX : X.IsLocallyNoetherianAnalytic}
    {U V : Site hX} {a : V ⟶ (ν (DataX hX)).obj Y} {q : V ⟶ U}
    {b : U ⟶ (ν (DataX hX)).obj Z}
    (m : Model hX a q b) (i : I) (x : (O).obj (op (m.B.F.obj i))) :
    stageMap (DataX hX) (O) (leg (DataX hX) (U := V) m.T i) ((O).map (m.f.app i).op x) =
    (Plus hX).map q.op (stageMap (DataX hX) (O) (leg (DataX hX) (U := U) m.B i) x) := by
  rw [← ConcreteCategory.comp_apply, stageMap_target, m.side, ← stageMap_source]
  rfl

private theorem atLimit {hX : X.IsLocallyNoetherianAnalytic}
    {U V : Site hX} {a : V ⟶ (ν (DataX hX)).obj Y} {q : V ⟶ U}
    {b : U ⟶ (ν (DataX hX)).obj Z}
    (m : Model hX a q b) (w : ∀ i, Chart (m.f.app i)) (i : I) :
    Cartesian (coord (w i).g) ((Base U m w).send i) (genericMap p.val (resMap hX q))
      ((Top V m w).send i) := by
  let F := Base U m w
  let G := Top V m w
  let h : Diagram F G (resMap hX q) := by
    refine ⟨fun i => coord (w i).g, ?_, ?_, ?_, ?_⟩
    · intro j
      exact onGeneric (F := F) (G := G) (resMap hX q) j (coord (w j).g)
        ((O).map (m.f.app j).op).hom
        (fun y => (place_map (w j).a (w j).b _ _ (w j).comm y).symm) (compatible m j)
    · intro j k r
      have := (w k).strong
      exact chartTensor (chartSquare hX (w j) (w k) (m.pullback r)).flip (w j).fin
    · intro j k r x
      have sq := chartSquare hX (w j) (w k) (m.pullback r)
      change coord (across (w j).b (w k).b (m.T.F.map r)) (coord (w j).g x) =
        coord (w k).g (coord (across (w j).a (w k).a (m.B.F.map r)) x)
      erw [coord_comp, coord_comp, sq.w]
    · intro j k l r t y
      change coord (across (w k).b (w l).b (m.T.F.map t))
        (coord (across (w j).b (w k).b (m.T.F.map r)) y) =
        coord (across (w j).b (w l).b (m.T.F.map (t ≫ r))) y
      erw [coord_comp, Functor.map_comp]
      simp only [across, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  exact cartesian h i

local notation "Ints" h:max W:max => CommRingCat.carrier (CategoryTheory.Functor.obj (Plus h) (op W))
local notation "Rat" h:max W:max => Localization.Away (p.val : Ints h W)
local notation "ι₀" h:max W:max => algebraMap (Ints h W) (Rat h W)

include c u in
private theorem closure {hX : X.IsLocallyNoetherianAnalytic}
    {U V : Site hX} {a : V ⟶ (ν (DataX hX)).obj Y} {q : V ⟶ U}
    {b : U ⟶ (ν (DataX hX)).obj Z}
    (m : Model hX a q b) (w : ∀ i, Chart (m.f.app i)) :
    letI := ((ι₀ hX V).comp (resMap hX q)).toAlgebra
    IsIntegralClosure (Ints hX V) (Ints hX U) (Rat hX V) := by
  let := ((ι₀ hX V).comp (resMap hX q)).toAlgebra
  let F := Base U m w
  let G := Top V m w
  refine ⟨G.injective, fun {x} => ⟨fun hx => G.integrallyClosed x
    (RingHom.IsIntegralElem.of_comp (f := (resMap hX q)) (g := ι₀ hX V) hx), ?_⟩⟩
  rintro ⟨z, rfl⟩
  obtain ⟨i, y, rfl⟩ := G.rep z
  have hi := (placeIntegral (w i).a (w i).b (w i).fin y).map (G.send i)
  have e : (G.send i).comp ((coord (w i).g).comp (place (w i).a)) =
      ((ι₀ hX V).comp (resMap hX q)).comp (F.toLimit i) := by
    apply RingHom.ext
    intro t
    have ht : coord (w i).g (place (w i).a t) = G.inc i ((O).map (m.f.app i).op t) :=
      (place_map (w i).a (w i).b _ _ (w i).comm t).symm
    erw [RingHom.comp_apply, RingHom.comp_apply, ht, G.onInc]
    exact congrArg (ι₀ hX V) (compatible m i t)
  erw [e] at hi
  change ((ι₀ hX V).comp (resMap hX q)).IsIntegralElem ((ι₀ hX V) (G.toLimit i y))
  rw [← G.onInc]
  exact hi.of_comp

include c u in
private theorem finiteAtLimit {hX : X.IsLocallyNoetherianAnalytic}
    {U V : Site hX} {a : V ⟶ (ν (DataX hX)).obj Y} {q : V ⟶ U}
    {b : U ⟶ (ν (DataX hX)).obj Z}
    (m : Model hX a q b) (w : ∀ i, Chart (m.f.app i)) (i : I) :
    letI := (genericMap p.val (resMap hX q)).toAlgebra
    Module.Finite (Rat hX U) (Rat hX V) ∧ Algebra.Etale (Rat hX U) (Rat hX V) ∧
      Module.FaithfullyFlat (Rat hX U) (Rat hX V) := by
  let := (genericMap p.val (resMap hX q)).toAlgebra
  let := (coord (w i).g).toAlgebra
  let : Algebra (w i).A.R (Rat hX U) := ((Base U m w).send i).toAlgebra
  have : Module.Finite (w i).A.R (w i).B.R := Pair.Hom.IsFiniteEtale.finite (w i).fin
  have : Algebra.Etale (w i).A.R (w i).B.R := Pair.Hom.IsFiniteEtale.etale (w i).fin
  have : Module.FaithfullyFlat (w i).A.R (w i).B.R := faithful (w i).fin (w i).surj
  obtain ⟨e, _⟩ := atLimit c u m w i
  exact properties e

include c u in
private theorem traceAtLimit {hX : X.IsLocallyNoetherianAnalytic}
    {U V : Site hX} {a : V ⟶ (ν (DataX hX)).obj Y} {q : V ⟶ U}
    {b : U ⟶ (ν (DataX hX)).obj Z}
    (s : Square (DataX hX) (affinoids X) d a q b)
    (m : Model hX a q b) (w : ∀ i, Chart (m.f.app i)) (z : Ints hX V) :
    letI := (genericMap p.val (resMap hX q)).toAlgebra
    ∀ [Module.Finite (Rat hX U) (Rat hX V)] [Algebra.Etale (Rat hX U) (Rat hX V)],
    (ι₀ hX U) (trace (analyticGeometry X hX) (ordinary hX) s z) =
      finiteTrace (Rat hX U) (Rat hX V) ((ι₀ hX V) z) := by
  let := (genericMap p.val (resMap hX q)).toAlgebra
  intro hf he
  obtain ⟨i, x, rfl⟩ := stage_exists (DataX hX) (O) m.T z
  let F := Base U m w
  let G := Top V m w
  let := (coord (w i).g).toAlgebra
  let : Algebra (w i).A.R (Rat hX U) := (F.send i).toAlgebra
  have : Module.Finite (w i).A.R (w i).B.R := Pair.Hom.IsFiniteEtale.finite (w i).fin
  have : Algebra.Etale (w i).A.R (w i).B.R := Pair.Hom.IsFiniteEtale.etale (w i).fin
  obtain ⟨e, heq⟩ := atLimit c u m w i
  have ht := finiteTrace_change e (place (w i).b x)
  have hi := m.step (analyticGeometry X hX) i
  have hh := ordinary_in_chart hX (m.f.app i) hi (m.mem i)
    (w i).a (w i).b (w i).g (w i).strong (w i).fin (w i).comm x
  rw [chartTrace_apply] at hh
  erw [heq, ← hh, F.onInc, G.onInc] at ht
  rw [atStage _ _ s (m.pb i) hi (m.mem i) _ _ (m.base i) (m.top i) (m.side i)]
  exact ht


open scoped nonZeroDivisors

/-- A single ordinary affinoid pullback over the target, with its two maps
to the generic fibres. Both are prescribed on integral sections, and the
tensor equivalence takes the second factor to the specified map. -/
@[expose] def FromStage {hX : X.IsLocallyNoetherianAnalytic}
    {U V : Site hX} (a : V ⟶ (ν (DataX hX)).obj Y) (q : V ⟶ U)
    (b : U ⟶ (ν (DataX hX)).obj Z) : Prop :=
  ∃ (W T : AnalyticEtale X) (l : W ⟶ Y) (f : W ⟶ T) (g : T ⟶ Z)
    (v : V ⟶ (ν (DataX hX)).obj W) (r : U ⟶ (ν (DataX hX)).obj T),
    IsPullback l f d g ∧ (DataX hX).transition f ∧ T ∈ affinoids X ∧
    v ≫ (ν (DataX hX)).map l = a ∧ r ≫ (ν (DataX hX)).map g = b ∧
    v ≫ (ν (DataX hX)).map f = q ≫ r ∧
    ∃ (A B : TateChart.{0}) (α : A.space ≅ (toAdic X).obj T)
      (β : B.space ≅ (toAdic X).obj W) (t : B.space ⟶ A.space)
      (ρ : A.R →+* Rat hX U) (σ : B.R →+* Rat hX V),
      IsStronglyNoetherian A.R ∧ FiniteChart t ∧ t ≫ α.hom = β.hom ≫ (toAdic X).map f ∧
      (∀ x, ρ (place α x) = (ι₀ hX U) (stageMap (DataX hX) (O) r x)) ∧
      (∀ y, σ (place β y) = (ι₀ hX V) (stageMap (DataX hX) (O) v y)) ∧
      (letI := (coord t).toAlgebra
       letI := ρ.toAlgebra
       letI := (genericMap p.val (resMap hX q)).toAlgebra
       Module.FaithfullyFlat A.R B.R ∧
       ∃ e : Rat hX U ⊗[A.R] B.R ≃ₐ[Rat hX U] Rat hX V, ∀ y, e (1 ⊗ₜ[A.R] y) = σ y)


include c u in
private theorem fromStage {hX : X.IsLocallyNoetherianAnalytic}
    {U V : Site hX} {a : V ⟶ (ν (DataX hX)).obj Y} {q : V ⟶ U}
    {b : U ⟶ (ν (DataX hX)).obj Z}
    (m : Model hX a q b) (w : ∀ i, Chart (m.f.app i)) (i : I) :
    FromStage (p := p) (d := d) a q b := by
  let F := Base U m w
  let G := Top V m w
  exact ⟨_, _, m.l.app i, m.f.app i, m.g.app i, leg (DataX hX) m.T i, leg (DataX hX) m.B i,
    m.pb i, m.step (analyticGeometry X hX) i, m.mem i, m.top i, m.base i, m.side i,
    (w i).A, (w i).B, (w i).a, (w i).b, (w i).g, F.send i, G.send i, (w i).strong,
    (w i).fin, (w i).comm, F.onInc i, G.onInc i, faithful (w i).fin (w i).surj,
    atLimit c u m w i⟩


private theorem regular {A : Type} [CommRing A] (F : Levels I p.val A) :
    (p.val : A) ∈ A⁰ :=
  mem_nonZeroDivisors_of_injective F.injective
    (by rw [map_natCast]; exact (unitLoc p.val A).mem_nonZeroDivisors)

include c u in
omit [HasFiniteLimits (AnalyticEtale X)] in
/-- Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.10, pp. 36–37.
The generic fibre of a single pulled-back transition is faithfully flat
finite étale. Both integral colimits are p-regular, and the upper colimit
is exactly the integral closure of the lower one in its generic extension.
The base change is witnessed by an ordinary affinoid pullback. -/
theorem genericFibre {hX : X.IsLocallyNoetherianAnalytic}
    {U V : Site hX} {a : V ⟶ (ν (DataX hX)).obj Y} {q : V ⟶ U}
    {b : U ⟶ (ν (DataX hX)).obj Z}
    (s : Square (DataX hX) (affinoids X) d a q b) :
    letI := AnalyticEtale.finiteLimits hX
    letI := (genericMap p.val (resMap hX q)).toAlgebra
    letI := ((ι₀ hX V).comp (resMap hX q)).toAlgebra
    Module.Finite (Rat hX U) (Rat hX V) ∧ Algebra.Etale (Rat hX U) (Rat hX V) ∧
    Module.FaithfullyFlat (Rat hX U) (Rat hX V) ∧ FaithfulSMul (Rat hX U) (Rat hX V) ∧
    (p.val : Ints hX U) ∈ (Ints hX U)⁰ ∧ (p.val : Ints hX V) ∈ (Ints hX V)⁰ ∧
    IsIntegralClosure (Ints hX V) (Ints hX U) (Rat hX V) ∧
    FromStage (p := p) (d := d) a q b := by
  let := AnalyticEtale.finiteLimits hX
  let := (genericMap p.val (resMap hX q)).toAlgebra
  let := ((ι₀ hX V).comp (resMap hX q)).toAlgebra
  obtain ⟨J, _, _, ⟨m⟩⟩ := common s
  let w := fun j => (chartExists (m.step (analyticGeometry X hX) j) (m.mem j)).some
  let i : J := Classical.choice IsCofiltered.nonempty
  obtain ⟨hf, he, hp⟩ := finiteAtLimit c u m w i
  exact ⟨hf, he, hp, inferInstance, regular (Base U m w), regular (Top V m w),
    closure c u m w, fromStage c u m w i⟩

omit [HasFiniteLimits (AnalyticEtale X)] in
/-- Integral trace on the actual square agrees after inverting p with the
finite projective trace. The finite and étale instances come from the square. -/
theorem trace_generic {hX : X.IsLocallyNoetherianAnalytic}
    {U V : Site hX} {a : V ⟶ (ν (DataX hX)).obj Y} {q : V ⟶ U}
    {b : U ⟶ (ν (DataX hX)).obj Z}
    (s : Square (DataX hX) (affinoids X) d a q b) (z : Ints hX V) :
    letI := AnalyticEtale.finiteLimits hX
    letI := (genericMap p.val (resMap hX q)).toAlgebra
    letI := (genericFibre c u s).1
    letI := (genericFibre c u s).2.1
    (ι₀ hX U) (trace (analyticGeometry X hX) (ordinary hX) s z) =
      finiteTrace (Rat hX U) (Rat hX V) ((ι₀ hX V) z) := by
  let := AnalyticEtale.finiteLimits hX
  let := (genericMap p.val (resMap hX q)).toAlgebra
  have := (genericFibre c u s).1
  have := (genericFibre c u s).2.1
  obtain ⟨J, _, _, ⟨m⟩⟩ := common s
  let w := fun j => (chartExists (m.step (analyticGeometry X hX) j) (m.mem j)).some
  exact traceAtLimit c u s m w z

end Analytic

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
