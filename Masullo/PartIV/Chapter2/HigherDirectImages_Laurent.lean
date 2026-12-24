module

public import Masullo.PartIV.Chapter2.FixedVectorRank
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Masullo.PartIV.Chapter2.HigherDirectImages_Laurent_Imports

/-! Complete IV.2.5.3.2, p. 426. The Laurent prism diagram.
After the first completion, invert ξ and complete at the uniformizer. The universal
property modulo each power determines the Frobenius and the diagram maps. -/

noncomputable section

namespace Masullo.PartIV.Shtukas.DirectImage.Laurent
open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct
open AlgebraicGeometry Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
open AdicCompletion

private theorem cancel_pair {A : Type*} [CommRing A] (a t : A)
    (ha : IsSMulRegular A a) (ht : ∀ z, a ∣ t * z → a ∣ z) (n : ℕ) (z : A)
    (hz : a * z ∈ (Ideal.span {a,t}) ^ (n + 1 + n)) : z ∈ (Ideal.span {a,t}) ^ n := by
  let I : Ideal A := Ideal.span {a, t}
  have ht_pow (n : ℕ) (z : A) : a ∣ t ^ n * z → a ∣ z := by
    induction n with
    | zero => simpa only [pow_zero, one_mul] using (id : (a ∣ z) → a ∣ z)
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact fun h ↦ ih (ht _ h)
  have h : a * z ∈ I ^ (n + 1 + n) := hz
  dsimp only [I] at h
  rw [Ideal.span_insert] at h
  obtain ⟨b, hb, c, hc, he⟩ := Submodule.mem_sup.mp
    (Ideal.sup_pow_add_le_pow_sup_pow (n := n + 1) (m := n) h)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb hc
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨c', rfl⟩ := hc
  have hd : a ∣ t ^ n * c' := ⟨z - a ^ n * b', by
    rw [mul_sub, ← mul_assoc, ← pow_succ', ← he, add_sub_cancel_left]⟩
  obtain ⟨d, hd⟩ := ht_pow n c' hd
  rw [hd, mul_left_comm (t ^ n), pow_succ' a, mul_assoc, ← mul_add] at he
  have he' : a ^ n * b' + t ^ n * d = z := ha he
  rw [← he']
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow
    (Ideal.subset_span (Set.mem_insert _ _)) n)) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) n))

private theorem chart_regular_completion {A : Type*} [CommRing A] (a t : A)
    (ha : IsSMulRegular A a) (ht : ∀ z, a ∣ t * z → a ∣ z) :
    IsSMulRegular (AdicCompletion (Ideal.span {a, t}) A)
      (algebraMap A (AdicCompletion (Ideal.span {a, t}) A) a) := by
  let I : Ideal A := Ideal.span {a, t}
  have hcancel := cancel_pair a t ha ht
  refine IsSMulRegular.of_right_eq_zero_of_smul fun z hz ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  have hz' : AdicCompletion.of I A a * z = 0 := hz
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n + 1 + n) z)
  have hm : a * w ∈ I ^ (n + 1 + n) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, hw, ← AdicCompletion.evalₐ_of I (n + 1 + n) a, ← map_mul, hz', _root_.map_zero]
  rw [← AdicCompletion.factor_evalₐTC (I := I) (show n ≤ n + 1 + n by omega) z,
    ← hw, Ideal.Quotient.factor_mk, _root_.map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hcancel n w hm)

-- Divisibility by a modulo every power descends to actual divisibility.
-- The loss of precision in cancel_pair dictates the subsequence used below.
private theorem completion_div {A : Type} [CommRing A] (a t : A)
    (ha : IsSMulRegular A a) (ht : ∀ z, a ∣ t * z → a ∣ z) :
    let I : Ideal A := Ideal.span {a,t}
    ∀ z : AdicCompletion I A, of I A a ∣ of I A t * z → of I A a ∣ z := by
  intro I z hz
  obtain ⟨w,hw⟩ := hz
  have h (n : ℕ) : ∃ u : A, evalₐ I n z = Ideal.Quotient.mk (I^n) (a*u) := by
    let k := 1 + (n+1)
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (evalₐ I k z)
    obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (evalₐ I k w)
    have he : t * x - a * y ∈ I^k := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_mul, map_mul, hx, hy, ← evalₐ_of I k t, ← evalₐ_of I k a,
        ← map_mul, ← map_mul, hw, sub_self]
    dsimp only [I,k] at he
    rw [Ideal.span_insert] at he
    obtain ⟨b,hb,c,hc,e⟩ := Submodule.mem_sup.mp
      (Ideal.sup_pow_add_le_pow_sup_pow (n := 1) (m := n+1) he)
    rw [pow_one, Ideal.mem_span_singleton] at hb
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hc
    obtain ⟨d,rfl⟩ := hc
    have hd : a ∣ t * (x - t^n*d) := by
      rw [mul_sub, ← mul_assoc, ← pow_succ', show t*x = b + t^(n+1)*d + a*y from
        (eq_sub_iff_add_eq.mp e).symm, add_right_comm, add_sub_cancel_right]
      exact dvd_add hb (dvd_mul_right _ _)
    obtain ⟨u,hu⟩ := ht _ hd
    refine ⟨u,?_⟩
    rw [← factor_evalₐTC (I := I) (show n ≤ k by omega) z, ← hx, Ideal.Quotient.factor_mk,
      ← hu, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _
        (Ideal.pow_mem_pow (show t ∈ I from Ideal.subset_span (by simp)) n)), sub_zero]
  choose u hu using h
  let k (n : ℕ) := n + 1 + n
  have hf (m n : ℕ) (hmn : m ≤ n) :
      evalₐ I m z = Ideal.Quotient.mk (I^m) (a * u n) := by
    rw [← factor_evalₐTC (I := I) hmn z, hu, Ideal.Quotient.factor_mk]
  have hc : IsAdicCauchy I A (fun n => u (k n)) := by
    intro m n hmn
    rw [SModEq.sub_mem, show I^m • (⊤ : Submodule A A) = I^m from Ideal.mul_top _]
    apply cancel_pair a t ha ht
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [mul_sub, map_sub, ← hu, ← hf (k m) (k n) (by unfold k; omega), sub_self]
  refine ⟨AdicCompletion.mk I A ⟨_,hc⟩,ext_evalₐ fun n => ?_⟩
  erw [map_mul, evalₐ_mk, evalₐ_of, ← map_mul]
  exact hf n (k n) (by unfold k; omega)

private theorem completed_test {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    (p t : B) (hp : IsSMulRegular R (algebraMap B R p))
    (ht : ∀ z : R, algebraMap B R p ∣ algebraMap B R t * z → algebraMap B R p ∣ z)
    (I : Ideal R) (he : I = Ideal.span {algebraMap B R p,algebraMap B R t}) :
    passes (ModuleCat.ofHom (Algebra.linearMap R (AdicCompletion I R) |>.restrictScalars B)) [p,t] := by
  subst I
  let a := algebraMap B R p
  let b := algebraMap B R t
  let I : Ideal R := Ideal.span {a,b}
  let C := AdicCompletion I R
  have hI : I.FG := Submodule.fg_span (Set.finite_insert.mpr (Set.finite_singleton _))
  have e : Ideal.span {algebraMap B C p,algebraMap B C t} = I.map (algebraMap R C) := by
    change _ = (Ideal.span {a,b}).map (algebraMap R C)
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
      IsScalarTower.algebraMap_apply B R C,IsScalarTower.algebraMap_apply B R C t]
  apply passes_pair
  · exact hp
  · rw [IsScalarTower.algebraMap_apply B R C]
    exact chart_regular_completion a b hp ht
  · exact ht
  · rw [IsScalarTower.algebraMap_apply B R C,IsScalarTower.algebraMap_apply B R C t]
    exact completion_div a b hp ht
  · intro x hx
    rw [e] at hx
    have h : I.map (algebraMap R C) ≤ RingHom.ker (evalₐ I 1).toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro z hz
      change evalₐ I 1 (of I R z) = 0
      rw [evalₐ_of, Ideal.Quotient.eq_zero_iff_mem, pow_one]
      exact hz
    have h' : evalₐ I 1 (of I R x) = 0 := h hx
    rw [evalₐ_of, Ideal.Quotient.eq_zero_iff_mem, pow_one] at h'
    exact h'
  · intro y
    obtain ⟨x,hx⟩ := Lift.approx I hI y 1
    rw [pow_one] at hx
    exact ⟨x,by rw [e]; exact hx⟩

section
variable {R B : Type} [CommRing R] [CommRing B]
private theorem ext (I : Ideal R) (J : Ideal B) (hI : I.FG) [IsAdicComplete J B]
    (f g : AdicCompletion I R →+* B)
    (hf : I.map (f.comp (algebraMap R _)) ≤ J)
    (he : ∀ z, f (of I R z) = g (of I R z)) : f = g := by
  have hg : I.map (g.comp (algebraMap R _)) ≤ J := by
    rwa [show g.comp (algebraMap R _) = f.comp (algebraMap R _) from
      RingHom.ext fun z => (he z).symm]
  refine RingHom.ext fun z => (IsHausdorff.eq_iff_smodEq («I» := J)).mpr fun n => ?_
  obtain ⟨r,hr⟩ := Lift.approx I hI z n
  have hh (u : AdicCompletion I R →+* B) (hu : I.map (u.comp (algebraMap R _)) ≤ J) :
      SModEq (J ^ n • (⊤ : Submodule B B)) (u z) (u (of I R r)) := by
    rw [SModEq.sub_mem, show J ^ n • (⊤ : Submodule B B) = J ^ n from Ideal.mul_top _,
      ← map_sub]
    rw [← Ideal.map_map] at hu
    apply Ideal.pow_right_mono hu n
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hr
  exact (hh f hf).trans (by rw [he]; exact (hh g hg).symm)

structure Loc (p t : R) where
  T : CommRingCat.{0}
  j : R →+* T
  reg : IsSMulRegular T (j p)
  comp : IsAdicComplete (Ideal.span {j p}) T
  unit : IsUnit (j t)
  lift {B : Type} [CommRing B] (f : R →+* B) (J : Ideal B)
    (hc : IsAdicComplete J B) (hp : f p ∈ J) (ht : IsUnit (f t)) :
    ∃! g : T →+* B, ∀ z, g (j z) = f z

private theorem away_lift (p t : R) (f : R →+* B) (J : Ideal B)
    (hc : IsAdicComplete J B) (hfp : f p ∈ J) (hft : IsUnit (f t)) :
    let L := Localization.Away t
    let i := algebraMap R L
    let I := Ideal.span {i p}
    ∃! u : AdicCompletion I L →+* B, ∀ z, u (of I L (i z)) = f z := by
  intro L i I
  let T := AdicCompletion I L
  let w := algebraMap L T
  have hI : I.FG := Submodule.fg_span_singleton _
  let v : L →+* B := IsLocalization.Away.lift t hft
  have hv (z) : v (i z) = f z := IsLocalization.Away.lift_eq _ _ _
  have hle : I.map v ≤ J := by
    rw [show I = Ideal.span {i p} from rfl,Ideal.map_span, Set.image_singleton,hv,
      Ideal.span_singleton_le_iff_mem]
    exact hfp
  obtain ⟨u, hu⟩ := Lift.extend I J v hle
  refine ⟨u,fun z => (hu (i z)).trans (hv z), ?_⟩
  intro g hg
  have hg' : g.comp w = v := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    exact RingHom.ext fun z => (hg z).trans (hv z).symm
  exact ext I J hI g u (by rw [show algebraMap L T = w from rfl, hg']; exact hle)
    fun z => (RingHom.congr_fun hg' z).trans (hu z).symm

private theorem loc (p t : R) (hp : IsSMulRegular R p) : Nonempty (Loc p t) := by
  let L := Localization.Away t
  let i := algebraMap R L
  let I := Ideal.span {i p}
  let T := AdicCompletion I L
  let w := algebraMap L T
  have hr : IsSMulRegular L (i p) := by
    exact hp.of_flat
  have hI : I.FG := Submodule.fg_span_singleton _
  refine ⟨⟨CommRingCat.of T, w.comp i, Disc.reg_complete I (i p) 1 (pow_one I) hr, ?_,
    (IsLocalization.Away.algebraMap_isUnit t (S := L)).map w, ?_⟩⟩
  · change IsAdicComplete (Ideal.span {w (i p)}) T
    have hh := (IsAdicComplete.map_algebraMap_iff (S := T) I T).mpr
      (AdicCompletion.isAdicComplete hI)
    change IsAdicComplete ((Ideal.span {i p}).map w) T at hh
    rwa [Ideal.map_span, Set.image_singleton] at hh
  · intro B _ f J hc hfp hft
    exact away_lift p t f J hc hfp hft

private theorem nil (t : B) (n : ℕ) (h : t^n = 0) : IsAdicComplete (Ideal.span {t}) B := by
  have hh : (Ideal.span {t}) ^ n • (⊤ : Submodule B B) = ⊥ := by
    rw [Ideal.span_singleton_pow,h,Ideal.span_singleton_eq_bot.mpr rfl,Submodule.bot_smul]
  exact {
    haus' := fun z hz => by simpa only [hh,SModEq.bot] using hz n
    prec' := fun f hf => by
      refine ⟨f n, fun k => ?_⟩
      rcases le_total k n with h'|h'
      · exact hf h'
      · have he : f n = f k := by simpa only [hh,SModEq.bot] using hf h'
        rw [he] }

variable {p t : R} (L : Loc p t)
private theorem Loc.ext (f g : L.T →+* B) (J : Ideal B) (hc : IsAdicComplete J B) (hp : f (L.j p) ∈ J)
    (he : ∀ z, f (L.j z) = g (L.j z)) : f = g :=
  (L.lift (f.comp L.j) J hc hp (L.unit.map f)).unique (fun _ => rfl) fun z => (he z).symm

private theorem Loc.modPow (n : ℕ) :
    let q := Ideal.Quotient.mk (Ideal.span {p ^ n})
    let b := Ideal.Quotient.mk (Ideal.span {L.j p ^ n})
    ∃ e : Localization.Away (q t) ≃+* (L.T ⧸ Ideal.span {L.j p ^ n}),
      ∀ z, e (algebraMap _ (Localization.Away (q t)) (q z)) = b (L.j z) := by
  intro q b
  let V := Localization.Away (q t)
  let u := algebraMap (R ⧸ Ideal.span {p^n}) V
  let v := u.comp q
  have hv : v p ^ n = 0 := by
    rw [← map_pow]
    simp only [v,q,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self (p ^ n)), _root_.map_zero]
  obtain ⟨g,hg,-⟩ := L.lift v _ (nil _ _ hv) (Ideal.mem_span_singleton_self _)
      (IsLocalization.Away.algebraMap_isUnit (q t) (S := V))
  let k := Ideal.Quotient.lift (Ideal.span {L.j p ^ n}) g (by
    change Ideal.span {L.j p ^ n} ≤ RingHom.ker g
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_pow,hg,hv])
  have hk (z) : k (b z) = g z := rfl
  have hb : b (L.j p) ^ n = 0 := by
    refine (map_pow b (L.j p) n).symm.trans ?_
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let d := Ideal.Quotient.lift (Ideal.span {p ^ n}) (b.comp L.j) (by
    change Ideal.span {p ^ n} ≤ RingHom.ker (b.comp L.j)
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_pow,RingHom.comp_apply]
    exact hb)
  let w : V →+* _ := IsLocalization.Away.lift (q t) (show IsUnit (d (q t)) from L.unit.map b)
  have hw (z) : w (v z) = b (L.j z) := IsLocalization.Away.lift_eq _ (show IsUnit (d (q t)) from L.unit.map b) (q z)
  have hkw : k.comp w = RingHom.id V := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (q t))
    refine RingHom.ext fun z => ?_
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (congrArg k (hw z)).trans ((hk _).trans (hg _))
  have hwk : w.comp g = b := by
    refine L.ext _ _ _ (nil _ _ hb) ?_ fun z => (congrArg w (hg z)).trans (hw z)
    rw [RingHom.comp_apply,hg,hw]
    exact Ideal.mem_span_singleton_self _
  refine ⟨RingEquiv.ofRingHom w k ?_ hkw,hw⟩
  refine RingHom.ext fun z => ?_
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact RingHom.congr_fun hwk z

private theorem Loc.modPow_as (n : ℕ) (s : L.T) (hs : s = L.j p) :
    let q := Ideal.Quotient.mk (Ideal.span {p ^ n})
    let b := Ideal.Quotient.mk (Ideal.span {s ^ n})
    ∃ e : Localization.Away (q t) ≃+* (L.T ⧸ Ideal.span {s ^ n}),
      ∀ z, e (algebraMap _ (Localization.Away (q t)) (q z)) = b (L.j z) := by
  subst s
  exact L.modPow n

private theorem tensorMap {D P Y : Type} [CommRing D] [CommRing P] [CommRing Y]
    [Algebra D P] [Algebra D Y] (f : P →+* B) (g : Y →+* B)
    (h : ∀ d : D, f (algebraMap D P d) = g (algebraMap D Y d)) :
    ∃ u : P ⊗[D] Y →+* B, ∀ z y, u (z ⊗ₜ[D] y) = f z * g y := by
  let : Algebra D B := (f.comp (algebraMap D P)).toAlgebra
  let a : P →ₐ[D] B := { toRingHom := f, commutes' := fun _ => rfl }
  let b : Y →ₐ[D] B := { toRingHom := g, commutes' := fun d => (h d).symm }
  exact ⟨(Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _)).toRingHom,fun z y =>
    Algebra.TensorProduct.lift_tmul _ _ _ _ _⟩

section Inverted
open Algebra.TensorProduct
variable {P W R : Type} [CommRing P] [CommRing W] [CommRing R] [Algebra P W] [Algebra P R]
    (p t : P) (L : Loc (algebraMap P R p) (algebraMap P R t))
    (b : W →+* L.T) (hb : ∀ z, b (algebraMap P W z) = L.j (algebraMap P R z))

local notation "Ten" => W ⊗[P] R
local notation "a" => algebraMap P W p
local notation "i" => algebraMap W Ten
local notation "j" => RingHomClass.toRingHom (includeRight (R := P) (A := W) (B := R))

-- Both sides represent inversion of t modulo p. The inverse on the quotient
-- comes from the lift on R. Uniqueness on W ensures that it fixes both factors.
include hb in
private theorem inverted_test (hf : Module.Flat P W) (hr : IsSMulRegular R (algebraMap P R p))
    (ht : IsUnit (algebraMap P W t))
    (hl : ∀ {Z : Type} [CommRing Z] (f : P →+* Z) (J : Ideal Z)
      (_ : IsAdicComplete J Z) (_ : f p ∈ J) (_ : IsUnit (f t)),
      ∃! g : W →+* Z, ∀ z, g (algebraMap P W z) = f z) :
    let := b.toAlgebra
    ∃ w : ModuleCat.of W Ten ⟶ ModuleCat.of W L.T,
      (∀ z : R, w (1 ⊗ₜ[P] z) = L.j z) ∧ passes w [a] := by
  let := b.toAlgebra
  obtain ⟨w,hw⟩ := tensorMap (D := P) b L.j hb
  have hi (z) : w (i z) = b z := (hw z 1).trans (by rw [map_one, mul_one])
  have hj (z) : w (j z) = L.j z := (hw 1 z).trans (by rw [map_one, one_mul])
  have he (z) : i (algebraMap P W z) = j (algebraMap P R z) :=
    RingHom.congr_fun (includeLeftRingHom_comp_algebraMap (R := P) (A := W) (B := R)) z
  let q := Ideal.Quotient.mk (Ideal.span {i a})
  let d := Ideal.Quotient.mk (Ideal.span {b a})
  have hq : q (i a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hd : d (b a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have cq := nil (q (i a)) 1 (by rw [pow_one,hq])
  have cd := nil (d (b a)) 1 (by rw [pow_one,hd])
  obtain ⟨r,hr',-⟩ := L.lift (q.comp j) _ cq
    (by rw [RingHom.comp_apply, ← he]; exact Ideal.mem_span_singleton_self _)
    (by rw [RingHom.comp_apply, ← he]; exact (ht.map i).map q)
  have e : r.comp w = q := by
    apply Algebra.TensorProduct.ringHom_ext
    · refine (hl ((q.comp i).comp (algebraMap P W)) _ cq
        (Ideal.mem_span_singleton_self _) ((ht.map i).map q)).unique ?_ (fun _ => rfl)
      intro z
      change r (w (i (algebraMap P W z))) = q (i (algebraMap P W z))
      rw [hi,hb,hr',RingHom.comp_apply]
      exact congrArg q (he z).symm
    · exact RingHom.ext fun z => (congrArg r (hj z)).trans (hr' z)
  let u := Ideal.Quotient.lift (Ideal.span {i a}) (d.comp w) (by
    change Ideal.span {i a} ≤ RingHom.ker (d.comp w)
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,RingHom.comp_apply,hi,hd])
  have hu (z) : u (q z) = d (w z) := rfl
  have eu : u.comp r = d := by
    apply L.ext _ _ _ cd
    · rw [RingHom.comp_apply,hr',RingHom.comp_apply,← he,hu,hi]
      exact Ideal.mem_span_singleton_self _
    · intro z
      rw [RingHom.comp_apply,hr',RingHom.comp_apply,hu,hj]
  let k : Ten →ₐ[W] L.T := { toRingHom := w, commutes' := hi }
  refine ⟨ModuleCat.ofHom k.toLinearMap,hj, passes_one _ _ ?_ ?_ ?_ ?_⟩
  · rw [he]
    intro x y h
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := W)
      (LinearMap.lsmul P R p) ((isSMulRegular_algebraMap_iff R).mp hr)
    have eq (x : Ten) : (LinearMap.lsmul P R p).lTensor W x =
        j (algebraMap P R p) * x := by
      induction x with
      | add x y hx hy => rw [_root_.map_add, hx, hy, mul_add]
      | tmul x y =>
        rw [LinearMap.lTensor_tmul,LinearMap.lsmul_apply,Algebra.smul_def]
        change x ⊗ₜ[P] (algebraMap P R p * y) = (1 ⊗ₜ[P] algebraMap P R p) * (x ⊗ₜ[P] y)
        rw [tmul_mul_tmul,one_mul]
    rw [eq,eq]
    exact h
  · change IsSMulRegular L.T (b a)
    rw [hb]
    exact L.reg
  · intro z hz
    change b a ∣ w z at hz
    obtain ⟨v,hv⟩ := hz
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q z = 0
    rw [← RingHom.congr_fun e z, RingHom.comp_apply, hv,map_mul, ← hi,
      show r (w (i a)) = 0 from (RingHom.congr_fun e _).trans hq,zero_mul]
  · intro y
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (r y)
    refine ⟨z,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
    change d (y - w z) = 0
    rw [map_sub,← hu,show q z = r y from hz,show u (r y) = d y from RingHom.congr_fun eu _,sub_self]

end Inverted
private theorem flat_div [Algebra R B] [Module.Flat R B] (p t : R)
    (ht : IsSMulRegular (R ⧸ Ideal.span {p}) t)
    (z : B) (hz : algebraMap R B p ∣ algebraMap R B t * z) : algebraMap R B p ∣ z := by
  let I := Ideal.span {p}
  let J := I.map (algebraMap R B)
  have hJ : J = Ideal.span {algebraMap R B p} := by simp only [J,I,Ideal.map_span,Set.image_singleton]
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
  have h (b : B) (hb : algebraMap R B p ∣ b) :
      b ⊗ₜ[R] (1 : R ⧸ I) = 0 := by
    change e (Ideal.Quotient.mk J b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show b ∈ J by rw [hJ, Ideal.mem_span_singleton]; exact hb),
      _root_.map_zero]
  have hx : z ⊗ₜ[R] (1 : R ⧸ I) = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := B) (LinearMap.lsmul R (R ⧸ I) t) ht
    rw [_root_.map_zero,LinearMap.lTensor_tmul,LinearMap.lsmul_apply,← TensorProduct.smul_tmul,
      Algebra.smul_def]
    exact h _ hz
  rw [← Ideal.mem_span_singleton,← hJ,← Ideal.Quotient.eq_zero_iff_mem]
  exact e.injective (hx.trans (_root_.map_zero e).symm)

private theorem regular [Algebra R B] [Module.Flat R B] (p t : R) (hp : IsSMulRegular R p)
    (ht : IsSMulRegular (R ⧸ Ideal.span {p}) t) :
    let I := (Ideal.span {p,t}).map (algebraMap R B)
    IsSMulRegular (AdicCompletion I B) (algebraMap R (AdicCompletion I B) p) := by
  intro I
  rw [IsScalarTower.algebraMap_apply R B (AdicCompletion I B)]
  have he : I = Ideal.span {algebraMap R B p,algebraMap R B t} := by
    rw [show I = (Ideal.span {p,t}).map (algebraMap R B) from rfl,
      Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  exact he.symm ▸ chart_regular_completion _ _ hp.of_flat (flat_div p t ht)

end

section Tensor
variable {D P : Type} [CommRing D] [CommRing P] [Algebra D P] (p t : P)
local notation "BB[" Z "]" => (P ⊗[D] (Z : Type))
local notation "II[" Z "]" => (Ideal.map (algebraMap (P) BB[Z]) (Ideal.span (insert p (singleton t))))
local notation "CC[" Z "]" => AdicCompletion II[Z] BB[Z]
local notation "ii[" Z "]" => algebraMap (P) CC[Z]
local notation "jj[" Z "]" => RingHom.comp (algebraMap BB[Z] CC[Z])
  (AlgHom.toRingHom (Algebra.TensorProduct.includeRight (R := D) (A := P) (B := (Z : Type))))

variable (Z : CommAlgCat.{0} D)
include p t Z in
private theorem on_tensor (z : P) (y : Z) :
    of II[Z] BB[Z] (z ⊗ₜ[D] y) = ii[Z] z * jj[Z] y := by
  rw [IsScalarTower.algebraMap_apply P BB[Z] CC[Z],RingHom.comp_apply,← map_mul]
  change _ = algebraMap BB[Z] CC[Z] ((z ⊗ₜ[D] (1 : Z)) * ((1 : P) ⊗ₜ[D] y))
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rfl

include p t Z in
private theorem incl_base (d : D) : jj[Z] (algebraMap D Z d) = ii[Z] (algebraMap D P d) := by
  rw [IsScalarTower.algebraMap_apply P BB[Z] CC[Z],RingHom.comp_apply]
  change algebraMap BB[Z] CC[Z] ((1 : P) ⊗ₜ[D] (algebraMap D Z d)) =
    algebraMap BB[Z] CC[Z] ((algebraMap D P d) ⊗ₜ[D] (1 : Z))
  rw [show algebraMap D Z d = d • (1 : Z) by rw [Algebra.smul_def,mul_one]]
  rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one]

include p t Z in
private theorem fg : II[Z].FG :=
  Ideal.FG.map (Submodule.fg_span (Set.finite_insert.mpr (Set.finite_singleton t)) (R := P) (s := {p,t})) (algebraMap P BB[Z])

include p t Z in
private theorem cp : IsAdicComplete ((Ideal.span {p,t}).map ii[Z]) CC[Z] := by
  have hc := (IsAdicComplete.map_algebraMap_iff (S := CC[Z]) II[Z] CC[Z]).mpr
    (AdicCompletion.isAdicComplete (fg p t Z))
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq] at hc
  exact hc

private theorem mem_span (v : P →+* P) (hp : v p = p)
    (ht : ∃ n : ℕ, 0 < n ∧ p ∣ v t - t ^ n) :
    (Ideal.span {p,t}).map v ≤ Ideal.span {p,t} := by
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,hp,Ideal.span_insert]
  refine sup_le (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert ..))) ?_
  rw [Ideal.span_singleton_le_iff_mem]
  obtain ⟨n,hn,h⟩ := ht
  have hp' : p ∈ Ideal.span {p,t} := Ideal.subset_span (Set.mem_insert ..)
  have ht' : t ∈ Ideal.span {p,t} := Ideal.subset_span (by simp)
  have hh : v t - t^n ∈ Ideal.span {p,t} := Ideal.mem_of_dvd _ h hp'
  simpa only [sub_add_cancel] using (Ideal.span {p,t}).add_mem hh
    (Ideal.pow_mem_of_mem _ ht' _ hn)

variable {Z} {Y : CommAlgCat.{0} D}
include p t Z Y in
private theorem extendC (f : Z →+* Y) (u : P →+* P)
    (v : D →+* D) (h : ∀ d : D, f (algebraMap D Z d) = algebraMap D Y (v d))
    (h' : ∀ d, u (algebraMap D P d) = algebraMap D P (v d))
    (hi : (Ideal.span {p,t}).map u ≤ Ideal.span {p,t}) :
    ∃ F : CC[Z] →+* CC[Y], (∀ z : P, F (ii[Z] z) = ii[Y] (u z)) ∧
      ∀ y : Z, F (jj[Z] y) = jj[Y] (f y) := by
  obtain ⟨w,hw⟩ := tensorMap («D» := D) (ii[Y].comp u) (jj[Y].comp f) (fun d => by
    rw [RingHom.comp_apply, RingHom.comp_apply,h, incl_base]
    exact congrArg ii[Y] (h' d))
  have he (z) : w (algebraMap P BB[Z] z) = ii[Y] (u z) := by
    change w (z ⊗ₜ[D] (1 : Z)) = _
    rw [hw,map_one,mul_one]
    rfl
  have hc := cp p t Y
  obtain ⟨F,hF⟩ := Lift.extend II[Z] _ w (show II[Z].map w ≤ (Ideal.span {p,t}).map ii[Y] by
    rw [Ideal.map_map,show w.comp (algebraMap P BB[Z]) = ii[Y].comp u from RingHom.ext he,
      ← Ideal.map_map]
    exact Ideal.map_mono hi)
  refine ⟨F, fun z => ?_,fun y => ?_⟩
  · rw [IsScalarTower.algebraMap_apply P BB[Z] CC[Z]]
    exact (hF _).trans (he z)
  · change F (of II[Z] BB[Z] ((1 : P) ⊗ₜ[D] y)) = _
    rw [hF,hw,map_one,one_mul]
    rfl

include p t Z Y in
private theorem extC (f g : CC[Z] →+* CC[Y]) (u : P →+* P)
    (hi : (Ideal.span {p,t}).map u ≤ Ideal.span {p,t})
    (hf : ∀ z, f (ii[Z] z) = ii[Y] (u z))
    (hg : ∀ z, g (ii[Z] z) = ii[Y] (u z))
    (he : ∀ z : Z, f (jj[Z] z) = g (jj[Z] z)) : f = g := by
  have hc := cp p t Y
  refine ext II[Z] ((Ideal.span {p,t}).map ii[Y]) (fg p t Z) f g ?_ ?_
  · rw [Ideal.map_map, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq,
      show f.comp ii[Z] = ii[Y].comp u from RingHom.ext hf,← Ideal.map_map]
    exact Ideal.map_mono hi
  · intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b => rw [on_tensor,map_mul,map_mul,hf,hg,he]
    | add a b h k => rw [_root_.map_add,_root_.map_add,_root_.map_add,h,k]

def completed (Z : CommAlgCat.{0} D) := CommRingCat.of CC[Z]
def left (Z : CommAlgCat.{0} D) : P →+* completed p t Z := ii[Z]
def right (Z : CommAlgCat.{0} D) : Z →+* completed p t Z := jj[Z]

private theorem reg (Z : CommAlgCat.{0} D) (hf : Module.Flat D Z)
    (hp : IsSMulRegular P p) (ht : IsSMulRegular (P ⧸ Ideal.span {p}) t) :
    IsSMulRegular (completed p t Z) (left p t Z p) :=
  regular (B := BB[Z]) _ _ hp ht

private theorem lift_tensor (f : Z →+* Y) (u : P →+* P)
    (v : D →+* D) (h : ∀ d : D, f (algebraMap D Z d) = algebraMap D Y (v d))
    (h' : ∀ d, u (algebraMap D P d) = algebraMap D P (v d))
    (hi : (Ideal.span {p,t}).map u ≤ Ideal.span {p,t}) :
    ∃ F : completed p t Z →+* completed p t Y, (∀ z, F (left p t Z z) = left p t Y (u z)) ∧
      ∀ y, F (right p t Z y) = right p t Y (f y) :=
  extendC p t f u v h h' hi

private theorem ext_tensor (f g : completed p t Z →+* completed p t Y) (u : P →+* P)
    (hi : (Ideal.span {p,t}).map u ≤ Ideal.span {p,t})
    (hf : ∀ z, f (left p t Z z) = left p t Y (u z))
    (hg : ∀ z, g (left p t Z z) = left p t Y (u z))
    (he : ∀ z, f (right p t Z z) = g (right p t Z z)) : f = g :=
  extC p t (Z := Z) (Y := Y) f g u hi hf hg he

private theorem right_base (Z : CommAlgCat.{0} D) (d : D) :
    right p t Z (algebraMap D Z d) = left p t Z (algebraMap D P d) :=
  incl_base p t Z d

private theorem tensor_eq (Z : CommAlgCat.{0} D) (z : P) (y : Z) :
    (of II[Z] BB[Z] (z ⊗ₜ[D] y) : completed p t Z) = left p t Z z * right p t Z y :=
  on_tensor p t Z z y
end Tensor

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c} {x : PlaceIndex F H}
variable (A : WittPeriod G x)
local notation "D" => PowerSeries (HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x))
local notation "π" => WittPeriod.base A (canonicalLocalUniformizer (PlaceIndex.v x))

private theorem pi_ne : π ≠ 0 := by
  intro h
  have hz := RingHom.congr_fun A.extendsBase (canonicalLocalUniformizer x.v)
  rw [RingHom.comp_apply,h,_root_.map_zero] at hz
  exact (canonicalLocalUniformizer_irreducible x.v).ne_zero
    (A.faithful (hz.symm.trans (_root_.map_zero _).symm))

private theorem xi_reg : IsSMulRegular (A.P ⧸ Ideal.span {π}) A.xi := by
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro z hz
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Algebra.smul_def,Ideal.Quotient.algebraMap_eq,← map_mul,Ideal.Quotient.eq_zero_iff_mem] at hz
  rw [Ideal.Quotient.eq_zero_iff_mem]
  rw [← A.integralTilt,RingHom.mem_ker,RingHom.comp_apply] at hz ⊢
  rw [map_mul,map_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left A.positive.1

private theorem pow_eq : ∃ n : ℕ, 0 < n ∧ π ∣ A.frob A.xi - A.xi ^ n := by
  refine ⟨x.v.asIdeal.absNorm,Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr ?_,?_⟩
  · exact mem_nonZeroDivisors_of_ne_zero x.v.ne_bot
  rw [← Ideal.mem_span_singleton, ← A.integralTilt, RingHom.mem_ker,RingHom.comp_apply,
    map_sub,A.commute,map_pow,map_sub,A.liftQ,map_pow,sub_self]

private theorem witt_lift {B : Type} [CommRing B] (f : A.P →+* B) (J : Ideal B)
    (hc : IsAdicComplete J B) (hp : f π ∈ J) (ht : IsUnit (f A.xi)) :
    ∃! u : A.W →+* B, ∀ z, u (A.inc z) = f z := by
  obtain ⟨e,he⟩ := witt_completion G x A
  obtain ⟨u,hu,uniq⟩ := away_lift π A.xi f J hc hp ht
  refine ⟨u.comp e.symm.toRingHom,fun z => ?_,?_⟩
  · rw [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,← he,e.symm_apply_apply,hu]
  · intro v hv
    have h := uniq (v.comp e.toRingHom) (fun z => (congrArg v (he z)).trans (hv z))
    exact RingHom.ext fun z => (congrArg v (e.apply_symm_apply z)).symm.trans
      (RingHom.congr_fun h (e.symm z))

private theorem frob_pi : A.frob π = π := by
  apply A.inj
  rw [A.commute,show A.inc π = A.coeff (canonicalLocalUniformizer x.v) from
    RingHom.congr_fun A.extendsBase _,A.fixes]

private theorem unit_of_congr {R : Type} [CommRing R] {p t z : R}
    (hc : IsAdicComplete (Ideal.span {p}) R) (ht : IsUnit t)
    (n : ℕ) (h : p ∣ z - t^n) : IsUnit z := by
  obtain ⟨w,hw⟩ := (isUnit_iff_exists_inv.mp (ht.pow n))
  suffices IsUnit (z*w) from isUnit_of_mul_isUnit_left this
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  apply IsAdicComplete.le_jacobson (Ideal.span {p})
  rw [← hw,← sub_mul,Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_left h _

local instance alg : Algebra D A.P := A.u.toAlgebra

section Flat

open FixedVectorCompletion
local notation "ρ" => LocalGround.intMap (canonicalLocalGround g (PlaceIndex.liesOver x))
  (canonicalLocalUniformizer (PlaceIndex.v x))

-- Flatness of the two individual maps, as in FixedVectorRank.WittScalar.
private theorem inc_flat : A.inc.Flat := by
  apply principalLocalFlat A.inc A.inj (A.base (canonicalLocalUniformizer x.v))
  · rw [show A.inc (A.base (canonicalLocalUniformizer x.v)) =
      A.coeff (canonicalLocalUniformizer x.v) from DFunLike.congr_fun A.extendsBase _]
    exact A.uniformizer
  · exact A.integralTilt

private theorem u_flat : A.u.Flat := by
  let V := x.w.adicCompletionIntegers H
  let D₀ := D
  let p : D₀ := PowerSeries.C ρ
  let t := A.base (canonicalLocalUniformizer x.v)
  let : Algebra D₀ A.P := A.u.toAlgebra
  let I : Ideal D₀ := Ideal.span {p}
  let J := I.map (algebraMap D₀ A.P)
  have ht : algebraMap D₀ A.P p = t := A.coefficients _
  have hJ : J = Ideal.span {t} := by
    change (Ideal.span {p}).map (algebraMap D₀ A.P) = _
    rw [Ideal.map_span, Set.image_singleton, ht]
  have hcomplete : IsAdicComplete I A.P :=
    (IsAdicComplete.map_algebraMap_iff («S» := A.P) I A.P).mp
      (show IsAdicComplete J A.P by rw [hJ]; exact A.completeP)
  have hreg : IsSMulRegular A.P p := by
    rw [← isSMulRegular_algebraMap_iff A.P, ht]
    refine mul_right_injective₀ ?_
    intro h
    have e : A.inc t = A.coeff (canonicalLocalUniformizer x.v) :=
      DFunLike.congr_fun A.extendsBase _
    exact (canonicalLocalUniformizer_irreducible x.v).ne_zero
      (A.faithful (e.symm.trans ((congrArg A.inc h).trans ((map_zero A.inc).trans (map_zero A.coeff).symm))))
  have hI : I = (Ideal.span {ρ} : Ideal V).map PowerSeries.C := by
    rw [Ideal.map_span, Set.image_singleton]
  let e := (Ideal.quotEquivOfEq hI).trans
    (PowerSeries.quotientMapCEquiv (Ideal.span {ρ} : Ideal V) (Submodule.fg_span_singleton _))
  have hmax : (Ideal.span {ρ} : Ideal V).IsMaximal :=
    (localUniformizer_span_eq_maximalIdeal (canonicalLocalGround g x.liesOver)
      _ (canonicalLocalUniformizer_irreducible x.v)) ▸ inferInstance
  let : Field (V ⧸ Ideal.span {ρ}) := Ideal.Quotient.field _
  have hD : IsDomain (D₀ ⧸ I) := e.toMulEquiv.isDomain
  have hP : IsPrincipalIdealRing (D₀ ⧸ I) :=
    .of_surjective e.symm.toRingHom e.symm.surjective
  have hJker : J = RingHom.ker ((IsLocalRing.residue A.W).comp A.inc) :=
    hJ.trans A.integralTilt.symm
  have hJprime : J.IsPrime := hJker ▸ RingHom.ker_isPrime _
  have : IsDomain (A.P ⧸ J) := Ideal.Quotient.isDomain J
  have hinj : Function.Injective (algebraMap (D₀ ⧸ I) (A.P ⧸ J)) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    apply le_antisymm ?_ bot_le
    intro a ha
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [RingHom.mem_ker, Ideal.Quotient.algebraMap_quotient_map_quotient,
      Ideal.Quotient.eq_zero_iff_mem] at ha
    change algebraMap D₀ A.P s ∈ J at ha
    rw [hJker] at ha
    have hs : s ∈ RingHom.ker (((IsLocalRing.residue A.W).comp A.inc).comp A.u) := ha
    rw [A.modPi] at hs
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hs
  have : Module.IsTorsionFree (D₀ ⧸ I) (A.P ⧸ J) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Module.Flat (D₀ ⧸ I) (A.P ⧸ J) := inferInstance
  have := Disc.flatReduction (T := A.P) p
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hreg)

private theorem radical :
    (Ideal.span {PowerSeries.C ρ,(PowerSeries.X : D)}).map A.u ≤
      (Ideal.span {π,A.xi}).radical := by
  let J : Ideal A.P := Ideal.span {π,A.xi}
  have hπ : π ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have h : PowerSeries.C ρ ∣ G.localDivisionFactor x.v x.w 1 -
      (PowerSeries.X : D) ^ (x.v.asIdeal.absNorm ^ 0 * (x.v.asIdeal.absNorm-1)) := by
    rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, map_sub,
      G.localDivisionFactor_mod_uniformizer (canonicalLocalGround g x.liesOver)
        _ (canonicalLocalUniformizer_irreducible x.v),map_pow,PowerSeries.map_X,sub_self]
  have hh := map_dvd A.u h
  rw [map_sub, map_pow, A.coefficients] at hh
  have hd : A.u (G.localDivisionFactor x.v x.w 1) ∈ J := by
    rw [← Ideal.span_singleton_le_iff_mem,A.division,Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,A.coefficients,
    Ideal.span_insert, sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
  refine ⟨Ideal.le_radical hπ,x.v.asIdeal.absNorm ^ 0 * (x.v.asIdeal.absNorm-1),?_⟩
  have hs := J.sub_mem hd (J.mem_of_dvd hh hπ)
  rwa [sub_sub_cancel] at hs

end Flat
local notation "C[" Z "]" => completed π (WittPeriod.xi A) Z
local notation "i[" Z "]" => left π (WittPeriod.xi A) Z
local notation "j[" Z "]" => right π (WittPeriod.xi A) Z

variable {Z Y : CommAlgCat.{0} (PowerSeries (x.w.adicCompletionIntegers H))}
structure Term (Z : CommAlgCat.{0} (PowerSeries (x.w.adicCompletionIntegers H))) where
  l : Loc (i[Z] π) (i[Z] A.xi)
  w : A.W →+* l.T
  w_inc (z : A.P) : w (A.inc z) = l.j (i[Z] z)

private theorem term (Z : CommAlgCat.{0} (PowerSeries (x.w.adicCompletionIntegers H))) (hZ : Module.Flat D Z) : Nonempty (Term A Z) := by
  have hr : IsSMulRegular C[Z] (i[Z] π) :=
    reg π A.xi Z hZ (IsSMulRegular.of_ne_zero (pi_ne A)) (xi_reg A)
  obtain ⟨l⟩ := loc _ (i[Z] A.xi) hr
  obtain ⟨u,hu,-⟩ := witt_lift A (l.j.comp i[Z]) _ l.comp (Ideal.mem_span_singleton_self _) l.unit
  exact ⟨⟨l,u,hu⟩⟩

namespace Term
variable {A} (L : Term A Z) (M : Term A Y)

def obj : CommAlgCat.{0} A.W :=
  letI : Algebra A.W L.l.T := L.w.toAlgebra
  CommAlgCat.of A.W L.l.T

def inclusion : Z →+* L.obj := L.l.j.comp j[Z]

private theorem inclusion_base (d : D) : L.inclusion (algebraMap D Z d) =
    algebraMap A.W L.obj (A.inc (A.u d)) := by
  change L.l.j (j[Z] (algebraMap D Z d)) = L.w (A.inc (A.u d))
  rw [right_base,L.w_inc]
  rfl

private theorem lift (F : C[Z] →+* C[Y]) (u : A.P →+* A.P)
    (hu : ∀ z, F (i[Z] z) = i[Y] (u z)) (hp : u π = π)
    (ht : ∃ n : ℕ, 0 < n ∧ π ∣ u A.xi - A.xi ^ n) :
    ∃ f : L.obj →+* M.obj, ∀ z, f (L.l.j z) = M.l.j (F z) := by
  refine (L.l.lift (M.l.j.comp F) _ M.l.comp ?_ ?_).exists
  · rw [RingHom.comp_apply,hu,hp]
    exact Ideal.mem_span_singleton_self _
  · obtain ⟨n,-,hn⟩ := ht
    rw [RingHom.comp_apply,hu]
    refine unit_of_congr M.l.comp M.l.unit n ?_
    simpa only [RingHom.comp_apply,map_sub,map_pow] using map_dvd (M.l.j.comp i[Y]) hn

private theorem ext_l (f h : L.obj →+* M.obj) (u : A.P →+* A.P) (hp : u π = π)
    (he : ∀ z, f (L.l.j z) = h (L.l.j z)) (hf : ∀ z, f (L.l.j (i[Z] z)) = M.l.j (i[Y] (u z))) :
    f = h := by
  apply L.l.ext f h _ M.l.comp _ he
  exact Ideal.mem_span_singleton.mpr (dvd_of_eq ((hf π).trans
    (congrArg (M.l.j.comp i[Y]) hp)).symm)

private theorem witt_base (v : A.W →+* A.W) (u : A.P →+* A.P) (hp : u π = π)
    (hv : ∀ z, v (A.inc z) = A.inc (u z))
    (f : L.obj →+* M.obj) (h : ∀ z, f (L.l.j (i[Z] z)) = M.l.j (i[Y] (u z)))
    (w : A.W) : f (L.w w) = M.w (v w) := by
  have ht : IsUnit (M.l.j (i[Y] (u A.xi))) := by
    exact (h A.xi) ▸ (L.l.unit.map f)
  have hd : (M.l.j.comp (i[Y].comp u)) π ∈ Ideal.span {M.l.j (i[Y] π)} := by
    rw [RingHom.comp_apply,RingHom.comp_apply,hp]
    exact Ideal.mem_span_singleton_self _
  have k := witt_lift A _ _ M.l.comp hd ht
  have he : f.comp L.w = M.w.comp v := k.unique
    (fun z => (congrArg f (L.w_inc z)).trans (h z))
    fun z => (congrArg M.w (hv z)).trans (M.w_inc (u z))
  exact RingHom.congr_fun he w

structure Arrow (v : D →+* D) (u : A.P →+* A.P) (f : Z →+* Y) where
  pre : C[Z] →+* C[Y]
  preBase (z) : pre (i[Z] z) = i[Y] (u z)
  preExt (z) : pre (j[Z] z) = j[Y] (f z)
  post : L.obj →+* M.obj
  postExt (z) : post (L.l.j z) = M.l.j (pre z)

private theorem arrow (f : Z →+* Y) (u : A.P →+* A.P) (v : D →+* D)
    (h : ∀ d : D, f (algebraMap D Z d) = algebraMap D Y (v d))
    (h' : ∀ d, u (A.u d) = A.u (v d))
    (hp : u π = π) (ht : ∃ n : ℕ, 0 < n ∧ π ∣ u A.xi - A.xi ^ n) :
    Nonempty (Arrow L M v u f) := by
  obtain ⟨F,hF,hf⟩ := lift_tensor π A.xi f u v h h' (mem_span π A.xi u hp ht)
  obtain ⟨k,hk⟩ := L.lift M F u hF hp ht
  exact ⟨⟨F,hF,hf,k,hk⟩⟩

private theorem id_pow (a : A.P) : ∃ n : ℕ, 0 < n ∧ π ∣ RingHom.id A.P a - a^n :=
  ⟨1, Nat.one_pos, by rw [RingHom.id_apply,pow_one,sub_self]; exact dvd_zero _⟩

def map (f : Z ⟶ Y) : Arrow L M (RingHom.id _) (RingHom.id _) f.hom.toRingHom :=
  (L.arrow M _ _ _ (fun d => f.hom.commutes d) (fun _ => rfl) rfl (id_pow A.xi)).some

def frob (σ : Z →+* Z) (hσ : ∀ d, σ (algebraMap D Z d) =
    algebraMap D Z (G.localFrobenius (canonicalLocalGround g x.liesOver) d)) :
    Arrow L L (G.localFrobenius (canonicalLocalGround g x.liesOver)) A.frob.toRingHom σ :=
  (L.arrow L _ _ _ hσ (fun d => (RingHom.congr_fun A.equivariant d).symm)
    (frob_pi A) (pow_eq A)).some

private theorem post_base {v : D →+* D} {u : A.P →+* A.P} {f : Z →+* Y} (a : Arrow L M v u f)
    (z : A.P) : a.post (L.l.j (i[Z] z)) = M.l.j (i[Y] (u z)) :=
  (a.postExt _).trans (congrArg M.l.j (a.preBase z))

def morphism (f : Z ⟶ Y) : L.obj ⟶ M.obj :=
  CommAlgCat.ofHom (X := L.obj) (Y := M.obj) (R := A.W)
    { toRingHom := (L.map M f).post
      commutes' := L.witt_base M (RingHom.id _) (RingHom.id _) rfl (fun _ => rfl)
        _ (L.post_base M (L.map M f)) }

private theorem post_equal {v w : D →+* D} {u : A.P →+* A.P}
    {f h : Z →+* Y} (a : Arrow L M v u f) (b : Arrow L M w u h)
    (hp : u π = π) (ht : ∃ n : ℕ, 0 < n ∧ π ∣ u A.xi - A.xi ^ n)
    (e : ∀ z, f z = h z) : a.post = b.post := by
  have hh : a.pre = b.pre := ext_tensor π A.xi _ _ u (mem_span π A.xi u hp ht)
    a.preBase b.preBase (fun z => by rw [a.preExt,b.preExt,e])
  refine ext_l L M _ _ u hp ?_ (post_base L M a)
  intro z
  exact (a.postExt z).trans ((congrArg (fun k : C[Z] →+* C[Y] => M.l.j (k z)) hh).trans
    (b.postExt z).symm)

def identity : Arrow L L (RingHom.id _) (RingHom.id _) (RingHom.id _) where
  pre := RingHom.id _
  preBase _ := rfl
  preExt _ := rfl
  post := RingHom.id _
  postExt _ := rfl

variable {N : CommAlgCat.{0} (PowerSeries (x.w.adicCompletionIntegers H))} (O : Term A N)
def composite {v v' : D →+* D} {u u' : A.P →+* A.P}
    {f : Z →+* Y} {h : Y →+* N} (a : Arrow L M v u f) (b : Arrow M O v' u' h) :
    Arrow L O (v'.comp v) (u'.comp u) (h.comp f) where
  pre := b.pre.comp a.pre
  preBase z := (congrArg b.pre (a.preBase z)).trans (b.preBase _)
  preExt z := (congrArg b.pre (a.preExt z)).trans (b.preExt _)
  post := b.post.comp a.post
  postExt z := (congrArg b.post (a.postExt z)).trans (b.postExt _)

private theorem morphism_id : L.morphism L (𝟙 Z) = 𝟙 L.obj := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  exact RingHom.congr_fun (L.post_equal L (L.map L (𝟙 Z)) (identity L)
    rfl (id_pow A.xi) (fun _ => rfl))
private theorem morphism_comp (f : Z ⟶ Y) (h : Y ⟶ N) :
    L.morphism O (f ≫ h) = L.morphism M f ≫ M.morphism O h := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  exact RingHom.congr_fun (L.post_equal O (L.map O (f ≫ h))
    (composite L M O (L.map M f) (M.map O h)) rfl (id_pow A.xi) (fun _ => rfl))

local notation "φ" => IntegralModel.localFrobenius G (canonicalLocalGround g (PlaceIndex.liesOver x))
private theorem frob_nat (f : Z ⟶ Y) (σ : Z →+* Z) (τ : Y →+* Y)
    (hσ : ∀ d, σ (algebraMap D Z d) = algebraMap D Z (φ d))
    (hτ : ∀ d, τ (algebraMap D Y d) = algebraMap D Y (φ d))
    (he : ∀ z, f (σ z) = τ (f z)) (r : L.obj) :
    L.morphism M f ((L.frob σ hσ).post r) = (M.frob τ hτ).post (L.morphism M f r) :=
  by
    let l := composite L L M (L.frob σ hσ) (L.map M f)
    let r' := composite L M M (L.map M f) (M.frob τ hτ)
    exact RingHom.congr_fun (L.post_equal M (u := A.frob.toRingHom)
      l r' (frob_pi A) (pow_eq A) he) r

private theorem incl_nat (f : Z ⟶ Y) (r : Z) :
    L.morphism M f (L.inclusion r) = M.inclusion (f r) :=
  ((L.map M f).postExt (j[Z] r)).trans (congrArg M.l.j ((L.map M f).preExt r))

private theorem onW (σ : Z →+* Z) (hσ : ∀ d, σ (algebraMap D Z d) = algebraMap D Z (φ d)) (r : A.W) :
    (L.frob σ hσ).post (algebraMap A.W L.obj r) = algebraMap A.W L.obj (A.varphi r) :=
  L.witt_base L A.varphi.toRingHom A.frob.toRingHom (frob_pi A)
    (fun z => (A.commute z).symm) _ (L.post_base L (L.frob σ hσ)) r

private theorem laurent (σ : Z →+* Z) (hσ : ∀ d, σ (algebraMap D Z d) = algebraMap D Z (φ d)) :
    IsLaurentPrism G x A Z L.obj σ (L.frob σ hσ).post L.inclusion := by
  let a := L.frob σ hσ
  have hw : algebraMap A.W L.obj (A.inc π) = L.l.j (i[Z] π) := L.w_inc _
  rw [IsLaurentPrism]
  dsimp only
  refine ⟨?_,?_,a.pre,L.l.j,?_,?_,a.postExt,fun n => L.l.modPow_as (n+1) _ hw⟩
  · rw [hw]; exact L.l.comp
  · rw [hw]; exact L.l.reg
  · intro z y
    exact (congrArg a.pre (tensor_eq π A.xi Z z y)).trans
      ((map_mul a.pre _ _).trans (by
        rw [a.preBase,a.preExt]
        exact (tensor_eq π A.xi Z (A.frob z) (σ y)).symm))
  · intro z y
    exact (congrArg L.l.j (tensor_eq π A.xi Z z y)).trans
      ((map_mul L.l.j _ _).trans (congrArg (· * L.inclusion y) (L.w_inc z).symm))

end Term
attribute [local instance] HasDerivedCategory.standard

private def firstObj (Z : CommAlgCat.{0} D) : CommAlgCat.{0} A.P :=
  let B := A.P ⊗[D] (Z : Type)
  let I := (Ideal.span {π,A.xi}).map (algebraMap A.P B)
  CommAlgCat.of A.P (AdicCompletion I B)

namespace Term
variable {A} (L : Term A Z) (M : Term A Y)
private def preMap (f : Z ⟶ Y) : firstObj A Z ⟶ firstObj A Y :=
  CommAlgCat.ofHom (X := firstObj A Z) (Y := firstObj A Y) (R := A.P)
    { toRingHom := (L.map M f).pre, commutes' := (L.map M f).preBase }

private theorem pre_id : L.preMap L (𝟙 Z) = 𝟙 (firstObj A Z) := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  let k := L.map L (𝟙 Z)
  exact RingHom.congr_fun (ext_tensor π A.xi k.pre (RingHom.id _) (RingHom.id _)
    (mem_span π A.xi _ rfl (id_pow A.xi)) k.preBase (fun _ => rfl) k.preExt)

private theorem pre_comp {N : CommAlgCat.{0} D} (O : Term A N) (f : Z ⟶ Y) (g' : Y ⟶ N) :
    L.preMap O (f ≫ g') = L.preMap M f ≫ M.preMap O g' := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  let k := L.map O (f ≫ g')
  let b := composite L M O (L.map M f) (M.map O g')
  exact RingHom.congr_fun (ext_tensor π A.xi k.pre b.pre (RingHom.id _)
    (mem_span π A.xi _ rfl (id_pow A.xi)) k.preBase b.preBase
    (fun z => (k.preExt z).trans (b.preExt z).symm))

end Term

private theorem first_test (Z : CommAlgCat.{0} D) (h : Module.Flat D Z) :
    ∃ w : (ModuleCat.extendScalars A.u).obj (ModuleCat.of D Z) ⟶ ModuleCat.of A.P (firstObj A Z),
      (∀ z, ((ModuleCat.extendRestrictScalarsAdj A.u).homEquiv _ _ w) z = j[Z] z) ∧
        passes w [π,A.xi] := by
  let B := A.P ⊗[D] (Z : Type)
  let I := (Ideal.span {π,A.xi}).map (algebraMap A.P B)
  have he : I = Ideal.span {algebraMap A.P B π,algebraMap A.P B A.xi} := by
    rw [show I = (Ideal.span {π,A.xi}).map (algebraMap A.P B) from rfl,
      Ideal.map_span, Set.image_insert_eq,Set.image_singleton]
  let w := ModuleCat.ofHom ((Algebra.linearMap B (AdicCompletion I B)).restrictScalars A.P)
  have hw : passes w [π,A.xi] := completed_test π A.xi
    (IsSMulRegular.of_ne_zero (pi_ne A)).of_flat (flat_div π A.xi (xi_reg A)) I he
  exact ⟨w,fun _ => rfl,hw⟩

local notation "ω" => WittDVR.coeff (WittPeriod.toWittDVR A) (canonicalLocalUniformizer (PlaceIndex.v x))
private theorem last_test (L : Term A Z) (h : Module.Flat D Z) :
    ∃ w : (ModuleCat.extendScalars A.inc).obj (ModuleCat.of A.P (firstObj A Z)) ⟶
        ModuleCat.of A.W L.obj,
      (∀ z, ((ModuleCat.extendRestrictScalarsAdj A.inc).homEquiv _ _ w) z = L.l.j z) ∧
        passes w [ω] := by
  let := A.inc.toAlgebra
  have hf : Module.Flat A.P A.W := RingHom.flat_algebraMap_iff.mp (inc_flat A)
  have ht := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp A.positive.1
  rw [show ω = A.inc π from (RingHom.congr_fun A.extendsBase _).symm]
  let B := A.P ⊗[D] (Z : Type)
  let I := (Ideal.span {π,A.xi}).map (algebraMap A.P B)
  let l : Loc (algebraMap A.P (AdicCompletion I B) π) (algebraMap A.P (AdicCompletion I B) A.xi) := L.l
  have hl := inverted_test (W := A.W) (R := AdicCompletion I B) π A.xi l L.w L.w_inc hf
    (reg π A.xi Z h (IsSMulRegular.of_ne_zero (pi_ne A)) (xi_reg A)) ht (witt_lift A)
  exact hl

local notation "Sm" => ObjectProperty.FullSubcategory (smoothBSchemes H)
local notation "S" => PowerSeries (𝓞 H)
variable {X : ObjectProperty.FullSubcategory (smoothBSchemes H)}

/-- The cosimplicial Laurent extensions with their Frobenius and coefficient maps. -/
private structure Diagram (L : RelativePrismModel G X x) where
  rings : SimplexCategory ⥤ CommAlgCat.{0} A.W
  scalar (a) : L.rings.obj a →+* rings.obj a
  action (a) : rings.obj a →+* rings.obj a
  laurent (a) : IsLaurentPrism G x A (L.rings.obj a) (rings.obj a)
    (L.frob a) (action a) (scalar a)
  overBase (a) (d : D) : scalar a (algebraMap D _ d) = algebraMap A.W _ (A.inc (A.u d))
  onW (a) (r : A.W) : action a (algebraMap A.W _ r) = algebraMap A.W _ (A.varphi r)
  natural {a b} (f : a ⟶ b) (z : L.rings.obj a) : rings.map f (scalar a z) = scalar b (L.rings.map f z)
  frob_natural {a b} (f : a ⟶ b) (z : rings.obj a) :
    rings.map f (action a z) = action b (rings.map f z)
  commute (a) (z : L.rings.obj a) : action a (scalar a z) = scalar a (L.frob a z)

/-- Paper: Complete IV.2.5.3.2, p. 426. Base change a relative prism resolution
termwise and extend the two actions through both completions and localization. -/
private def diagram (L : RelativePrismModel G X x) : Diagram A L := by
  let T (a : SimplexCategory) := (term A (L.rings.obj a) (L.flat a)).some
  let R : SimplexCategory ⥤ CommAlgCat.{0} A.W :=
    { obj := fun a => (T a).obj
      map := fun {a b} f => (T a).morphism (T b) (L.rings.map f)
      map_id := fun a => by rw [L.rings.map_id]; exact (T a).morphism_id
      map_comp := fun {a b c} f g => by
        rw [L.rings.map_comp]
        exact (T a).morphism_comp (T b) (T c) _ _ }
  refine ⟨R,fun a => (T a).inclusion,fun a => ((T a).frob _ (L.overBase a)).post,
    fun a => (T a).laurent _ (L.overBase a), fun a => (T a).inclusion_base,
    fun a => (T a).onW _ (L.overBase a),fun {a b} f => (T a).incl_nat (T b) (L.rings.map f),
    fun {a b} f => (T a).frob_nat (T b) (L.rings.map f) _ _ (L.overBase a) (L.overBase b)
      (L.natural f),?_⟩
  intro a z
  let k := (T a).frob _ (L.overBase a)
  exact (k.postExt _).trans (congrArg (T a).l.j (k.preExt z))

/-- Paper: Complete III.4.4.2.2, p. 339 and IV.2.5.3.2, p. 426.
Factor the given scalar map on diagrams through the completed tensor
product and identify both derived arrows as completion units. -/
private theorem stages (L : RelativePrismModel G X x) :
    let T := diagram A L
    ∃ (Y : SimplexCategory ⥤ CommAlgCat.{0} A.P)
      (u : ∀ a, L.rings.obj a →+* Y.obj a) (v : ∀ a, Y.obj a →+* T.rings.obj a)
      (U : NormalizedMap A.u L.rings Y u) (V : NormalizedMap A.inc Y T.rings v),
      (∀ a z, T.scalar a z = v a (u a z)) ∧
      Completes (Ideal.span {π,A.xi}) U.derived ∧ Completes (Ideal.span {ω}) V.derived := by
  intro T
  let M (a : SimplexCategory) := (term A (L.rings.obj a) (L.flat a)).some
  let Y : SimplexCategory ⥤ CommAlgCat.{0} A.P :=
    { obj := fun a => firstObj A (L.rings.obj a)
      map := fun {a b} f => (M a).preMap (M b) (L.rings.map f)
      map_id := fun a => by rw [L.rings.map_id]; exact (M a).pre_id
      map_comp := fun {a b c} f g => by
        rw [L.rings.map_comp]
        exact (M a).pre_comp (M b) (M c) _ _ }
  let u : ∀ a, L.rings.obj a →+* Y.obj a := fun a => j[L.rings.obj a]
  let v : ∀ a, Y.obj a →+* T.rings.obj a := fun a => (M a).l.j
  have hu {a b} (f : a ⟶ b) (z : L.rings.obj a) : Y.map f (u a z) = u b (L.rings.map f z) :=
    ((M a).map (M b) (L.rings.map f)).preExt _
  have hv {a b} (f : a ⟶ b) (z : Y.obj a) : T.rings.map f (v a z) = v b (Y.map f z) :=
    ((M a).map (M b) (L.rings.map f)).postExt _
  obtain ⟨U⟩ := Reduction.prism_map_exists _ _ u (f := A.u)
    (fun a d => right_base π A.xi _ d) hu
  obtain ⟨V⟩ := Reduction.prism_map_exists _ _ v (f := A.inc)
    (fun a z => ((M a).w_inc z).symm) hv
  refine ⟨Y,u,v,U,V,fun _ _ => rfl,?_,?_⟩
  · refine completes_normalized [π,A.xi] _ ?_ U (u_flat A) hu
      (fun a => cp π A.xi (L.rings.obj a)) (fun a => first_test A _ (L.flat a))
    intro b hb
    exact Ideal.subset_span (by simpa using hb)
  · refine completes_normalized [ω] _ ?_ V (inc_flat A) hv ?_
      (fun a => last_test A (M a) (L.flat a))
    · intro b hb
      exact Ideal.subset_span (by simpa using hb)
    intro a
    rw [Ideal.map_span,Set.image_singleton]
    have he : algebraMap A.W (T.rings.obj a) ω = (M a).l.j (i[L.rings.obj a] π) :=
      (congrArg (M a).w (RingHom.congr_fun A.extendsBase _).symm).trans ((M a).w_inc π)
    rw [he]
    exact (M a).l.comp
section Transfers

open DerivedCategory (Q)
open CochainComplex Limits

attribute [local instance] HasExt.standard

/-- The finite-level comparison for the ordinary quotient of the Laurent cochains.
Here the Frobenius chain map is only restricted to the coefficient DVR. -/
@[expose] public def FiniteComparison
    (Y : Scheme.{0}) (R : SimplexCategory ⥤ CommAlgCat.{0} A.W)
    (w : prismCochains R ⟶
      ((ModuleCat.restrictScalars A.varphi.toRingHom).mapHomologicalComplex (.up ℤ)).obj
        (prismCochains R)) : Prop :=
  let P := ((ModuleCat.restrictScalars A.coeff).mapHomologicalComplex (.up ℤ)).obj (prismCochains R)
  let t := canonicalLocalUniformizer x.v
  ∀ q : P ⟶ P, (∀ a z, q.f a z = w.f a z) → ∀ n i : ℕ,
    let f := Ideal.Quotient.mk (Ideal.span {t ^ (n+1)})
    let B := (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)
    let V := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1}).obj
      (AddCommGrpCat.of (ULift.{1} ((x.v.adicCompletionIntegers F) ⧸ Ideal.span {t ^ (n+1)})))
    Nonempty (((mappingCocone (B.map q - 𝟙 (B.obj P))).homology (i : ℤ)) ≃+ Sheaf.H V i)

section Generic

open Masullo.ADI.Scholze

-- Use the integral model specified by the period datum, with its untwisted coefficients.
attribute [local instance] WittPeriod.normed

private theorem ultra : IsUltrametricDist A.C := by
  apply isUltrametricDist_iff_forall_norm_natCast_le_one.mpr
  intro n
  exact (show (n : A.C) ∈ {z : A.C | norm z ≤ 1} from
    A.unitBall ▸ (show (n : A.C) ∈ Set.range A.integers from ⟨n, map_natCast _ n⟩))

attribute [local instance] ultra

private def integralBase : 𝓞 H →+* valuationRing A.C :=
  let f := A.theta.comp (A.eta.comp ((localDiscMap x.w).comp PowerSeries.C))
  (A.integers.comp f).codRestrict (valuationRing A.C) fun r =>
    show norm (A.integers (f r)) ≤ 1 from
      (show A.integers (f r) ∈ {z : A.C | norm z ≤ 1} from
        A.unitBall ▸ (show A.integers (f r) ∈ Set.range A.integers from ⟨_, rfl⟩))

section

variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
    (p : Nat.Primes) [Fact p.val.Prime] (b : 𝓞 H →+* valuationRing C)

/-- Paper: Complete (III.4.4.3.8), p. 341 and A.7.6.11, p. 595. Evaluate the
formal model on the integral rings of affinoid perfectoid tests over C. -/
private def testSchemes : (PerfectoidTest p C)ᵒᵖ ⥤ Over (specB H) where
  obj T := Over.mk (Scheme.Spec.map (CommRingCat.ofHom
    ((algebraMap (valuationRing C) ((perfectoidRing p C).obj T.unop)).comp b)).op)
  map {T U} f := Over.homMk (Scheme.Spec.map (CommRingCat.ofHom (testHom f.unop)).op) (by
    erw [← Scheme.Spec.map_comp]
    congr 1
    apply Quiver.Hom.unop_inj
    apply CommRingCat.hom_ext
    exact RingHom.ext fun r => ((perfectoidRing p C).map f.unop).hom.commutes (b r))
  map_id T := by
    apply Over.OverMorphism.ext
    exact Scheme.Spec.map_id _
  map_comp f g := by
    apply Over.OverMorphism.ext
    exact Scheme.Spec.map_comp (CommRingCat.ofHom (testHom f.unop)).op
      (CommRingCat.ofHom (testHom g.unop)).op

/-- Free abelian sheaf on the generic fibre, presented by its integral points. -/
private def genericFree (Y : Over (specB H)) :
    Sheaf (proEtaleTopology p C) AddCommGrpCat.{1} :=
  (presheafToSheaf _ _).obj ((testSchemes p b).op ⋙ yoneda.obj Y ⋙
    uliftFunctor.{1,0} ⋙ AddCommGrpCat.free)

private def testGroup (Y : Over (specB H)) (M : AddCommGrpCat.{1}) (i : ℕ) : AddCommGrpCat.{2} :=
  let V := (constantSheaf (proEtaleTopology p C) AddCommGrpCat.{1}).obj M
  AddCommGrpCat.of (Abelian.Ext (genericFree p b Y) V i)

end

local notation "O" => HeightOneSpectrum.adicCompletionIntegers F (PlaceIndex.v x)
local notation "t" => canonicalLocalUniformizer (PlaceIndex.v x)
private def genericGroup (Y : Over (specB H)) (n i : ℕ) : AddCommGrpCat.{2} :=
  let p : Nat.Primes := ⟨residueChar x.v, residueChar_prime _⟩
  letI : Fact p.val.Prime := ⟨p.property⟩
  testGroup p (integralBase A) Y (AddCommGrpCat.of (ULift.{1} (O ⧸ Ideal.span {t ^ (n+1)}))) i

/-- Paper: Complete (III.4.4.3.8), pp. 341–342. The relative comparison
on the completed generic fibre with finite coefficients. The operator on
the normalized terms is specified inside the Laurent diagram. -/
private theorem generic_fixed (R : RelativePrismModel G X x) (n i : ℕ) :
    let T := diagram A R
    let P := ((ModuleCat.restrictScalars A.coeff).mapHomologicalComplex (.up ℤ)).obj
      (prismCochains T.rings)
    let f := Ideal.Quotient.mk (Ideal.span {t ^ (n+1)})
    let B := (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)
    ∀ q : P ⟶ P, (∀ (j : ℕ) (z : P.X j),
      Reduction.readTerm T.rings j (q.f j z) =
        T.action (SimplexCategory.mk j) (Reduction.readTerm T.rings j z)) →
    Nonempty (((mappingCocone (B.map q - 𝟙 (B.obj P))).homology (i : ℤ)) ≃+
      genericGroup A X.obj n i) := by sorry

/-- Paper: Complete IV.2.5.3, p. 427. For a proper smooth model compare
finite constant coefficients on the completed generic fibre with those
on the small étale site of the geometric algebraic fibre. -/
private theorem proper_generic (h : IsProper X.obj.hom) (n i : ℕ) :
    let Y := pullback X.obj.hom (Scheme.Spec.map (CommRingCat.ofHom
      (algebraMap (𝓞 H) (AlgebraicClosure H))).op)
    let V := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1}).obj
      (AddCommGrpCat.of (ULift.{1} (O ⧸ Ideal.span {t ^ (n+1)})))
    Nonempty (genericGroup A X.obj n i ≃+ Sheaf.H V i) := by sorry

end Generic

/-- Paper: Complete Theorem III.4.4.3.3, pp. 341–342. For the structure sheaf on
these charts, the finite-level Frobenius fibre computes geometric étale
cohomology. This includes passage from the completed generic fibre of a
proper scheme to the algebraic geometric generic fibre. -/
private theorem finite_fixed (h : IsProper X.obj.hom) (R : RelativePrismModel G X x) :
    let T := diagram A R
    ∀ W : NormalizedMap A.varphi.toRingHom T.rings T.rings T.action,
      FiniteComparison A (pullback X.obj.hom (Scheme.Spec.map (CommRingCat.ofHom
        (algebraMap (𝓞 H) (AlgebraicClosure H))).op)) T.rings W.chain := by
  intro T W q hq n i
  obtain ⟨e⟩ := generic_fixed A R n i q (fun j z =>
    (congrArg (Reduction.readTerm T.rings j) (hq _ z)).trans (Reduction.readTerm_map W j z))
  obtain ⟨d⟩ := proper_generic A h n i
  exact ⟨e.trans d⟩

/-- Paper: Complete (IV.2.5.3.4), pp. 425–426. Comparison on classes for
the explicit pair and principal completion units. -/
private theorem extension_units (K : DerivedCategory (ModuleCat.{0} S))
    (L : PrismaticComparison G X x K) :
    let T := diagram A L.resolution
    let c' : (derivedBaseChangeFunctor (A.u.comp (localDiscMap x.w))).obj K ⟶
        geometricComplex G x A K :=
      (Q.objObjPreimageIso _).inv ≫ Q.map (derivedPairCompletionMap π A.xi _)
    let d : (derivedBaseChangeFunctor A.inc).obj (geometricComplex G x A K) ⟶
        geometricLaurent G x A K :=
      (Q.objObjPreimageIso _).inv ≫ Q.map (derivedElemCompletionMap ω _)
    ∀ V : NormalizedMap (A.inc.comp A.u) L.resolution.rings T.rings T.scalar,
      ∃ e : geometricLaurent G x A K ≅ Q.obj (prismCochains T.rings),
        ∀ (a : ℤ) (m : coh K a),
          let H := DerivedCategory.homologyFunctor (ModuleCat.{0} D) a
          let W := DerivedCategory.homologyFunctor (ModuleCat.{0} A.W) a
          let z := cohomologyUnit (localDiscMap x.w) (toLocalCompletion (g := g) x K) a m
          (W.map e.hom) (cohomologyUnit A.inc d a (cohomologyUnit _ c' a m)) =
            cohomologyUnit (A.inc.comp A.u) V.derived a ((H.map (L.compare.hom ≫ L.total.hom)) z) := by
  intro T c' d V
  obtain ⟨Y,u,v,U,W,hcomp,hU,hW⟩ := stages A L.resolution
  let s := toLocalCompletion (g := g) x K ≫ (L.compare ≪≫ L.total).hom
  obtain ⟨e,he⟩ := completed_change (localDiscMap x.w) A.u _ _ (radical A) s U.derived c'
    ((pair_arrow _ _ _).after (L.compare ≪≫ L.total)) hU (pair_arrow π A.xi _)
  obtain ⟨r,hr⟩ := completed_transport A.inc _ e W.derived d hW (elem_arrow ω _)
  refine ⟨r,fun a m => ?_⟩
  dsimp only
  refine (hr a (cohomologyUnit _ c' a m)).trans ?_
  rw [he, normalized_trans U W V hcomp]
  exact congrArg (cohomologyUnit _ V.derived a)
    (unit_after _ (toLocalCompletion (g := g) x K) (L.compare ≪≫ L.total).hom a m)

/-- Paper: Complete IV.2.5.3.2, pp. 425–426. Completed scalar extension
on normalized cochains. Compare first at (ϖ, ξ) and then modulo powers
of ϖ after inverting ξ, with the maps from global sections. -/
private theorem completed_extension (K : DerivedCategory (ModuleCat.{0} S))
    (L : PrismaticComparison G X x K) :
    let T := diagram A L.resolution
    ∀ V : NormalizedMap (A.inc.comp A.u) L.resolution.rings T.rings T.scalar,
      ∃ e : geometricLaurent G x A K ≅ Q.obj (prismCochains T.rings),
        ∀ (a : ℤ) (m : coh (A := S) K a),
          let H := DerivedCategory.homologyFunctor (ModuleCat.{0} D) a
          let W := DerivedCategory.homologyFunctor (ModuleCat.{0} A.W) a
          let z := localScalarMap (g := g) x K a (PullbackModule.tmul _ 1 m)
          (W.map e.hom) (toGeometric G x A K a m) =
            cohomologyUnit (A.inc.comp A.u) V.derived a ((H.map (L.compare.hom ≫ L.total.hom)) z) := by
  intro T V
  obtain ⟨e, he⟩ := extension_units A K L V
  refine ⟨e, fun a m => ?_⟩
  dsimp only
  rw [toGeometric_apply, localScalarMap_eq, linearizeCoh_one]
  exact he a m

/-- Paper: Complete IV.2.5.3.2, p. 426. The two normalized operators and
the finite-level comparison on the very same Laurent resolution. -/
public theorem realization (h : IsProper X.obj.hom) {K : DerivedCategory (ModuleCat.{0} S)}
    (L : PrismaticComparison G X x K) :
    ∃ U : LaurentResolution G x A K L,
      FiniteComparison A (pullback X.obj.hom (Scheme.Spec.map (CommRingCat.ofHom
        (algebraMap (𝓞 H) (AlgebraicClosure H))).op)) U.rings U.action.chain := by
  let T := diagram A L.resolution
  obtain ⟨V⟩ := Reduction.prism_map_exists _ _ _ (f := A.inc.comp A.u) T.overBase T.natural
  obtain ⟨W⟩ := Reduction.prism_map_exists _ _ _ (f := A.varphi.toRingHom) T.onW T.frob_natural
  obtain ⟨e,he⟩ := completed_extension A K L V
  exact ⟨⟨T.rings,T.scalar,T.action,T.laurent,T.overBase,T.onW,T.natural,T.frob_natural,V,W,e,he⟩,
    finite_fixed A h L.resolution W⟩

end Transfers

end Masullo.PartIV.Shtukas.DirectImage.Laurent
