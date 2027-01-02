module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeMixed
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentDetection

/-!
# Detecting the three mixed Laurent charts

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.5.
Test the ordinary universal property against the reflecting extension
of the localized object itself. The inverse of the original function
after clearing denominators suffices for closed generation.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity
open TauCeti Huber Perfectoid SharpResidue AnalyticSite AdicSpace
open LaurentApproximation Ordinary LocalizedTower
open scoped nonZeroDivisors Classical
open LaurentDetection StageChart KummerTorus

variable {q : ℕ} {R T : Type} [CommRing R] [CommRing T] {k : Side}
  {n : ℕ} {x : R} {r : R →+* T}

/-- A mixed Laurent chart has the required fractions, receives every map
satisfying the test, and is generated topologically by the base and the
inverse denominator. -/
structure MixedLocalization {B D : MixedPair.{0} q} (φ : Pair.Hom B.pair D.pair)
    (k : Side) (a : B.carrier) : Prop where
  valid : k.Holds D (φ.toRingHom a)
  factor : ∀ (E : MixedPair.{0} q) (u : Pair.Hom B.pair E.pair), k.Holds E (u.toRingHom a) →
    ∃ v : Pair.Hom D.pair E.pair, v.toRingHom.comp φ.toRingHom = u.toRingHom
  generate : ∀ H : Subring D.carrier, IsClosed (H : Set D.carrier) →
    (∀ y, φ.toRingHom y ∈ H) → Ring.inverse (φ.toRingHom (k.den a)) ∈ H → H = ⊤

/-- The numerator becomes a unit after inversion of p, on the right and overlap. -/
@[expose] def ClearedInverse (q : ℕ) (x : R) : Prop :=
  ∃ (m : ℕ) (y : R), x * y = (q : R) ^ m

theorem ClearedInverse.map (h : ClearedInverse q x) (v : R →+* T) : ClearedInverse q (v x) := by
  obtain ⟨m, y, hy⟩ := h
  exact ⟨m, v y, by rw [← map_mul, hy, map_pow, map_natCast]⟩

theorem MixedCut.ext (cut : MixedCut q x n r k) (D : MixedPair.{0} q)
    {g h : T →+* D.pair.plus} (e : g.comp r = h.comp r) : g = h := by
  obtain ⟨z, hz⟩ := (D.unit.pow n).exists_right_inv
  obtain ⟨v, w⟩ := cut D (h.comp r) (z * ↑((h.comp r) x))
    (by rw [← mul_assoc, hz, one_mul])
  exact (w (v ⟨h, rfl⟩)).unique e rfl

section

variable {B D : MixedPair.{0} q}

private theorem inverse_mem {z : D.carrier} (e : T →+* D.pair.plus)
    (he : (q : D.carrier) ^ n * z = e (r x))
    (hi : ClearedInverse q (r x)) {t : D.carrier} (ht : z * t = 1) :
    t ∈ saturation D e := by
  obtain ⟨m, y, hy⟩ := hi
  have h := congrArg (D.pair.plus.subtype.comp e) hy
  rw [map_mul, map_pow, map_natCast] at h
  refine (mem_saturation D e).mpr ⟨m, (q : T) ^ n * y, ?_⟩
  rw [map_mul, map_pow, map_natCast, Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast]
  apply (IsUnit.of_mul_eq_one t ht).mul_left_cancel
  rw [mul_left_comm, ← mul_assoc, he, mul_left_comm z, ht, mul_one]
  exact h

private theorem inverse_mem_closure (e : T →+* D.pair.plus)
    {z a : D.carrier} (ha : Approximates D z a)
    (he : (q : D.carrier) ^ n * z = e (r x))
    (hi : ClearedInverse q (r x)) (hm : a ∈ (saturation D e).topologicalClosure)
    (ht : ∃ t ∈ D.pair.plus, a * t = 1) :
    Ring.inverse a ∈ (saturation D e).topologicalClosure := by
  obtain ⟨t, ht, h⟩ := ha.inverse_iff.mpr ht
  obtain ⟨s, hs, eq⟩ := exists_inverse_mem_closed D _ (Subring.isClosed_topologicalClosure _) hm
    (Subring.le_topologicalClosure _ (inverse_mem e he hi h)) (ha.close ht h)
  have hu := IsUnit.of_mul_eq_one s eq
  rwa [show Ring.inverse a = s from hu.mul_left_cancel ((Ring.mul_inverse_cancel _ hu).trans eq.symm)]

private theorem localized_dense {φ : Pair.Hom B.pair D.pair} {a z : B.carrier}
    (loc : MixedLocalization (B := B) (D := D) φ k a)
    (e : T →+* D.pair.plus) (base : ∀ y, φ.toRingHom y ∈ (saturation D e).topologicalClosure)
    (he : (q : D.carrier) ^ n * φ.toRingHom z = e (r x))
    (hi : k ≠ .left → ClearedInverse q (r x)) (ha : Approximates B z a) :
    Dense (saturation D e : Set D.carrier) := by
  intro y
  change y ∈ (saturation D e).topologicalClosure
  have inv : Ring.inverse (φ.toRingHom (k.den a)) ∈ (saturation D e).topologicalClosure := by
    have v := loc.valid
    cases k with
    | left =>
      change Ring.inverse (φ.toRingHom 1) ∈ (saturation D e).topologicalClosure
      rw [map_one, Ring.inverse_one]
      exact Subring.one_mem _
    | right => exact inverse_mem_closure e (ha.map φ) he (hi (by intro h; cases h)) (base a) v
    | meet => exact inverse_mem_closure e (ha.map φ) he (hi (by intro h; cases h)) (base a) v.2
  rw [loc.generate _ (Subring.isClosed_topologicalClosure _) base inv]
  exact Subring.mem_top _

end

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {V W : (objects S).FullSubcategory}
  {I : Type} [SmallCategory I] [IsCofiltered I] {J : Stages V.obj I}
  {p : Nat.Primes} [Fact p.val.Prime]

local notation "F" => integralPresheaf S Γ
local notation "A" => CommRingCat.carrier (Functor.obj (F) (op V))
local notation "N" => CommRingCat.carrier (Functor.obj (F) (op W))

variable (O : StageChart S Γ p.val J) {D : MixedPair.{0} p.val}
  {φ : Pair.Hom O.mixed.pair D.pair} {ξ : (integralPresheaf S Γ).obj (op V)}
  {ρ : (integralPresheaf S Γ).obj (op V) →+* (integralPresheaf S Γ).obj (op W)}
  {z a : O.mixed.carrier}

/-- The localized integral comparison and its agreement on all base sections. -/
structure LocalComparison (K : Stages W.obj I) (D : MixedPair.{0} p.val)
    (φ : Pair.Hom O.mixed.pair D.pair) (ρ : A →+* N) where
  map : N →+* D.pair.plus
  square : ∀ y : A, (map (ρ y) : D.carrier) = φ.toRingHom (O.toPlus y)
  detects : DetectsPowers S Γ K p.val D.pair.plus map
  dense : Dense (saturation D map : Set D.carrier)

/-- The comparison on the localized pro-object, with unchanged maps. -/
@[expose] def LocalComparison.chart {K : Stages W.obj I}
    (L : LocalComparison O K D φ ρ) : StageChart S Γ p.val K :=
  ofSaturation K D L.map L.detects L.dense

private theorem factor_detector (E : MixedPair.{0} p.val) (f : N →+* E.pair.plus)
    (hx : (p.val : O.mixed.carrier) ^ n * z = O.toPlus ξ)
    (ha : Approximates O.mixed z a) (cut : MixedCut p.val ξ n ρ k)
    (loc : MixedLocalization (B := O.mixed) (D := D) φ k a) :
    ∃ v : Pair.Hom D.pair E.pair, ∀ y : A, v.toRingHom (φ.toRingHom (O.toPlus y)) = f (ρ y) := by
  obtain ⟨u, hu⟩ := O.extendMixed E (f.comp ρ)
  have he := congrArg u.toRingHom hx
  rw [map_mul, map_pow, map_natCast, hu] at he
  have hv := (cut E (f.comp ρ) _ he).1 ⟨f, rfl⟩
  obtain ⟨v, h⟩ := loc.factor E u ((k.holds_iff (ha.map u)).mp hv)
  exact ⟨v, fun y ↦ (DFunLike.congr_fun h _).trans (hu y)⟩

private theorem localized_detects (K : Stages W.obj I)
    (E : Detector p.val ((completedColimit S Γ p.val).obj (op W)))
    (hx : (p.val : O.mixed.carrier) ^ n * z = O.toPlus ξ)
    (ha : Approximates O.mixed z a) (cut : MixedCut p.val ξ n ρ k)
    (loc : MixedLocalization (B := O.mixed) (D := D) φ k a)
    (e : N →+* D.pair.plus) (square : ∀ y : A, (e (ρ y) : D.carrier) = φ.toRingHom (O.toPlus y)) :
    DetectsPowers S Γ K p.val D.pair.plus e := by
  let f := E.toPlus.comp (algebraMap N PComp(p.val, N))
  obtain ⟨v, hv⟩ := factor_detector O E.mixed f hx ha cut loc
  let g := (v.toRingHom.restrict _ _ v.map_mem_plus).comp e
  have he : g = f := by
    apply cut.ext E.mixed
    refine RingHom.ext fun y ↦ Subtype.ext ?_
    change v.toRingHom (e (ρ y)) = (f (ρ y) : E.mixed.carrier)
    rw [square, hv]
  exact E.detectsPowers_of_hom K D e v fun _ _ ↦ congrArg Subtype.val (DFunLike.congr_fun he _)

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.5.
Construct the localized chart using the detector for the actual integral colimit.
No assumption of perfectoidness of that colimit is needed. -/
theorem localComparison (K : Stages W.obj I)
    (E : Detector p.val ((completedColimit S Γ p.val).obj (op W)))
    (hx : (p.val : O.mixed.carrier) ^ n * z = O.toPlus ξ)
    (ha : Approximates O.mixed z a) (cut : MixedCut p.val ξ n ρ k)
    (hi : k ≠ .left → ClearedInverse p.val (ρ ξ))
    (loc : MixedLocalization (B := O.mixed) (D := D) φ k a) :
    Nonempty (LocalComparison O K D φ ρ) := by
  let f := (φ.toRingHom.restrict _ _ φ.map_mem_plus).comp O.toPlus
  have he := congrArg φ.toRingHom hx
  rw [map_mul, map_pow, map_natCast] at he
  obtain ⟨e, eq, _⟩ := (cut D f _ he).2 ((k.holds_iff (ha.map φ)).mpr loc.valid)
  have square (y : A) : (e (ρ y) : D.carrier) = φ.toRingHom (O.toPlus y) :=
    congrArg Subtype.val (DFunLike.congr_fun eq y)
  refine ⟨⟨e, square, localized_detects O K E hx ha cut loc e square, ?_⟩⟩
  apply localized_dense loc e _ (he.trans (square ξ).symm) hi ha
  exact base_mem_of_stages J O D e φ.toRingHom φ.continuous_toRingHom
    (fun _ _ ↦ ⟨_, square _⟩)

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
