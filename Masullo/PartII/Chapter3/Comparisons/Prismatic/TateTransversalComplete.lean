module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TatePrismaticLog
import Masullo.PartII.Chapter3.PrimewiseComparison.Bounded

/-!
# The transversal twist and logarithm over a complete target

For Complete II.3.8.1.2, p. 207, we work with the divided conormal tower.
Write `K = (p, I)`. For a compatible sequence of coefficients, the differences beyond
stage `r` can be divided by the regular generator of `Iᵣ`. The resulting sequence is
again Cauchy since `Iᵣ₊ₙ ≤ Kⁿ Iᵣ`. Taking both limits in the prism gives exact agreement
modulo `Iᵣ`, without any separatedness assumption on the finite conormals.

Transversality implies boundedness, so the joint adic completeness used here follows
from `boundedPrism_complete` once an orientation is given.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.TateTransversalComplete

open TauCeti TauCeti.Prismatic.BKTwist Ideal DeltaRing
open TateTransversalLine (projection projection_apply projection_surjective twistMap
  projection_twistMap conormalMap_class twistMap_comp)
open scoped TensorProduct

section Limits

variable {A : Type*} [CommRing A] {K : Ideal A}

/-- Cancel a regular generator from membership in a product of ideals. -/
private theorem cancelFactor {I J : Ideal A} {g x : A} (hg : I = span {g})
    (hr : IsRegular g) (hx : x * g ∈ J * I) : x ∈ J := by
  rw [hg, mem_mul_span_singleton] at hx
  obtain ⟨y, hy, he⟩ := hx
  exact hr.right he ▸ hy

private theorem adicLimit (hc : IsAdicComplete K A) (b : ℕ → A)
    (hb : ∀ {m n : ℕ}, m ≤ n → b n - b m ∈ K ^ m) :
    ∃ x, ∀ n, x - b n ∈ K ^ n := by
  have h {m n : ℕ} (hmn : m ≤ n) : b m ≡ b n [SMOD (K ^ m • ⊤ : Submodule A A)] := by
    apply SModEq.symm
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    exact hb hmn
  obtain ⟨x, hx⟩ := hc.prec (f := b) h
  exact ⟨x, fun n ↦ by
    simpa only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using (hx n).symm⟩

/-- For a fixed stage, take the limit of the divided differences in the ring itself. -/
private theorem limitAtStage (hc : IsAdicComplete K A) (b : ℕ → A) {x : A}
    (hx : ∀ n, x - b n ∈ K ^ n) (r : ℕ) {I : Ideal A} {g : A}
    (hg : I = span {g}) (hr : IsRegular g)
    (hb : ∀ {m n : ℕ}, m ≤ n → b (r + n) - b (r + m) ∈ K ^ m * I) :
    x - b r ∈ I := by
  have hd (n : ℕ) : ∃ t, t * g = b (r + n) - b r :=
    mem_span_singleton'.mp (hg.le (Ideal.mul_le_right (hb (Nat.zero_le n))))
  choose t ht using hd
  have hdiff {m n : ℕ} (hmn : m ≤ n) : t n - t m ∈ K ^ m := by
    apply cancelFactor hg hr
    rw [sub_mul, ht, ht, sub_sub_sub_cancel_right]
    exact hb hmn
  obtain ⟨y, hy⟩ := adicLimit hc t hdiff
  rw [hg, mem_span_singleton']
  refine ⟨y, (IsHausdorff.eq_iff_smodEq (I := K)).mpr fun n ↦ ?_⟩
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
  have h₁ := (K ^ n).mul_mem_right g (hy n)
  rw [sub_mul, ht] at h₁
  have h₂ := Ideal.pow_le_pow_right (I := K) (Nat.le_add_left n r) (hx (r + n))
  rw [← sub_sub_sub_cancel_right x (b (r + n)) (b r)] at h₂
  rw [← sub_sub_sub_cancel_right (y * g) (x - b r) (b (r + n) - b r)]
  exact (K ^ n).sub_mem h₁ h₂

end Limits

section Conormals

variable {A : Type*} [CommRing A] {I : Ideal A} {g : A}

private theorem classSurjective (hg : I = span {g}) (hm : g ∈ I) :
    ∀ y, ∃ a : A, a • I.toCotangent ⟨g, hm⟩ = y := by
  intro y
  obtain ⟨z, rfl⟩ := I.toCotangent_surjective y
  obtain ⟨a, ha⟩ := mem_span_singleton'.mp (hg.le z.property)
  refine ⟨a, ?_⟩
  rw [← map_smul]
  exact congrArg I.toCotangent (Subtype.ext ha)

private theorem classKernel (hg : I = span {g}) (hr : IsRegular g) {hm : g ∈ I}
    {a : A} (ha : a • I.toCotangent ⟨g, hm⟩ = 0) : a ∈ I := by
  rw [← map_smul, toCotangent_eq_zero, pow_two] at ha
  exact cancelFactor hg hr ha

private theorem regularGenerator (hf : FaithfulSMul A (span {g} : Ideal A)) :
    IsRegular g := by
  refine isRightRegular_iff_isRegular.mp fun a b hab ↦ ?_
  refine eq_of_smul_eq_smul (α := (span {g} : Ideal A)) fun x ↦ Subtype.ext ?_
  obtain ⟨c, hc⟩ := mem_span_singleton'.mp x.property
  change a * x.val = b * x.val
  change a * g = b * g at hab
  rw [← hc, mul_left_comm, hab, mul_left_comm]

end Conormals

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
  {P : Prism p A}

section Stages

private theorem stagePrincipal (hP : P.IsTransversal) (d : P.Orientation) (r : ℕ) :
    ∃ g : A, Ir (frobenius p A) P.ideal r = span {g} ∧ IsRegular g := by
  rw [d.ideal_eq, Ir_span_singleton]
  refine ⟨_, rfl, IsRegular.prod fun k _ ↦ ?_⟩
  have h := hP.faithfulSMul_frobeniusIdeal k
  rw [d.ideal_eq, frobeniusIdeal_span_singleton] at h
  exact regularGenerator h

private theorem stageBound (P : Prism p A) (r n : ℕ) :
    Ir (frobenius p A) P.ideal (r + n) ≤
      (span {(p : A)} ⊔ P.ideal) ^ n * Ir (frobenius p A) P.ideal r := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [Nat.add_succ, Ir_succ, pow_succ, mul_right_comm]
    refine Ideal.mul_mono ih ?_
    cases r + n with
    | zero => rw [frobeniusIdeal_zero]; exact le_sup_right
    | succ k =>
      exact (frobeniusIdeal_le_span_sup_Ir P.ideal (isFrobeniusLift_frobenius p A) _).trans
        (sup_le_sup_left (Ir_le _ _ (Nat.succ_pos k)) _)

private theorem stageSmall (P : Prism p A) (n : ℕ) :
    Ir (frobenius p A) P.ideal n ≤ (span {(p : A)} ⊔ P.ideal) ^ n := by
  simpa only [Nat.zero_add, Ir_zero, Ideal.mul_top] using stageBound P 0 n

private theorem agreeBelow (hP : P.IsTransversal) {m n : ℕ} (hmn : m ≤ n) {x y : hP.twist}
    (h : hP.twistProj n x = hP.twistProj n y) :
    hP.twistProj m x = hP.twistProj m y := by
  induction hmn with
  | refl => exact h
  | step _ ih =>
    apply ih
    simpa only [Prism.IsTransversal.cotangentTransition_twistProj] using
      congrArg (hP.cotangentTransition _) h

/-- A scalar generating the oriented class at level one is a unit in the ring. -/
private theorem unitAtOne (hP : P.IsTransversal) (d : P.Orientation) {a : A}
    {x : hP.twist} (h : projection hP (a • x) = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) :
    IsUnit a := by
  obtain ⟨b, hb⟩ := classSurjective d.ideal_eq d.gen_mem (projection hP x)
  apply isUnit_of_mul_isUnit_left (y := b)
  apply isUnit_of_sub_one_mem_jacobson
  apply P.ideal_le_jacobson
  apply classKernel d.ideal_eq d.isRegular (hm := d.gen_mem)
  rw [sub_smul, mul_smul, one_smul, hb, ← map_smul, h, sub_self]

/-- Compare a lift of the oriented class with a regular generator at each stage. -/
private theorem stageBasis (hP : P.IsTransversal) (d : P.Orientation) {e : hP.twist}
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) (r : ℕ) :
    (∀ z, ∃ a : A, a • hP.twistProj r e = z) ∧
      (∀ a : A, a • hP.twistProj r e = 0 → a ∈ Ir (frobenius p A) P.ideal r) := by
  cases r with
  | zero =>
    constructor
    · intro z
      obtain ⟨x, rfl⟩ := hP.twistProj_surjective 0 z
      exact ⟨0, by rw [zero_smul, hP.twistProj_zero, LinearMap.zero_apply]⟩
    · intro a _
      rw [Ir_zero]
      exact Submodule.mem_top
  | succ n =>
    obtain ⟨g, hg, hr⟩ := stagePrincipal hP d (n + 1)
    have hm := hg.ge (mem_span_singleton_self g)
    have hs := classSurjective hg hm
    obtain ⟨a, ha⟩ := hs (hP.twistProj (n + 1) e)
    obtain ⟨x, hx⟩ := hP.twistProj_surjective (n + 1) (toCotangent _ ⟨g, hm⟩)
    have hu : IsUnit a := by
      apply unitAtOne hP d (x := x)
      rw [← he, projection_apply, projection_apply]
      exact congrArg _ (agreeBelow hP (Nat.succ_le_succ (Nat.zero_le n))
        (x := a • x) (y := e) (by rw [map_smul, hx]; exact ha))
    obtain ⟨u, rfl⟩ := hu
    rw [← ha]
    constructor
    · intro z
      obtain ⟨b, rfl⟩ := hs z
      exact ⟨b * ↑u⁻¹, by rw [← mul_smul, mul_assoc, Units.inv_mul, mul_one]⟩
    · intro b hb
      apply classKernel hg hr (hm := hm)
      apply u.isUnit.smul_left_cancel.mp
      rw [smul_comm, hb, smul_zero]

private theorem coeffDiff (hP : P.IsTransversal) (d : P.Orientation) {e : hP.twist}
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    {m : ℕ} {a b : A} (h : hP.twistProj m (a • e) = hP.twistProj m (b • e)) :
    a - b ∈ Ir (frobenius p A) P.ideal m := by
  apply (stageBasis hP d he m).2
  rw [← map_smul, sub_smul, map_sub, h, sub_self]

private theorem liftSurjective (hP : P.IsTransversal) (d : P.Orientation)
    (hc : IsAdicComplete (span {(p : A)} ⊔ P.ideal) A) {e : hP.twist}
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) :
    Function.Surjective (fun a : A ↦ a • e) := by
  intro x
  have hex (n : ℕ) : ∃ b : A, hP.twistProj n (b • e) = hP.twistProj n x := by
    simp only [map_smul]
    exact (stageBasis hP d he n).1 _
  choose b hb using hex
  have hdiff {m n : ℕ} (hmn : m ≤ n) : b n - b m ∈ Ir (frobenius p A) P.ideal m :=
    coeffDiff hP d he ((agreeBelow hP hmn (hb n)).trans (hb m).symm)
  obtain ⟨a, ha⟩ := adicLimit hc b fun {m n} hmn ↦ stageSmall P m (hdiff hmn)
  refine ⟨a, hP.twist_ext fun r ↦ ?_⟩
  obtain ⟨g, hg, hr⟩ := stagePrincipal hP d r
  have h := limitAtStage hc b ha r hg hr fun {m n} hmn ↦
    stageBound P r m (hdiff (Nat.add_le_add_left hmn r))
  rw [← hb r, map_smul, map_smul, ← sub_eq_zero, ← sub_smul]
  exact Cotangent.smul_eq_zero_of_mem h _

end Stages

/-- Paper: Complete II.3.8.1.2, p. 207. Every lift of the oriented conormal class
trivializes the transversal Breuil–Kisin twist, including over non-Noetherian prisms. -/
theorem lift_bijective (hP : P.IsTransversal) (d : P.Orientation) {e : hP.twist}
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) :
    Function.Bijective (fun a : A ↦ a • e) := by
  have hc := boundedPrism_complete P hP.isBounded d
  refine ⟨?_, liftSurjective hP d hc he⟩
  intro a b h
  apply (IsHausdorff.eq_iff_smodEq (I := span {(p : A)} ⊔ P.ideal)).mpr
  intro n
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
  exact stageSmall P n (coeffDiff hP d he (congrArg (hP.twistProj n) h))

/-- Paper: Complete II.3.8.1.2, p. 207. The positive twist of an oriented
transversal prism is invertible. -/
theorem invertible (hP : P.IsTransversal) (d : P.Orientation) :
    Module.Invertible A hP.twist := by
  obtain ⟨e, he⟩ := projection_surjective hP (P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
  exact Module.Invertible.congr (LinearEquiv.ofBijective (LinearMap.toSpanSingleton A _ e)
    (lift_bijective hP d he))

variable {B C : Type*} [CommRing B] [CommRing C] [DeltaRing p B] [DeltaRing p C]
  {Q : Prism p B} {R : Prism p C} (f : P.Hom Q)

section Coordinates

/-- Rigidity transports an orientation along any prism map. -/
@[expose] def transportOrientation (d : P.Orientation) : Q.Orientation :=
  ⟨f.toRingHom d.gen, by rw [← f.map_ideal_eq, d.ideal_eq, Ideal.map_span, Set.image_singleton]⟩

theorem transportOrientation_gen (d : P.Orientation) :
    (transportOrientation f d).gen = f d.gen := by rfl

/-- Transport of the basis vector lifts the transported orientation. -/
theorem projection_transport (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation)
    {e : hP.twist} (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) :
    projection hQ (twistMap f hP hQ e) =
      Q.ideal.toCotangent ⟨(transportOrientation f d).gen, (transportOrientation f d).gen_mem⟩ := by
  rw [projection_twistMap, he, conormalMap_class]
  rfl

/-- Coefficient in the target twist relative to the image of a chosen base lift.
The base and target may both be non-Noetherian. -/
def coordinate (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation)
    (e : hP.twist) (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) :
    hQ.twist ≃ₗ[B] B :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton B _ (twistMap f hP hQ e))
    (lift_bijective hQ (transportOrientation f d) (projection_transport f hP hQ d he))).symm

/-- Multiplication by the transported lift recovers the original vector. -/
theorem coordinate_apply (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation)
    (e : hP.twist) (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    (x : hQ.twist) :
    coordinate f hP hQ d e he x • twistMap f hP hQ e = x :=
  (coordinate f hP hQ d e he).symm_apply_apply x

/-- Characterization by the coefficient equation. -/
theorem coordinate_eq_iff (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation)
    (e : hP.twist) (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    (x : hQ.twist) (b : B) :
    coordinate f hP hQ d e he x = b ↔ b • twistMap f hP hQ e = x := by
  constructor
  · rintro rfl
    exact coordinate_apply f hP hQ d e he x
  · intro hb
    exact (lift_bijective hQ (transportOrientation f d) (projection_transport f hP hQ d he)).1
      ((coordinate_apply f hP hQ d e he x).trans hb.symm)

/-- On Noetherian targets the two coordinate equivalences agree. -/
theorem coordinate_eq_of_noetherian [IsNoetherianRing B]
    (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation)
    (e : hP.twist) (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) :
    coordinate f hP hQ d e he = TatePrismaticLog.coordinate f hP hQ d e he := by
  exact LinearEquiv.ext fun x ↦ (coordinate_eq_iff f hP hQ d e he x _).mpr
    (TatePrismaticLog.coordinate_apply f hP hQ d e he x)

/-- A further prism map acts on coefficients by the underlying ring map. -/
theorem coordinate_twistMap (g : Q.Hom R) (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (hR : R.IsTransversal) (d : P.Orientation)
    (e : hP.twist) (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    (x : hQ.twist) :
    coordinate (g.comp f) hP hR d e he (twistMap g hQ hR x) =
      g (coordinate f hP hQ d e he x) := by
  rw [coordinate_eq_iff, twistMap_comp f g hP hQ hR]
  exact (map_smulₛₗ (twistMap g hQ hR) _ _).symm.trans
    (congrArg (twistMap g hQ hR) (coordinate_apply f hP hQ d e he x))

/-- Computing coefficients in two steps agrees with using the composite prism map. -/
theorem coordinate_transport (g : Q.Hom R) (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (hR : R.IsTransversal) (d : P.Orientation)
    (e : hP.twist) (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) :
    coordinate g hQ hR (transportOrientation f d) (twistMap f hP hQ e)
        (projection_transport f hP hQ d he) =
      coordinate (g.comp f) hP hR d e he := by
  apply LinearEquiv.ext
  intro x
  rw [coordinate_eq_iff, ← twistMap_comp, coordinate_apply]

/-- Two lifts, even of distinct orientations, differ by a unit of the base. -/
theorem exists_unit_smul (hP : P.IsTransversal) (d s : P.Orientation) (e t : hP.twist)
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    (ht : projection hP t = P.ideal.toCotangent ⟨s.gen, s.gen_mem⟩) :
    ∃ u : Aˣ, (u : A) • e = t := by
  obtain ⟨a, ha⟩ := (lift_bijective hP d he).surjective t
  have hu : IsUnit a := unitAtOne hP s (x := e) ((congrArg (projection hP) ha).trans ht)
  exact ⟨hu.unit, ha⟩

/-- Changing the base generator multiplies the coordinate by the image of the inverse unit. -/
theorem coordinate_change (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (d s : P.Orientation) (e t : hP.twist)
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    (ht : projection hP t = P.ideal.toCotangent ⟨s.gen, s.gen_mem⟩)
    (u : Aˣ) (hu : (u : A) • e = t) (x : hQ.twist) :
    coordinate f hP hQ s t ht x = f ↑u⁻¹ * coordinate f hP hQ d e he x := by
  have hunit : f ↑u⁻¹ * f.toRingHom u = 1 := by
    exact (map_mul f _ _).symm.trans (by rw [Units.inv_mul, map_one])
  rw [coordinate_eq_iff, mul_comm, mul_smul, ← hu, map_smulₛₗ,
    ← mul_smul (f ↑u⁻¹), hunit, one_smul, coordinate_apply]

end Coordinates

section Logarithms

open TatePrismaticLog (log log_mul logRatio logRatio_def projection_log map_mem map_rank_one
  twistMap_log mul_mem mul_rank_one ratio_sub_one)

/-- The scalar logarithm sends products of rank-one principal units to sums. -/
theorem coordinate_log_mul (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation)
    (e : hP.twist) (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    {x y : B} (hx : x - 1 ∈ Q.ideal) (hy : y - 1 ∈ Q.ideal)
    (hφ : frobenius p B x = x ^ p) (hψ : frobenius p B y = y ^ p) :
    coordinate f hP hQ d e he (log hQ (x * y) (mul_mem hx hy) (mul_rank_one hφ hψ)) =
      coordinate f hP hQ d e he (log hQ x hx hφ) +
      coordinate f hP hQ d e he (log hQ y hy hψ) := by
  rw [log_mul, map_add]

/-- Paper: BL Remark 2.3.4, p. 25. Naturality of the logarithm coefficient
under a map of transversal targets over the same oriented base. -/
theorem coordinate_log_map (g : Q.Hom R) (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (hR : R.IsTransversal) (d : P.Orientation)
    (e : hP.twist) (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    {x : B} (hx : x - 1 ∈ Q.ideal) (hφ : frobenius p B x = x ^ p) :
    coordinate (g.comp f) hP hR d e he (log hR (g x) (map_mem g hx) (map_rank_one g hφ)) =
      g (coordinate f hP hQ d e he (log hQ x hx hφ)) := by
  rw [← twistMap_log g hQ hR, coordinate_twistMap]

/-- Naturality also allows a simultaneous change of oriented base along a commutative
square of prisms, using the image of the chosen lift on the new base. -/
theorem coordinate_log_map_of_square {D : Type*} [CommRing D] [DeltaRing p D] {T : Prism p D}
    (g : Q.Hom R) (k : P.Hom T) (j : T.Hom R) (w : j.comp k = g.comp f)
    (hP : P.IsTransversal) (hQ : Q.IsTransversal) (hR : R.IsTransversal) (hT : T.IsTransversal)
    (d : P.Orientation) (e : hP.twist)
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    {x : B} (hx : x - 1 ∈ Q.ideal) (hφ : frobenius p B x = x ^ p) :
    coordinate j hT hR (transportOrientation k d) (twistMap k hP hT e)
        (projection_transport k hP hT d he) (log hR (g x) (map_mem g hx) (map_rank_one g hφ)) =
      g (coordinate f hP hQ d e he (log hQ x hx hφ)) := by
  rw [coordinate_transport, w, coordinate_log_map f g hP hQ]

/-- Paper: BL Proposition 2.5.19, p. 31. If `x - 1 = c f(d)`, then the coefficient
of the actual logarithm is congruent to `c` modulo the target prism ideal. -/
theorem coordinate_log_mod (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation)
    (e : hP.twist) (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    {x : B} (hx : x - 1 ∈ Q.ideal) (hφ : frobenius p B x = x ^ p)
    {c : B} (hc : c * f d.gen = x - 1) :
    coordinate f hP hQ d e he (log hQ x hx hφ) - c ∈ Q.ideal := by
  have h := congrArg (projection hQ) (coordinate_apply f hP hQ d e he (log hQ x hx hφ))
  rw [map_smul, projection_transport f hP hQ d he, projection_log, ← map_smul,
    toCotangent_eq, pow_two] at h
  apply cancelFactor (transportOrientation f d).ideal_eq (transportOrientation f d).isRegular
  rw [sub_mul, transportOrientation_gen, hc]
  exact h

/-- The reduced scalar logarithm is independent of the chosen lift of a fixed orientation. -/
theorem coordinate_log_independent_mod (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (d : P.Orientation) (e t : hP.twist)
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    (ht : projection hP t = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    {x : B} (hx : x - 1 ∈ Q.ideal) (hφ : frobenius p B x = x ^ p) :
    Ideal.Quotient.mk Q.ideal (coordinate f hP hQ d e he (log hQ x hx hφ)) =
      Ideal.Quotient.mk Q.ideal (coordinate f hP hQ d t ht (log hQ x hx hφ)) := by
  obtain ⟨c, hc⟩ := mem_span_singleton'.mp ((transportOrientation f d).ideal_eq.le hx)
  rw [transportOrientation_gen] at hc
  exact (Ideal.Quotient.eq.mpr (coordinate_log_mod f hP hQ d e he hx hφ hc)).trans
    (Ideal.Quotient.eq.mpr (coordinate_log_mod f hP hQ d t ht hx hφ hc)).symm

/-- For two rank-one units with difference `c f(d)`, the coefficient of the logarithm
of their ratio reduces to `c` divided by the denominator. -/
theorem coordinate_logRatio_mod (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (d : P.Orientation) (e : hP.twist)
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    {a b : Bˣ} (hab : (a : B) - b ∈ Q.ideal) (ha : frobenius p B a = (a : B) ^ p)
    (hb : frobenius p B b = (b : B) ^ p) {c : B} (hc : c * f d.gen = (a : B) - b) :
    coordinate f hP hQ d e he (logRatio hQ a b hab ha hb) - c * ↑b⁻¹ ∈ Q.ideal := by
  rw [logRatio_def]
  apply coordinate_log_mod
  rw [ratio_sub_one, mul_right_comm, hc]

end Logarithms

section ScalarExtension

open TatePrismaticLog (log map_mem map_rank_one twistMap_log)

private def extendTwist (hP : P.IsTransversal) (hQ : Q.IsTransversal) :
    letI _alg := f.toRingHom.toAlgebra
    B ⊗[A] hP.twist →ₗ[B] hQ.twist :=
  letI _alg := f.toRingHom.toAlgebra
  letI _modQ := Module.compHom hQ.twist f.toRingHom
  letI _tower : IsScalarTower A B hQ.twist := IsScalarTower.of_compHom A B _
  let u := twistMap f hP hQ
  LinearMap.liftBaseChange B (LinearMap.mk u.toAddHom (map_smulₛₗ u) : hP.twist →ₗ[A] hQ.twist)

private theorem extendTwist_bijective (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (d : P.Orientation) : Function.Bijective (extendTwist f hP hQ) := by
  let alg := f.toRingHom.toAlgebra
  have hsource := invertible hP d
  have htarget := invertible hQ (transportOrientation f d)
  obtain ⟨e, he⟩ := projection_surjective hP (P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
  apply Module.Invertible.bijective_of_surjective
  intro x
  exact ⟨coordinate f hP hQ d e he x ⊗ₜ[A] e, coordinate_apply f hP hQ d e he x⟩

/-- Paper: Complete II.3.8.1.2, p. 207. Scalar extension of the base twist along a
map of transversal prisms, with no finiteness restriction on the target ring. -/
def baseChange (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation) :
    letI _alg := f.toRingHom.toAlgebra
    B ⊗[A] hP.twist ≃ₗ[B] hQ.twist :=
  letI _alg := f.toRingHom.toAlgebra
  LinearEquiv.ofBijective _ (extendTwist_bijective f hP hQ d)

/-- Scalar extension on pure tensors is induced by the canonical map of towers. -/
theorem baseChange_apply (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation)
    (b : B) (x : hP.twist) :
    letI _alg := f.toRingHom.toAlgebra
    baseChange f hP hQ d (b ⊗ₜ[A] x) = b • twistMap f hP hQ x := by
  rfl

/-- The scalar extension agrees with the earlier comparison on Noetherian rings. -/
theorem baseChange_eq_of_noetherian [IsNoetherianRing A] [IsNoetherianRing B]
    (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation) :
    baseChange f hP hQ d = TateTransversalLine.baseChange f hP hQ d := by
  let alg := f.toRingHom.toAlgebra
  apply LinearEquiv.ext
  intro z
  induction z with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul b x => rw [baseChange_apply, TateTransversalLine.baseChange_tmul]

/-- The logarithm in the extended base twist is its coefficient tensored with the base lift. -/
theorem baseChange_symm_log (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation)
    (e : hP.twist) (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    {x : B} (hx : x - 1 ∈ Q.ideal) (hφ : frobenius p B x = x ^ p) :
    letI _alg := f.toRingHom.toAlgebra
    (baseChange f hP hQ d).symm (log hQ x hx hφ) =
      coordinate f hP hQ d e he (log hQ x hx hφ) ⊗ₜ[A] e := by
  let alg := f.toRingHom.toAlgebra
  rw [LinearEquiv.symm_apply_eq, baseChange_apply, coordinate_apply]

/-- For an element from the base, the comparison carries its logarithm to the
logarithm of its image. -/
theorem baseChange_symm_log_map (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation)
    {u : A} (hu : u - 1 ∈ P.ideal) (hφ : frobenius p A u = u ^ p) :
    letI _alg := f.toRingHom.toAlgebra
    (baseChange f hP hQ d).symm (log hQ (f u) (map_mem f hu) (map_rank_one f hφ)) =
      (1 : B) ⊗ₜ[A] log hP u hu hφ := by
  let alg := f.toRingHom.toAlgebra
  rw [LinearEquiv.symm_apply_eq, baseChange_apply, one_smul, twistMap_log]

end ScalarExtension

end Masullo.ADIV.PrimeComparison.TateTransversalComplete
