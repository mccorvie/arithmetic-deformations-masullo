module

public import TauCeti.RingTheory.Prismatic.BKTwist.Transversal
public import TauCeti.RingTheory.Prismatic.Orientation
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# The Breuil–Kisin line of an oriented Noetherian transversal prism

Complete, Theorem II.3.8.1.2, p. 207, uses the conormal reduction of the positive twist.
Here the twist is TauCeti's inverse limit of conormals with divided transition maps.
A lift of the oriented class generates at every level. The coefficients converge for the
`(p, I)`-adic topology and each finite conormal is separated for this topology.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.TateTransversalLine

open TauCeti TauCeti.Prismatic.BKTwist Ideal DeltaRing

section Generators

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]

private def Generates (J : Ideal A) (x : M) : Prop :=
  (∀ y : M, ∃ a : A, a • x = y) ∧ (∀ a : A, a • x = 0 → a ∈ J)

private theorem generatesClass {J : Ideal A} {d : A} (hd : J = span {d})
    (hr : IsRegular d) (hm : d ∈ J) :
    Generates J (J.toCotangent ⟨d, hm⟩) := by
  constructor
  · intro y
    obtain ⟨x, rfl⟩ := J.toCotangent_surjective y
    have hx := mem_span_singleton'.mp (hd.le x.property)
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, by rw [← map_smul]; exact congrArg J.toCotangent (Subtype.ext ha)⟩
  · intro a ha
    rw [← map_smul, toCotangent_eq_zero, Submodule.coe_smul_of_tower, smul_eq_mul] at ha
    change a * d ∈ J ^ 2 at ha
    rw [hd, span_singleton_pow, mem_span_singleton', pow_two] at ha
    obtain ⟨b, hb⟩ := ha
    rw [hd, mem_span_singleton']
    exact ⟨b, hr.right ((mul_assoc b d d).trans hb)⟩

private theorem regularOfFaithful {d : A} (h : FaithfulSMul A (span {d} : Ideal A)) :
    IsRegular d := by
  refine isRightRegular_iff_isRegular.mp fun a b hab ↦ ?_
  refine eq_of_smul_eq_smul (α := (span {d} : Ideal A)) fun x ↦ Subtype.ext ?_
  obtain ⟨c, hc⟩ := mem_span_singleton'.mp x.property
  change a * x.val = b * x.val
  change a * d = b * d at hab
  rw [← hc, mul_left_comm, hab, mul_left_comm]

private theorem Generates.unit {J : Ideal A} {x : M} (hx : Generates J x)
    (hj : J ≤ Ring.jacobson A) {a : A} (h : ∃ b : A, a • b • x = x) : IsUnit a := by
  obtain ⟨b, hb⟩ := h
  apply isUnit_of_mul_isUnit_left (y := b)
  apply isUnit_of_sub_one_mem_jacobson
  apply hj
  apply hx.2
  rw [sub_smul, mul_smul, one_smul, hb, sub_self]

private theorem Generates.scale {J : Ideal A} {x : M} (hx : Generates J x)
    {a : A} (ha : IsUnit a) : Generates J (a • x) := by
  obtain ⟨u, rfl⟩ := ha
  constructor
  · intro y
    obtain ⟨b, rfl⟩ := hx.1 y
    exact ⟨b * ↑u⁻¹, by rw [← mul_smul, mul_assoc, Units.inv_mul, mul_one]⟩
  · intro b hb
    apply hx.2
    apply u.isUnit.smul_left_cancel.mp
    rw [smul_comm, hb, smul_zero]

end Generators

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
  {P : Prism p A}

/-- Paper: Complete II.3.8.1.2, p. 207. Projection to the first conormal, identifying
the one-factor Frobenius product with the prism ideal. -/
def projection (hP : P.IsTransversal) : hP.twist →ₗ[A] P.ideal.Cotangent :=
  (Cotangent.equivOfEq _ _ (Ir_one (frobenius p A) P.ideal)).toLinearMap.comp (hP.twistProj 1)

theorem projection_apply (hP : P.IsTransversal) (x : hP.twist) :
    projection hP x = Cotangent.equivOfEq _ _ (Ir_one (frobenius p A) P.ideal)
      (hP.twistProj 1 x) := by rfl

theorem projection_surjective (hP : P.IsTransversal) : Function.Surjective (projection hP) :=
  (Cotangent.equivOfEq _ _ (Ir_one (frobenius p A) P.ideal)).surjective.comp
    (hP.twistProj_surjective 1)

section Stages

private theorem stageGenerator (hP : P.IsTransversal) (d : P.Orientation) (r : ℕ) :
    ∃ x : (Ir (frobenius p A) P.ideal r).Cotangent,
      Generates (Ir (frobenius p A) P.ideal r) x := by
  let g := ∏ k ∈ Finset.range r, (frobenius p A ^ k) d.gen
  have hg : Ir (frobenius p A) P.ideal r = span {g} := by
    rw [d.ideal_eq, Ir_span_singleton]
  have hr : IsRegular g := by
    apply IsRegular.prod
    intro k _
    have h := hP.faithfulSMul_frobeniusIdeal k
    rw [d.ideal_eq, frobeniusIdeal_span_singleton] at h
    exact regularOfFaithful h
  exact ⟨_, generatesClass hg hr (by rw [hg]; exact mem_span_singleton_self _)⟩

private theorem agreeBelow (hP : P.IsTransversal) {m n : ℕ} (hmn : m ≤ n) {x y : hP.twist}
    (h : hP.twistProj n x = hP.twistProj n y) :
    hP.twistProj m x = hP.twistProj m y := by
  induction hmn with
  | refl => exact h
  | step _ ih =>
    apply ih
    simpa only [Prism.IsTransversal.cotangentTransition_twistProj] using
      congrArg (hP.cotangentTransition _) h

private theorem generatesStage (hP : P.IsTransversal) (d : P.Orientation) {e : hP.twist}
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) (r : ℕ) :
    Generates (Ir (frobenius p A) P.ideal r) (hP.twistProj r e) := by
  obtain ⟨x, hx⟩ := stageGenerator hP d r
  by_cases hr : r = 0
  · subst r
    have hz : x = hP.twistProj 0 e := by
      obtain ⟨y, rfl⟩ := hP.twistProj_surjective 0 x
      rw [hP.twistProj_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    rwa [← hz]
  obtain ⟨a, ha⟩ := hx.1 (hP.twistProj r e)
  -- Lift the stage generator to compare its coefficient with the oriented class at level one.
  obtain ⟨y, hy⟩ := hP.twistProj_surjective r x
  have h1 := agreeBelow hP (Nat.one_le_iff_ne_zero.mpr hr) (x := a • y) (y := e)
    (by rw [map_smul, hy, ha])
  have hgen : Generates P.ideal (projection hP e) := by
    rw [he]
    exact generatesClass d.ideal_eq d.isRegular d.gen_mem
  obtain ⟨b, hb⟩ := hgen.1 (projection hP y)
  have hu : IsUnit a := by
    apply hgen.unit P.ideal_le_jacobson
    exact ⟨b, by rw [hb, ← map_smul, projection_apply, h1, ← projection_apply]⟩
  rw [← ha]
  exact hx.scale hu

end Stages

section Completeness

private theorem smallStages (P : Prism p A) (r : ℕ) :
    Ir (frobenius p A) P.ideal r ≤ (span {(p : A)} ⊔ P.ideal) ^ r := by
  induction r with
  | zero => rw [Ir_zero, pow_zero, Ideal.one_eq_top]
  | succ r ih =>
    rw [Ir_succ, pow_succ]
    refine mul_le_mul' ih ?_
    cases r with
    | zero => rw [frobeniusIdeal_zero]; exact le_sup_right
    | succ n =>
      exact (frobeniusIdeal_le_span_sup_Ir P.ideal (isFrobeniusLift_frobenius p A) _).trans
        (sup_le_sup_left (Ir_le _ _ (Nat.succ_pos n)) _)

private theorem adicRadical (P : Prism p A) :
    span {(p : A)} ⊔ P.ideal ≤ Ring.jacobson A :=
  sup_le ((span_singleton_le_iff_mem _).mpr P.natCast_mem_jacobson) P.ideal_le_jacobson

variable [IsNoetherianRing A]

private theorem adicComplete (P : Prism p A) :
    IsAdicComplete (span {(p : A)} ⊔ P.ideal) A :=
  (isAdicComplete_iff_isDerivedComplete_and_isHausdorff (IsNoetherian.noetherian _)).mpr
    ⟨P.isDerivedComplete, IsHausdorff.of_le_jacobson _ _ (adicRadical P)⟩

private theorem coeffDiff (hP : P.IsTransversal) (d : P.Orientation) {e : hP.twist}
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    {m : ℕ} {a b : A} (h : hP.twistProj m (a • e) = hP.twistProj m (b • e)) :
    a - b ∈ (span {(p : A)} ⊔ P.ideal) ^ m := by
  apply smallStages P m
  apply (generatesStage hP d he m).2
  rw [← map_smul, sub_smul, map_sub, h, sub_self]

private theorem liftInjective (hP : P.IsTransversal) (d : P.Orientation) {e : hP.twist}
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) :
    Function.Injective (fun a : A ↦ a • e) := by
  have hcomplete := adicComplete P
  intro a b h
  apply (IsHausdorff.eq_iff_smodEq (I := span {(p : A)} ⊔ P.ideal)).mpr
  intro n
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
  exact coeffDiff hP d he (congrArg (hP.twistProj n) h)

private theorem liftSurjective (hP : P.IsTransversal) (d : P.Orientation) {e : hP.twist}
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) :
    Function.Surjective (fun a : A ↦ a • e) := by
  intro x
  let K := span {(p : A)} ⊔ P.ideal
  have hex (n : ℕ) : ∃ a : A, hP.twistProj n (a • e) = hP.twistProj n x := by
    simp only [map_smul]
    exact (generatesStage hP d he n).1 _
  choose a ha using hex
  have hc {m n : ℕ} (hmn : m ≤ n) :
      a m ≡ a n [SMOD (K ^ m • ⊤ : Submodule A A)] := by
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    exact coeffDiff hP d he ((ha m).trans (agreeBelow hP hmn (ha n)).symm)
  obtain ⟨b, hb⟩ := (adicComplete P).prec (f := a) hc
  refine ⟨b, hP.twist_ext fun r ↦ ?_⟩
  -- Compare at level r using the coefficients from levels r + n for every precision n.
  have hsep : IsHausdorff K (Ir (frobenius p A) P.ideal r).Cotangent :=
    IsHausdorff.of_le_jacobson _ _ (adicRadical P)
  apply (IsHausdorff.eq_iff_smodEq (I := K)).mpr
  intro n
  have hn := SModEq.sub_mem.mp (hb (r + n)).symm
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at hn
  rw [← agreeBelow hP (Nat.le_add_right r n) (ha (r + n)), SModEq.sub_mem,
    map_smul, map_smul, ← sub_smul]
  exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right (Nat.le_add_left n r) hn)
    Submodule.mem_top

end Completeness

variable [IsNoetherianRing A]

/-- Paper: Complete II.3.8.1.2, p. 207. Any lift of the oriented conormal class
trivializes the Breuil–Kisin twist by scalar multiplication. -/
theorem lift_bijective (hP : P.IsTransversal) (d : P.Orientation) {e : hP.twist}
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) :
    Function.Bijective (fun a : A ↦ a • e) :=
  ⟨liftInjective hP d he, liftSurjective hP d he⟩

/-- The actual inverse limit is free of rank one. -/
theorem nonempty_equiv (hP : P.IsTransversal) (d : P.Orientation) :
    Nonempty (A ≃ₗ[A] hP.twist) := by
  obtain ⟨e, he⟩ := projection_surjective hP (P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
  exact ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton A _ e) (lift_bijective hP d he)⟩

/-- Paper: Complete II.3.8.1.2, p. 207. The positive Breuil–Kisin twist is invertible. -/
theorem invertible (hP : P.IsTransversal) (d : P.Orientation) :
    Module.Invertible A hP.twist :=
  Module.Invertible.congr (nonempty_equiv hP d).some

/-- The full kernel formula for the divided tower, including level zero. -/
theorem ker_twistProj (hP : P.IsTransversal) (d : P.Orientation) (r : ℕ) :
    LinearMap.ker (hP.twistProj r) =
      Ir (frobenius p A) P.ideal r • (⊤ : Submodule A hP.twist) := by
  refine le_antisymm ?_ (hP.Ir_smul_top_le_ker_twistProj r)
  obtain ⟨e, he⟩ := projection_surjective hP (P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
  intro x hx
  obtain ⟨a, rfl⟩ := (lift_bijective hP d he).surjective x
  rw [LinearMap.mem_ker, map_smul] at hx
  exact Submodule.smul_mem_smul ((generatesStage hP d he r).2 a hx) Submodule.mem_top

theorem ker_projection (hP : P.IsTransversal) (d : P.Orientation) :
    LinearMap.ker (projection hP) = P.ideal • (⊤ : Submodule A hP.twist) := by
  conv_rhs => rw [← Ir_one (frobenius p A) P.ideal, ← ker_twistProj hP d 1]
  ext x
  rw [LinearMap.mem_ker, projection_apply, LinearEquiv.map_eq_zero_iff, LinearMap.mem_ker]

section Quotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {J : Ideal R}

private def descend (f : M →ₗ[R] J.Cotangent) (hf : Function.Surjective f)
    (hk : LinearMap.ker f = J • (⊤ : Submodule R M)) :
    (M ⧸ (J • (⊤ : Submodule R M))) ≃ₗ[R ⧸ J] J.Cotangent :=
  LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    ((Submodule.quotEquivOfEq _ _ hk.symm).trans (f.quotKerEquivOfSurjective hf))

private theorem descend_mk (f : M →ₗ[R] J.Cotangent) (hf : Function.Surjective f)
    (hk : LinearMap.ker f = J • (⊤ : Submodule R M)) (x : M) :
    descend f hf hk (Submodule.Quotient.mk x) = f x := by
  rw [descend, LinearEquiv.extendScalarsOfSurjective_apply, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

end Quotient

/-- The quotient by each stage ideal is its conormal, via the corresponding limit projection. -/
def reductionAt (hP : P.IsTransversal) (d : P.Orientation) (r : ℕ) :
    (hP.twist ⧸ (Ir (frobenius p A) P.ideal r • (⊤ : Submodule A hP.twist))) ≃ₗ[
      A ⧸ Ir (frobenius p A) P.ideal r] (Ir (frobenius p A) P.ideal r).Cotangent :=
  descend _ (hP.twistProj_surjective r) (ker_twistProj hP d r)

theorem reductionAt_mk (hP : P.IsTransversal) (d : P.Orientation) (r : ℕ) (x : hP.twist) :
    reductionAt hP d r (Submodule.Quotient.mk x) = hP.twistProj r x :=
  descend_mk _ _ _ x

/-- Paper: Complete II.3.8.1.2, p. 207. Canonical conormal reduction of the positive twist. -/
def reduction (hP : P.IsTransversal) (d : P.Orientation) :
    (hP.twist ⧸ (P.ideal • (⊤ : Submodule A hP.twist))) ≃ₗ[A ⧸ P.ideal] P.ideal.Cotangent :=
  descend _ (projection_surjective hP) (ker_projection hP d)

theorem reduction_mk (hP : P.IsTransversal) (d : P.Orientation) (x : hP.twist) :
    reduction hP d (Submodule.Quotient.mk x) = projection hP x :=
  descend_mk _ _ _ x

/-- The orientation only enters the proof of the kernel formula. -/
theorem reduction_eq (hP : P.IsTransversal) (d t : P.Orientation) :
    reduction hP d = reduction hP t := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [reduction_mk, reduction_mk]

end Masullo.ADIV.PrimeComparison.TateTransversalLine
