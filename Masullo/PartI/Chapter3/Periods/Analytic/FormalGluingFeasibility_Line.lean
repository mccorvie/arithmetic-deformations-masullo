module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluingFeasibility_Excision
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Away
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# The two charts of the projective line and an étale neighbourhood on their overlap

Paper: Complete Theorem I.3.5.3.2, p. 103. We identify the overlap of the standard
charts of `ℙ¹` over any ring with the spectrum of a Laurent polynomial ring and glue
sections of étale sheaves on the two charts. On the overlap we apply étale excision to
the open subset where `1 + p T` is invertible.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomogeneousLocalization
open Stacks.AlgebraicGeometry.ProjPolyChart
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

section Coordinates
variable (R : Type u) [CommRing R]

local notation "G" => polyGrading R 1
local notation "X₀" => (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R)
local notation "X₁" => (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R)
local notation "PZ" => (AlgebraicGeometry.Proj (polyGrading R 1))
local notation "P" => Polynomial R
local notation "B" => LaurentPolynomial R
local notation "A₀" => Away G X₀
local notation "A₁" => Away G X₁
local notation "A₀₁" => Away G (X₀ * X₁)
local notation "x₀" => X_mem_one R 1 0
local notation "x₁" => X_mem_one R 1 1

private theorem ring_chart (i j : Fin 2) (h : j ≠ i) :
    ∃ e : P ≃+* Away G (MvPolynomial.X i),
      e Polynomial.X = Away.isLocalizationElem (X_mem_one R 1 i) (X_mem_one R 1 j) ∧
        ∀ c, e (Polynomial.C c) = coeffToAway R 1 i c := by
  let σ := {a : Fin 2 // a ≠ i}
  let : Unique σ := ⟨⟨⟨j, h⟩⟩, fun a => Subtype.ext (by
    change a.val = j
    have := a.property
    omega)⟩
  let e := MvPolynomial.uniqueAlgEquiv R σ
  refine ⟨e.symm.toRingEquiv.trans (chartEquiv R 1 i), ?_, fun c ↦ ?_⟩
  swap
  · have hc : e.symm (Polynomial.C c) = MvPolynomial.C c := by
      change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (⟨j, h⟩ : σ)) (Polynomial.C c) = _
      rw [Polynomial.eval₂_C]
    change chartEquiv R 1 i (e.symm (Polynomial.C c)) = _
    rw [hc, chartEquiv_apply, chartHom_C]
  have he : e.symm Polynomial.X = MvPolynomial.X (⟨j, h⟩ : σ) := by
    change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (⟨j, h⟩ : σ)) Polynomial.X = _
    rw [Polynomial.eval₂_X]
  change chartEquiv R 1 i (e.symm Polynomial.X) = _
  rw [he, chartEquiv_apply, chartHom_X]
  ext
  simp only [chartCoord, Away.isLocalizationElem, Away.val_mk, pow_one]

private def left : A₀ →+* A₀₁ := awayMap G x₁ rfl
private def right : A₁ →+* A₀₁ := awayMap G x₀ (mul_comm X₀ X₁)

private theorem same_constants (c : R) :
    left R (coeffToAway R 1 0 c) = right R (coeffToAway R 1 1 c) := by
  rw [coeffToAway_eq_mk, coeffToAway_eq_mk]
  ext
  simp only [left, right, awayMap_mk, Away.val_mk, pow_zero, mul_one]

private theorem inverse_coordinates :
    left R (Away.isLocalizationElem x₀ x₁) * right R (Away.isLocalizationElem x₁ x₀) = 1 := by
  ext
  simp only [left, right, val_mul, val_one, Away.isLocalizationElem, awayMap_mk, Away.val_mk,
    Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one]
  ring

open LaurentPolynomial in
private theorem ring_overlap (e : P ≃+* A₀) (h : e Polynomial.X = Away.isLocalizationElem x₀ x₁)
    (hc : ∀ c, e (Polynomial.C c) = coeffToAway R 1 0 c) :
    ∃ b : B ≃+* A₀₁, b (T 1) = left R (Away.isLocalizationElem x₀ x₁) ∧
        b (T (-1)) = right R (Away.isLocalizationElem x₁ x₀) ∧
          ∀ c, b (C c) = left R (coeffToAway R 1 0 c) := by
  let := (left R).toAlgebra
  have ht : IsLocalization.Away (Away.isLocalizationElem x₀ x₁) A₀₁ :=
    Away.isLocalization_mul x₀ x₁ rfl (by decide)
  have hm : Submonoid.map e.toMonoidHom (Submonoid.powers Polynomial.X) =
      Submonoid.powers (Away.isLocalizationElem x₀ x₁) := by
    rw [Submonoid.map_powers, ← h]
    rfl
  let b := IsLocalization.ringEquivOfRingEquiv B A₀₁ e hm
  have hb : b (T 1) = left R (Away.isLocalizationElem x₀ x₁) := by
    rw [← Polynomial.toLaurent_X, ← algebraMap_eq_toLaurent, ← h]
    exact IsLocalization.ringEquivOfRingEquiv_eq hm _
  refine ⟨b, hb, ?_, fun c ↦ ?_⟩
  swap
  · rw [← Polynomial.toLaurent_C, ← algebraMap_eq_toLaurent, ← hc]
    exact IsLocalization.ringEquivOfRingEquiv_eq hm _
  have hi : b (T (-1)) * left R (Away.isLocalizationElem x₀ x₁) = 1 := by
    rw [← hb, ← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]
  exact left_inv_eq_right_inv hi (inverse_coordinates R)

local notation "U₀" => Proj.basicOpen G X₀
local notation "U₁" => Proj.basicOpen G X₁

private theorem restrict_away (f g : MvPolynomial (Fin 2) R)
    (hf : f ∈ G 1) (hg : g ∈ G 1) (he : X₀ * X₁ = f * g)
    (j : Proj.basicOpen G (X₀ * X₁) ≤ Proj.basicOpen G f) (x : Away G f) :
    let e := (Proj.basicOpenIsoAway G f hf (by decide)).commRingCatIsoToRingEquiv
    let a := (Proj.basicOpenIsoAway G (X₀ * X₁)
      (SetLike.mul_mem_graded x₀ x₁) (by decide)).commRingCatIsoToRingEquiv
    (PZ).presheaf.map (homOfLE j).op (e x) = a (awayMap G hg he x) := by
  change (Proj.awayToSection G f ≫ (PZ).presheaf.map (homOfLE j).op) x =
    (CommRingCat.ofHom (awayMap G hg he) ≫ Proj.awayToSection G (X₀ * X₁)) x
  rw [Proj.awayMap_awayToSection G hg he]


open LaurentPolynomial in
/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The two standard charts of `ℙ¹` over `R` have
polynomial coordinate rings, and in the Laurent coordinate ring of their overlap the two
variables restrict to `T` and `T⁻¹`. -/
public theorem line_coordinates :
    ∃ (l : P ≃+* Γ(PZ, U₀)) (r : P ≃+* Γ(PZ, U₁)) (b : B ≃+* Γ(PZ, U₀ ⊓ U₁)),
      ((PZ).presheaf.map (homOfLE inf_le_left).op).hom.comp l.toRingHom =
        b.toRingHom.comp (Polynomial.aeval (T 1 : B)).toRingHom ∧
      ((PZ).presheaf.map (homOfLE inf_le_right).op).hom.comp r.toRingHom =
        b.toRingHom.comp (Polynomial.aeval (T (-1) : B)).toRingHom := by
  suffices h : ∀ (W : (PZ).Opens) (_ : W = U₀ ⊓ U₁) (hl : W ≤ U₀) (hr : W ≤ U₁),
      ∃ (l : P ≃+* Γ(PZ, U₀)) (r : P ≃+* Γ(PZ, U₁)) (b : B ≃+* Γ(PZ, W)),
      ((PZ).presheaf.map (homOfLE hl).op).hom.comp l.toRingHom =
        b.toRingHom.comp (Polynomial.aeval (T 1 : B)).toRingHom ∧
      ((PZ).presheaf.map (homOfLE hr).op).hom.comp r.toRingHom =
        b.toRingHom.comp (Polynomial.aeval (T (-1) : B)).toRingHom from h _ rfl _ _
  intro W hW hl hr
  rw [← Proj.basicOpen_mul] at hW
  subst W
  obtain ⟨l, hl', lc⟩ := ring_chart R 0 1 (by decide)
  obtain ⟨r, hr', rc⟩ := ring_chart R 1 0 (by decide)
  obtain ⟨b, hb, hb', bc⟩ := ring_overlap R l hl' lc
  let e₀ := (Proj.basicOpenIsoAway G X₀ x₀ (by decide)).commRingCatIsoToRingEquiv
  let e₁ := (Proj.basicOpenIsoAway G X₁ x₁ (by decide)).commRingCatIsoToRingEquiv
  let a := (Proj.basicOpenIsoAway G (X₀ * X₁)
    (SetLike.mul_mem_graded x₀ x₁) (by decide)).commRingCatIsoToRingEquiv
  refine ⟨l.trans e₀, r.trans e₁, b.trans a, ?_, ?_⟩
  · apply Polynomial.ringHom_ext
    · intro i
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.trans_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_C,
        LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, lc, bc]
      exact restrict_away R X₀ X₁ x₀ x₁ rfl hl _
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.trans_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X,
        hl', hb]
      exact restrict_away R X₀ X₁ x₀ x₁ rfl hl _
  · apply Polynomial.ringHom_ext
    · intro i
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.trans_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_C,
        LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, rc, bc,
        same_constants]
      exact restrict_away R X₁ X₀ x₁ x₀ (mul_comm X₀ X₁) hr _
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.trans_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X,
        hr', hb']
      exact restrict_away R X₁ X₀ x₁ x₀ (mul_comm X₀ X₁) hr _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The two standard charts cover the projective line.
-/
public theorem line_cover : U₀ ⊔ U₁ = ⊤ := by
  rw [← top_le_iff, ← Proj.iSup_basicOpen_eq_top' G (MvPolynomial.X : Fin 2 → _)
    (fun i ↦ ⟨1, X_mem_one R 1 i⟩) (adjoin_range_X_eq_top R 1)]
  refine iSup_le fun i ↦ ?_
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

end Coordinates

section Gluing
variable {X : Scheme.{u}}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Sections of an étale sheaf on two open subsets
glue uniquely when they agree on the intersection. -/
public theorem open_square (U V : X.Opens) (h : U ⊔ V = ⊤) {A : Type*} [Category* A]
    (F : Sheaf Scheme.etaleTopology.{u} A) :
    IsPullback (F.obj.map U.ι.op) (F.obj.map V.ι.op)
      (F.obj.map (X.homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
      (F.obj.map (X.homOfLE (inf_le_right : U ⊓ V ≤ V)).op) := by
  refine scheme_square (isPullback_opens_inf U V) (fun K _ t ht ↦ ?_) F
  have hr : Set.range t ⊆ Set.range V.ι := by
    rintro _ ⟨z, rfl⟩
    have hz : t z ∈ U ⊔ V := h ▸ trivial
    have hu : t z ∉ U := fun hu ↦ ht z ⟨⟨_, hu⟩, rfl⟩
    exact ⟨⟨_, hz.resolve_left hu⟩, rfl⟩
  exact ⟨IsOpenImmersion.lift V.ι t hr, IsOpenImmersion.lift_fac _ _ _,
    fun l hl ↦ (cancel_mono V.ι).mp (hl.trans (IsOpenImmersion.lift_fac _ _ _).symm)⟩

end Gluing

section Neighbourhood
variable (p : ℕ) (R : CommRingCat.{u}) (a : R)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The localization of `R` in which `1 + p a` is
invertible. -/
@[expose] public def neighbourhood : R ⟶ CommRingCat.of (Localization.Away (1 + (p : R) * a)) :=
  CommRingCat.ofHom (algebraMap R _)

private theorem one_mod (n : ℕ) : (1 + (p : R) * a) ^ n - 1 ∈ Ideal.span {(p : R)} := by
  rw [← Ideal.Quotient.eq, map_pow, map_add, map_mul, map_one,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul, add_zero,
    one_pow]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Localizing away from `1 + p a` is an étale
neighbourhood of the special fibre. -/
public theorem neighbourhood_special : SpecialNeighbourhood p (neighbourhood p R a) := by
  let g : R := 1 + (p : R) * a
  let L := Localization.Away g
  refine ⟨RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway g), ?_, ?_⟩
  · let q := Ideal.Quotient.mk (Ideal.span {(p : R)})
    have hp : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hg : IsUnit (q g) := by
      rw [map_add, map_mul, hp, zero_mul, add_zero, map_one]
      exact isUnit_one
    let l : L →+* R ⧸ Ideal.span {(p : R)} := IsLocalization.Away.lift g hg
    have hl (x : R) : l (algebraMap R L x) = q x := IsLocalization.Away.lift_eq g hg x
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp
      ((Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {(p : L)})).mp hx)
    change q x = 0
    rw [← hl]
    refine (congrArg l hy).trans ?_
    rw [map_mul, map_natCast, ← map_natCast q, hp, zero_mul]
  · intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers g) (x : L)
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    change Ideal.Quotient.mk (Ideal.span {(p : L)}) (algebraMap R L r) = Ideal.Quotient.mk _ x
    rw [Ideal.Quotient.eq]
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (one_mod p R a n)
    have hy' : algebraMap R L (g ^ n) - 1 = (p : L) * algebraMap R L y := by
      rw [← map_natCast (algebraMap R L), ← map_mul, ← hy, map_sub, map_one]
    refine Ideal.mem_span_singleton.mpr ⟨x * algebraMap R L y, ?_⟩
    have hr' : x * algebraMap R L (g ^ n) = algebraMap R L r := hr
    rw [← hr']
    linear_combination x * hy'

end Neighbourhood

section Unit
open LaurentPolynomial

/-- The function `1 + p T` vanishes at the point `T = -1 / p` of the generic fibre. -/
private theorem laurent_not_unit {O K : Type*} [CommRing O] [Field K] (i : O →+* K) (p : ℕ)
    (hp : (p : K) ≠ 0) : ¬ IsUnit (1 + (p : O[T;T⁻¹]) * T 1) := by
  intro h
  let v : Kˣ := Units.mk0 (-(p : K)⁻¹) (neg_ne_zero.mpr (inv_ne_zero hp))
  have := h.map (eval₂ i v)
  rw [map_add, map_mul, map_natCast, map_one, eval₂_T, zpow_one, Units.val_mk0, mul_neg,
    mul_inv_cancel₀ hp, add_neg_cancel] at this
  exact not_isUnit_zero this

local notation "ℙ(" O ")" => Proj (polyGrading O 1)
local notation "U₀(" O ")" => Proj.basicOpen (polyGrading O 1) (MvPolynomial.X (0 : Fin 2))
local notation "U₁(" O ")" => Proj.basicOpen (polyGrading O 1) (MvPolynomial.X (1 : Fin 2))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Let `t` be the coordinate on the overlap of the
two charts of `ℙ¹` over `O`, and let `O` map to a field in which `p` is nonzero. Then `1 + p t`
is not a unit on the overlap, and inverting it does not change the torsion étale cochains
supported on the special fibre. -/
public theorem line_excision_over (O : Type u) [CommRing O] {K : Type*} [Field K] (i : O →+* K)
    (p : ℕ) (hp : (p : K) ≠ 0) :
    ∃ (l : Polynomial O ≃+* Γ(ℙ(O), U₀(O))) (r : Polynomial O ≃+* Γ(ℙ(O), U₁(O)))
      (t : Γ(ℙ(O), U₀(O) ⊓ U₁(O))),
      t = (ℙ(O)).presheaf.map (homOfLE inf_le_left).op (l Polynomial.X) ∧
      t * (ℙ(O)).presheaf.map (homOfLE inf_le_right).op (r Polynomial.X) = 1 ∧
      ¬ IsUnit (1 + (p : Γ(ℙ(O), U₀(O) ⊓ U₁(O))) * t) ∧
      SpecialNeighbourhood p (neighbourhood p Γ(ℙ(O), U₀(O) ⊓ U₁(O)) t) ∧
      ∀ m, IsIso ((supported p (etale.{u} m)).map
        (neighbourhood p Γ(ℙ(O), U₀(O) ⊓ U₁(O)) t)) := by
  obtain ⟨l, r, b, hl, hr⟩ := line_coordinates O
  have hl' := RingHom.congr_fun hl Polynomial.X
  have hr' := RingHom.congr_fun hr Polynomial.X
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X] at hl' hr'
  refine ⟨l, r, b (T 1), hl'.symm, ?_, fun h ↦ ?_, neighbourhood_special p _ _,
    fun m ↦ excision p m (neighbourhood_special p _ _)⟩
  · refine (congrArg (b (T 1) * ·) hr').trans ?_
    rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  · refine laurent_not_unit i p hp ?_
    have := h.map b.symm
    rwa [map_add, map_mul, map_natCast, map_one, b.symm_apply_apply] at this

end Unit
end Masullo.Complete.BettiLattices.FormalGluing
