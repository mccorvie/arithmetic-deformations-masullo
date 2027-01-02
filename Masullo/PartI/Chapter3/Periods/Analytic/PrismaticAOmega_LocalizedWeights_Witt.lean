module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTilt
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Action
import TauCeti.RingTheory.AdicCompletion.Nilpotent

/-!
# Witt vectors of the tilt of an integral perfectoid ring, allowing the zero ring

Paper: BMS Lemma 3.10 and Remark 3.11, pp. 22–23; Definition 5.4(v)–(vi), p. 46. Let `A` and `Z` be
integral perfectoid rings with a map `u : A ⟶ Z`, such that `p` is not a unit in `A`. The ring `Z`
is allowed to be zero. We consider the Witt vectors of the tilt of `Z`.

* `specialMap u` is the map on Witt vectors of tilts.
* `specialResidue` is the reduction of Fontaine's map modulo `p`. It is the first component of the
  first Witt coordinate, hence it is natural and also defined for the zero ring.
* If `g` generates the kernel of `θ` for `A`, then `special_kernel`, `special_complete` and
  `special_relation` show that `(p, g)` generates the kernel of `specialResidue`, that the Witt
  vectors are complete for it, and that the Koszul relations of `(p, g)` are trivial.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open Ideal TauCeti TauCeti.Perfectoid LocalizedTower EtaleKummerTower
open scoped nonZeroDivisors

section Maps

variable {p : ℕ} [hp : Fact p.Prime] {A T Z Z' : Type} [CommRing A] [CommRing T] [CommRing Z]
  [CommRing Z'] [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : T)]

/-- The Witt vectors of the tilt of a ring, which can be zero. -/
local notation "𝕎" Z:max => WittVector p (SpecialTilt p Z)

variable (p) in
/-- The map on Witt vectors of tilts induced by a map of rings. The target can be zero. -/
@[expose] def specialMap (u : A →+* Z) : WittVector p (PreTilt A p) →+* 𝕎 Z :=
  WittVector.map ((tiltMap p u).comp (tiltEquiv p A).symm.toRingHom)

variable (p Z) in
/-- Paper: BMS §9. Fontaine's map modulo `p`, for a ring which can be zero. -/
@[expose] def specialResidue : 𝕎 Z →+* ModP Z p := (tiltCoeff 0).comp WittVector.constantCoeff

theorem specialResidue_map (v : Z →+* Z') (x : 𝕎 Z) :
    specialResidue p Z' (WittVector.map (tiltMap p v) x) = ModP.map p v (specialResidue p Z x) :=
  (congrArg (tiltCoeff 0) (WittVector.map_coeff _ x 0)).trans (tiltCoeff_map v 0 _)

theorem specialMap_comp (v : Z →+* Z') (u : A →+* Z) (x : WittVector p (PreTilt A p)) :
    WittVector.map (tiltMap p v) (specialMap p u x) = specialMap p (v.comp u) x := by
  refine WittVector.ext fun i => ?_
  rw [WittVector.map_coeff, specialMap, specialMap, WittVector.map_coeff, WittVector.map_coeff,
    tiltMap_comp]
  rfl

private theorem period_coeff (u : A →+* T) (x : WittVector p (PreTilt A p)) (i : ℕ) :
    (periodMap p u x).coeff i = PreTilt.map p u (x.coeff i) := by
  rw [AOmega.periodMap_eq_map, WittVector.map_coeff]

theorem specialMap_period (v : T →+* Z) (u : A →+* T) (x : WittVector p (PreTilt A p)) :
    specialMap p v (periodMap p u x) = specialMap p (v.comp u) x := by
  refine WittVector.ext fun i => ?_
  rw [specialMap, specialMap, WittVector.map_coeff, WittVector.map_coeff, period_coeff,
    tiltMap_comp]
  exact congrArg (tiltMap p v) (tiltEquiv_symm_map u _)

/-- The residue of an element from a complete ring is the class of Fontaine's map. -/
theorem specialResidue_specialMap [IsAdicComplete (span {(p : A)}) A] (u : A →+* Z)
    (x : WittVector p (PreTilt A p)) :
    specialResidue p Z (specialMap p u x) =
      Ideal.Quotient.mk _ (u (WittVector.fontaineTheta A p x)) := by
  have h : tiltCoeff 0 ((tiltEquiv p A).symm (x.coeff 0)) = PreTilt.coeff 0 (x.coeff 0) :=
    (coeff_tiltEquiv 0 _).symm.trans (congrArg _ ((tiltEquiv p A).apply_symm_apply _))
  have e : specialResidue p Z (specialMap p u x) =
      ModP.map p u (tiltCoeff 0 ((tiltEquiv p A).symm (x.coeff 0))) :=
    (congrArg (tiltCoeff 0) (WittVector.map_coeff _ x 0)).trans (tiltCoeff_map u 0 _)
  rw [e, h, ← WittVector.mk_fontaineTheta, ModP.map_mk]

theorem specialResidue_natCast : specialResidue p Z (p : 𝕎 Z) = 0 := by
  rw [map_natCast, ← map_natCast (Ideal.Quotient.mk (span {(p : Z)}))]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)

theorem special_subsingleton [h : Subsingleton Z] : Subsingleton (𝕎 Z) :=
  ⟨fun _ _ => WittVector.ext fun _ => Subsingleton.elim _ _⟩

end Maps

section Kernel

variable {p : ℕ} [hp : Fact p.Prime] {A Z : Type} [CommRing A] [CommRing Z]
  [Fact ¬IsUnit (p : A)] [IsIntegralPerfectoid p A] [hZ : IsIntegralPerfectoid p Z]
  [hc : IsAdicComplete (span {(p : Z)}) Z] {g : WittVector p (PreTilt A p)}

local notation "𝕎" Z:max => WittVector p (SpecialTilt p Z)

section Nonunit

variable [Fact ¬IsUnit (p : Z)]

private def compare : WittVector p (PreTilt Z p) ≃+* 𝕎 Z :=
  RingEquiv.ofBijective (WittVector.map (tiltEquiv p Z).symm.toRingHom)
    ⟨WittVector.map_injective _ (tiltEquiv p Z).symm.injective,
      WittVector.map_surjective _ (tiltEquiv p Z).symm.surjective⟩

private theorem compare_eq (x : WittVector p (PreTilt Z p)) :
    compare x = specialMap p (RingHom.id Z) x := by
  refine WittVector.ext fun i => ?_
  refine (WittVector.map_coeff _ x i).trans ?_
  rw [specialMap, WittVector.map_coeff, tiltMap_id]
  rfl

private theorem compare_period (u : A →+* Z) (x : WittVector p (PreTilt A p)) :
    compare (periodMap p u x) = specialMap p u x := by
  rw [compare_eq, specialMap_period, RingHom.id_comp]

private theorem compare_residue (x : WittVector p (PreTilt Z p)) :
    specialResidue p Z (compare x) = Ideal.Quotient.mk _ (WittVector.fontaineTheta Z p x) := by
  rw [compare_eq, specialResidue_specialMap, RingHom.id_apply]

private theorem period_kernel (u : A →+* Z)
    (hg : RingHom.ker (WittVector.fontaineTheta A p) = span {g}) :
    RingHom.ker (WittVector.fontaineTheta Z p) = span {periodMap p u g} := by
  rw [AOmega.periodMap_eq_map]
  exact WittVector.ker_fontaineTheta_eq_span_map _ hg

private theorem theta_zero (u : A →+* Z)
    (hg : RingHom.ker (WittVector.fontaineTheta A p) = span {g}) :
    WittVector.fontaineTheta Z p (periodMap p u g) = 0 := by
  rw [← RingHom.mem_ker, period_kernel u hg]
  exact mem_span_singleton_self _

private theorem kernel_nonunit (u : A →+* Z)
    (hg : RingHom.ker (WittVector.fontaineTheta A p) = span {g}) :
    RingHom.ker (specialResidue p Z) = span {(p : 𝕎 Z), specialMap p u g} := by
  have hk := period_kernel u hg
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := (compare (p := p) (Z := Z)).surjective y
    rw [RingHom.mem_ker, compare_residue, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at hy
    obtain ⟨z, hz⟩ := hy
    obtain ⟨z, rfl⟩ := IsIntegralPerfectoid.surjective_fontaineTheta (p := p) z
    have hm : x - p * z ∈ RingHom.ker (WittVector.fontaineTheta Z p) := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, hz, sub_self]
    rw [hk, mem_span_singleton] at hm
    obtain ⟨w, hw⟩ := hm
    refine mem_span_pair.mpr ⟨compare z, compare w, ?_⟩
    rw [← compare_period, ← map_natCast (compare (p := p) (Z := Z)), ← map_mul, ← map_mul,
      ← map_add]
    exact congrArg compare (by linear_combination -hw)
  · rw [Ideal.span_le]
    rintro y (rfl | rfl)
    · exact specialResidue_natCast
    · refine RingHom.mem_ker.mpr ?_
      rw [← compare_period, compare_residue, theta_zero u hg, map_zero]

private theorem complete_nonunit (u : A →+* Z)
    (hg : RingHom.ker (WittVector.fontaineTheta A p) = span {g}) :
    IsAdicComplete (span {(p : 𝕎 Z), specialMap p u g}) (𝕎 Z) := by
  have hk := period_kernel u hg
  have := IsIntegralPerfectoid.isAdicComplete_span_coeff_zero hk
  have h : IsAdicComplete (span {(p : WittVector p (PreTilt Z p)), periodMap p u g})
      (WittVector p (PreTilt Z p)) :=
    WittVector.isAdicComplete_span_pair_of_dvd_coeff_zero (ϖ := (periodMap p u g).coeff 0)
      (by rw [WittVector.coeff_p_zero]; exact dvd_zero _) dvd_rfl
  have h' := (IsAdicComplete.congr_ringEquiv _ (compare (p := p) (Z := Z))).mpr h
  rwa [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast, compare_period] at h'

private theorem relation_nonunit (hr : (p : Z) ∈ Z⁰) (u : A →+* Z)
    (hg : RingHom.ker (WittVector.fontaineTheta A p) = span {g}) (x y : 𝕎 Z)
    (h : p * x + specialMap p u g * y = 0) :
    ∃ z, x = specialMap p u g * z ∧ y = -(p * z) := by
  have hk := period_kernel u hg
  obtain ⟨x, rfl⟩ := (compare (p := p) (Z := Z)).surjective x
  obtain ⟨y, rfl⟩ := (compare (p := p) (Z := Z)).surjective y
  rw [← compare_period, ← map_natCast (compare (p := p) (Z := Z)), ← map_mul, ← map_mul, ← map_add,
    map_eq_zero_iff _ (compare (p := p) (Z := Z)).injective] at h
  have hx := congrArg (WittVector.fontaineTheta Z p) h
  rw [map_add, map_mul, map_mul, map_natCast, theta_zero u hg, zero_mul, add_zero, map_zero] at hx
  have hm : x ∈ RingHom.ker (WittVector.fontaineTheta Z p) := RingHom.mem_ker.mpr
    ((isRegular_iff_mem_nonZeroDivisors.mpr hr).left (hx.trans (mul_zero _).symm))
  rw [hk, mem_span_singleton] at hm
  obtain ⟨z, rfl⟩ := hm
  refine ⟨compare z, by rw [← compare_period, ← map_mul], ?_⟩
  rw [← map_natCast (compare (p := p) (Z := Z)), ← map_mul, ← map_neg]
  refine congrArg compare ?_
  have hw := IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span hk
  apply (isRegular_iff_mem_nonZeroDivisors.mpr hw).left
  change periodMap p u g * y = periodMap p u g * -(p * z)
  linear_combination h

private theorem surjective_nonunit : Function.Surjective (specialResidue p Z) := by
  intro z
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨w, rfl⟩ := IsIntegralPerfectoid.surjective_fontaineTheta (p := p) z
  exact ⟨compare w, compare_residue w⟩

end Nonunit

omit hZ in
private theorem zero_or (p : ℕ) (Z : Type) [CommRing Z] [IsAdicComplete (span {(p : Z)}) Z] :
    Subsingleton Z ∨ ¬IsUnit (p : Z) :=
  (em (IsUnit (p : Z))).imp_left subsingleton_of_unit

/-- Paper: BMS Remark 3.11, p. 23. The kernel of the reduction of Fontaine's map modulo `p` is
generated by `p` and the image of a generator of the kernel of `θ` for the base. -/
theorem special_kernel (u : A →+* Z)
    (hg : RingHom.ker (WittVector.fontaineTheta A p) = span {g}) :
    RingHom.ker (specialResidue p Z) = span {(p : 𝕎 Z), specialMap p u g} := by
  rcases zero_or p Z with h | h
  · have := special_subsingleton (p := p) (Z := Z)
    exact Subsingleton.elim _ _
  · have : Fact ¬IsUnit (p : Z) := ⟨h⟩
    exact kernel_nonunit u hg

/-- Paper: BMS §9. The Witt vectors of the tilt are complete for the ideal generated by `p` and the
image of a generator of the kernel of `θ` for the base. -/
theorem special_complete (u : A →+* Z)
    (hg : RingHom.ker (WittVector.fontaineTheta A p) = span {g}) :
    IsAdicComplete (span {(p : 𝕎 Z), specialMap p u g}) (𝕎 Z) := by
  rcases zero_or p Z with h | h
  · have := special_subsingleton (p := p) (Z := Z)
    exact TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := 0) (Subsingleton.elim _ _)
  · have : Fact ¬IsUnit (p : Z) := ⟨h⟩
    exact complete_nonunit u hg

/-- Paper: BMS Lemma 3.10(i), pp. 22–23. The Koszul relations of the two generators are trivial
if `p` is regular in `Z`. -/
theorem special_relation (hr : (p : Z) ∈ Z⁰) (u : A →+* Z)
    (hg : RingHom.ker (WittVector.fontaineTheta A p) = span {g}) (x y : 𝕎 Z)
    (h : p * x + specialMap p u g * y = 0) :
    ∃ z, x = specialMap p u g * z ∧ y = -(p * z) := by
  rcases zero_or p Z with h' | h'
  · have := special_subsingleton (p := p) (Z := Z)
    exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have : Fact ¬IsUnit (p : Z) := ⟨h'⟩
    exact relation_nonunit hr u hg x y h

omit A g [CommRing A] [Fact ¬IsUnit (p : A)] [IsIntegralPerfectoid p A] in
/-- The reduction of the Witt vectors of the tilt is surjective. -/
theorem special_surjective : Function.Surjective (specialResidue p Z) := by
  rcases zero_or p Z with h | h
  · have : Subsingleton (ModP Z p) := Ideal.Quotient.mk_surjective.subsingleton
    exact fun z => ⟨0, Subsingleton.elim _ _⟩
  · have : Fact ¬IsUnit (p : Z) := ⟨h⟩
    exact surjective_nonunit

end Kernel

end Masullo.Foundations.PrismaticSite.LocalizedWeights
