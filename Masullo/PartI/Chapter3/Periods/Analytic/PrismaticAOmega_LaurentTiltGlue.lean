module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentUntilt_Chart
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.LaurentCover.Uniform
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.CompletedHomeomorph
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral

/-!
# Integral gluing for the Laurent square on the tilt

Paper: Complete I.3.5.3.1, pp. 102–103.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt

open TauCeti Huber ValuationSpectrum UniformSpace
open scoped Classical

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [IsUniform A] [CompleteSpace A] [T2Space A]
  (P : PairOfDefinition A) (Q : Pair A)

section Integral

-- Only the auxiliary pair needs its whole ring of definition in the plus ring.
-- Changing this pair preserves the uniformity, hence also the closure defining plus.
private theorem vle_of_local_mem (T : Finset A) (s : A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (d : P.HasDenominatorPower T s S)
    (hd : ∀ D : PairOfDefinition A, D.HasDenominatorPower T s S)
    (z : A) (v : Spv A) (hv : v ∈ rationalSubset Q.plus T s) :
    letI := P.locUniformSpace T s S d
    letI := P.isUniformAddGroup_locUniformSpace T s S d
    letI := P.isTopologicalRing_locUniformSpace T s S d
    P.toCompletionLoc T s S d z ∈ P.completedPlusSubring Q.plus T s S d →
      v.toValuativeRel.vle z 1 := by
  obtain ⟨D, hD⟩ := exists_pairOfDefinition_ringOfDefinition_le Q.isRingOfIntegralElements.isOpen
  intro hz
  rw [P.mem_completedPlusSubring_iff, P.toCompletionLoc_apply,
    P.locUniformSpace_congr_pairOfDefinition D T s S d (hd D)] at hz
  let _ := D.locUniformSpace T s S (hd D)
  have _ := D.isUniformAddGroup_locUniformSpace T s S (hd D)
  have _ := D.isTopologicalRing_locUniformSpace T s S (hd D)
  have hzD : D.toCompletionLoc T s S (hd D) z ∈ D.completedPlusSubring Q.plus T s S (hd D) := by
    rw [D.mem_completedPlusSubring_iff, D.toCompletionLoc_apply]
    exact hz
  let x : (Subtype.val ⁻¹' rationalSubset Q.plus T s : Set (spa Q.plus)) :=
    ⟨⟨v, rationalSubset_subset_spa Q.plus T s hv⟩, hv⟩
  let y := (spaCompletedLocalizationHomeomorph D Q.plus hD T s S (hd D)).symm x
  have hy : comap (D.toCompletionLoc T s S (hd D)) y.val = v :=
    (spaComapLoc_val D Q.plus T s S (hd D) y).symm.trans (congrArg Subtype.val
      (spaComapLoc_spaCompletedLocalizationHomeomorph_symm D Q.plus hD T s S (hd D) x))
  rw [← hy, comap_vle, map_one]
  exact ((mem_spa_iff _ _).mp y.property).2 _ hzD

end Integral

variable (x : A) (L R H : Type*) [CommRing L] [Algebra A L] [IsLocalization.Away (1 : A) L]
  [CommRing R] [Algebra A R] [IsLocalization.Away x R]
  [CommRing H] [Algebra A H] [IsLocalization.Away x H]

local notation "Tl" => (Singleton.singleton x : Finset A)
local notation "Tr" => ({1} : Finset A)
local notation "T" => ({1, x * x} : Finset A)

section Comparison

local notation "Ul" => (insert x {1} : Finset A)
local notation "U" => ({x * x, x, 1} : Finset A)

-- Adding the denominator to the numerators gives an isomorphism. The
-- reverse map uses the universal property since the extra fraction is 1.
private theorem denominator_bijective (X Y : Finset A) (s t : A)
    (C D : Type*) [CommRing C] [Algebra A C] [IsLocalization.Away s C]
    [CommRing D] [Algebra A D] [IsLocalization.Away t D]
    (d : P.HasDenominatorPower X s C) (u : P.HasDenominatorPower Y t D)
    (ht : t = s * 1) (hX : ∀ x ∈ X, x * 1 ∈ Y) (hY : ∀ y ∈ Y, y ∈ X ∨ y = s) :
    letI := P.locUniformSpace X s C d
    letI := P.isUniformAddGroup_locUniformSpace X s C d
    letI := P.isTopologicalRing_locUniformSpace X s C d
    letI := P.locUniformSpace Y t D u
    letI := P.isUniformAddGroup_locUniformSpace Y t D u
    letI := P.isTopologicalRing_locUniformSpace Y t D u
    Function.Bijective (P.restrictionRingHom X s C d Y t D u 1 ht hX) := by
  have hst : s = t := (ht.trans (mul_one s)).symm
  subst hst
  let _ := P.locUniformSpace X s C d
  have _ := P.isUniformAddGroup_locUniformSpace X s C d
  have _ := P.isTopologicalRing_locUniformSpace X s C d
  have _ := P.isHuberRing_completion_locTopology X s C d
  let _ := P.locUniformSpace Y s D u
  have _ := P.isUniformAddGroup_locUniformSpace Y s D u
  have _ := P.isTopologicalRing_locUniformSpace Y s D u
  have hu := P.isUnit_toCompletionLoc_of_dvd X s C d (dvd_refl s)
  have hp : ∀ y ∈ Y, IsPowerBounded (P.toCompletionLoc X s C d y * ↑hu.unit⁻¹) := by
    intro y hy
    rcases hY y hy with hx | hs
    · exact P.isPowerBounded_toCompletionLoc_mul_unit_inv X s C d (mul_one _).symm hu
        (by rwa [mul_one])
    · rw [hs, show P.toCompletionLoc X s C d s * ↑hu.unit⁻¹ = 1 from hu.unit.mul_inv]
      exact isPowerBounded_one
  obtain ⟨g, ⟨hg, he⟩, -⟩ := P.existsUnique_continuous_ringHom_completion_locTopology Y s D u
    (P.continuous_toCompletionLoc X s C d).continuousAt hu hp
  let i := P.restrictionRingHom X s C d Y s D u 1 ht hX
  have ci := P.continuous_restrictionRingHom X s C d Y s D u 1 ht hX
  have hi := P.eq_id_of_comp_toCompletionLoc_eq_self X s C d (g.comp i) (hg.comp ci) (by
    rw [RingHom.comp_assoc, P.restrictionRingHom_comp_toCompletionLoc, he])
  have hj := P.eq_id_of_comp_toCompletionLoc_eq_self Y s D u (i.comp g) (ci.comp hg) (by
    rw [RingHom.comp_assoc, he, P.restrictionRingHom_comp_toCompletionLoc])
  exact Function.bijective_iff_has_inverse.mpr
    ⟨g, fun x => DFunLike.congr_fun hi x, fun y => DFunLike.congr_fun hj y⟩

-- Pass to the larger presentations on the left and the intersection.
-- Agreement only has to travel forwards on the intersection.
private theorem ambient_glue (D E : Type*) [CommRing D] [Algebra A D]
    [IsLocalization.Away (1 : A) D] [CommRing E] [Algebra A E] [IsLocalization.Away (1 * x) E]
    (d : P.HasDenominatorPower Tl 1 L) (e : P.HasDenominatorPower Tr x R)
    (w : P.HasDenominatorPower T x H) :
    letI := P.locUniformSpace Tl 1 L d
    letI := P.isUniformAddGroup_locUniformSpace Tl 1 L d
    letI := P.isTopologicalRing_locUniformSpace Tl 1 L d
    letI := P.locUniformSpace Tr x R e
    letI := P.isUniformAddGroup_locUniformSpace Tr x R e
    letI := P.isTopologicalRing_locUniformSpace Tr x R e
    letI := P.locUniformSpace T x H w
    letI := P.isUniformAddGroup_locUniformSpace T x H w
    letI := P.isTopologicalRing_locUniformSpace T x H w
    ∀ (a : Completion L) (b : Completion R),
      P.restrictionRingHom Tl 1 L d T x H w x (one_mul x).symm (by simp) a =
        P.restrictionRingHom Tr x R e T x H w 1 (mul_one x).symm (by simp) b →
      ∃ z : A, P.toCompletionLoc Tl 1 L d z = a ∧ P.toCompletionLoc Tr x R e z = b := by
  let _ := P.locUniformSpace Tl 1 L d
  have _ := P.isUniformAddGroup_locUniformSpace Tl 1 L d
  have _ := P.isTopologicalRing_locUniformSpace Tl 1 L d
  let _ := P.locUniformSpace Tr x R e
  have _ := P.isUniformAddGroup_locUniformSpace Tr x R e
  have _ := P.isTopologicalRing_locUniformSpace Tr x R e
  let _ := P.locUniformSpace T x H w
  have _ := P.isUniformAddGroup_locUniformSpace T x H w
  have _ := P.isTopologicalRing_locUniformSpace T x H w
  let u := P.hasDenominatorPower_denom_one Ul D
  let v := P.hasDenominatorPower_mul Ul Tr U 1 x D R E (by simp) (by simp) u e
  let _ := P.locUniformSpace Ul 1 D u
  have _ := P.isUniformAddGroup_locUniformSpace Ul 1 D u
  have _ := P.isTopologicalRing_locUniformSpace Ul 1 D u
  let _ := P.locUniformSpace U (1 * x) E v
  have _ := P.isUniformAddGroup_locUniformSpace U (1 * x) E v
  have _ := P.isTopologicalRing_locUniformSpace U (1 * x) E v
  intro a b hab
  let i := P.restrictionRingHom Tl 1 L d Ul 1 D u 1 (mul_one _).symm (by simp)
  let j := P.restrictionRingHom T x H w U (1 * x) E v 1 (mul_comm 1 x) (by simp)
  let ei := RingEquiv.ofBijective i (denominator_bijective P Tl Ul 1 1 L D d u
    (mul_one _).symm (by simp) (by simp))
  let ej := RingEquiv.ofBijective j (denominator_bijective P T U x (1 * x) H E w v
    (mul_comm 1 x) (by simp) (by simp))
  let l := P.restrictionRingHom Tl 1 L d T x H w x (one_mul x).symm (by simp)
  let r := P.restrictionRingHom Tr x R e T x H w 1 (mul_one x).symm (by simp)
  let m := P.restrictionRingHom Ul 1 D u U (1 * x) E v x rfl (by simp)
  let n := P.restrictionRingHom Tr x R e U (1 * x) E v 1 (mul_comm 1 x) (by simp)
  have hl : m.comp i = j.comp l := by
    apply P.completion_locTopology_ringHom_ext_of_continuous Tl 1 L d
    · exact (P.continuous_restrictionRingHom ..).comp
        (P.continuous_restrictionRingHom ..)
    · exact (P.continuous_restrictionRingHom ..).comp
        (P.continuous_restrictionRingHom ..)
    · simp only [m, i, j, l, RingHom.comp_assoc, P.restrictionRingHom_comp_toCompletionLoc]
  have hr : j.comp r = n := by
    apply P.eq_restrictionRingHom
    · exact (P.continuous_restrictionRingHom ..).comp
        (P.continuous_restrictionRingHom ..)
    · simp only [j, r, RingHom.comp_assoc, P.restrictionRingHom_comp_toCompletionLoc]
  have he : m (i a) = n b := (DFunLike.congr_fun hl a).trans
    ((congrArg ej hab).trans (DFunLike.congr_fun hr b))
  obtain ⟨z, hz⟩ := (laurentCover_exact_of_isUniform P x D R e E (i a, b)).mp
    (sub_eq_zero.mpr he)
  refine ⟨z, ei.injective ?_, congrArg Prod.snd hz⟩
  change i (P.toCompletionLoc Tl 1 L d z) = i a
  rw [← RingHom.comp_apply, P.restrictionRingHom_comp_toCompletionLoc]
  exact congrArg Prod.fst hz

end Comparison

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Compatible sections of the two
completed plus rings glue in the original plus ring. The four maps are the
restrictions of the completion and refinement maps of the Laurent square.
This applies to the tilt and allows any of the charts to be empty. -/
theorem tiltGlue
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Q.plus)
    (d : P.HasDenominatorPower Tl 1 L) (e : P.HasDenominatorPower Tr x R)
    (w : P.HasDenominatorPower T x H) :
    letI := P.locUniformSpace Tl 1 L d
    letI := P.isUniformAddGroup_locUniformSpace Tl 1 L d
    letI := P.isTopologicalRing_locUniformSpace Tl 1 L d
    letI := P.isTateRing_completion_locTopology_of_isTateRing Tl 1 L d
    letI := P.locUniformSpace Tr x R e
    letI := P.isUniformAddGroup_locUniformSpace Tr x R e
    letI := P.isTopologicalRing_locUniformSpace Tr x R e
    letI := P.isTateRing_completion_locTopology_of_isTateRing Tr x R e
    letI := P.locUniformSpace T x H w
    letI := P.isUniformAddGroup_locUniformSpace T x H w
    letI := P.isTopologicalRing_locUniformSpace T x H w
    letI := P.isTateRing_completion_locTopology_of_isTateRing T x H w
    let V := P.completedPlusSubring Q.plus Tl 1 L d
    let W := P.completedPlusSubring Q.plus Tr x R e
    let O := P.completedPlusSubring Q.plus T x H w
    let f := (P.toCompletionLoc Tl 1 L d).restrict Q.plus V
      (fun _ hx => P.toCompletionLoc_mem_completedPlusSubring Q.plus Tl 1 L d hx)
    let g := (P.toCompletionLoc Tr x R e).restrict Q.plus W
      (fun _ hx => P.toCompletionLoc_mem_completedPlusSubring Q.plus Tr x R e hx)
    let l := (P.restrictionRingHom Tl 1 L d T x H w x (one_mul x).symm (by simp)).restrict V O
      (refineMap P Q Tl 1 L T x H hI d w x (one_mul x).symm (by simp)).map_mem_plus
    let r := (P.restrictionRingHom Tr x R e T x H w 1 (mul_one x).symm (by simp)).restrict W O
      (refineMap P Q Tr x R T x H hI e w 1 (mul_one x).symm (by simp)).map_mem_plus
    ∀ (a : V) (b : W), l a = r b → ∃ z : Q.plus, f z = a ∧ g z = b := by
  let _ := P.locUniformSpace Tl 1 L d
  have _ := P.isUniformAddGroup_locUniformSpace Tl 1 L d
  have _ := P.isTopologicalRing_locUniformSpace Tl 1 L d
  let _ := P.locUniformSpace Tr x R e
  have _ := P.isUniformAddGroup_locUniformSpace Tr x R e
  have _ := P.isTopologicalRing_locUniformSpace Tr x R e
  let _ := P.locUniformSpace T x H w
  have _ := P.isUniformAddGroup_locUniformSpace T x H w
  have _ := P.isTopologicalRing_locUniformSpace T x H w
  intro V W O f g l r a b hab
  obtain ⟨z, ha, hb⟩ := ambient_glue P x L R H (_root_.Localization.Away (1 : A))
    (_root_.Localization.Away (1 * x)) d e w a.val b.val (congrArg Subtype.val hab)
  have hz : z ∈ Q.plus := by
    refine Q.isRingOfIntegralElements.mem_of_forall_vle_one fun v hv => ?_
    rcases v.toValuativeRel.vle_total x 1 with hh | hh
    · have hL : v ∈ rationalSubset Q.plus Tl 1 :=
        (mem_rationalSubset_iff _ _ _ _).mpr
          ⟨hv, by simpa only [Finset.mem_singleton, forall_eq] using hh,
            v.toValuativeRel.not_vle_one_zero⟩
      apply vle_of_local_mem P Q Tl 1 L d (fun D => D.hasDenominatorPower_denom_one Tl L) z v hL
      rw [ha]
      exact a.property
    · have hR := (mem_rationalSubset_singleton_one_iff hv x).mpr hh
      apply vle_of_local_mem P Q Tr x R e
        (fun D => D.hasDenominatorPower_of_isOpen_span Tr x R (by simp)) z v hR
      rw [hb]
      exact b.property
  exact ⟨⟨z, hz⟩, Subtype.ext ha, Subtype.ext hb⟩

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt
