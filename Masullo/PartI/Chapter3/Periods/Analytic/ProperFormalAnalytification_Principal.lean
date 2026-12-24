module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Comparison
import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Principal_Imports

/-!
# Principal formal opens

The unit-ball comparison commutes with restriction of integral functions.
For a localization this map identifies the source with the rational
subdomain where the inverse of the localized function is integral.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti Huber ValuationSpectrum CategoryTheory Topology Filter
open scoped NormedField Valued

namespace Test

variable {B C : Test}

/-- The rational domain on which 1 ≤ |a|. -/
def principal (C : Test) (a : C.R) : Set C.space.obj :=
  C.valuations ⁻¹' (spaBasicOpen C.pair.plus {1} a : Set _)

private theorem inverse_iff (a : B.R) :
    (∀ v ∈ spa B.pair.plus, 1 ≤ v.valuation a) ↔
      ∃ b ∈ B.pair.plus, a * b = 1 := by
  constructor
  · intro h
    have ha : IsUnit a := by
      apply (isUnit_iff_forall_mem_spa_notMem_supp _ B.pair.isRingOfIntegralElements a).mpr
      intro v hv hm
      rw [supp_eq_valuation_supp] at hm
      have he := h v hv
      change v.valuation a = 0 at hm
      rw [hm] at he
      exact not_le_of_gt zero_lt_one he
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp ha
    refine ⟨b, B.pair.isRingOfIntegralElements.mem_of_forall_vle_one ?_, hb⟩
    intro v hv
    rw [← valuation_le_iff, ← hb, map_mul]
    exact le_mul_of_one_le_left' (h v hv)
  · rintro ⟨b, hb, e⟩ v hv
    have h := ((mem_spa_iff _ _).mp hv).2 _ hb
    rw [← valuation_le_iff, map_one] at h
    have e' : v.valuation a * v.valuation b = 1 := by rw [← map_mul, e, map_one]
    exact e'.symm.le.trans (mul_le_of_le_one_right' h)

theorem subset_principal (a : C.R) (f : B.space ⟶ C.space) :
    Set.range f.hom.base ⊆ C.principal a ↔
      ∃ b ∈ B.pair.plus, (pull f).toRingHom a * b = 1 := by
  rw [← inverse_iff, Set.range_subset_iff]
  have aux (x : B.space.obj) : f.hom.base x ∈ C.principal a ↔
      1 ≤ (B.valuations x).val.valuation ((pull f).toRingHom a) := by
    rw [principal, Set.mem_preimage, SetLike.mem_coe, mem_spaBasicOpen,
      mem_rationalSubset_iff, and_iff_right (C.valuations _).property,
      Test.valuations_apply, Pair.Hom.spaComap_val]
    simp only [Finset.mem_singleton, forall_eq, comap_vle, ← valuation_le_iff,
      map_one, map_zero]
    exact and_iff_left_of_imp fun h => not_le_of_gt (lt_of_lt_of_le zero_lt_one h)
  simp only [aux]
  refine ⟨fun h v hv => ?_, fun h x => h _ (B.valuations x).property⟩
  obtain ⟨x, hx⟩ := B.valuations.surjective ⟨v, hv⟩
  have hh := h x
  rw [hx] at hh
  exact hh

end Test

namespace Model

variable {K R S A D : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing R] [Algebra 𝒪[K] R] [CommRing S] [Algebra 𝒪[K] S]
  [CommRing A] [Algebra K A] [Algebra R A] [CommRing D] [Algebra K D] [Algebra S D]
  {P : Presentation K A} {Q : Presentation K D} {r : R} {s : S}
  (M : Model P r) (N : Model Q s)

section Restrict

variable (u : R →+* S) (v : A →ₐ[K] D)

include M N in
private theorem restriction_exists
    (h : ∀ x, v (algebraMap R A x) = algebraMap S D (u x)) :
    ∃ f : (Q.chart 0).space ⟶ (P.chart 0).space,
      P.eval 0 f = (Q.point 0).comp v.toRingHom := by
  have ho : OverField (K := K) (Q.chart 0) ((Q.point 0).comp v.toRingHom) := by
    obtain ⟨c, hc⟩ := Q.point_over 0
    exact ⟨c, fun k => by rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, v.commutes, hc]⟩
  apply (P.represents 0 _ ho _).exists
  apply (M.bounded_iff ho).mpr
  intro x
  change Q.point 0 (v (algebraMap R A x)) ∈ _
  rw [h]
  exact (N.bounded_iff (Q.point_over 0)).mp (Q.point_bounded 0) _

/-- A map on the unit balls induced by a morphism of integral models. -/
def restriction (h : ∀ x, v (algebraMap R A x) = algebraMap S D (u x)) :
    (Q.chart 0).space ⟶ (P.chart 0).space := (M.restriction_exists N u v h).choose

theorem eval_restriction (h : ∀ x, v (algebraMap R A x) = algebraMap S D (u x))
    {B : Test} (f : B.space ⟶ (Q.chart 0).space) :
    P.eval 0 (f ≫ M.restriction N u v h) = (Q.eval 0 f).comp v.toRingHom := by
  rw [P.eval_comp, restriction, (M.restriction_exists N u v h).choose_spec]
  exact (RingHom.comp_assoc _ _ _).symm

theorem restriction_incl (h : ∀ x, v (algebraMap R A x) = algebraMap S D (u x)) :
    M.restriction N u v h ≫ P.incl 0 = Q.incl 0 ≫ P.map Q v := by
  apply P.functions_injective
  rw [P.functions_incl, P.functions_map, Q.functions_chart]
  exact (M.restriction_exists N u v h).choose_spec

end Restrict

section Principal

variable [Algebra R S] (a : R) [IsLocalization.Away a S]
  [IsLocalization.Away r A] [IsLocalization.Away s D]
  (v : A →ₐ[K] D)

include a in
private theorem cancel_generic
    (h : ∀ x, v (algebraMap R A x) = algebraMap S D (algebraMap R S x))
    {E : Type} [CommRing E] {u w : D →+* E}
    (he : u.comp v.toRingHom = w.comp v.toRingHom) (s : S) [IsLocalization.Away s D] : u = w := by
  apply IsLocalization.ringHom_ext (.powers s)
  apply IsLocalization.ringHom_ext (.powers a)
  refine RingHom.ext fun x => ?_
  simp only [RingHom.comp_apply, ← h]
  exact DFunLike.congr_fun he (algebraMap R A x)

include M N a in
private theorem principal_lift
    (h : ∀ x, v (algebraMap R A x) = algebraMap S D (algebraMap R S x))
    (hs : s = algebraMap R S r) {B : Test}
    (j : B.space ⟶ (P.chart 0).space)
    (b : B.R) (hb : b ∈ B.pair.plus) (e : P.eval 0 j (algebraMap R A a) * b = 1) :
    ∃ k : B.space ⟶ (Q.chart 0).space, k ≫ M.restriction N (algebraMap R S) v h = j := by
  let φ := P.eval 0 j
  have hi := (M.bounded_iff (P.eval_over 0 j)).mp (P.eval_bounded 0 j)
  let u := (φ.comp (algebraMap R A)).codRestrict B.pair.plus hi
  have hu : IsUnit (u a) :=
    isUnit_iff_exists_inv.mpr ⟨⟨b, hb⟩, Subtype.ext e⟩
  let w := B.pair.plus.subtype.comp (IsLocalization.Away.lift (S := S) a hu)
  have hw (x : R) : w (algebraMap R S x) = φ (algebraMap R A x) :=
    congrArg Subtype.val (IsLocalization.Away.lift_eq a hu x)
  have hws : IsUnit (w s) := by
    rw [hs, hw]
    exact (IsLocalization.Away.algebraMap_isUnit r).map φ
  let ψ : D →+* B.R := IsLocalization.Away.lift s hws
  have hψ (x : S) : ψ (algebraMap S D x) = w x := IsLocalization.Away.lift_eq _ hws _
  have he : ψ.comp v.toRingHom = φ := by
    apply IsLocalization.ringHom_ext (.powers r)
    refine RingHom.ext fun x => ?_
    change ψ (v (algebraMap R A x)) = _
    rw [h, hψ, hw]
    rfl
  have ho : OverField (K := K) B ψ := by
    obtain ⟨c, hc⟩ := P.eval_over 0 j
    refine ⟨c, fun x => ?_⟩
    rw [← v.commutes]
    exact (DFunLike.congr_fun he _).trans (hc _)
  have ht : Q.Bounded 0 B ψ := (N.bounded_iff ho).mpr fun x => by
    rw [hψ]
    exact (IsLocalization.Away.lift (S := S) a hu x).property
  obtain ⟨k, hk, _⟩ := Q.represents 0 ψ ho ht
  refine ⟨k, P.eval_injective 0 ?_⟩
  rw [eval_restriction, hk, he]

include a in
/-- Restriction to the completed principal open is the rational immersion
1 ≤ |a| on the unit ball, including the restricted structure sheaf. -/
theorem rational_principal
    (h : ∀ x, v (algebraMap R A x) = algebraMap S D (algebraMap R S x))
    (hs : s = algebraMap R S r) :
    PreAdicSpace.IsOpenImmersion (M.restriction N (algebraMap R S) v h).hom ∧
      Set.range (M.restriction N (algebraMap R S) v h).hom.base =
        (P.chart 0).principal (P.point 0 (algebraMap R A a)) := by
  let t := M.restriction N (algebraMap R S) v h
  let z := P.point 0 (algebraMap R A a)
  obtain ⟨L, j, hj, hj'⟩ := (P.chart 0).rational {1} z (by
    simp only [Finset.coe_singleton, Ideal.span_singleton_one, Submodule.top_coe, isOpen_univ])
  have hj'' : Set.range j.hom.base = (P.chart 0).principal z := hj'
  have ht : Set.range t.hom.base ⊆ Set.range j.hom.base := by
    rw [hj'', Test.subset_principal]
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp
      (IsLocalization.Away.algebraMap_isUnit (S := S) a)
    refine ⟨Q.point 0 (algebraMap S D b),
      (N.bounded_iff (Q.point_over 0)).mp (Q.point_bounded 0) b, ?_⟩
    change P.eval 0 t (algebraMap R A a) * _ = _
    have he : P.eval 0 t = (Q.point 0).comp v.toRingHom :=
      (M.restriction_exists N _ _ h).choose_spec
    rw [he, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, h,
      ← map_mul, ← map_mul, hb, map_one, map_one]
  obtain ⟨u, hu⟩ := (AdicSpace.exists_comp_eq_iff_of_isOpenImmersion j t).mpr ht
  obtain ⟨b, hb, he⟩ := (Test.subset_principal z j).mp hj''.le
  obtain ⟨k, hk⟩ := M.principal_lift N a v h hs j b hb he
  have hu' : u ≫ k = 𝟙 _ := by
    apply Q.eval_injective 0
    apply cancel_generic a v h _ s
    rw [← M.eval_restriction N (algebraMap R S) v h, Category.assoc, hk, hu,
      ← M.eval_restriction N (algebraMap R S) v h, Category.id_comp]
  have hk' : k ≫ u = 𝟙 _ := by
    rw [← cancel_mono j, Category.assoc, hu, Category.id_comp]
    exact hk
  have : IsIso u := ⟨k, hu', hk'⟩
  change PreAdicSpace.IsOpenImmersion t.hom ∧ Set.range t.hom.base = _
  refine ⟨by rw [← hu]; infer_instance, Set.Subset.antisymm (ht.trans hj''.le) ?_⟩
  change (P.chart 0).principal z ⊆ _
  rw [← hj'', ← hk]
  rintro _ ⟨x, rfl⟩
  exact ⟨k.hom.base x, rfl⟩

end Principal

section Naturality

open Formal AdicSpace

local notation "Hat" x:max D:max => AdicCompletion (Ideal.span {x}) D
local notation "par" x:max D:max => algebraMap D (Hat x D) x

variable [IsLocalization.Away r A] [IsLocalization.Away s D]
  {G : Type} [CommRing G] [Algebra (Hat r R) G] [IsLocalization.Away (par r R) G]
  [UniformSpace G] [IsUniformAddGroup G] [IsTopologicalRing G] [IsTateRing G]
  {H : Type} [CommRing H] [Algebra (Hat s S) H] [IsLocalization.Away (par s S) H]
  [UniformSpace H] [IsUniformAddGroup H] [IsTopologicalRing H] [IsTateRing H]

/-- The map on completed model spectra agrees with restriction on the
bounded charts whenever it agrees on the integral coefficients. -/
theorem boundOne_natural (hr : Basis r G) (hs : Basis s H) (u : R →+* S) (v : A →ₐ[K] D)
    (h : ∀ x, v (algebraMap R A x) = algebraMap S D (u x))
    (w : Pair.Hom (pair r hr) (pair s hs))
    (hw : ∀ x, w.toRingHom (coeff r x) = coeff s (u x)) :
    (N.boundOneIso hs).hom ≫ comapOfPair (M.sheaf hr) (N.sheaf hs) w =
      M.restriction N u v h ≫ (M.boundOneIso hr).hom := by
  let g := M.restriction N u v h
  have e : (N.comparison hs).comp w = (Test.pull g).comp (M.comparison hr) := by
    apply Formal.ext r hr
    intro x
    rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp, RingHom.comp_apply, hw,
      N.comparison_apply, RingHom.comp_apply, M.comparison_apply]
    have he : P.eval 0 g = (Q.point 0).comp v.toRingHom :=
      (M.restriction_exists N u v h).choose_spec
    change _ = P.eval 0 g (algebraMap R A x)
    rw [he, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, h]
  rw [N.boundOneIso_hom, M.boundOneIso_hom]
  refine (comapOfPair_comp (M.sheaf hr) (N.sheaf hs) (Q.chart 0).sheaf w
    (N.comparison hs)).symm.trans ?_
  rw [e,
    comapOfPair_comp (M.sheaf hr) (P.chart 0).sheaf (Q.chart 0).sheaf]
  exact congrArg (fun f => f ≫ comapOfPair (M.sheaf hr) (P.chart 0).sheaf (M.comparison hr))
    (comapOfPair_ofPairHomEquiv (P.chart 0).sheaf (Q.chart 0).sheaf g)

end Naturality

end Model

end Masullo.Foundations.PrismaticSite.Analytification
