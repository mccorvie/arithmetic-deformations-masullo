module

public import Masullo.PartIV.Chapter1.LocalCompletionQuotients
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic
import Masullo.PartIV.Chapter1.IntermediateQuotientGeometry_AtlasTools_Imports

/-! Proofs for the annular atlas of Complete §IV.1.8.2, p. 398. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient.AtlasTools

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open TauCeti TauCeti.ValuationSpectrum Filter Topology

section UniformTests

variable {B₀ : Type*} [CommRing B₀]

/-- Pull a point of a uniform analytic test back along a map of its rings. -/
@[expose] def testComap {U W : UniformTateTest B₀} (f : U ⟶ W)
    (x : spa W.plus) : spa U.plus := by
  refine ⟨comap f.toRingHom x.val, (mem_spa_iff _ _).mpr ⟨?_, ?_⟩⟩
  · exact ((mem_spa_iff _ _).mp x.property).1.comap f.continuous_toRingHom
  · intro b hb
    rw [comap_vle, map_one]
    exact ((mem_spa_iff _ _).mp x.property).2 _ (f.map_mem_plus b hb)

/-- Pullback on the full adic spectra is continuous. -/
theorem continuous_testComap {U W : UniformTateTest B₀} (f : U ⟶ W) :
    Continuous (testComap f) :=
  ((continuous_comap f.toRingHom).comp continuous_subtypeVal).subtype_mk _

/-- Pullback along the identity fixes the adic point. -/
theorem testComap_id (U : UniformTateTest B₀) (x : spa U.plus) :
    testComap (𝟙 U) x = x := by
  apply Subtype.ext
  exact congrFun comap_id x.val

/-- Pullback on adic points reverses composition. -/
theorem testComap_comp {U W Z : UniformTateTest B₀} (f : U ⟶ W) (h : W ⟶ Z)
    (x : spa Z.plus) : testComap (f ≫ h) x = testComap f (testComap h x) :=
  Subtype.ext (comap_comap f.toRingHom h.toRingHom x.val).symm

end UniformTests

section UniformRationalRefinement

open Huber
open UniformSpace (Completion)

section DenseSpa

variable {A C : Type*} [CommRing A] [CommRing C] [TopologicalSpace A] [TopologicalSpace C]
  [IsTopologicalRing C]

private theorem dense_approx (φ : A →+* C) (hφ : DenseRange φ) (P : Subring C)
    (hP : IsOpen (P : Set C)) (q : Cˣ) (n : ℕ) (a : C) :
    ∃ b : A, ∃ c ∈ P, a - φ b = (q : C) ^ n * c := by
  let S := {x : C | (↑(q⁻¹ ^ n) : C) * (a-x) ∈ P}
  have hS : IsOpen S := hP.preimage (continuous_const.mul (continuous_const.sub continuous_id))
  have ha : a ∈ S := by change (↑(q⁻¹ ^ n) : C) * (a-a) ∈ P; rw [sub_self,mul_zero]; exact P.zero_mem
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := (show Dense (Set.range φ) from hφ).exists_mem_open hS ⟨a,ha⟩
  refine ⟨b,_,hb, ?_⟩
  rw [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow,
    Units.val_one, one_mul]

private theorem dense_basic_neighbourhood (φ : A →+* C) (hφ : DenseRange φ) (P : Subring C)
    (hP : IsOpen (P : Set C)) (u : Aˣ) (hu : IsTopologicallyNilpotent (φ u))
    (a b : C) (x : spa P) (hx : x.val ∈ basicOpen a b) :
    ∃ (a' b' : A) (n : ℕ),
      x.val ∈ basicOpen (φ a') (φ b') ∧ x.val ∈ basicOpen (φ ((u : A)^n)) (φ b') ∧
      ∀ y : spa P, y.val ∈ basicOpen (φ a') (φ b') → y.val ∈ basicOpen (φ ((u : A)^n)) (φ b') →
        y.val ∈ basicOpen a b := by
  obtain ⟨hx₁,hx₂⟩ := (mem_basicOpen_iff_valuation a b x.val).mp hx
  have hv := (isContinuous_def x.val).mp ((mem_spa_iff _ _).mp x.property).1
  have hpos : 0 < x.val.valuation b := pos_iff_ne_zero.mpr hx₂
  obtain ⟨n,hn⟩ := Valuation.exists_pow_lt_of_isTopologicallyNilpotent
    ((Valuation.isContinuous_def.mp hv b).mem_nhds (by rwa [Set.mem_ofPred_eq, map_zero])) hu
  let q := u.map φ.toMonoidHom
  obtain ⟨a',c,hc,hac⟩ := dense_approx φ hφ P hP q (n+1) a
  obtain ⟨b',d,hd,hbd⟩ := dense_approx φ hφ P hP q (n+1) b
  have herror (y : spa P) (z z' : C) (p : C) (hp : p ∈ P)
      (he : z-z' = (q : C)^(n+1)*p) : y.val.valuation (z-z') < y.val.valuation (φ u)^n := by
    have huv := ((isContinuous_def y.val).mp ((mem_spa_iff _ _).mp y.property).1).lt_one_of_isTopologicallyNilpotent hu
    have hq₀ : 0 < y.val.valuation (φ u) := pos_iff_ne_zero.mpr ((u.isUnit.map φ).map y.val.valuation).ne_zero
    rw [he, map_mul, map_pow, show (q : C) = φ u from rfl]
    exact (mul_le_of_le_one_right zero_le (valuation_le_one_of_mem_spa y.property hp)).trans_lt
      ((pow_lt_pow_iff_right_of_lt_one₀ hq₀ huv).mpr (Nat.lt_succ_self n))
  have haerr := (herror x a (φ a') c hc hac).trans hn
  have hberr := (herror x b (φ b') d hd hbd).trans hn
  have hbval : x.val.valuation (φ b') = x.val.valuation b := by
    have h := x.val.valuation.map_sub_eq_of_lt_right (x := b-φ b') (y := b) hberr
    rwa [sub_sub_cancel_left, x.val.valuation.map_neg] at h
  have haval : x.val.valuation (φ a') ≤ x.val.valuation b := by
    calc
      _ = x.val.valuation (a - (a - φ a')) := by rw [sub_sub_self]
      _ ≤ max (x.val.valuation a) (x.val.valuation (a - φ a')) := x.val.valuation.map_sub _ _
      _ ≤ _ := max_le hx₁ haerr.le
  refine ⟨a',b',n, (mem_basicOpen_iff_valuation _ _ _).mpr ⟨haval.trans_eq hbval.symm, hbval.trans_ne hx₂⟩,
    (mem_basicOpen_iff_valuation _ _ _).mpr ⟨?_, hbval.trans_ne hx₂⟩, ?_⟩
  · rw [map_pow, map_pow, hbval]
    exact hn.le
  · intro y hy hy'
    obtain ⟨hy₁,hy₂⟩ := (mem_basicOpen_iff_valuation _ _ _).mp hy
    have hy₃ := ((mem_basicOpen_iff_valuation _ _ _).mp hy').1
    rw [map_pow, map_pow] at hy₃
    have hberr := (herror y b (φ b') d hd hbd).trans_le hy₃
    have haerr := (herror y a (φ a') c hc hac).trans_le hy₃
    have hbval : y.val.valuation b = y.val.valuation (φ b') := by
      have h := y.val.valuation.map_add_eq_of_lt_right (x := b-φ b') (y := φ b') hberr
      rwa [sub_add_cancel] at h
    refine (mem_basicOpen_iff_valuation _ _ _).mpr ⟨?_, hbval.trans_ne hy₂⟩
    rw [hbval]
    calc
      _ = y.val.valuation ((a-φ a') + φ a') := by rw [sub_add_cancel]
      _ ≤ max (y.val.valuation (a-φ a')) (y.val.valuation (φ a')) := y.val.valuation.map_add _ _
      _ ≤ _ := max_le haerr.le hy₁

-- Work with the topology generated by the valuation comparisons directly.
-- This avoids importing the rational basis of the second adic-space library.
private theorem dense_spa_inducing (φ : A →+* C) (hφ : Continuous φ) (hdense : DenseRange φ)
    (P : Subring A) (Q : Subring C) (hQ : IsOpen (Q : Set C))
    (hplus : ∀ a ∈ P, φ a ∈ Q) (u : Aˣ) (hu : IsTopologicallyNilpotent (φ u)) :
    IsInducing (spaComap φ hφ P Q hplus) := by
  let f := spaComap φ hφ P Q hplus
  refine ⟨le_antisymm (continuous_spaComap φ hφ P Q hplus).le_induced ?_⟩
  change TopologicalSpace.induced f _ ≤ TopologicalSpace.induced (Subtype.val : spa Q → Spv C) _
  rw [instTopologicalSpace_eq_generateFrom (A := C), induced_generateFrom_eq]
  refine le_generateFrom fun V hV ↦ ?_
  obtain ⟨_,⟨a,b,rfl⟩,rfl⟩ := hV
  refine (@isOpen_iff_forall_mem_open _ (TopologicalSpace.induced f _) _).mpr ?_
  intro x hx
  obtain ⟨a',b',n,h₁,h₂,h⟩ := dense_basic_neighbourhood φ hdense Q hQ u hu a b x hx
  let W := (((↑) : spa P → Spv A) ⁻¹' basicOpen a' b') ∩
    (((↑) : spa P → Spv A) ⁻¹' basicOpen ((u : A)^n) b')
  have hW : IsOpen W := ((isOpen_basicOpen _ _).preimage continuous_subtypeVal).inter
    ((isOpen_basicOpen _ _).preimage continuous_subtypeVal)
  have hmem (y : spa Q) : f y ∈ W ↔
      y.val ∈ basicOpen (φ a') (φ b') ∧ y.val ∈ basicOpen (φ ((u : A)^n)) (φ b') := by
    change ((f y).val ∈ basicOpen a' b' ∧ (f y).val ∈ basicOpen ((u : A)^n) b') ↔ _
    have hf : (f y).val = comap φ y.val := spaComap_val φ hφ P Q hplus y
    have hcmp (s t : A) : comap φ y.val ∈ basicOpen s t ↔ y.val ∈ basicOpen (φ s) (φ t) := by
      change y.val ∈ (ValuationSpectrum.comap φ) ⁻¹' basicOpen s t ↔ _
      rw [comap_preimage_basicOpen]
    rw [hf, hcmp, hcmp]
  exact ⟨f ⁻¹' W, fun y hy ↦ h y ((hmem y).mp hy).1 ((hmem y).mp hy).2,
    isOpen_induced hW, (hmem x).mpr ⟨h₁,h₂⟩⟩

end DenseSpa

section CompletionSpa

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]

-- The assembly from surjectivity and an inducing map is adapted from
-- TauCeti/AlgebraicGeometry/AdicSpace/Spa/Completion/Homeomorph.lean,
-- copyright (c) 2026 The Tau Ceti contributors, Apache-2.0.
private def completionSpaHomeomorph (P : Subring A) (q : Aˣ) (hq : IsTopologicallyNilpotent (q : A))
    (hP : IsOpen (completionPlus P : Set (Completion A))) : spa (completionPlus P) ≃ₜ spa P :=
  (dense_spa_inducing Completion.coeRingHom Completion.continuous_coeRingHom Completion.denseRange_coe
    P (completionPlus P) hP (fun _ ha ↦ map_mem_completionPlus ha) q
    (hq.map Completion.continuous_coeRingHom)).isEmbedding.toHomeomorphOfSurjective (by
      suffices ∀ (Q : Subring (Completion A)) (hQ : ∀ a ∈ P, Completion.coeRingHom a ∈ Q),
        Q = (P.map Completion.coeRingHom).topologicalClosure →
        Function.Surjective (spaComap Completion.coeRingHom Completion.continuous_coeRingHom P Q hQ) from
          this _ _ (completionPlus_def P)
      rintro _ _ rfl
      exact spaComap_coeRingHom_surjective P)

private theorem completionSpaHomeomorph_apply (P : Subring A) (q : Aˣ)
    (hq : IsTopologicallyNilpotent (q : A)) (hP : IsOpen (completionPlus P : Set (Completion A)))
    (v : spa (completionPlus P)) :
    completionSpaHomeomorph P q hq hP v = spaComap Completion.coeRingHom Completion.continuous_coeRingHom
      P (completionPlus P) (fun _ ha ↦ map_mem_completionPlus ha) v :=
  IsEmbedding.toHomeomorphOfSurjective_apply _ _ v

end CompletionSpa

section PrincipalBasis

variable {A : Type*} [CommRing A] (P : Subring A) (u : Aˣ)

private def principalNhd (n : ℕ) : AddSubgroup A :=
  P.toAddSubgroup.map (AddMonoidHom.mulLeft ((u : A) ^ n))

private theorem mem_principalNhd {n : ℕ} {x : A} :
    x ∈ principalNhd P u n ↔ ∃ a ∈ P, (u : A) ^ n * a = x := Iff.rfl

private theorem principalNhd_antitone (hu : (u : A) ∈ P) : Antitone (principalNhd P u) := by
  intro m n hmn x hx
  obtain ⟨a, ha, rfl⟩ := (mem_principalNhd P u).mp hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  refine (mem_principalNhd P u).mpr ⟨(u : A) ^ k * a, P.mul_mem (P.pow_mem hu k) ha, ?_⟩
  rw [pow_add, mul_assoc]

private theorem principalNhd_mul_mem {n : ℕ} {x y : A}
    (hx : x ∈ principalNhd P u n) (hy : y ∈ P) : x * y ∈ principalNhd P u n := by
  obtain ⟨a, ha, rfl⟩ := (mem_principalNhd P u).mp hx
  exact (mem_principalNhd P u).mpr ⟨a * y, P.mul_mem ha hy, (mul_assoc _ _ _).symm⟩

private theorem principalBasis (hu : (u : A) ∈ P)
    (hc : ∀ a : A, ∃ n : ℕ, (u : A) ^ n * a ∈ P) : RingSubgroupsBasis (principalNhd P u) := by
  refine RingSubgroupsBasis.of_comm _ (fun i j ↦ ⟨max i j,
    le_inf (principalNhd_antitone P u hu (le_max_left i j))
      (principalNhd_antitone P u hu (le_max_right i j))⟩) ?_ ?_
  · intro i
    refine ⟨i, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨b, hb, rfl⟩ := (mem_principalNhd P u).mp hy
    exact principalNhd_mul_mem P u hx (P.mul_mem (P.pow_mem hu _) hb)
  · intro x i
    obtain ⟨k, hk⟩ := hc x
    refine ⟨i + k, fun y hy ↦ ?_⟩
    obtain ⟨b, hb, rfl⟩ := (mem_principalNhd P u).mp hy
    exact (mem_principalNhd P u).mpr ⟨((u : A) ^ k * x) * b, P.mul_mem hk hb,
      by rw [pow_add]; ring⟩

private theorem principalNhd_zero : principalNhd P u 0 = P.toAddSubgroup := by
  ext x
  rw [mem_principalNhd, pow_zero]
  simp only [one_mul, exists_eq_right]
  rfl

private theorem principalBasis_structures (hu : (u : A) ∈ P)
    (hc : ∀ a : A, ∃ n : ℕ, (u : A) ^ n * a ∈ P) :
    letI := (principalBasis P u hu hc).topology
    IsOpen (P : Set A) ∧ Huber.IsBounded (P : Set A) ∧ IsPseudoUniformizer (u : A) := by
  let b := principalBasis P u hu hc
  let _ := b.topology
  let _ := b.toRingFilterBasis.isTopologicalRing
  have h := b.hasBasis_nhds_zero
  refine ⟨?_, ?_, isPseudoUniformizer_iff.mpr ⟨u.isUnit, ?_⟩⟩
  · have ho : (principalNhd P u 0 : Set A) ∈ nhds 0 := h.mem_of_mem trivial
    rw [principalNhd_zero] at ho
    exact P.toAddSubgroup.isOpen_of_mem_nhds ho
  · refine isBounded_iff.mpr fun V hV ↦ ?_
    obtain ⟨n, _, hn⟩ := h.mem_iff.mp hV
    refine ⟨principalNhd P u n, h.mem_of_mem trivial, ?_⟩
    rintro y ⟨a, ha, b', hb', rfl⟩
    exact hn (principalNhd_mul_mem P u ha hb')
  · refine h.tendsto_right_iff.mpr fun n _ ↦ ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    apply principalNhd_antitone P u hu hm
    exact (mem_principalNhd P u).mpr ⟨1, P.one_mem, mul_one _⟩

private theorem uniform_of_open_integrallyClosed (hI : ∀ a : A, IsIntegral P a → a ∈ P)
    [TopologicalSpace A] [IsTopologicalRing A] (hP : IsOpen (P : Set A))
    (hPb : Huber.IsBounded (P : Set A)) (hu : IsPseudoUniformizer (u : A)) : IsUniform A := by
  refine isUniform_iff.mpr (((isBounded_singleton ((u⁻¹ : Aˣ) : A)).mul hPb).subset ?_)
  intro a ha
  have hn : IsTopologicallyNilpotent ((u : A) * a) := by
    rw [mul_comm]
    exact ha.isTopologicallyNilpotent_mul hu.isTopologicallyNilpotent
  obtain ⟨n, hn₁, hn₂⟩ := ((hn.eventually_mem (hP.mem_nhds P.zero_mem)).and
    (eventually_gt_atTop 0)).exists
  have hmem : (u : A) * a ∈ P := hI _ (IsIntegral.of_pow hn₂
    (isIntegral_algebraMap (x := (⟨_, hn₁⟩ : P))))
  exact ⟨_, rfl, _, hmem, u.inv_mul_cancel_left a⟩

-- The uniformity of the completion follows from its ring of definition.
private theorem completion_uniform {A : Type*} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [IsUniform A] :
    IsUniform (Completion A) := by
  rw [isUniform_iff_isBounded_powerBoundedSubring,
    ← topologicalClosure_map_coeRingHom_powerBoundedSubring,
    Subring.topologicalClosure_coe, Subring.coe_map]
  exact (isBounded_image_completion_coe_of_isBounded
    (IsUniform.isBounded_powerBoundedSubring (A := A))).closure

end PrincipalBasis


section SpectrumHelpers

private theorem comap_isEmbedding {A C : Type*} [CommRing A] [CommRing C] (e : A ≃+* C) :
    IsEmbedding (ValuationSpectrum.comap e.toRingHom) := by
  let h : Spv C ≃ Spv A :=
    ⟨ValuationSpectrum.comap e.toRingHom, ValuationSpectrum.comap e.symm.toRingHom,
      fun v ↦ by rw [ValuationSpectrum.comap_comap, e.toRingHom_comp_symm_toRingHom, ValuationSpectrum.comap_id, id],
      fun v ↦ by rw [ValuationSpectrum.comap_comap, e.symm_toRingHom_comp_toRingHom, ValuationSpectrum.comap_id, id]⟩
  exact (Homeomorph.mk h (continuous_comap _) (continuous_comap _)).isEmbedding

private theorem integral_valuation_intersection {A : Type*} [CommRing A] {I : Type*}
    {Γ : I → Type*} [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    (v : ∀ i, Valuation A (Γ i)) (a : A) (h : IsIntegral (⨅ i, (v i).integer : Subring A) a) :
    a ∈ (⨅ i, (v i).integer : Subring A) := by
  let P : Subring A := ⨅ i, (v i).integer
  refine Subring.mem_iInf.mpr fun i ↦ ?_
  let W := (v i).integer
  have hPW : P ≤ W := iInf_le _ i
  let _ : Algebra P W := (Subring.inclusion hPW).toAlgebra
  have : IsScalarTower P W A := IsScalarTower.of_algebraMap_eq' rfl
  exact (Valuation.integer.integers (v i)).mem_of_integral (IsIntegral.tower_top (A := W) h)

private theorem continuous_of_principal_basis {A C : Type*} [CommRing A] [CommRing C]
    [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace C] [IsTopologicalRing C]
    (P : Subring A) (Q : Subring C) (e : A →+* C) (u : Aˣ)
    (hP : IsOpen (P : Set A)) (hQ : ∀ a ∈ P, e a ∈ Q)
    (h : (nhds (0 : C)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (principalNhd Q (u.map e.toMonoidHom) n : Set C))) : Continuous e := by
  refine continuous_of_continuousAt_zero e ?_
  rw [ContinuousAt, map_zero, h.tendsto_right_iff]
  intro n _
  have he := (u.isUnit.pow n).smul_mem_nhds_smul_iff (a := (0 : A)) (s := (P : Set A))
  rw [smul_zero] at he
  filter_upwards [he.mpr (hP.mem_nhds P.zero_mem)] with x hx
  obtain ⟨b, hb, rfl⟩ := hx
  exact (mem_principalNhd Q (u.map e.toMonoidHom)).mpr ⟨e b, hQ b hb, by
    change e (u : A) ^ n * e b = e ((u : A) ^ n * b)
    rw [map_mul, map_pow]⟩

private theorem continuous_valuation_of_principal_basis {A : Type*} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (P : Subring A) (u : Aˣ) (v : Valuation A Γ)
    (hvP : ∀ a ∈ P, v a ≤ 1)
    (hvpow : ∀ b : A, 0 < v b → ∃ n : ℕ, v (u : A) ^ n < v b)
    (h : (nhds (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (principalNhd P u n : Set A)) :
    v.IsContinuous := by
  refine Valuation.isContinuous_def.mpr fun b ↦ ?_
  by_cases hb : v b = 0
  · rw [hb, show {a | v a < 0} = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun a ↦ not_lt_of_ge zero_le]
    exact isOpen_empty
  let γ := Units.mk0 (v b) hb
  let S := v.ltAddSubgroup γ
  obtain ⟨n, hn⟩ := hvpow b (pos_iff_ne_zero.mpr hb)
  have hs : (S : Set A) ∈ nhds 0 := h.mem_iff.mpr ⟨n, trivial, fun a ha ↦ by
    obtain ⟨c, hc, rfl⟩ := (mem_principalNhd P u).mp ha
    change v ((u : A) ^ n * c) < v b
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right zero_le (hvP c hc)).trans_lt hn⟩
  exact S.isOpen_of_mem_nhds hs

end SpectrumHelpers

section Refinement

universe u

private def RefinedRing (A : Type u) : Type u := A
private instance refinedRingCommRing (A : Type u) [CommRing A] : CommRing (RefinedRing A) :=
  inferInstanceAs (CommRing A)
private def refinedEquiv (A : Type u) [CommRing A] : A ≃+* RefinedRing A := RingEquiv.refl A

variable {B₀ : Type u} [CommRing B₀]

/-- Paper: Complete IV.1.8.2, p. 398. A uniform rational refinement for two
inequalities with unit denominators, retaining points of every valuation rank. -/
theorem uniform_rational_refinement (U : UniformTateTest B₀) (s t p w : U.carrier)
    (ht : IsUnit t) (hw : IsUnit w) :
    ∃ (Z : UniformTateTest B₀) (f : U ⟶ Z),
      (∃ b ∈ Z.plus, f.toRingHom s = f.toRingHom t * b) ∧
      (∃ b ∈ Z.plus, f.toRingHom p = f.toRingHom w * b) ∧
      IsOpenEmbedding (testComap f) ∧
      Set.range (testComap f) = {x : spa U.plus |
        x.val.valuation s ≤ x.val.valuation t ∧ x.val.valuation p ≤ x.val.valuation w} := by
  let V : Set (spa U.plus) := {x | x.val.valuation s ≤ x.val.valuation t ∧
    x.val.valuation p ≤ x.val.valuation w}
  let N := RefinedRing U.carrier
  let e : U.carrier ≃+* N := refinedEquiv U.carrier
  let vx (x : V) := x.val.val.valuation.comap e.symm.toRingHom
  let P : Subring N := ⨅ x : V, (vx x).integer
  have hplus (a : U.carrier) (ha : a ∈ U.plus) : e a ∈ P := Subring.mem_iInf.mpr fun x ↦ by
    change x.val.val.valuation (e.symm (e a)) ≤ 1
    rw [RingEquiv.symm_apply_apply]
    exact valuation_le_one_of_mem_spa x.val.property ha
  have hI : ∀ a : N, IsIntegral P a → a ∈ P := integral_valuation_intersection vx
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := U.carrier)
  obtain ⟨u, rfl⟩ := hϖ.isUnit
  let q := u.map e.toMonoidHom
  have hq : (q : N) ∈ P := hplus _ (U.mem_plus_of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent)
  have hc (a : N) : ∃ n : ℕ, (q : N) ^ n * a ∈ P := by
    obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent
      (U.isOpen_plus.mem_nhds U.plus.zero_mem) (e.symm a)
    refine ⟨n, ?_⟩
    have h' := hplus _ hn
    rw [map_mul, map_pow, RingEquiv.apply_symm_apply, mul_comm] at h'
    exact h'
  let basis := principalBasis P q hq hc
  let _ : TopologicalSpace N := basis.topology
  let _ : IsTopologicalRing N := basis.toRingFilterBasis.isTopologicalRing
  let _ : UniformSpace N := IsTopologicalAddGroup.rightUniformSpace N
  let _ : IsUniformAddGroup N := isUniformAddGroup_of_addCommGroup
  obtain ⟨hP, hPb, hqn⟩ := principalBasis_structures P q hq hc
  have : IsTateRing N := IsTateRing.of_isOpen_isBounded P hP hPb hqn
  have : IsUniform N := uniform_of_open_integrallyClosed P q hI hP hPb hqn
  have : IsUniform (Completion N) := completion_uniform
  have hInt : IsRingOfIntegralElements P :=
    ⟨hP, isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, fun {a} ha ↦ ⟨⟨a, hI a ha⟩, rfl⟩⟩,
      fun a ha ↦ mem_powerBoundedSubring.mpr (hPb.isPowerBounded_of_mem ha)⟩
  have hInt' : IsRingOfIntegralElements (completionPlus P) :=
    completionPlus_def P ▸ hInt.completion
  have he : Continuous e.toRingHom := continuous_of_principal_basis U.plus P e.toRingHom u
    U.isOpen_plus hplus basis.hasBasis_nhds_zero
  let φ : U.carrier →+* Completion N := Completion.coeRingHom.comp e.toRingHom
  let Z : UniformTateTest B₀ :=
    { carrier := Completion N
      plus := completionPlus P
      isOpen_plus := hInt'.isOpen
      le_powerBounded := hInt'.le_powerBoundedSubring
      isIntegrallyClosed_plus := fun a ha ↦ by
        obtain ⟨b, hb⟩ := (isIntegrallyClosedIn_iff.mp hInt'.isIntegrallyClosedIn).2 ha
        exact hb ▸ b.property
      algebraMapB := φ.comp U.algebraMapB
      map_mem_plus := fun a ↦ map_mem_completionPlus (hplus _ (U.map_mem_plus a)) }
  have hφ : Continuous φ := (Completion.continuous_coeRingHom (α := N)).comp he
  let f : U ⟶ Z := ⟨φ, hφ,
    fun a ha ↦ map_mem_completionPlus (hplus a ha), rfl⟩
  let F (x : spa Z.plus) := testComap f x
  let eSpa : spa (completionPlus P) ≃ₜ spa P := completionSpaHomeomorph P q hqn.isTopologicallyNilpotent hInt'.isOpen
  have heVal (x : spa Z.plus) : (F x).val = ValuationSpectrum.comap e.toRingHom (eSpa x).val := by
    change ValuationSpectrum.comap φ x.val = _
    rw [completionSpaHomeomorph_apply, spaComap_val, ValuationSpectrum.comap_comap]
  have hEmb : IsEmbedding F := by
    have h : IsEmbedding (fun x : spa Z.plus ↦ (F x).val) := by
      have hc : IsEmbedding (ValuationSpectrum.comap e.toRingHom ∘ Subtype.val ∘ eSpa) :=
        (comap_isEmbedding e).comp (IsEmbedding.subtypeVal.comp eSpa.isEmbedding)
      exact (funext heVal).symm ▸ hc
    exact IsEmbedding.of_comp (continuous_testComap f) continuous_subtypeVal h
  obtain ⟨i, rfl⟩ := ht
  obtain ⟨j, rfl⟩ := hw
  have hi : e (s * ↑i⁻¹) ∈ P := Subring.mem_iInf.mpr fun x ↦ by
    change x.val.val.valuation (e.symm (e (s * ↑i⁻¹))) ≤ 1
    rw [RingEquiv.symm_apply_apply, map_mul]
    refine (mul_le_mul_of_nonneg_right x.property.1 zero_le).trans_eq ?_
    rw [← map_mul, Units.mul_inv, map_one]
  have hj : e (p * ↑j⁻¹) ∈ P := Subring.mem_iInf.mpr fun x ↦ by
    change x.val.val.valuation (e.symm (e (p * ↑j⁻¹))) ≤ 1
    rw [RingEquiv.symm_apply_apply, map_mul]
    refine (mul_le_mul_of_nonneg_right x.property.2 zero_le).trans_eq ?_
    rw [← map_mul, Units.mul_inv, map_one]
  have hf₁ : ∃ b ∈ Z.plus, f.toRingHom s = f.toRingHom i * b := by
    refine ⟨φ (s * ↑i⁻¹), map_mem_completionPlus hi, ?_⟩
    change φ s = φ i * φ (s * ↑i⁻¹)
    rw [← map_mul, mul_left_comm, Units.mul_inv, mul_one]
  have hf₂ : ∃ b ∈ Z.plus, f.toRingHom p = f.toRingHom j * b := by
    refine ⟨φ (p * ↑j⁻¹), map_mem_completionPlus hj, ?_⟩
    change φ p = φ j * φ (p * ↑j⁻¹)
    rw [← map_mul, mul_left_comm, Units.mul_inv, mul_one]
  have hR : Set.range F = V := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨b, hb, heq⟩ := hf₁
      obtain ⟨c, hc', heq'⟩ := hf₂
      have hval (a b : U.carrier) : (F z).val.valuation a ≤ (F z).val.valuation b ↔
          z.val.valuation (f.toRingHom a) ≤ z.val.valuation (f.toRingHom b) := by
        rw [valuation_le_iff, valuation_le_iff]
        exact Iff.of_eq (comap_vle f.toRingHom z.val)
      change (F z).val.valuation s ≤ (F z).val.valuation ↑i ∧
        (F z).val.valuation p ≤ (F z).val.valuation ↑j
      rw [hval, hval, heq, heq', map_mul, map_mul]
      exact ⟨mul_le_of_le_one_right zero_le (valuation_le_one_of_mem_spa z.property hb),
        mul_le_of_le_one_right zero_le (valuation_le_one_of_mem_spa z.property hc')⟩
    · intro hx
      let v := vx ⟨x, hx⟩
      have hvP (a : N) (ha : a ∈ P) : v a ≤ 1 := (Subring.mem_iInf.mp ha) ⟨x, hx⟩
      have hvpow (b : N) (hb : 0 < v b) : ∃ n : ℕ, v (q : N) ^ n < v b := by
        have hv := (TauCeti.ValuationSpectrum.isContinuous_def x.val).mp
          ((mem_spa_iff _ _).mp x.property).1
        have ho := Valuation.isContinuous_def.mp hv (e.symm b)
        have hh : x.val.valuation 0 < x.val.valuation (e.symm b) := by rw [map_zero]; exact hb
        obtain ⟨n, hn⟩ := Valuation.exists_pow_lt_of_isTopologicallyNilpotent (ho.mem_nhds hh) hϖ.isTopologicallyNilpotent
        refine ⟨n, ?_⟩
        change x.val.valuation (e.symm (e u)) ^ n < x.val.valuation (e.symm b)
        rwa [RingEquiv.symm_apply_apply]
      have hv := continuous_valuation_of_principal_basis P q v hvP hvpow basis.hasBasis_nhds_zero
      let x' : spa P := ⟨ofValuation v, (mem_spa_iff _ _).mpr
        ⟨(isContinuous_ofValuation_iff v).mpr hv, fun a ha ↦ by
          rw [vle_ofValuation, map_one]; exact hvP a ha⟩⟩
      let z := eSpa.symm x'
      refine ⟨z, Subtype.ext ?_⟩
      rw [heVal, show eSpa z = x' from eSpa.apply_symm_apply _, show x'.val = ofValuation v from rfl,
        comap_ofValuation]
      have hvEq : v.comap e.toRingHom = x.val.valuation := Valuation.ext fun a ↦ by
        change x.val.valuation (e.symm (e a)) = x.val.valuation a
        rw [RingEquiv.symm_apply_apply]
      rw [hvEq, ofValuation_valuation]
  have hV : IsOpen V := by
    have h : V = (((↑) : spa U.plus → Spv U.carrier) ⁻¹' (basicOpen s i)) ∩
        (((↑) : spa U.plus → Spv U.carrier) ⁻¹' (basicOpen p j)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, mem_basicOpen_iff_valuation]
      exact ⟨fun hx ↦ ⟨⟨hx.1, (i.isUnit.map x.val.valuation).ne_zero⟩,
        ⟨hx.2, (j.isUnit.map x.val.valuation).ne_zero⟩⟩, fun hx ↦ ⟨hx.1.1,hx.2.1⟩⟩
    rw [h]
    exact ((isOpen_basicOpen _ _).preimage continuous_subtypeVal).inter
      ((isOpen_basicOpen _ _).preimage continuous_subtypeVal)
  exact ⟨Z, f, hf₁, hf₂, ⟨hEmb, hR.symm ▸ hV⟩, hR⟩

end Refinement

end UniformRationalRefinement

section Amalgamation

open Algebra.TensorProduct TensorProduct Huber
open UniformSpace (Completion)
open scoped TensorProduct

universe u
variable {B : Type u} [CommRing B]

-- Use the algebraic tensor product with the plus ring generated by the two factors.
/-- Powers of a common scalar unit carry every tensor into the subring
generated by the two factor subrings. -/
theorem tensor_cofinal {A C D : Type u} [CommRing A] [CommRing C] [CommRing D]
    [Algebra A C] [Algebra A D] (P : Subring C) (Q : Subring D) (u : Aˣ)
    (hC : (algebraMap A C) (u : A) ∈ P)
    (hc : ∀ x : C, ∃ n : ℕ, (algebraMap A C (u : A)) ^ n * x ∈ P)
    (hd : ∀ x : D, ∃ n : ℕ, (algebraMap A D (u : A)) ^ n * x ∈ Q) :
    let j : C →+* C ⊗[A] D := includeLeftRingHom
    let k : D →+* C ⊗[A] D := includeRight.toRingHom
    let q := j (algebraMap A C (u : A))
    let R := P.map j ⊔ Q.map k
    ∀ x : C ⊗[A] D, ∃ n : ℕ, q ^ n * x ∈ R := by
  dsimp only
  let j : C →+* C ⊗[A] D := includeLeftRingHom
  let k : D →+* C ⊗[A] D := includeRight.toRingHom
  let q := j (algebraMap A C (u : A))
  let R := P.map j ⊔ Q.map k
  have hq : q ∈ R := (le_sup_left : P.map j ≤ R) (Subring.mem_map.mpr ⟨_, hC, rfl⟩)
  have hq' : k (algebraMap A D (u : A)) = q :=
    (RingHom.congr_fun includeLeftRingHom_comp_algebraMap (u : A)).symm
  intro x
  change ∃ n : ℕ, q ^ n * x ∈ R
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨n, hn⟩ := hc a
    obtain ⟨m, hm⟩ := hd b
    have h₁ : q ^ n * j a ∈ R := by
      have h := (le_sup_left : P.map j ≤ R) (Subring.mem_map.mpr ⟨_, hn, rfl⟩)
      rwa [map_mul, map_pow] at h
    have h₂ : q ^ m * k b ∈ R := by
      have h := (le_sup_right : Q.map k ≤ R) (Subring.mem_map.mpr ⟨_, hm, rfl⟩)
      rwa [map_mul, map_pow, hq'] at h
    have he : j a * k b = a ⊗ₜ[A] b := by
      simp only [j, k, includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        includeRight_apply, tmul_mul_tmul, mul_one, one_mul]
    refine ⟨n + m, ?_⟩
    rw [← he, pow_add, mul_mul_mul_comm]
    exact R.mul_mem h₁ h₂
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    rw [mul_add]
    have h₁ : q ^ (n + m) * x ∈ R := by
      rw [pow_add, mul_comm (q ^ n), mul_assoc]
      exact R.mul_mem (R.pow_mem hq _) hn
    have h₂ : q ^ (n + m) * y ∈ R := by
      rw [pow_add, mul_assoc]
      exact R.mul_mem (R.pow_mem hq _) hm
    exact R.add_mem h₁ h₂

private theorem continuity_to_test {A : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] (P : Subring A) (q : Aˣ)
    (h : (nhds (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (principalNhd P q n : Set A))
    (U : UniformTateTest B) (f : A →+* U.carrier)
    (hnil : IsTopologicallyNilpotent (f (q : A))) (hplus : ∀ a ∈ P, f a ∈ U.plus) :
    Continuous f := by
  have hb : Huber.IsBounded (U.plus : Set U.carrier) :=
    (IsUniform.isBounded_powerBoundedSubring (A := U.carrier)).subset U.le_powerBounded
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, map_zero, Filter.tendsto_def]
  intro S hS
  obtain ⟨n, hn⟩ := hb.exists_pow_mul_subset hnil hS
  refine h.mem_iff.mpr ⟨n, trivial, fun a ha ↦ ?_⟩
  obtain ⟨b, hb, rfl⟩ := (mem_principalNhd P q).mp ha
  change f ((q : A) ^ n * b) ∈ S
  rw [map_mul, map_pow]
  exact hn (Set.mul_mem_mul (Set.mem_singleton _) (hplus b hb))

/-- Complete a principal ring topology on an integrally closed subring.
The completion receives bounded maps into the subring and extends continuous
bounded maps out of it. Continuous valuations bounded on the subring lift. -/
theorem principal_uniform_completion {A : Type u} [CommRing A]
    (P : Subring A) (q : Aˣ) (hP : (q : A) ∈ P)
    (hc : ∀ a : A, ∃ n : ℕ, (q : A) ^ n * a ∈ P)
    (hI : ∀ a : A, IsIntegral P a → a ∈ P)
    (b : B →+* A) (hb : ∀ a, b a ∈ P) :
    ∃ (Z : UniformTateTest B) (ρ : A →+* Z.carrier),
      ρ.comp b = Z.algebraMapB ∧ DenseRange ρ ∧
      (∀ a ∈ P, ρ a ∈ Z.plus) ∧
      (∀ {C : Type u} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C]
        (P' : Subring C) (φ : C →+* A) (u : Cˣ),
        IsOpen (P' : Set C) → u.map φ.toMonoidHom = q →
          (∀ a ∈ P', φ a ∈ P) → Continuous (ρ.comp φ)) ∧
      (∀ (U : UniformTateTest B) (φ : A →+* U.carrier),
        IsTopologicallyNilpotent (φ (q : A)) → (∀ a ∈ P, φ a ∈ U.plus) →
        φ.comp b = U.algebraMapB → ∃ f : Z ⟶ U, f.toRingHom.comp ρ = φ) ∧
      ∀ v : Spv A, (∀ a ∈ P, v.valuation a ≤ 1) →
        (∀ b : A, 0 < v.valuation b → ∃ n : ℕ, v.valuation (q : A) ^ n < v.valuation b) →
        ∃ z : spa Z.plus, ValuationSpectrum.comap ρ z.val = v := by
  let basis := principalBasis P q hP hc
  let _ : TopologicalSpace A := basis.topology
  let _ : IsTopologicalRing A := basis.toRingFilterBasis.isTopologicalRing
  let _ : UniformSpace A := IsTopologicalAddGroup.rightUniformSpace A
  let _ : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  obtain ⟨hPopen, hPb, hqn⟩ := principalBasis_structures P q hP hc
  have : IsTateRing A := IsTateRing.of_isOpen_isBounded P hPopen hPb hqn
  have : IsUniform A := uniform_of_open_integrallyClosed P q hI hPopen hPb hqn
  have : IsUniform (Completion A) := completion_uniform
  have hInt : IsRingOfIntegralElements P :=
    ⟨hPopen, isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, fun {a} ha ↦ ⟨⟨a, hI a ha⟩, rfl⟩⟩,
      fun a ha ↦ mem_powerBoundedSubring.mpr (hPb.isPowerBounded_of_mem ha)⟩
  have hInt' : IsRingOfIntegralElements (completionPlus P) := completionPlus_def P ▸ hInt.completion
  let ρ : A →+* Completion A := Completion.coeRingHom
  let Z : UniformTateTest B :=
    { carrier := Completion A
      plus := completionPlus P
      isOpen_plus := hInt'.isOpen
      le_powerBounded := hInt'.le_powerBoundedSubring
      isIntegrallyClosed_plus := fun a ha ↦ by
        obtain ⟨c, hc⟩ := (isIntegrallyClosedIn_iff.mp hInt'.isIntegrallyClosedIn).2 ha
        exact hc ▸ c.property
      algebraMapB := ρ.comp b
      map_mem_plus := fun a ↦ map_mem_completionPlus (hb a) }
  refine ⟨Z, ρ, rfl, Completion.denseRange_coe, fun _ ha ↦ map_mem_completionPlus ha, ?_, ?_, ?_⟩
  · intro C _ _ _ P' φ u hP' hu hφ
    have hcont := continuous_of_principal_basis P' P φ u hP' hφ
      (show (nhds (0 : A)).HasBasis (fun _ : ℕ ↦ True)
        (fun n ↦ (principalNhd P (u.map φ.toMonoidHom) n : Set A)) from hu.symm ▸ basis.hasBasis_nhds_zero)
    exact (Completion.continuous_coeRingHom (α := A)).comp hcont
  · intro U φ hn hplus hcoeff
    have hφ := continuity_to_test P q basis.hasBasis_nhds_zero U φ hn hplus
    let S : Huber.Pair A := ⟨P, hInt⟩
    let T : Huber.Pair U.carrier := ⟨U.plus, ⟨U.isOpen_plus, U.isIntegrallyClosedIn_plus,
      U.le_powerBounded⟩⟩
    let g : S.Hom T := ⟨φ, hφ, hplus⟩
    let g' := g.extension
    have hcomp : g'.toRingHom.comp ρ = φ := RingHom.ext fun a ↦ g.extension_toRingHom_coe a
    refine ⟨⟨g'.toRingHom, g'.continuous_toRingHom, ?_, ?_⟩, hcomp⟩
    · intro a ha
      apply g'.map_mem_plus a
      rw [Huber.Pair.completion_plus]
      exact ha
    · change g'.toRingHom.comp (ρ.comp b) = U.algebraMapB
      rw [← RingHom.comp_assoc, hcomp, hcoeff]
  · intro v hvP hpow
    have hv := continuous_valuation_of_principal_basis P q v.valuation hvP hpow basis.hasBasis_nhds_zero
    let x : spa P := ⟨v, (mem_spa_iff _ _).mpr
      ⟨(TauCeti.ValuationSpectrum.isContinuous_def _).mpr hv, fun a ha ↦ by
        rw [← valuation_le_iff, map_one]; exact hvP a ha⟩⟩
    let z := (completionSpaHomeomorph P q hqn.isTopologicallyNilpotent hInt'.isOpen).symm x
    have hz : completionSpaHomeomorph P q hqn.isTopologicallyNilpotent hInt'.isOpen z = x := (completionSpaHomeomorph P q hqn.isTopologicallyNilpotent hInt'.isOpen).apply_symm_apply x
    rw [completionSpaHomeomorph_apply] at hz
    have hVal := congrArg Subtype.val hz
    rw [spaComap_val] at hVal
    exact ⟨z, hVal⟩

/-- Paper: Complete IV.1.8.2, p. 398. Compatible valuations on two uniform
analytic tests over a third admit a common uniform refinement. -/
theorem uniform_point_amalgamation {U V W : UniformTateTest B} (f : U ⟶ V) (h : U ⟶ W)
    (x : spa V.plus) (y : spa W.plus) (he : testComap f x = testComap h y) :
    ∃ (Z : UniformTateTest B) (j : V ⟶ Z) (k : W ⟶ Z) (z : spa Z.plus),
      f ≫ j = h ≫ k ∧ testComap j z = x ∧ testComap k z = y := by
  let _ : Algebra U.carrier V.carrier := f.toRingHom.toAlgebra
  let _ : Algebra U.carrier W.carrier := h.toRingHom.toAlgebra
  let A := V.carrier ⊗[U.carrier] W.carrier
  let j : V.carrier →+* A := includeLeftRingHom
  let k : W.carrier →+* A := includeRight.toRingHom
  have hbase : j.comp f.toRingHom = k.comp h.toRingHom := includeLeftRingHom_comp_algebraMap
  obtain ⟨v, hv₁, hv₂⟩ := exists_amalgamation x.val y.val (congrArg Subtype.val he)
  have hV : (v.valuation.comap j).IsContinuous := by
    rw [← isContinuous_ofValuation_iff, ← comap_ofValuation, ofValuation_valuation]
    exact hv₁.symm ▸ ((mem_spa_iff _ _).mp x.property).1
  have hW : (v.valuation.comap k).IsContinuous := by
    rw [← isContinuous_ofValuation_iff, ← comap_ofValuation, ofValuation_valuation]
    exact hv₂.symm ▸ ((mem_spa_iff _ _).mp y.property).1
  let P : Subring A := V.plus.map j ⊔ W.plus.map k
  have hP : P ≤ v.valuation.integer := by
    refine sup_le (Subring.map_le_iff_le_comap.mpr ?_) (Subring.map_le_iff_le_comap.mpr ?_)
    · intro b hb
      have hh := ((mem_spa_iff _ _).mp x.property).2 b hb
      rw [← hv₁, comap_vle] at hh
      exact (Valuation.mem_integer_iff _ _).mpr (by simpa only [map_one] using (valuation_le_iff v _ _).mpr hh)
    · intro b hb
      have hh := ((mem_spa_iff _ _).mp y.property).2 b hb
      rw [← hv₂, comap_vle] at hh
      exact (Valuation.mem_integer_iff _ _).mpr (by simpa only [map_one] using (valuation_le_iff v _ _).mpr hh)
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := U.carrier)
  obtain ⟨u, rfl⟩ := hϖ.isUnit
  let uV := u.map f.toRingHom.toMonoidHom
  let uW := u.map h.toRingHom.toMonoidHom
  have hnilV : IsPseudoUniformizer (uV : V.carrier) := hϖ.map f.continuous_toRingHom
  have hnilW : IsPseudoUniformizer (uW : W.carrier) := hϖ.map h.continuous_toRingHom
  let q := uV.map j.toMonoidHom
  have hq' : uW.map k.toMonoidHom = q := Units.ext (RingHom.congr_fun hbase (u : U.carrier)).symm
  have huP : (uV : V.carrier) ∈ V.plus := V.mem_plus_of_isTopologicallyNilpotent hnilV.isTopologicallyNilpotent
  have hqP : (q : A) ∈ P := (le_sup_left : V.plus.map j ≤ P) (Subring.mem_map.mpr ⟨_, huP, rfl⟩)
  have hc (a : A) : ∃ n : ℕ, (q : A) ^ n * a ∈ P := by
    refine tensor_cofinal V.plus W.plus u huP ?_ ?_ a
    · intro b
      obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hnilV.isTopologicallyNilpotent
        (V.isOpen_plus.mem_nhds V.plus.zero_mem) b
      exact ⟨n, by rwa [mul_comm] at hn⟩
    · intro b
      obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hnilW.isTopologicallyNilpotent
        (W.isOpen_plus.mem_nhds W.plus.zero_mem) b
      exact ⟨n, by rwa [mul_comm] at hn⟩
  let basis := principalBasis P q hqP hc
  let _ : TopologicalSpace A := basis.topology
  let _ : IsTopologicalRing A := basis.toRingFilterBasis.isTopologicalRing
  obtain ⟨hPopen, hPb, hqn⟩ := principalBasis_structures P q hqP hc
  have hvq : v.valuation q < 1 := hV.lt_one_of_isTopologicallyNilpotent hnilV.isTopologicallyNilpotent
  have hball : {a : A | v.valuation a < 1} ∈ nhds 0 := basis.hasBasis_nhds_zero.mem_iff.mpr
    ⟨1, trivial, fun a ha ↦ by
      obtain ⟨b, hb, rfl⟩ := (mem_principalNhd P q).mp ha
      change v.valuation ((q : A) ^ 1 * b) < 1
      rw [pow_one, map_mul]
      exact (mul_le_of_le_one_right zero_le ((Valuation.mem_integer_iff _ _).mp (hP hb))).trans_lt hvq⟩
  let w := v.valuation.restrictToIdeal ⊤ ⟨⊤, Ideal.fg_top _, rfl⟩
  have hw : w.IsContinuous := v.valuation.isContinuous_restrictToIdeal_top hball
  have hw₁ : ValuationSpectrum.comap j (ofValuation w) = x.val := by
    rw [comap_ofValuation]
    exact (ofValuation_eq_of_isEquiv (v.valuation.isEquiv_restrictToIdeal_comap _ _ _ hV
      hnilV.isUnit hnilV.isTopologicallyNilpotent)).trans (by
      simpa only [← comap_ofValuation, ofValuation_valuation] using hv₁)
  have hw₂ : ValuationSpectrum.comap k (ofValuation w) = y.val := by
    rw [comap_ofValuation]
    exact (ofValuation_eq_of_isEquiv (v.valuation.isEquiv_restrictToIdeal_comap _ _ _ hW
      hnilW.isUnit hnilW.isTopologicallyNilpotent)).trans (by
      simpa only [← comap_ofValuation, ofValuation_valuation] using hv₂)
  let v' := ofValuation w
  have hP' : P ≤ v'.valuation.integer := by
    refine sup_le (Subring.map_le_iff_le_comap.mpr ?_) (Subring.map_le_iff_le_comap.mpr ?_)
    · intro b hb
      have hh := ((mem_spa_iff _ _).mp x.property).2 b hb
      rw [← hw₁, comap_vle] at hh
      exact (Valuation.mem_integer_iff _ _).mpr (by simpa only [map_one] using (valuation_le_iff v' _ _).mpr hh)
    · intro b hb
      have hh := ((mem_spa_iff _ _).mp y.property).2 b hb
      rw [← hw₂, comap_vle] at hh
      exact (Valuation.mem_integer_iff _ _).mpr (by simpa only [map_one] using (valuation_le_iff v' _ _).mpr hh)
  have hv' : v'.valuation.IsContinuous := (TauCeti.ValuationSpectrum.isContinuous_def v').mp
    ((isContinuous_ofValuation_iff w).mpr hw)
  have hpow (b : A) (hb : 0 < v'.valuation b) : ∃ n : ℕ, v'.valuation (q : A) ^ n < v'.valuation b :=
    Valuation.exists_pow_lt_of_isTopologicallyNilpotent
      ((Valuation.isContinuous_def.mp hv' b).mem_nhds (by rw [Set.mem_ofPred_eq, map_zero]; exact hb))
      hqn.isTopologicallyNilpotent
  let bMap := j.comp V.algebraMapB
  have hbMap (b : B) : bMap b ∈ v'.valuation.integer := hP' ((le_sup_left : V.plus.map j ≤ P) (Subring.mem_map.mpr ⟨_, V.map_mem_plus b, rfl⟩))
  obtain ⟨Z, ρ, hρ, _, hplus, hcont, _, hlift⟩ := principal_uniform_completion
    v'.valuation.integer q (hP' hqP) (fun a ↦ let ⟨n, hn⟩ := hc a; ⟨n, hP' hn⟩)
    (fun _ ha ↦ (Valuation.integer.integers v'.valuation).mem_of_integral ha) bMap hbMap
  obtain ⟨z, hval⟩ := hlift v' (fun _ ha ↦ ha) hpow
  have hjplus (a : V.carrier) (ha : a ∈ V.plus) : j a ∈ v'.valuation.integer :=
    hP' ((le_sup_left : V.plus.map j ≤ P) (Subring.mem_map.mpr ⟨_, ha, rfl⟩))
  have hkplus (a : W.carrier) (ha : a ∈ W.plus) : k a ∈ v'.valuation.integer :=
    hP' ((le_sup_right : W.plus.map k ≤ P) (Subring.mem_map.mpr ⟨_, ha, rfl⟩))
  have hb₀ : j.comp V.algebraMapB = k.comp W.algebraMapB := calc
    _ = j.comp (f.toRingHom.comp U.algebraMapB) := congrArg j.comp f.commutes.symm
    _ = k.comp (h.toRingHom.comp U.algebraMapB) := by rw [← RingHom.comp_assoc, hbase, RingHom.comp_assoc]
    _ = _ := congrArg k.comp h.commutes
  let J : V ⟶ Z := ⟨ρ.comp j, hcont V.plus j uV V.isOpen_plus rfl hjplus, fun a ha ↦ hplus _ (hjplus a ha),
    (RingHom.comp_assoc _ _ _).trans hρ⟩
  let K : W ⟶ Z := ⟨ρ.comp k, hcont W.plus k uW W.isOpen_plus hq' hkplus, fun a ha ↦ hplus _ (hkplus a ha),
    (RingHom.comp_assoc _ _ _).trans ((congrArg ρ.comp hb₀.symm).trans hρ)⟩
  refine ⟨Z, J, K, z, UniformTateTest.Hom.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · change (ρ.comp j).comp f.toRingHom = (ρ.comp k).comp h.toRingHom
    rw [RingHom.comp_assoc, hbase, ← RingHom.comp_assoc]
  · change ValuationSpectrum.comap (ρ.comp j) z.val = x.val
    rw [← ValuationSpectrum.comap_comap, hval, hw₁]
  · change ValuationSpectrum.comap (ρ.comp k) z.val = y.val
    rw [← ValuationSpectrum.comap_comap, hval, hw₂]

end Amalgamation

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
variable {B : Base D}

/-- Naturality of the evaluation of the chosen tower parameter. -/
theorem map_parameter_root (T : TowerParameter D.w M) {U W : IntegralLocalTest M D.w.w}
    (f : IntegralLocalTest.Hom U W) (n : ℕ) :
    f.hom.toRingHom (T.root U n) = T.root W n := by
  let φ := (existsUnique_towerEvaluation D.w U).exists.choose
  have hφ : IsTowerEvaluation D.w U φ := (existsUnique_towerEvaluation D.w U).exists.choose_spec
  have hc : IsTowerEvaluation D.w W (f.hom.toRingHom.comp φ) := by
    refine ⟨fun b ↦ ?_, fun i ↦ ?_, fun V hV ↦ ?_⟩
    · rw [RingHom.comp_apply, hφ.constants]
      exact RingHom.congr_fun f.comm_toV b
    · rw [RingHom.comp_apply, hφ.coord]
      exact congrArg (fun x : PuncturedTowerPoint M.action W.test ↦
        x.coord ⟨D.w.p ^ i, pow_pos D.w.prime.pos i⟩) f.map_pt
    · have hpre := f.hom.continuous_toRingHom.continuousAt.preimage_mem_nhds
        (show V ∈ nhds (f.hom.toRingHom 0) by rwa [map_zero])
      obtain ⟨m, hm⟩ := hφ.continuous _ hpre
      exact ⟨m, fun x hx ↦ hm x hx⟩
  have he := (existsUnique_towerEvaluation D.w W).unique hc
    (existsUnique_towerEvaluation D.w W).exists.choose_spec
  exact RingHom.congr_fun he _

/-- The identity scalar fixes an integral division test. -/
theorem translate_identity (U : IntegralLocalTest M D.w.w) : translate D 1 U = U := by
  have h : translate D 1 U = U.scalarAct (1 : Fˣ) := by
    simpa only [map_one] using translate_global D (1 : Fˣ) U
  exact h.trans (congrArg (fun x : PuncturedTowerPoint M.action U.test ↦
    { U with pt := x }) (one_smul (Fˣ) U.pt))

/-- Equality of integral tests identifies their division points. -/
theorem integral_point_heq {U W : IntegralLocalTest M D.w.w} (h : U = W) : HEq U.pt W.pt :=
  h ▸ HEq.rfl

/-- Translate the division point while fixing its analytic test and coefficients. -/
@[expose] def translatedTest (d : (D.v.adicCompletion F)ˣ) (U : X M B) : X M B :=
  { U with pt := (translate D d U.toIntegralLocalTest).pt }

/-- The underlying integral test of a translate is the integral translate. -/
theorem translatedTest_integral (d : (D.v.adicCompletion F)ˣ) (U : X M B) :
    (translatedTest d U).toIntegralLocalTest = translate D d U.toIntegralLocalTest := rfl

/-- Translation by one fixes the test. -/
theorem translatedTest_one (U : X M B) : translatedTest 1 U = U := by
  have hp : (translate D 1 U.toIntegralLocalTest).pt = U.pt :=
    eq_of_heq (integral_point_heq (translate_identity U.toIntegralLocalTest))
  exact congrArg (fun p : PuncturedTowerPoint M.action U.test ↦ { U with pt := p }) hp

/-- Composition of translations multiplies the scalars. -/
theorem translatedTest_mul (b d : (D.v.adicCompletion F)ˣ) (U : X M B) :
    translatedTest (b * d) U = translatedTest b (translatedTest d U) := by
  have hp : (translate D (b * d) U.toIntegralLocalTest).pt =
      (translate D b (translate D d U.toIntegralLocalTest)).pt :=
    eq_of_heq (integral_point_heq (translate_mul D b d U.toIntegralLocalTest))
  exact congrArg (fun p : PuncturedTowerPoint M.action U.test ↦ { U with pt := p }) hp

/-- Pull the division point and coefficient maps to another uniform test. -/
@[expose] def pullTest (U : X M B) (Z : UniformTateTest (𝓞 H)) (f : U.test ⟶ Z) : X M B where
  test := Z
  pt := U.pt.map f
  toV := f.toRingHom.comp U.toV
  continuous_toV := f.continuous_toRingHom.comp U.continuous_toV
  map_plus b := f.map_mem_plus _ (U.map_plus b)
  commutes := by rw [RingHom.comp_assoc, U.commutes, f.commutes]
  coeff := f.toRingHom.comp U.coeff
  cont := f.continuous_toRingHom.comp U.cont
  bounded b hb := f.map_mem_plus _ (U.bounded b hb)
  comm := by rw [RingHom.comp_assoc, U.comm]

/-- The arrow with scalar one from a test to a pulled-back test. -/
@[expose] def pullArrow (Q : Presentation D) (U : X M Q.base)
    (Z : UniformTateTest (𝓞 H)) (f : U.test ⟶ Z) :
    Arrow Q U (pullTest U Z f) :=
  ⟨1, Subgroup.one_mem _, f, rfl, eq_of_heq (integral_point_heq
    (translate_identity (pullTest U Z f).toIntegralLocalTest).symm)⟩

/-- Absorb the scalar of an arrow into its target division point. -/
@[expose] def arrowAsIdentity {Q : Presentation D} {U W : X M Q.base} (f : Arrow Q U W) :
    Arrow ⟨Q.base, ⊥⟩ U (translatedTest f.a W) :=
  ⟨1, Subgroup.one_mem _, f.φ, f.coeff, f.point.trans (eq_of_heq (integral_point_heq
    (translate_identity (translatedTest f.a W).toIntegralLocalTest).symm))⟩

/-- Translate the source and absorb the resulting scalar into the target point. -/
@[expose] def translateArrowToIdentity {Q : Presentation D} {U W : X M Q.base}
    (f : Arrow Q U W) (d e : (D.v.adicCompletion F)ˣ) (he : d * f.a = e) :
    Arrow ⟨Q.base, ⊥⟩ (translatedTest d U) (translatedTest e W) := by
  have hc : f.φ.toRingHom.comp U.toV = W.toV := by
    rw [← U.comm, ← RingHom.comp_assoc, f.coeff]
    exact W.comm
  let j : IntegralLocalTest.Hom U.toIntegralLocalTest (translate D f.a W.toIntegralLocalTest) :=
    ⟨⟨f.φ, f.point⟩, hc⟩
  have hn := translate_natural D d j
  have hp : (translate D d (translate D f.a W.toIntegralLocalTest)).pt =
      (translate D e W.toIntegralLocalTest).pt :=
    eq_of_heq (integral_point_heq ((translate_mul D d f.a W.toIntegralLocalTest).symm.trans
      (congrArg (fun b ↦ translate D b W.toIntegralLocalTest) he)))
  refine ⟨1, Subgroup.one_mem _, f.φ, f.coeff, hn.trans (hp.trans ?_)⟩
  exact eq_of_heq (integral_point_heq
    (translate_identity (translatedTest e W).toIntegralLocalTest).symm)

/-- Include an arrow with trivial scalar in any presentation over the same base. -/
@[expose] def includeIdentity (Q : Presentation D) {U W : X M Q.base}
    (f : Arrow ⟨Q.base, ⊥⟩ U W) : Arrow Q U W :=
  ⟨f.a, (bot_le : (⊥ : Subgroup _) ≤ Q.scalars) f.allowed, f.φ, f.coeff, f.point⟩

/-- The arrow changing just the scalar translate of a test. -/
@[expose] def scalarArrow (Q : Presentation D) (d : (D.v.adicCompletion F)ˣ)
    (hd : d ∈ Q.scalars) (U : X M Q.base) : Arrow Q (translatedTest d U) U :=
  ⟨d, hd, 𝟙 U.test, RingHom.id_comp _, PuncturedTowerPoint.map_id _⟩

/-- A pure scalar arrow fixes the underlying valuation. -/
theorem scalarArrow_comap (Q : Presentation D) (d : (D.v.adicCompletion F)ˣ)
    (hd : d ∈ Q.scalars) (U : X M Q.base) (x : spa U.test.plus) :
    testComap (scalarArrow Q d hd U).φ x = x := testComap_id U.test x

/-- Two compatible points over one test have a common refinement of their translated tests. -/
theorem arrow_point_refinement {Q : Presentation D} {U V W : X M Q.base}
    (f : Arrow Q U V) (h : Arrow Q U W) (x : spa V.test.plus) (y : spa W.test.plus)
    (he : testComap f.φ x = testComap h.φ y) :
    ∃ (Z : X M Q.base) (j : Arrow Q V Z) (k : Arrow Q W Z) (z : spa Z.test.plus),
      testComap j.φ z = x ∧ testComap k.φ z = y := by
  obtain ⟨S, j, k, z, hjk, hx, hy⟩ := uniform_point_amalgamation f.φ h.φ x y he
  let Z := pullTest V S j
  let J := pullArrow Q V S j
  have hcoeff : k.toRingHom.comp W.coeff = Z.coeff := calc
    _ = k.toRingHom.comp (h.φ.toRingHom.comp U.coeff) := congrArg k.toRingHom.comp h.coeff.symm
    _ = j.toRingHom.comp (f.φ.toRingHom.comp U.coeff) :=
      congrArg (fun q : U.test ⟶ S ↦ q.toRingHom.comp U.coeff) hjk.symm
    _ = _ := congrArg j.toRingHom.comp f.coeff
  have hV : j.toRingHom.comp V.toV = Z.toV := rfl
  have hW : k.toRingHom.comp W.toV = Z.toV := by
    rw [← W.comm, ← Z.comm, ← RingHom.comp_assoc, hcoeff]
    rfl
  let j' : IntegralLocalTest.Hom (translatedTest f.a V).toIntegralLocalTest
      (translatedTest f.a Z).toIntegralLocalTest :=
    ⟨⟨j, (translate_natural D f.a (⟨⟨j, rfl⟩, hV⟩ : IntegralLocalTest.Hom
      V.toIntegralLocalTest Z.toIntegralLocalTest))⟩, hV⟩
  have hmaps : (U.pt.map f.φ).map j = (U.pt.map h.φ).map k := by
    rw [← PuncturedTowerPoint.map_comp, ← PuncturedTowerPoint.map_comp, hjk]
  have hpoint : (translatedTest f.a Z).pt = (translatedTest h.a W).pt.map k :=
    j'.map_pt.symm.trans ((congrArg (fun p : PuncturedTowerPoint M.action V.test ↦ p.map j)
      f.point.symm).trans (hmaps.trans (congrArg
        (fun p : PuncturedTowerPoint M.action W.test ↦ p.map k) h.point)))
  let K' : IntegralLocalTest.Hom (translatedTest h.a W).toIntegralLocalTest
      (translatedTest f.a Z).toIntegralLocalTest := ⟨⟨k, hpoint.symm⟩, hW⟩
  have hp := translate_natural D h.a⁻¹ K'
  have hl : translatedTest h.a⁻¹ (translatedTest h.a W) = W := by
    rw [← translatedTest_mul, inv_mul_cancel, translatedTest_one]
  have hr : translatedTest h.a⁻¹ (translatedTest f.a Z) = translatedTest (h.a⁻¹ * f.a) Z :=
    (translatedTest_mul _ _ _).symm
  have hp' : W.pt.map k = (translatedTest (h.a⁻¹ * f.a) Z).pt := by
    have h1 : (translatedTest h.a⁻¹ (translatedTest h.a W)).pt = W.pt :=
      eq_of_heq (integral_point_heq (congrArg X.toIntegralLocalTest hl))
    have h2 : (translatedTest h.a⁻¹ (translatedTest f.a Z)).pt =
        (translatedTest (h.a⁻¹ * f.a) Z).pt :=
      eq_of_heq (integral_point_heq (congrArg X.toIntegralLocalTest hr))
    exact (congrArg (fun p ↦ p.map k) h1.symm).trans (hp.trans h2)
  exact ⟨Z, J, ⟨h.a⁻¹ * f.a, Q.scalars.mul_mem (Q.scalars.inv_mem h.allowed) f.allowed,
    k, hcoeff, hp'⟩, z, hx, hy⟩

/-- Two test points have a common refinement if they pull back from one point. -/
@[expose] def CommonRefinement (Q : Presentation D) {U W : X M Q.base}
    (x : spa U.test.plus) (y : spa W.test.plus) : Prop :=
  ∃ (Z : X M Q.base) (f : Arrow Q U Z) (h : Arrow Q W Z) (z : spa Z.test.plus),
    testComap f.φ z = x ∧ testComap h.φ z = y

/-- Identity arrows give a common refinement of a point with itself. -/
theorem commonRefinement_refl (Q : Presentation D) (U : X M Q.base)
    (x : spa U.test.plus) : CommonRefinement Q x x := by
  obtain ⟨f, _, hf⟩ := (arrow_laws (Q := Q) U).1
  exact ⟨U, f, f, x, hf ▸ testComap_id U.test x, hf ▸ testComap_id U.test x⟩

/-- Common refinement is symmetric. -/
theorem commonRefinement_symm {Q : Presentation D} {U W : X M Q.base}
    {x : spa U.test.plus} {y : spa W.test.plus} (h : CommonRefinement Q x y) :
    CommonRefinement Q y x := by
  obtain ⟨Z, f, g, z, hx, hy⟩ := h
  exact ⟨Z, g, f, z, hy, hx⟩

/-- Amalgamation of compatible points makes common refinement transitive. -/
theorem commonRefinement_trans {Q : Presentation D} {U V W : X M Q.base}
    {x : spa U.test.plus} {y : spa V.test.plus} {z : spa W.test.plus}
    (h₁ : CommonRefinement Q x y) (h₂ : CommonRefinement Q y z) : CommonRefinement Q x z := by
  obtain ⟨S, f, g, s, hx, hy⟩ := h₁
  obtain ⟨S', f', g', s', hy', hz⟩ := h₂
  obtain ⟨Z, j, k, w, hw₁, hw₂⟩ := arrow_point_refinement g f' s s' (hy.trans hy'.symm)
  obtain ⟨l, _, hl⟩ := (arrow_laws (Q := Q) U).2 f j
  obtain ⟨m, _, hm⟩ := (arrow_laws (Q := Q) W).2 g' k
  refine ⟨Z, l, m, w, ?_, ?_⟩
  · rw [hl, testComap_comp, hw₁, hx]
  · rw [hm, testComap_comp, hw₂, hz]

/-- An arrow identifies a point with its pullback in the common-refinement relation. -/
theorem commonRefinement_arrow {Q : Presentation D} {U W : X M Q.base}
    (f : Arrow Q U W) (x : spa W.test.plus) : CommonRefinement Q (testComap f.φ x) x := by
  obtain ⟨h, _, hh⟩ := (arrow_laws (Q := Q) W).1
  exact ⟨W, f, h, x, rfl, hh ▸ testComap_id W.test x⟩

section SmallQuotient

-- Use a small set of representatives of a relation on a possibly large type.
/-- A small set meeting every equivalence class presents the quotient in the small universe. -/
theorem quotient_from_cover {P : Type*} {S : Type} (r : P → P → Prop)
    (hr : Equivalence r) (ι : S → P) (hc : ∀ p, ∃ s, r (ι s) p) :
    ∃ (Q : Type) (π : P → Q), Function.Surjective π ∧
      (∀ p q, π p = π q ↔ r p q) ∧ ∀ p, ∃ s, π (ι s) = π p := by
  classical
  let rel : Setoid S := ⟨fun x y ↦ r (ι x) (ι y),
    ⟨fun x ↦ hr.refl _, fun h ↦ hr.symm h, fun h h' ↦ hr.trans h h'⟩⟩
  let π (p : P) : Quotient rel := Quotient.mk rel (hc p).choose
  have hπ (p q) : π p = π q ↔ r p q := by
    constructor
    · intro h
      exact hr.trans (hr.symm (hc p).choose_spec)
        (hr.trans (Quotient.exact h) (hc q).choose_spec)
    · intro h
      exact Quotient.sound (hr.trans (hc p).choose_spec (hr.trans h (hr.symm (hc q).choose_spec)))
  refine ⟨Quotient rel, π, ?_, hπ, fun p ↦ ⟨(hc p).choose, (hπ _ _).mpr (hc p).choose_spec⟩⟩
  intro z
  obtain ⟨s, rfl⟩ := Quotient.mk_surjective z
  exact ⟨ι s, Quotient.sound (hc (ι s)).choose_spec⟩

end SmallQuotient

section OrderedGroup

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

private theorem rational_cross {m n : ℕ} (hn : 0 < n) :
    let q : ℚ := m / n
    q.num.toNat * n = m * q.den := by
  dsimp only
  let q : ℚ := m / n
  have hq : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have he : (q.num : ℚ) / q.den = (m : ℚ) / n := Rat.num_div_den q
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := (div_eq_div_iff hd hn').mp he
  have hcast : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum
  change q.num.toNat * n = m * q.den
  exact_mod_cast (show (q.num.toNat : ℚ) * n = (m : ℚ) * q.den from by rw [hcast]; exact h)

private theorem lower_rational_iff (t π : Γ) {m n : ℕ} (hn : 0 < n) :
    let q : ℚ := m / n
    π ^ q.den ≤ t ^ q.num.toNat ↔ π ^ n ≤ t ^ m := by
  dsimp only
  let q : ℚ := m / n
  change π ^ q.den ≤ t ^ q.num.toNat ↔ π ^ n ≤ t ^ m
  have h : q.num.toNat * n = m * q.den := rational_cross (m := m) hn
  constructor
  · intro he
    apply (pow_le_pow_iff_left₀ zero_le zero_le q.den_nz).mp
    have hp := pow_le_pow_left₀ zero_le he n
    rw [← pow_mul, ← pow_mul, h, Nat.mul_comm q.den n] at hp
    simpa only [pow_mul] using hp
  · intro he
    apply (pow_le_pow_iff_left₀ zero_le zero_le hn.ne').mp
    have hp := pow_le_pow_left₀ zero_le he q.den
    rw [← pow_mul, ← pow_mul, ← h, Nat.mul_comm n q.den] at hp
    simpa only [pow_mul] using hp

private theorem upper_rational_iff (t π : Γ) {m n : ℕ} (hn : 0 < n) :
    let q : ℚ := m / n
    t ^ q.num.toNat ≤ π ^ q.den ↔ t ^ m ≤ π ^ n := by
  dsimp only
  let q : ℚ := m / n
  change t ^ q.num.toNat ≤ π ^ q.den ↔ t ^ m ≤ π ^ n
  have h : q.num.toNat * n = m * q.den := rational_cross (m := m) hn
  constructor
  · intro he
    apply (pow_le_pow_iff_left₀ zero_le zero_le q.den_nz).mp
    have hp := pow_le_pow_left₀ zero_le he n
    rw [← pow_mul, ← pow_mul, h, Nat.mul_comm q.den n] at hp
    simpa only [pow_mul] using hp
  · intro he
    apply (pow_le_pow_iff_left₀ zero_le zero_le hn.ne').mp
    have hp := pow_le_pow_left₀ zero_le he q.den
    rw [← pow_mul, ← pow_mul, ← h, Nat.mul_comm n q.den] at hp
    simpa only [pow_mul] using hp

/-- Cofinality of the powers of two values gives a rational band of relative width less than q. -/
theorem exists_small_bounds (q : ℕ) (hq : 1 < q) (t π : Γ)
    (ht₀ : 0 < t) (ht : t < 1)
    (h1 : ∃ n : ℕ, π ^ n < t ^ 2) (h2 : ∀ n : ℕ, ∃ m : ℕ, t ^ m < π ^ n) :
    ∃ l r : ℚ, 0 < l ∧ l < r ∧ r < q * l ∧
      π ^ l.den ≤ t ^ l.num.toNat ∧ t ^ r.num.toNat ≤ π ^ r.den := by
  obtain ⟨n, hn⟩ := h1
  have hn₀ : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hn
    exact (not_lt_of_ge (pow_le_one₀ ht₀.le ht.le)) hn
  let P (m : ℕ) := t ^ m ≤ π ^ n
  have hP : ∃ m, P m := by obtain ⟨m, hm⟩ := h2 n; exact ⟨m, hm.le⟩
  classical
  let m := Nat.find hP
  have hm : t ^ m ≤ π ^ n := Nat.find_spec hP
  have hm₂ : 2 < m := by
    by_contra! h
    have hh := (pow_le_pow_iff_right_of_lt_one₀ ht₀ ht).mpr h
    exact (hn.trans_le hh).not_ge hm
  have hm' : π ^ n ≤ t ^ (m - 1) :=
    le_of_not_ge (Nat.find_min hP (Nat.sub_lt (by omega) (by decide)))
  let l : ℚ := (↑(m - 1) : ℚ) / n
  let r : ℚ := (m : ℚ) / n
  have hnl : (0 : ℚ) < n := by exact_mod_cast hn₀
  have hml : 0 < m - 1 := by omega
  refine ⟨l, r, div_pos (by exact_mod_cast hml) hnl, ?_, ?_,
    (lower_rational_iff t π hn₀).mpr hm', (upper_rational_iff t π hn₀).mpr hm⟩
  · exact div_lt_div_of_pos_right (by exact_mod_cast (Nat.sub_lt (by omega : 0 < m) (by decide : 0 < 1))) hnl
  · dsimp only [l, r]
    rw [← mul_div_assoc]
    apply div_lt_div_of_pos_right _ hnl
    exact_mod_cast (show m < q * (m - 1) from by
      have hq' : 2 ≤ q := hq
      have hmul := Nat.mul_le_mul_right (m - 1) hq'
      omega)

/-- A positive integral power of q separates the lower and upper bounds of a small band. -/
theorem small_bounds_disjoint (q : ℕ) (hq : 1 < q) {l r : ℚ}
    (hl : 0 < l) (hr : l < r) (hs : r < q * l)
    {t π : Γ} (ht₀ : 0 < t) (ht : t < 1) {j : ℕ} (hj : 0 < j)
    (h₁ : π ^ l.den ≤ (t ^ q ^ j) ^ l.num.toNat)
    (h₂ : t ^ r.num.toNat ≤ π ^ r.den) : False := by
  have h : t ^ (r.num.toNat * l.den) ≤ t ^ (q ^ j * l.num.toNat * r.den) := by
    have h₁' := pow_le_pow_left₀ zero_le h₁ r.den
    have h₂' := pow_le_pow_left₀ zero_le h₂ l.den
    rw [← pow_mul, ← pow_mul, ← pow_mul] at h₁'
    rw [← pow_mul, ← pow_mul, mul_comm r.den l.den] at h₂'
    exact h₂'.trans (by simpa only [Nat.mul_assoc] using h₁')
  have h' := (pow_le_pow_iff_right_of_lt_one₀ ht₀ ht).mp h
  have hqle : q ≤ q ^ j := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ j := Nat.pow_le_pow_right (by omega) hj
  have hl' : 0 ≤ l.num := Rat.num_nonneg.mpr hl.le
  have hr' : 0 ≤ r.num := Rat.num_nonneg.mpr (hl.trans hr).le
  have hden₁ : (0 : ℚ) < l.den := by exact_mod_cast l.den_pos
  have hden₂ : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have hs' : (q : ℚ) * l ≤ (q ^ j : ℕ) * l := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqle) hl.le
  have hrat : r < (q ^ j : ℕ) * l := hs.trans_le hs'
  rw [← Rat.num_div_den r, ← Rat.num_div_den l, ← mul_div_assoc] at hrat
  have hc := (div_lt_div_iff₀ hden₂ hden₁).mp hrat
  have hnat : r.num.toNat * l.den < q ^ j * l.num.toNat * r.den := by
    exact_mod_cast (show (r.num.toNat : ℚ) * l.den < (q ^ j : ℕ) * (l.num.toNat : ℚ) * r.den from by
      have hrl : (r.num.toNat : ℚ) = (r.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hr'
      have hll : (l.num.toNat : ℚ) = (l.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hl'
      rw [hrl, hll]
      exact hc)
  exact (not_lt_of_ge h') hnat

end OrderedGroup

end Masullo.PartIV.Chapter1.IntermediateQuotient.AtlasTools
