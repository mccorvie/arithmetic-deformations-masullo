module

public import Masullo.PartIV.Chapter1.LocalCompletionQuotients
import Masullo.PartIV.Chapter1.LocalCompletionComparison_GenericCompletion_Imports

/-! Base change of a uniform Tate test to the completed algebraic closure.
We complete the algebraic tensor product using the integral closure of
the original plus ring. This also detects the original topology. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion.GenericDescent

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory
open TauCeti Filter Topology Huber
open UniformSpace (Completion)
open scoped TensorProduct

universe u

-- Adapt the principal topology construction of IntermediateQuotientGeometry_AtlasTools
-- to retain the inducing property on the original test.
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


variable {B : Type u} [CommRing B]

private theorem inducing_of_principal_basis {C : Type u} [CommRing C]
    [TopologicalSpace C] [IsTopologicalRing C] (U : UniformTateTest B)
    (Q : Subring C) (e : U.carrier →+* C) (u : U.carrierˣ)
    (hu : IsTopologicallyNilpotent (u : U.carrier))
    (hQ : ∀ a, e a ∈ Q ↔ a ∈ U.plus)
    (h : (nhds (0 : C)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (principalNhd Q (u.map e.toMonoidHom) n : Set C))) : IsInducing e := by
  have he := continuous_of_principal_basis U.plus Q e u U.isOpen_plus (fun a ↦ (hQ a).mpr) h
  apply IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr
  refine le_antisymm (map_le_iff_le_comap.mp (by simpa only [Tendsto, map_zero] using he.tendsto 0)) ?_
  intro S hS
  have hb : Huber.IsBounded (U.plus : Set U.carrier) :=
    (IsUniform.isBounded_powerBoundedSubring (A := U.carrier)).subset U.le_powerBounded
  obtain ⟨n, hn⟩ := hb.exists_pow_mul_subset hu hS
  refine (h.comap e).mem_iff.mpr ⟨n, trivial, fun x hx ↦ ?_⟩
  let v := u ^ n
  obtain ⟨b, hb', hbx⟩ := (mem_principalNhd Q (u.map e.toMonoidHom)).mp hx
  have heq : e (v : U.carrier) * b = e x := by rw [Units.val_pow_eq_pow_val, map_pow]; exact hbx
  have hv : (↑v⁻¹ : U.carrier) * x ∈ U.plus := by
    apply (hQ _).mp
    rw [map_mul, ← heq, ← mul_assoc, ← map_mul, v.inv_mul, map_one, one_mul]
    exact hb'
  exact hn ⟨_, rfl, _, hv, v.mul_inv_cancel_left x⟩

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

private theorem principal_completion {A : Type u} [CommRing A]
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
      ∀ (U : UniformTateTest B) (e : U.carrier →+* A) (u : U.carrierˣ),
        IsTopologicallyNilpotent (u : U.carrier) → u.map e.toMonoidHom = q →
          (∀ a, e a ∈ P ↔ a ∈ U.plus) → IsClosedEmbedding (ρ.comp e) := by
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
  · intro U e u hu hq he
    have hi := inducing_of_principal_basis U P e u hu he (hq.symm ▸ basis.hasBasis_nhds_zero)
    have h : IsInducing (ρ.comp e) := (Completion.isUniformInducing_coe A).isInducing.comp hi
    have hw : IsUniformEmbedding (ρ.comp e) :=
      ⟨AddMonoidHom.isUniformInducing_of_isInducing h, h.injective⟩
    exact hw.isClosedEmbedding

section Coefficients

open ValuativeRel

-- Pulling the norm back from the given realization of the completion
-- gives an extension of the base valuation.
private theorem integral_of_bound {K L C R : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [CommRing R] [Algebra R K] [Algebra R L] [IsScalarTower R K L]
    (hR : (valuation K).Integers R) [NormedField C] [IsUltrametricDist C]
    (j : L →+* C) (hj : ∀ x, ‖j (algebraMap K L x)‖ ≤ 1 ↔ valuation K x ≤ 1)
    (x : L) (hx : ‖j x‖ ≤ 1) : IsIntegral R x := by
  let v := NormedField.valuation.comap j
  have hle (y : L) : v y ≤ 1 ↔ ‖j y‖ ≤ 1 := by
    simp only [v, Valuation.comap_apply, NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnNorm]
  have hv : (v.comap (algebraMap K L)).IsEquiv (valuation K) :=
    Valuation.isEquiv_of_val_le_one fun y ↦ (hle _).trans (hj y)
  let _ := ValuativeRel.ofValuation v
  have : ValuativeExtension K L := by
    refine ⟨fun {a b} ↦ ?_⟩
    exact hv _ _ |>.trans (valuation K |>.vle_iff_le).symm
  have := Valuation.Compatible.ofValuation v
  exact (hR.isIntegral_iff_valuation_le_one x).mpr
    ((valuation L).vle_one_iff.mp (v.vle_one_iff.mpr ((hle x).mpr hx)))

private theorem extend_coeff {L C : Type u} [Field L] [NormedField C] [IsUltrametricDist C]
    (j : L →+* C) (hd : DenseRange j) (Z : UniformTateTest B)
    (f : L →+* Z.carrier)
    (h : ∀ b, ‖j b‖ ≤ 1 → f b ∈ Z.plus)
    (hc : ∀ [TopologicalSpace L] [IsTopologicalRing L],
      IsOpen (((normedFieldPlus C).comap j) : Set L) → Continuous f) :
    ∃ g : C →+* Z.carrier, Continuous g ∧ (∀ x ∈ normedFieldPlus C, g x ∈ Z.plus) ∧
      ∀ x, g (j x) = f x := by
  let _ := UniformSpace.comap j (inferInstance : UniformSpace C)
  have hj : IsUniformInducing j := ⟨rfl⟩
  have : IsUniformAddGroup L :=
    ⟨hj.uniformContinuous_iff.mpr (by
      simp only [Function.comp_def, map_sub]
      exact (hj.uniformContinuous.comp uniformContinuous_fst).sub
        (hj.uniformContinuous.comp uniformContinuous_snd))⟩
  have : IsTopologicalRing L := by
    have hm : ContinuousMul L := ⟨hj.isInducing.continuous_iff.mpr (by
      simp only [Function.comp_def, map_mul]
      exact (hj.isInducing.continuous.comp continuous_fst).mul
        (hj.isInducing.continuous.comp continuous_snd))⟩
    exact { toContinuousMul := hm }
  have hf := hc ((normedFieldPlus_isOpen C).preimage hj.isInducing.continuous)
  have hu : UniformContinuous f := uniformContinuous_of_continuousAt_zero f hf.continuousAt
  let g := IsDenseInducing.extendRingHom hj hd hu
  have hg : Continuous g := IsDenseInducing.continuous_extendRingHom hj hd hu
  have he : ∀ x, g (j x) = f x := IsDenseInducing.extendRingHom_eq hj hd hu
  refine ⟨g, hg, ?_, he⟩
  intro x hx
  have ho := normedFieldPlus_isOpen C
  have hz := Z.plus.toAddSubgroup.isClosed_of_isOpen Z.isOpen_plus
  refine hd.induction_on x (p := fun y ↦ y ∈ normedFieldPlus C → g y ∈ Z.plus) ?_ ?_ hx
  · simp only [imp_iff_not_or]
    exact ho.isClosed_compl.union (hz.preimage hg)
  · intro y hy
    rw [he]
    exact h y hy

end Coefficients

section Tensor

open Algebra.TensorProduct IntermediateQuotient.AtlasTools

variable {K L C : Type u} [Field K] [Field L] [Algebra K L]
  [NormedField C] [IsUltrametricDist C]

private theorem tensor_extension (U Z W : UniformTateTest B) [Algebra K U.carrier]
    (ρ : U.carrier ⊗[K] L →+* Z.carrier)
    (P : Subring (U.carrier ⊗[K] L)) (u : U.carrierˣ)
    (hu : IsTopologicallyNilpotent (u : U.carrier))
    (hP : ∀ x ∈ P, (includeLeftRingHom.comp U.plus.subtype).IsIntegralElem x)
    (hl : ∀ (φ : U.carrier ⊗[K] L →+* W.carrier),
      IsTopologicallyNilpotent (φ (includeLeftRingHom (u : U.carrier))) →
      (∀ x ∈ P, φ x ∈ W.plus) →
      φ.comp (includeLeftRingHom.comp U.algebraMapB) = W.algebraMapB →
      ∃ f : Z ⟶ W, f.toRingHom.comp ρ = φ)
    (f : U ⟶ W) (k : L →+* W.carrier)
    (hk : k.comp (algebraMap K L) = f.toRingHom.comp (algebraMap K U.carrier)) :
    ∃ g : Z ⟶ W, (g.toRingHom.comp ρ).comp includeLeftRingHom = f.toRingHom ∧
      (g.toRingHom.comp ρ).comp includeRight.toRingHom = k := by
  let _ := (f.toRingHom.comp (algebraMap K U.carrier)).toAlgebra
  let i : U.carrier →ₐ[K] W.carrier := { f.toRingHom with commutes' := fun _ ↦ rfl }
  let j : L →ₐ[K] W.carrier := { k with commutes' := RingHom.congr_fun hk }
  let φ := (lift i j (fun _ _ ↦ Commute.all _ _)).toRingHom
  have he : φ.comp includeLeftRingHom = f.toRingHom := by
    ext x
    simp only [φ, RingHom.comp_apply, includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, lift_tmul, map_one, mul_one]
    rfl
  have hp (x) (hx : x ∈ P) : φ x ∈ W.plus := by
    let k' := f.toRingHom.restrict U.plus W.plus f.map_mem_plus
    apply W.isIntegrallyClosed_plus
    have he' : W.plus.subtype.comp k' = φ.comp (includeLeftRingHom.comp U.plus.subtype) := by
      rw [← RingHom.comp_assoc, he]
      rfl
    apply RingHom.IsIntegralElem.of_comp (f := k') (g := W.plus.subtype)
    rw [he']
    exact (hP x hx).map φ
  obtain ⟨g, hg⟩ := hl φ (by rw [← RingHom.comp_apply, he]; exact hu.map f.continuous_toRingHom)
    hp (by rw [← RingHom.comp_assoc, he]; exact f.commutes)
  refine ⟨g, by rw [hg, he], ?_⟩
  rw [hg]
  ext x
  simp only [φ, RingHom.comp_apply, includeRight_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, lift_tmul, map_one, one_mul]
  rfl

private theorem tensor_completion (U : UniformTateTest B) [Algebra K U.carrier]
    (j : L →+* C) (hd : DenseRange j) (u : Kˣ)
    (hu : IsTopologicallyNilpotent (algebraMap K U.carrier (u : K)))
    (hv : IsTopologicallyNilpotent (j (algebraMap K L (u : K))))
    (hb : ∀ x, ‖j x‖ ≤ 1 →
      ((includeLeftRingHom : U.carrier →+* U.carrier ⊗[K] L).comp U.plus.subtype).IsIntegralElem
        (includeRight (R := K) x)) :
    ∃ (Z : UniformTateTest B) (i : U ⟶ Z) (c : C →+* Z.carrier),
      Continuous c ∧ (∀ x ∈ normedFieldPlus C, c x ∈ Z.plus) ∧
      (c.comp j).comp (algebraMap K L) = i.toRingHom.comp (algebraMap K U.carrier) ∧
      IsClosedEmbedding i.toRingHom ∧
      (∀ P : Subring Z.carrier, IsClosed (P : Set Z.carrier) →
        (∀ x, i.toRingHom x ∈ P) → (∀ y, c (j y) ∈ P) → ∀ z, z ∈ P) ∧
      ∀ (W : UniformTateTest B) (f : U ⟶ W) (k : L →+* W.carrier),
        k.comp (algebraMap K L) = f.toRingHom.comp (algebraMap K U.carrier) →
        ∃ g : Z ⟶ W, i ≫ g = f ∧ g.toRingHom.comp (c.comp j) = k := by
  let l : U.carrier →+* U.carrier ⊗[K] L := includeLeftRingHom
  let r : L →+* U.carrier ⊗[K] L := includeRight.toRingHom
  let _ := (l.comp U.plus.subtype).toAlgebra
  let P := (integralClosure U.plus (U.carrier ⊗[K] L)).toSubring
  let Q := (normedFieldPlus C).comap j
  let v := u.map (algebraMap K U.carrier).toMonoidHom
  let w := u.map (algebraMap K L).toMonoidHom
  let q := v.map l.toMonoidHom
  have he : l.comp (algebraMap K U.carrier) = r.comp (algebraMap K L) :=
    includeLeftRingHom_comp_algebraMap
  have hl (x) : l x ∈ P ↔ x ∈ U.plus := by
    refine ⟨fun hx ↦ U.isIntegrallyClosed_plus x (RingHom.IsIntegralElem.of_map
      (g := l) ?_ hx), fun hx ↦ isIntegral_algebraMap (R := U.plus) (x := ⟨x, hx⟩)⟩
    exact includeLeft_injective (S := K) (algebraMap K L).injective
  have hr (x) (hx : x ∈ Q) : r x ∈ P := hb x hx
  have hU := U.mem_plus_of_isTopologicallyNilpotent hu
  have hc (x : U.carrier ⊗[K] L) : ∃ n : ℕ, (q : U.carrier ⊗[K] L) ^ n * x ∈ P := by
    obtain ⟨n, hn⟩ := tensor_cofinal U.plus Q u hU (fun y ↦ by
      obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hu
        (U.isOpen_plus.mem_nhds U.plus.zero_mem) y
      exact ⟨n, by rwa [mul_comm] at hn⟩) (fun y ↦ by
      obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hv
        ((normedFieldPlus_isOpen C).mem_nhds (normedFieldPlus C).zero_mem) (j y)
      exact ⟨n, Subring.mem_comap.mpr (by rwa [map_mul, map_pow, mul_comm])⟩) x
    exact ⟨n, sup_le (Subring.map_le_iff_le_comap.mpr fun a ↦ (hl a).mpr)
      (Subring.map_le_iff_le_comap.mpr hr) hn⟩
  have hI (a) (ha : IsIntegral P a) : a ∈ P :=
    isIntegral_trans (R := U.plus) (A := integralClosure U.plus (U.carrier ⊗[K] L)) a ha
  obtain ⟨Z, ρ, hρ, hD, hp, hcont, hext, hclosed⟩ :=
    principal_completion P q ((hl _).mpr hU) hc hI (l.comp U.algebraMapB)
      (fun a ↦ (hl _).mpr (U.map_mem_plus a))
  have hi := hclosed U l v hu rfl hl
  let i : U ⟶ Z := ⟨ρ.comp l, hi.continuous, fun a ha ↦ hp _ ((hl a).mpr ha),
    (RingHom.comp_assoc _ _ _).trans hρ⟩
  obtain ⟨c, hcc, hcp, hce⟩ := extend_coeff j hd Z (ρ.comp r) (fun a ha ↦ hp _ (hr a ha))
    (fun ho ↦ hcont Q r w ho (Units.ext (RingHom.congr_fun he (u : K)).symm) hr)
  have hcr : c.comp j = ρ.comp r := RingHom.ext hce
  refine ⟨Z, i, c, hcc, hcp, ?_, hi, ?_, ?_⟩
  · rw [hcr, RingHom.comp_assoc, ← he]
    rfl
  · intro S hS hl' hr' z
    apply hS.closure_subset_iff.mpr _ (hD z)
    rintro _ ⟨x, rfl⟩
    change ρ x ∈ S
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have heq : a ⊗ₜ[K] b = l a * r b := by
        simp only [l, r, includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          includeRight_apply, tmul_mul_tmul, mul_one, one_mul]
      rw [heq, map_mul]
      exact S.mul_mem (hl' a) (hce b ▸ hr' b)
    | add _ _ h k => rw [map_add]; exact S.add_mem h k
  · intro W f k hk
    obtain ⟨g, hg, hk'⟩ := tensor_extension U Z W ρ P v hu (fun _ hx ↦ hx) (hext W) f k hk
    exact ⟨g, UniformTateTest.Hom.ext hg, hcr.symm ▸ hk'⟩

end Tensor

section Tests

open Algebra.TensorProduct ValuativeRel

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "L" => AlgebraicClosure K

variable (A : ClosureData D) (U : X M (generic D))

private theorem integral_coeff :
    letI : Algebra K U.test.carrier := U.coeff.toAlgebra
    ∀ x, ‖A.emb x‖ ≤ 1 →
      ((includeLeftRingHom : U.test.carrier →+* U.test.carrier ⊗[K] L).comp
        U.test.plus.subtype).IsIntegralElem (includeRight (R := K) x) := by
  let _ : Algebra K U.test.carrier := U.coeff.toAlgebra
  intro x hx
  have h : IsIntegral V x := by
    refine integral_of_bound D.w.w.valuation_integers_adicCompletionIntegers A.emb ?_ _ hx
    intro y
    rw [← RingHom.comp_apply, A.extendsK, A.bounded,
      ← (Valued.v : Valuation K _).vle_one_iff, (valuation K).vle_one_iff]
  let v : V →+* U.test.plus := U.toV.codRestrict U.test.plus U.map_plus
  let i : U.test.carrier →+* U.test.carrier ⊗[K] L := includeLeftRingHom
  let j : L →+* U.test.carrier ⊗[K] L := includeRight.toRingHom
  apply RingHom.IsIntegralElem.of_comp (f := v) (g := i.comp U.test.plus.subtype)
  have he : (i.comp U.test.plus.subtype).comp v = j.comp (algebraMap V L) := by
    show i.comp U.toV = (j.comp (algebraMap K L)).comp (algebraMap V K)
    rw [← show i.comp (algebraMap K U.test.carrier) = j.comp (algebraMap K L) from
      includeLeftRingHom_comp_algebraMap, RingHom.comp_assoc]
    exact congrArg i.comp U.comm.symm
  rw [he]
  exact RingHom.IsIntegralElem.map h j

/-- The completed extension of one arithmetic test, including the universal
property for maps whose coefficient homomorphism is only given on K-algebraic
elements. This allows arbitrary Galois translates. -/
theorem complete_test :
    ∃ (Z : UniformTateTest (𝓞 H)) (i : U.test ⟶ Z) (j : A.C →+* Z.carrier),
      Continuous j ∧ (∀ x ∈ normedFieldPlus A.C, j x ∈ Z.plus) ∧
      j.comp A.inc = i.toRingHom.comp U.coeff ∧
      IsClosedEmbedding i.toRingHom ∧
      (∀ P : Subring Z.carrier, IsClosed (P : Set Z.carrier) →
        (∀ x, i.toRingHom x ∈ P) → (∀ y, j (A.emb y) ∈ P) → ∀ z, z ∈ P) ∧
      ∀ (W : UniformTateTest (𝓞 H)) (f : U.test ⟶ W) (k : L →+* W.carrier),
        k.comp (algebraMap K L) = f.toRingHom.comp U.coeff →
        ∃ g : Z ⟶ W, i ≫ g = f ∧ g.toRingHom.comp (j.comp A.emb) = k := by
  let _ : Algebra K U.test.carrier := U.coeff.toAlgebra
  have hπ : (D.w.π : K) ≠ 0 := Valued.v.ne_zero_iff.mp (D.w.uniformizer ▸ WithZero.exp_ne_zero)
  let u : Kˣ := Units.mk0 D.w.π hπ
  have hn : IsTopologicallyNilpotent (u : K) :=
    Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le
  have hv : IsTopologicallyNilpotent (A.emb (algebraMap K L (u : K))) := by
    rw [← RingHom.comp_apply, A.extendsK]
    exact hn.map A.topology.continuous
  obtain ⟨Z, i, j, hj, hp, he, hi, hd, hl⟩ :=
    tensor_completion U.test A.emb A.dense u (hn.map U.cont) hv (integral_coeff A U)
  rw [RingHom.comp_assoc, A.extendsK] at he
  exact ⟨Z, i, j, hj, hp, he, hi, hd, hl⟩

end Tests

end Masullo.PartIV.Chapter1.LocalCompletion.GenericDescent
