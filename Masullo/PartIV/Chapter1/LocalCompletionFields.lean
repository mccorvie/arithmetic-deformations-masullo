module

public import Masullo.PartIV.Chapter1.LocalCompletionScalars
import Masullo.PartIV.Chapter1.LocalCompletionFields_Imports

/-! Complete IV.1.6 (2026-12-13), coefficients and residue action (pp. 390–394). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}

variable (D : Place g)

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "GK" => Gal(AlgebraicClosure K / K)
local notation "Gk" => Gal(AlgebraicClosure k / k)

/-- Paper: Complete IV.1.6.1 and IV.1.6.4, pp. 391, 393. A realization of
C = completion of an algebraic closure of K, with an identification of its
residue field with the chosen algebraic closure of k. -/
structure ClosureData where
  C : Type u
  [normed : NormedField C]
  [ultra : IsUltrametricDist C]
  [complete : CompleteSpace C]
  [closed : IsAlgClosed C]
  emb : AlgebraicClosure K →+* C
  dense : DenseRange emb
  inc : K →+* C
  extendsK : emb.comp (algebraMap K (AlgebraicClosure K)) = inc
  topology : Topology.IsEmbedding inc
  bounded : ∀ x, ‖inc x‖ ≤ 1 ↔ Valued.v x ≤ 1
  integers : V →+* normedFieldPlus C
  over : (normedFieldPlus C).subtype.comp integers = inc.comp (D.w.w.adicCompletionIntegers H).subtype
  red : normedFieldPlus C →+* AlgebraicClosure k
  surj : Function.Surjective red
  kernel : ∀ x, red x = 0 ↔ ‖(x : C)‖ < 1
  residue : red.comp integers = (algebraMap k (AlgebraicClosure k)).comp (IsLocalRing.residue V)

attribute [instance] ClosureData.normed ClosureData.ultra ClosureData.complete ClosureData.closed

section

open ValuativeRel IsLocalRing
open scoped NormedField

private theorem integral_integer_map (B L : Type*) [Field B] [ValuativeRel B]
    [TopologicalSpace B] [IsNonarchimedeanLocalField B] [Field L] [Algebra B L]
    [Algebra.IsAlgebraic B L] [ValuativeRel L] [ValuativeExtension B L] :
    (algebraMap 𝒪[B] 𝒪[L]).IsIntegral := by
  intro x
  apply RingHom.IsIntegralElem.of_map (g := algebraMap 𝒪[L] L)
    (FaithfulSMul.algebraMap_injective _ _)
  rw [← IsScalarTower.algebraMap_eq 𝒪[B] 𝒪[L] L]
  exact ((Valuation.integer.integers (valuation B)).isIntegral_iff_valuation_le_one
    (x : L)).2 x.property

private theorem normed_residue_isAlgClosed (L : Type*) [NormedField L] [IsUltrametricDist L]
    [IsAlgClosed L] : IsAlgClosed (ResidueField (Valued.integer L)) := by
  let R := Valued.integer L
  have hi : Function.Injective (algebraMap R L) := FaithfulSMul.algebraMap_injective _ _
  refine IsAlgClosed.of_exists_root _ fun p hp hirr ↦ ?_
  have hl : p ∈ Polynomial.lifts (residue R) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun _ ↦ residue_surjective _
  obtain ⟨q, hq, hdeg, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
  have hpos : 0 < q.natDegree := hdeg.symm ▸ hirr.natDegree_pos
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero L q
    (Polynomial.degree_ne_of_natDegree_ne hpos.ne')
  let z : R := ⟨x, (Valuation.integer.integers _).mem_of_integral ⟨q, hmon, hx⟩⟩
  have hz : q.eval z = 0 := hi (by
    rw [map_zero, ← Polynomial.eval₂_at_apply]
    exact hx)
  exact ⟨residue R z, by rw [← hq, Polynomial.eval_map, Polynomial.eval₂_hom, hz, map_zero]⟩

-- If the integral extension T of R already represents every residue of S,
-- the residue field of S is algebraic over that of R.
private theorem exists_reduction_of_integral {R T S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing T] [CommRing S] [IsLocalRing S] [IsAlgClosed (ResidueField S)]
    (f : R →+* T) (b : T →+* S) [IsLocalHom (b.comp f)] (hf : f.IsIntegral)
    (hb : Function.Surjective ((residue S).comp b)) :
    ∃ red : S →+* AlgebraicClosure (ResidueField R), Function.Surjective red ∧
      (∀ x, red x = 0 ↔ residue S x = 0) ∧
      red.comp (b.comp f) = (algebraMap _ _).comp (residue R) := by
  let r := ResidueField.map (b.comp f)
  have hr : r.IsIntegral := by
    apply RingHom.IsIntegral.tower_top (residue R)
    have he : r.comp (residue R) = ((residue S).comp b).comp f :=
      RingHom.ext (ResidueField.map_residue (b.comp f))
    rw [he]
    exact RingHom.IsIntegral.trans _ _ hf (RingHom.isIntegral_of_surjective _ hb)
  let : Algebra (ResidueField R) (ResidueField S) := r.toAlgebra
  have : Algebra.IsIntegral (ResidueField R) (ResidueField S) := ⟨hr⟩
  have : IsAlgClosure (ResidueField R) (ResidueField S) := ⟨inferInstance, inferInstance⟩
  let e := IsAlgClosure.equiv (ResidueField R) (ResidueField S) (AlgebraicClosure (ResidueField R))
  refine ⟨e.toRingHom.comp (residue S), e.surjective.comp residue_surjective,
    fun x ↦ map_eq_zero_iff e e.injective, RingHom.ext fun x ↦ ?_⟩
  exact (congrArg e (ResidueField.map_residue (b.comp f) x).symm).trans
    (e.commutes (residue R x))

-- Work with an abstract C so that Valued.integer uses the valuation induced by its norm.
private theorem normed_residue_maps {R L C : Type*} [CommRing R] [IsLocalRing R]
    [Field L] [ValuativeRel L] [NormedField C] [IsUltrametricDist C] [IsAlgClosed C]
    (f : R →+* 𝒪[L]) [IsLocalHom f] (hf : f.IsIntegral) (j : L →+* C) (hd : DenseRange j)
    (hnorm : ∀ x, ‖j x‖ ≤ 1 ↔ valuation L x ≤ 1)
    (hlt : ∀ x, ‖j x‖ < 1 ↔ valuation L x < 1) :
    ∃ (ι : R →+* normedFieldPlus C) (red : normedFieldPlus C →+* AlgebraicClosure (ResidueField R)),
      (∀ x, (ι x : C) = j (f x)) ∧ Function.Surjective red ∧
      (∀ x, red x = 0 ↔ ‖(x : C)‖ < 1) ∧
      red.comp ι = (algebraMap _ _).comp (residue R) := by
  have he : normedFieldPlus C = Valued.integer C :=
    SetLike.ext fun _ ↦ Valued.integer.mem_iff_norm_le_one.symm
  rw [he]
  let b : 𝒪[L] →+* Valued.integer C := j.restrict _ _ fun x hx ↦
    Valued.integer.mem_iff_norm_le_one.mpr ((hnorm x).mpr hx)
  have : IsLocalHom b := ⟨fun x hx ↦ by
    by_contra h
    rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one] at h
    have hz : residue (Valued.integer C) (b x) = 0 :=
      Valued.integer.residue_eq_zero_iff_norm_lt_one.mpr ((hlt _).mpr h)
    exact ((residue _).isUnit_map hx).ne_zero hz⟩
  have : IsLocalHom (b.comp f) := RingHom.isLocalHom_comp b f
  -- An approximation at distance less than one is integral and has the same residue.
  have hsurj : Function.Surjective ((residue (Valued.integer C)).comp b) := by
    intro y
    obtain ⟨z, rfl⟩ := residue_surjective y
    obtain ⟨x, hx⟩ := hd.exists_dist_lt (z : C) zero_lt_one
    have hd' : ‖j x - (z : C)‖ < 1 := by simpa only [dist_comm (z : C), dist_eq_norm] using hx
    have hzx : ‖j x‖ ≤ 1 := by
      calc
        ‖j x‖ = ‖(j x - (z : C)) + (z : C)‖ := by rw [sub_add_cancel]
        _ ≤ max ‖j x - (z : C)‖ ‖(z : C)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le hd'.le (Valued.integer.mem_iff_norm_le_one.mp z.property)
    refine ⟨⟨x, (hnorm x).mp hzx⟩, ?_⟩
    exact Valued.integer.residue_eq_residue_iff_norm_sub_lt_one.mpr hd'
  have := normed_residue_isAlgClosed C
  obtain ⟨red, hs, hk, hr⟩ := exists_reduction_of_integral f b hf hsurj
  exact ⟨b.comp f, red, fun _ ↦ rfl, hs,
    fun x ↦ (hk x).trans Valued.integer.residue_eq_zero_iff_norm_lt_one, hr⟩

private theorem closure_normed_properties {B L C : Type*} [Field B] [CharZero B]
    [ValuativeRel B] [TopologicalSpace B] [IsNonarchimedeanLocalField B]
    [Field L] [IsAlgClosed L] [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (j : L →+* C) (hd : DenseRange j) (inc : B →+* C)
    (hn : ∀ x, ‖inc x‖ = (normalizedAbsoluteValue B x : ℝ)) :
    IsAlgClosed C ∧ Topology.IsEmbedding inc := by
  have hnt : ∃ x : C, x ≠ 0 ∧ ‖x‖ ≠ 1 := by
    obtain ⟨x, hx0, hx1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation B)
    refine ⟨inc x, (map_ne_zero inc).mpr hx0, ne_of_lt ?_⟩
    rw [hn]
    exact_mod_cast (normalizedAbsoluteValue_lt_one_iff x).mpr hx1
  constructor
  · let : NontriviallyNormedField C := NontriviallyNormedField.ofNormNeOne hnt
    have : CharZero C := charZero_of_injective_ringHom inc.injective
    let : Algebra L C := j.toAlgebra
    exact IsAlgClosed.of_denseRange («K» := L) hd
  · rw [← normalizedNormedField_topology_eq B]
    let := normalizedNormedField B
    exact (AddMonoidHomClass.isometry_of_norm inc fun x ↦
      (hn x).trans (normalizedNormedField_norm_def x).symm).isEmbedding

end

section

open ValuativeRel

private theorem closureData_of_dense (C : Type u) [NormedField C] [IsUltrametricDist C]
    [CompleteSpace C] (j : AlgebraicClosure K →+* C) (hd : DenseRange j)
    (hj : letI := algebraicExtensionNormedField K (AlgebraicClosure K)
          ∀ x, ‖j x‖ = ‖x‖) :
    Nonempty (ClosureData D) := by
  let L := AlgebraicClosure K
  let : NormedField L := algebraicExtensionNormedField K L
  let : ValuativeRel L := algebraicExtensionValuativeRel K L
  have : ValuativeExtension K L := algebraicExtension_valuativeExtension K L
  let inc := j.comp (algebraMap K L)
  obtain ⟨hc, htop⟩ := closure_normed_properties j hd inc fun x ↦
    (hj _).trans (algebraicExtensionNormedField_norm_algebraMap x)
  have hnorm (x : L) : ‖j x‖ ≤ 1 ↔ valuation L x ≤ 1 := by
    rw [hj, ← (valuation L).vle_one_iff, algebraicExtensionValuativeRel_vle_iff, norm_one]
  have hlt (x : L) : ‖j x‖ < 1 ↔ valuation L x < 1 := by
    rw [hj, ← (valuation L).vlt_one_iff, ValuativeRel.vlt,
      algebraicExtensionValuativeRel_vle_iff, norm_one, not_le]
  let a := (D.w.w.integerEquivAdicCompletionIntegers («K» := H)).symm
  let f : V →+* 𝒪[L] := (algebraMap 𝒪[K] 𝒪[L]).comp a.toRingHom
  have : IsLocalHom a.toRingHom := a.surjective.isLocalHom a.toRingHom
  have : IsLocalHom f := RingHom.isLocalHom_comp _ a.toRingHom
  have hf : f.IsIntegral := RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective a.toRingHom a.surjective) (integral_integer_map K L)
  obtain ⟨ι, red, hi, hs, hk, hr⟩ := normed_residue_maps f hf j hd hnorm hlt
  refine ⟨{
    C := C
    emb := j
    dense := hd
    inc := inc
    extendsK := rfl
    topology := htop
    bounded := fun x ↦ ?_
    integers := ι
    over := RingHom.ext fun x ↦ ?_
    red := red
    surj := hs
    kernel := hk
    residue := hr }⟩
  · exact (hnorm _).trans ((ValuativeExtension.valuation_algebraMap_le_one_iff x).trans
      ((valuation K).vle_one_iff.symm.trans (Valued.v : Valuation K _).vle_one_iff))
  · have h := Valuation.HasExtension.val_algebraMap (vA := valuation L) (a x)
    have ha : (a x : K) = x := D.w.w.coe_integerEquivAdicCompletionIntegers_symm x
    exact (hi x).trans (congrArg j (h.trans (congrArg (algebraMap K L) ha)))

end

/-- The completed algebraic closure and a compatible residue identification exist. -/
theorem closureData_nonempty : Nonempty (ClosureData D) := by
  let L := AlgebraicClosure K
  let : NormedField L := algebraicExtensionNormedField K L
  have : IsUltrametricDist L := algebraicExtensionNormedField_isUltrametricDist K L
  exact closureData_of_dense D (UniformSpace.Completion L) UniformSpace.Completion.coeRingHom
    UniformSpace.Completion.denseRange_coe UniformSpace.Completion.norm_coe

/-- Coefficient data for a local puncture. Tests retain their map from V
and must carry the specified integral elements into the plus ring. -/
structure Base where
  R : Type u
  [ring : CommRing R]
  topology : TopologicalSpace R
  plus : Subring R
  ι : V →+* R

attribute [instance] Base.ring Base.topology

/-- Paper: Complete IV.1.6.1, p. 390. Integral coefficients, allowing π = 0. -/
@[expose] def integral : Base D :=
  { R := V, topology := inferInstance, plus := ⊤, ι := RingHom.id _ }

/-- Paper: Complete IV.1.6.1, p. 391. Generic coefficients, inverting π. -/
@[expose] def generic : Base D :=
  { R := K, topology := inferInstance, plus := (D.w.w.adicCompletionIntegers H).toSubring,
    ι := (D.w.w.adicCompletionIntegers H).subtype }

/-- Paper: Complete IV.1.6.4, p. 393. Special coefficients. -/
@[expose] def special : Base D :=
  { R := k, topology := ⊥, plus := ⊤, ι := IsLocalRing.residue V }

/-- Paper: Complete IV.1.6.4, p. 393. Geometric special coefficients.
Only constants change, the valuation of the parameter is still positive. -/
@[expose] def geometricSpecial : Base D :=
  { R := AlgebraicClosure k, topology := ⊥, plus := ⊤,
    ι := (algebraMap k (AlgebraicClosure k)).comp (IsLocalRing.residue V) }

variable {D} (A : ClosureData D)

/-- Paper: Complete IV.1.6.1, p. 391. The geometric generic coefficient pair. -/
@[expose] def geometric : Base D :=
  { R := A.C, topology := inferInstance, plus := normedFieldPlus A.C,
    ι := A.inc.comp (D.w.w.adicCompletionIntegers H).subtype }

/-- Paper: Complete IV.1.6.4, pp. 393–394. The integral base change to 𝓞_C. -/
@[expose] def geometricIntegral : Base D :=
  { R := normedFieldPlus A.C, topology := inferInstance, plus := ⊤, ι := A.integers }

/-- A change of local coefficients, in the direction of rings. -/
structure Change (B B' : Base D) where
  hom : B.R →+* B'.R
  cont : Continuous hom
  bounded : ∀ b ∈ B.plus, hom b ∈ B'.plus
  comm : hom.comp B.ι = B'.ι

/-- The identity change, also used when changing only the scalar subgroup. -/
@[expose] def Change.refl (B : Base D) : Change B B :=
  ⟨RingHom.id _, continuous_id, fun _ h ↦ h, RingHom.id_comp _⟩

/-- Paper: Complete IV.1.6.3, p. 392. The open immersion on generic fibres. -/
@[expose] def invert (D : Place g) : Change (integral D) (generic D) :=
  ⟨(generic D).ι, continuous_subtypeVal, fun b _ ↦ b.property, RingHom.comp_id _⟩

variable (D)

section

private theorem continuous_ringHom_of_isOpen_ker {R S : Type*} [Ring R] [Ring S]
    [TopologicalSpace R] [IsTopologicalRing R] (f : R →+* S)
    (hf : IsOpen (RingHom.ker f : Set R)) : @Continuous R S _ ⊥ f := by
  let : TopologicalSpace S := ⊥
  exact f.toAddMonoidHom.continuous_of_isOpen_ker hf

end

/-- Reduction modulo the maximal ideal is continuous for the discrete target. -/
theorem continuous_reduction :
    @Continuous V k _ ⊥ (IsLocalRing.residue V) := by
  apply continuous_ringHom_of_isOpen_ker
  rw [IsLocalRing.ker_residue, ← pow_one (IsLocalRing.maximalIdeal V)]
  exact D.w.w.isOpen_maximalIdeal_pow_adicCompletionIntegers 1

/-- Paper: Complete IV.1.6.3, p. 392. The closed fibre immersion. -/
@[expose] def reduce (D : Place g) : Change (integral D) (special D) :=
  ⟨(special D).ι, continuous_reduction D, fun _ _ ↦ trivial, RingHom.comp_id _⟩

variable {D}

/-- Paper: Complete IV.1.6.3, p. 392. Extension of generic coefficients to C. -/
@[expose] def extendGeneric : Change (generic D) (geometric A) :=
  ⟨A.inc, A.topology.continuous, fun b h ↦ (A.bounded b).mpr h, rfl⟩

variable (D)

/-- The residue field and its algebraic closure both carry the discrete topology. -/
theorem continuous_residue_inclusion :
    @Continuous k (AlgebraicClosure k) ⊥ ⊥ (algebraMap k (AlgebraicClosure k)) :=
  continuous_bot

/-- Paper: Complete IV.1.6.4, p. 393. Extension of constants on the closed fibre. -/
@[expose] def extendSpecial : Change (special D) (geometricSpecial D) :=
  ⟨algebraMap k (AlgebraicClosure k), continuous_residue_inclusion D, fun _ _ ↦ trivial, rfl⟩

variable {D}

/-- The inclusion of valuation rings is continuous. -/
theorem continuous_integers : Continuous A.integers := by
  refine continuous_induced_rng.mpr ?_
  have h : Continuous (A.inc.comp (D.w.w.adicCompletionIntegers H).subtype) :=
    A.topology.continuous.comp continuous_subtypeVal
  have he : Subtype.val ∘ A.integers = ⇑(A.inc.comp (D.w.w.adicCompletionIntegers H).subtype) :=
    funext (RingHom.congr_fun A.over)
  exact he.symm ▸ h

/-- Paper: Complete IV.1.6.4, p. 394. Change of integral coefficients. -/
@[expose] def extendIntegral : Change (integral D) (geometricIntegral A) :=
  ⟨A.integers, continuous_integers A, fun _ _ ↦ trivial, RingHom.comp_id _⟩

/-- Paper: Complete IV.1.6.4, p. 394. The geometric generic open. -/
@[expose] def invertGeometric : Change (geometricIntegral A) (geometric A) :=
  ⟨(normedFieldPlus A.C).subtype, continuous_subtypeVal, fun b _ ↦ b.property, A.over⟩

/-- Reduction from the valuation ring of C is continuous to the discrete residue field. -/
theorem continuous_closed_reduction :
    @Continuous (normedFieldPlus A.C) (AlgebraicClosure k) _ ⊥ A.red := by
  apply continuous_ringHom_of_isOpen_ker
  have hker : (RingHom.ker A.red : Set (normedFieldPlus A.C)) =
      Subtype.val ⁻¹' Metric.ball (0 : A.C) 1 := by
    ext x
    simpa only [SetLike.mem_coe, RingHom.mem_ker, Set.mem_preimage, Metric.mem_ball,
      dist_zero_right] using A.kernel x
  rw [hker]
  exact Metric.isOpen_ball.preimage continuous_subtypeVal

/-- Paper: Complete IV.1.6.4, p. 394. The geometric special fibre uses
the residue map on the full valuation ring of C. -/
@[expose] def reduceGeometric : Change (geometricIntegral A) (geometricSpecial D) :=
  ⟨A.red, continuous_closed_reduction A, fun _ _ ↦ trivial, A.residue⟩

/-- Paper: Complete IV.1.6.3, p. 392. The residue action is characterized on
all integral elements of the algebraic closure, via the chosen embedding into C. -/
@[expose] def IsResidueAction (r : GK →ₜ* Gk) : Prop :=
  ∀ (σ : GK) (x : AlgebraicClosure K) (y : normedFieldPlus A.C), A.emb x = y →
    ∃ z : normedFieldPlus A.C, A.emb (σ x) = z ∧ A.red z = r σ (A.red y)

section

private theorem residue_eq_of_norm_sub_lt_one {x y : normedFieldPlus A.C}
    (h : ‖(x : A.C) - (y : A.C)‖ < 1) : A.red x = A.red y := by
  rw [← sub_eq_zero, ← map_sub, A.kernel]
  simpa only [AddSubgroupClass.coe_sub] using h

private theorem exists_algebraic_residue_lift (a : AlgebraicClosure k) :
    ∃ (x : AlgebraicClosure K) (y : normedFieldPlus A.C), A.emb x = y ∧ A.red y = a := by
  obtain ⟨y, rfl⟩ := A.surj a
  obtain ⟨x, hx⟩ := A.dense.exists_dist_lt (y : A.C) zero_lt_one
  have hd : ‖A.emb x - (y : A.C)‖ < 1 := by
    simpa only [dist_comm (y : A.C), dist_eq_norm] using hx
  have hy : ‖(y : A.C)‖ ≤ 1 := y.property
  have hb : ‖A.emb x‖ ≤ 1 := by
    calc
      ‖A.emb x‖ = ‖(A.emb x - (y : A.C)) + (y : A.C)‖ := by rw [sub_add_cancel]
      _ ≤ max ‖A.emb x - (y : A.C)‖ ‖(y : A.C)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le hd.le hy
  exact ⟨x, ⟨A.emb x, hb⟩, rfl, residue_eq_of_norm_sub_lt_one A hd⟩

open ValuativeRel in
private theorem algebraic_norm_bounds_galois {B L C : Type*} [Field B] [ValuativeRel B]
    [TopologicalSpace B] [IsNonarchimedeanLocalField B] [Field L] [Algebra B L]
    [Algebra.IsAlgebraic B L] [NormedField C] [IsUltrametricDist C]
    (j : L →+* C) (hj : ∀ x, ‖j (algebraMap B L x)‖ ≤ 1 ↔ valuation B x ≤ 1)
    (σ : Gal(L/B)) (x : L) :
    (‖j (σ x)‖ ≤ 1 ↔ ‖j x‖ ≤ 1) ∧ (‖j (σ x)‖ < 1 ↔ ‖j x‖ < 1) := by
  let v := NormedField.valuation.comap j
  have hle (y : L) : v y ≤ 1 ↔ ‖j y‖ ≤ 1 := by
    simp only [v, Valuation.comap_apply, NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnNorm]
  have hlt (y : L) : v y < 1 ↔ ‖j y‖ < 1 := by
    simp only [v, Valuation.comap_apply, NormedField.valuation_apply, ← NNReal.coe_lt_coe,
      NNReal.coe_one, coe_nnNorm]
  have hv : (v.comap (algebraMap B L)).IsEquiv (valuation B) :=
    Valuation.isEquiv_of_val_le_one fun y ↦ (hle _).trans (hj y)
  let w := v.comap σ.toRingHom
  have hw : (w.comap (algebraMap B L)).IsEquiv (valuation B) :=
    Valuation.isEquiv_of_val_le_one fun y ↦ by
      show v (σ (algebraMap B L y)) ≤ 1 ↔ valuation B y ≤ 1
      rw [σ.commutes]
      exact hv.le_one_iff_le_one
  have he := algebraicExtensionValuation_isEquiv hw hv
  exact ⟨(hle _).symm.trans (he.le_one_iff_le_one.trans (hle x)),
    (hlt _).symm.trans (he.lt_one_iff_lt_one.trans (hlt x))⟩

open ValuativeRel in
private theorem closure_norm_bounds_galois (σ : GK) (x : AlgebraicClosure K) :
    (‖A.emb (σ x)‖ ≤ 1 ↔ ‖A.emb x‖ ≤ 1) ∧ (‖A.emb (σ x)‖ < 1 ↔ ‖A.emb x‖ < 1) := by
  refine algebraic_norm_bounds_galois A.emb (fun y ↦ ?_) σ x
  have hy := RingHom.congr_fun A.extendsK y
  rw [RingHom.comp_apply] at hy
  rw [hy, A.bounded, ← (Valued.v : Valuation K _).vle_one_iff, (valuation K).vle_one_iff]

private theorem exists_quotient_automorphism {R B L : Type*} [CommRing R] [Field B] [Field L]
    [Algebra B L] (q : R →+* L) (hq : Function.Surjective q) (s : R ≃+* R)
    (hs : ∀ x, q x = 0 → q (s x) = 0)
    (hbase : ∀ b : B, ∃ x : R, q x = algebraMap B L b ∧ s x = x) :
    ∃ τ : Gal(L/B), ∀ x : R, τ (q x) = q (s x) := by
  let e := q.quotientKerEquivOfSurjective hq
  let φ : L →+* L := (Ideal.Quotient.lift (RingHom.ker q) (q.comp s.toRingHom)
    (fun x hx ↦ hs x hx)).comp e.symm.toRingHom
  have hφ (x : R) : φ (q x) = q (s x) := by
    simp only [φ, e, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingHom.quotientKerEquivOfSurjective_symm_apply, Ideal.Quotient.lift_mk]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := (hq.comp s.surjective) y
    exact ⟨q x, hφ x⟩
  refine ⟨AlgEquiv.ofCommutes (RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩) (fun b ↦ ?_), hφ⟩
  obtain ⟨x, hx, hfix⟩ := hbase b
  rw [← hx]
  exact (hφ x).trans (congrArg q hfix)

private theorem exists_residue_automorphism (σ : GK) :
    ∃ τ : Gk, ∀ (x : AlgebraicClosure K) (y : normedFieldPlus A.C), A.emb x = y →
      ∃ z : normedFieldPlus A.C, A.emb (σ x) = z ∧ A.red z = τ (A.red y) := by
  let R := (normedFieldPlus A.C).comap A.emb
  let j : R →+* normedFieldPlus A.C := A.emb.restrict _ _ fun _ hx ↦ hx
  let q := A.red.comp j
  have hlift (x : AlgebraicClosure K) (y : normedFieldPlus A.C) (hxy : A.emb x = y) : x ∈ R := by
    show ‖A.emb x‖ ≤ 1
    rw [hxy]
    exact y.property
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨x, y, hxy, hy⟩ := exists_algebraic_residue_lift A a
    let t : R := ⟨x, hlift x y hxy⟩
    have ht : j t = y := Subtype.ext hxy
    exact ⟨t, (congrArg A.red ht).trans hy⟩
  let s : R ≃+* R := σ.toRingEquiv.restrict R R
    (fun x ↦ (closure_norm_bounds_galois A σ x).1.symm)
  have hs (x : R) (hx : q x = 0) : q (s x) = 0 :=
    (A.kernel _).2 ((closure_norm_bounds_galois A σ x).2.2 ((A.kernel _).1 hx))
  have hbase (b : k) : ∃ x : R, q x = algebraMap k (AlgebraicClosure k) b ∧ s x = x := by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective b
    have hj : A.emb (algebraMap K (AlgebraicClosure K) (a : K)) = (A.integers a : A.C) :=
      (RingHom.congr_fun A.extendsK (a : K)).trans (RingHom.congr_fun A.over a).symm
    let x : R := ⟨_, hlift _ _ hj⟩
    have hx : j x = A.integers a := Subtype.ext hj
    refine ⟨x, ?_, Subtype.ext (σ.commutes (a : K))⟩
    exact (congrArg A.red hx).trans (RingHom.congr_fun A.residue a)
  obtain ⟨τ, hτ⟩ := exists_quotient_automorphism q hq s hs hbase
  refine ⟨τ, fun x y hxy ↦ ?_⟩
  have hx := hlift x y hxy
  have hj : j ⟨x, hx⟩ = y := Subtype.ext hxy
  refine ⟨j (s ⟨x, hx⟩), rfl, ?_⟩
  exact (hτ ⟨x, hx⟩).symm.trans (congrArg (fun t ↦ τ (A.red t)) hj)

open Filter Topology in
private theorem continuous_of_residue_automorphisms [Finite k] (r : GK →* Gk)
    (hr : ∀ (σ : GK) (x : AlgebraicClosure K) (y : normedFieldPlus A.C), A.emb x = y →
      ∃ z : normedFieldPlus A.C, A.emb (σ x) = z ∧ A.red z = r σ (A.red y)) : Continuous r := by
  apply continuous_of_tendsto_nhds_one
  refine Filter.tendsto_def.mpr fun U hU ↦ ?_
  obtain ⟨P, hP, hPU⟩ := (krullTopology_mem_nhds_one_iff k (AlgebraicClosure k) U).1 hU
  have : Finite P := Module.finite_of_finite k
  have hfix : ∀ᶠ σ in 𝓝 (1 : GK), ∀ a : P, r σ (a : AlgebraicClosure k) = a := by
    refine Filter.eventually_all.mpr fun a ↦ ?_
    obtain ⟨x, y, hxy, hy⟩ := exists_algebraic_residue_lift A (a : AlgebraicClosure k)
    have hloc := (Algebra.IsIntegral.isIntegral (R := K) x).isLocallyConstant_apply
    filter_upwards [hloc.eventually_eq (1 : GK)] with σ hσ
    have hσx : σ x = x := hσ
    obtain ⟨z, hz, hz'⟩ := hr σ x y hxy
    have hzy : z = y := Subtype.ext (hz.symm.trans (congrArg A.emb hσx) |>.trans hxy)
    rw [← hy, ← hz', hzy]
  filter_upwards [hfix] with σ hσ
  exact hPU ((IntermediateField.mem_fixingSubgroup_iff P (r σ)).2 fun a ha ↦ hσ ⟨a, ha⟩)

end

/-- The action on integral lifts induces exactly one continuous residue homomorphism. -/
theorem existsUnique_residueAction : ∃! r, IsResidueAction A r := by
  have : Finite k := inferInstance
  choose φ hφ using exists_residue_automorphism A
  let r : GK →* Gk := {
    toFun := φ
    map_one' := AlgEquiv.ext fun a ↦ by
      obtain ⟨x, y, hxy, rfl⟩ := exists_algebraic_residue_lift A a
      obtain ⟨z, hz, h⟩ := hφ 1 x y hxy
      have hzy : z = y := Subtype.ext (hz.symm.trans hxy)
      exact h.symm.trans (congrArg A.red hzy)
    map_mul' := fun σ τ ↦ AlgEquiv.ext fun a ↦ by
      obtain ⟨x, y, hxy, rfl⟩ := exists_algebraic_residue_lift A a
      obtain ⟨z, hz, hz'⟩ := hφ τ x y hxy
      obtain ⟨w, hw, hw'⟩ := hφ σ (τ x) z hz
      obtain ⟨t, ht, ht'⟩ := hφ (σ * τ) x y hxy
      have htw : t = w := Subtype.ext (ht.symm.trans hw)
      exact ht'.symm.trans ((congrArg A.red htw).trans (hw'.trans (congrArg (φ σ) hz'))) }
  refine ⟨⟨r, continuous_of_residue_automorphisms A r hφ⟩, hφ, ?_⟩
  intro r' hr'
  apply ContinuousMonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro a
  obtain ⟨x, y, hxy, rfl⟩ := exists_algebraic_residue_lift A a
  obtain ⟨z, hz, hz'⟩ := hr' σ x y hxy
  obtain ⟨w, hw, hw'⟩ := hφ σ x y hxy
  exact hz'.symm.trans ((congrArg A.red (Subtype.ext (hz.symm.trans hw))).trans hw')

/-- Paper: Complete IV.1.6.3, p. 392. The continuous homomorphism G_K → G_k. -/
def res : GK →ₜ* Gk := (existsUnique_residueAction A).exists.choose

/-- The chosen residue action commutes with reduction. -/
theorem res_spec : IsResidueAction A (res A) :=
  (existsUnique_residueAction A).exists.choose_spec

section

open IntermediateField Polynomial in
private theorem frobenius_topologicalClosure (B L : Type*) [Field B] [Fintype B] [Field L]
    [Algebra B L] [IsGalois B L] :
    (Subgroup.zpowers (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic B L)).topologicalClosure = ⊤ := by
  have hfix : fixedField (Subgroup.zpowers (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic B L)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [mem_fixedField_zpowers_iffTC, _root_.FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at hx
    have hroot : ((X ^ Nat.card B - X : B[X]).map (algebraMap B L)).IsRoot x := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, IsRoot.def, eval_sub, eval_pow,
        eval_X, Nat.card_eq_fintype_card, hx, sub_self]
    have hsplit : (X ^ Nat.card B - X : B[X]).Splits := splits_X_pow_nat_card_sub_X
    exact IntermediateField.mem_bot.mpr
      (hsplit.mem_range_of_isRoot (X_pow_sub_X_ne_zero Finite.one_lt_card) hroot)
  rw [← fixingSubgroup_fixedField_eq_topologicalClosure, hfix, fixingSubgroup_bot]

open Polynomial in
private theorem lift_residue_pow_fixed {L C B : Type*} [Field L] [IsAlgClosed L]
    [NormedField C] [IsUltrametricDist C] [Field B]
    (j : L →+* C) (red : normedFieldPlus C →+* B) (m : ℕ) (hm : 1 < m)
    (a : B) (ha : a ^ m = a) :
    ∃ (x : L) (y : normedFieldPlus C), j x = y ∧ red y = a ∧ x ^ m = x := by
  classical
  let R := (normedFieldPlus C).comap j
  let f : R →+* B := red.comp (j.restrict _ _ fun _ hx ↦ hx)
  let p : R[X] := X ^ m - X
  have hL : p.map R.subtype = (X ^ m - X : L[X]) := by
    simp only [p, Polynomial.map_sub, Polynomial.map_pow, map_X]
  have hB : p.map f = (X ^ m - X : B[X]) := by
    simp only [p, Polynomial.map_sub, Polynomial.map_pow, map_X]
  have hsplit : p.Splits := by
    apply (IsAlgClosed.splits (p.map R.subtype)).of_splits_map_of_injective (Subring.subtype_injective R)
    intro x hx
    rw [hL, mem_roots (X_pow_sub_X_ne_zero hm), IsRoot.def, eval_sub, eval_pow, eval_X,
      sub_eq_zero] at hx
    have hj : ‖j x‖ ^ m = ‖j x‖ := by rw [← norm_pow, ← map_pow, hx]
    have hb : ‖j x‖ ≤ 1 := by
      by_contra h
      exact (pow_lt_pow_right₀ (not_le.mp h) hm).ne (by rw [pow_one, hj])
    exact ⟨⟨x, hb⟩, rfl⟩
  have hne : p.map f ≠ 0 := hB ▸ X_pow_sub_X_ne_zero hm
  have hmem : a ∈ (p.map f).roots := by
    rw [mem_roots hne, hB, IsRoot.def, eval_sub, eval_pow, eval_X, ha, sub_self]
  rw [hsplit.roots_map_of_ne_zero hne, Multiset.mem_map] at hmem
  obtain ⟨x, hx, hxa⟩ := hmem
  have hxp : x ^ m = x := by
    rw [mem_roots', IsRoot.def] at hx
    exact sub_eq_zero.mp (by simpa only [p, eval_sub, eval_pow, eval_X] using hx.2)
  exact ⟨x, ⟨j x, x.property⟩, rfl, hxa, congrArg Subtype.val hxp⟩

open IntermediateField in
private theorem exists_pow_card_pow_fixed {B L : Type*} [Field B] [Finite B] [Field L]
    [Algebra B L] [Algebra.IsAlgebraic B L] (x : L) :
    ∃ n : ℕ, 0 < n ∧ x ^ Nat.card B ^ n = x := by
  let P := B⟮x⟯
  have : FiniteDimensional B P := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : Finite P := Module.finite_of_finite B
  let _ := Fintype.ofFinite P
  let y : P := ⟨x, mem_adjoin_simple_self B x⟩
  refine ⟨Module.finrank B P, Module.finrank_pos, ?_⟩
  have hy := congrArg P.val (_root_.FiniteField.pow_card y)
  rwa [map_pow, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank («K» := B)] at hy

end

/-- Paper: Complete IV.1.6.4, p. 393. The absolute residue map is surjective. -/
theorem res_surjective : Function.Surjective (res A) := by
  let _ := Fintype.ofFinite k
  let φ := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  obtain ⟨σ, hσ⟩ := exists_isArithFrobeniusLift K
  let s : GK := σ
  have hcard : Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation K).integer) = Nat.card k :=
    Nat.card_congr (IsLocalRing.ResidueField.mapEquiv
      (D.w.w.integerEquivAdicCompletionIntegers («K» := H))).toEquiv
  have hφ : res A s = φ := by
    refine AlgEquiv.ext fun a ↦ ?_
    obtain ⟨n, hn, ha⟩ := exists_pow_card_pow_fixed (B := k) a
    obtain ⟨x, y, hxy, hy, hx⟩ := lift_residue_pow_fixed A.emb A.red (Nat.card k ^ n)
      (Nat.one_lt_pow hn.ne' Finite.one_lt_card) a ha
    have hσx : s x = x ^ Nat.card k := by
      have h := (isArithFrobeniusLift_iff.mp hσ) x n hn.ne' (by rwa [hcard])
      rwa [hcard] at h
    obtain ⟨z, hz, hz'⟩ := res_spec A s x y hxy
    have hzy : z = y ^ Nat.card k := Subtype.ext (by
      rw [← hz, hσx, map_pow, hxy]
      rfl)
    rw [← hy, ← hz', hzy, map_pow, _root_.FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
      Nat.card_eq_fintype_card]
  let R := (res A).toMonoidHom.range
  have : T2Space Gk := krullTopology_t2
  have hclosed : IsClosed (R : Set Gk) := (isCompact_range (res A).continuous).isClosed
  have hle := (Subgroup.zpowers φ).topologicalClosure_minimal
    (Subgroup.zpowers_le.mpr (show φ ∈ R from ⟨s, hφ⟩)) hclosed
  rw [frobenius_topologicalClosure] at hle
  exact fun τ ↦ hle (Subgroup.mem_top τ)

/-- Paper: Complete Corollary IV.1.6.4.1, p. 393. Absolute inertia in G_K. -/
@[expose] def inertia : Subgroup GK := (res A).toMonoidHom.ker

section

private theorem exists_intermediateField_finrank (B L : Type*) [Field B] [Fintype B] [Field L]
    [Algebra B L] [IsAlgClosed L] (n : ℕ+) :
    ∃ P : IntermediateField B L, Module.finrank B P = n := by
  obtain ⟨_, hp, _⟩ := _root_.FiniteField.card B (ringChar B)
  have : Fact (ringChar B).Prime := ⟨hp⟩
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let Q := _root_.FiniteField.Extension B (ringChar B) n
  let j : Q →ₐ[B] L := IsAlgClosed.lift
  exact ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finrank_eq.symm.trans
    (_root_.FiniteField.finrank_extension B (ringChar B) n)⟩

open ProfiniteGrp.ProfiniteCompletion in
private theorem frobenius_completion_injective (B L : Type*) [Field B] [Fintype B] [Field L]
    [Algebra B L] [IsAlgClosed L] [IsGalois B L]
    (f : completion (GrpCat.of (Multiplicative ℤ)) →ₜ* Gal(L/B))
    (hf : ∀ z : Multiplicative ℤ, f (etaFn (GrpCat.of (Multiplicative ℤ)) z) =
      _root_.FiniteField.frobeniusAlgEquivOfAlgebraic B L ^ z.toAdd) : Function.Injective f := by
  apply TauCeti.ProfiniteCompletion.injective_continuousMonoidHom_of_forall_exists_nhds_one_comap_le
  intro N
  let Q := Multiplicative ℤ ⧸ N.toSubgroup
  let t : Q := QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ))
  let n : ℕ+ := ⟨orderOf t, orderOf_pos t⟩
  obtain ⟨P, hP⟩ := exists_intermediateField_finrank B L n
  have : FiniteDimensional B P := Module.finite_of_finrank_pos (hP.symm ▸ n.pos)
  have : Finite P := Module.finite_of_finite B
  let _ := Fintype.ofFinite P
  let φ := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic B L
  let r : Gal(L/B) →* Gal(P/B) := AlgEquiv.restrictNormalHom P
  have hr : r φ = _root_.FiniteField.frobeniusAlgEquivOfAlgebraic B P := by
    refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
    show ((AlgEquiv.restrictNormalHom P φ x : P) : L) = _
    simp only [AlgEquiv.restrictNormalHom_apply, φ, _root_.FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
      SubmonoidClass.coe_pow]
  have hord : orderOf (r φ) = orderOf t := by
    rw [hr, _root_.FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hP]
    rfl
  refine ⟨P.fixingSubgroup, P.fixingSubgroup_isOpen.mem_nhds (one_mem _), fun z hz ↦ ?_⟩
  have hζ : r φ ^ z.toAdd = 1 := by
    rw [hf, ← IntermediateField.restrictNormalHom_ker] at hz
    exact (map_zpow r φ z.toAdd).symm.trans (MonoidHom.mem_ker.mp hz)
  have ht : t ^ z.toAdd = 1 := by
    rw [zpow_eq_one_iff_modEq, ← hord, ← zpow_eq_one_iff_modEq]
    exact hζ
  have hgen : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) ^ z.toAdd = z := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_zpow, toAdd_ofAdd, Int.zsmul_eq_mul, mul_one]
  have hq : (QuotientGroup.mk z : Q) = 1 := by
    rwa [← QuotientGroup.mk_zpow, hgen] at ht
  exact (QuotientGroup.eq_one_iff z).mp hq

open ProfiniteGrp.ProfiniteCompletion in
private theorem exists_frobenius_completion_equiv (B L : Type*) [Field B] [Fintype B] [Field L]
    [Algebra B L] [IsAlgClosed L] [IsGalois B L] :
    ∃ e : completion (GrpCat.of (Multiplicative ℤ)) ≃ₜ* Gal(L/B),
      e (etaFn (GrpCat.of (Multiplicative ℤ)) (Multiplicative.ofAdd (1 : ℤ))) =
        _root_.FiniteField.frobeniusAlgEquivOfAlgebraic B L := by
  have : T2Space Gal(L/B) := krullTopology_t2
  let φ := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic B L
  let f := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv (Multiplicative ℤ) Gal(L/B)).symm
    (zpowersHom Gal(L/B) φ)
  have hf (z : Multiplicative ℤ) : f (etaFn (GrpCat.of (Multiplicative ℤ)) z) = φ ^ z.toAdd :=
    (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn _ _ _ _).trans
      (zpowersHom_apply Gal(L/B) φ z)
  have hsurj : Function.Surjective f := by
    apply TauCeti.ProfiniteCompletion.surjective_continuousMonoidHom_of_denseRange
    have hset : (Set.range fun z : Multiplicative ℤ ↦ f (etaFn (GrpCat.of (Multiplicative ℤ)) z)) =
        (Subgroup.zpowers φ : Set Gal(L/B)) := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z.toAdd, (hf z).symm⟩
      · rintro ⟨n, rfl⟩
        exact ⟨Multiplicative.ofAdd n, hf _⟩
    show Dense (Set.range _)
    rw [hset, dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe,
      frobenius_topologicalClosure B L, Subgroup.coe_top]
  have hb : Function.Bijective f := ⟨frobenius_completion_injective B L f hf, hsurj⟩
  have hc : Continuous f := map_continuous f
  refine ⟨ContinuousMulEquiv.ofBijectiveOfCompact f hc hb, ?_⟩
  have hgen := hf (Multiplicative.ofAdd (1 : ℤ))
  rw [toAdd_ofAdd, zpow_one] at hgen
  exact (congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact f hc hb) _).trans hgen

end

variable (D)

/-- Paper: Complete Theorem IV.1.6.3.1, p. 392. The arithmetic Frobenius
normalization of the procyclic residue group. -/
theorem residue_procyclic :
    ∃ e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ)) ≃ₜ* Gk,
      ∀ x : AlgebraicClosure k,
        e (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (Multiplicative ℤ))
          (Multiplicative.ofAdd (1 : ℤ))) x = x ^ Nat.card k := by
  let _ := Fintype.ofFinite k
  obtain ⟨e, he⟩ := exists_frobenius_completion_equiv k (AlgebraicClosure k)
  refine ⟨e, fun x ↦ ?_⟩
  rw [he, _root_.FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]

end Masullo.PartIV.Chapter1.LocalCompletion
