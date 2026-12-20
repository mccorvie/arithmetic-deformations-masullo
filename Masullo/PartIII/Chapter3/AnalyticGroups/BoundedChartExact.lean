module

public import Masullo.PartIII.Chapter3.AnalyticGroups.BoundedChart

/-! The common domains of the local group and module identities from Complete
Lemma III.3.2.1.7, p. 289. The chart and its operations are those of (III.3.2.1.6). -/

public section

namespace Masullo.ADIII

open NumberField

section Laws

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (S : BoundedChart c) (σ : F →+* ℂ)

local notation "Vσ" => ComplexEmbedding.Extension H σ → ℂ
local notation "Lσ" => archBlockLog c σ

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. The local group law is associative when both
intermediate sums and the total sum of the logarithms belong to `B_r`. -/
theorem BoundedChart.add_assoc_on_common_domain {X Y Z : Vσ}
    (hX : X ∈ S.domain σ) (hY : Y ∈ S.domain σ) (hZ : Z ∈ S.domain σ)
    (hXY : ‖Lσ X + Lσ Y‖ < S.r) (hYZ : ‖Lσ Y + Lσ Z‖ < S.r)
    (hXYZ : ‖Lσ X + Lσ Y + Lσ Z‖ < S.r) :
    S.add σ (S.add σ X Y) Z = S.add σ X (S.add σ Y Z) := by
  conv_lhs => rw [BoundedChart.add]
  conv_rhs => rw [BoundedChart.add]
  rw [S.log_add σ X Y hXY, S.log_add σ Y Z hYZ, _root_.add_assoc]

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. The action is additive in the scalar when the
logarithm arguments for `[a]X`, `[b]X` and `[a + b]X` all belong to `B_r`. The last argument
is also the sum of the first two. -/
theorem BoundedChart.add_smul_on_common_domain (a b : 𝓞 F) {X : Vσ}
    (hX : X ∈ S.domain σ)
    (ha : ‖σ (a : F) • Lσ X‖ < S.r) (hb : ‖σ (b : F) • Lσ X‖ < S.r)
    (hab : ‖σ ((a + b : 𝓞 F) : F) • Lσ X‖ < S.r) :
    S.smul σ (a + b) X = S.add σ (S.smul σ a X) (S.smul σ b X) := by
  have hcast : ((a + b : 𝓞 F) : F) = (a : F) + (b : F) := by rfl
  conv_lhs => rw [BoundedChart.smul]
  conv_rhs => rw [BoundedChart.add]
  rw [S.log_smul σ a X ha, S.log_smul σ b X hb, hcast, map_add, _root_.add_smul]

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. The action preserves the local sum when the
sum of the logarithms, each scaled logarithm and their scaled sum all belong to `B_r`. -/
theorem BoundedChart.smul_add_on_common_domain (a : 𝓞 F) {X Y : Vσ}
    (hX : X ∈ S.domain σ) (hY : Y ∈ S.domain σ)
    (hXY : ‖Lσ X + Lσ Y‖ < S.r)
    (haX : ‖σ (a : F) • Lσ X‖ < S.r) (haY : ‖σ (a : F) • Lσ Y‖ < S.r)
    (haXY : ‖σ (a : F) • (Lσ X + Lσ Y)‖ < S.r) :
    S.smul σ a (S.add σ X Y) = S.add σ (S.smul σ a X) (S.smul σ a Y) := by
  conv_lhs => rw [BoundedChart.smul]
  conv_rhs => rw [BoundedChart.add]
  rw [S.log_add σ X Y hXY, S.log_smul σ a X haX, S.log_smul σ a Y haY, _root_.smul_add]

end Laws

/-- A joint witness over the rational Hilbert class field for the common domains above.
The opposite logarithms at radius `3r/5` give associativity with `Z = X`, additivity in
the scalars `1` and `-1`, and distributivity of `-1` over the sum of `X` and `Y`. -/
theorem rational_boundedChart_common_domain_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (S : BoundedChart c) (σ : ℚ →+* ℂ)
      (X Y : ComplexEmbedding.Extension ℚ σ → ℂ),
      X ∈ S.domain σ ∧ Y ∈ S.domain σ ∧
        archBlockLog c σ Y = -archBlockLog c σ X ∧ ‖archBlockLog c σ X‖ = 3 * S.r / 5 := by
  obtain ⟨g, c, ⟨S⟩⟩ := rational_boundedChart
  let σ : ℚ →+* ℂ := algebraMap ℚ ℂ
  have : Nonempty (ComplexEmbedding.Extension ℚ σ) :=
    ⟨⟨σ, ComplexEmbedding.liesOver_iff.mpr (RingHom.ext fun _ ↦ rfl)⟩⟩
  let z : ComplexEmbedding.Extension ℚ σ → ℂ := fun _ ↦ ((3 * S.r / 5 : ℝ) : ℂ)
  have hnorm : ‖z‖ = 3 * S.r / 5 := by
    simp only [z, pi_norm_const, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg]
    linarith [S.r_pos]
  have hz : ‖z‖ < S.r := by
    rw [hnorm]
    linarith [S.r_pos]
  have hnz : ‖-z‖ < S.r := by rwa [norm_neg]
  have hlog := (archBlockExp_spec c S.inverse σ (hz.trans S.r_lt)).2
  have hlogNeg := (archBlockExp_spec c S.inverse σ (hnz.trans S.r_lt)).2
  refine ⟨g, c, S, σ, archBlockExp c S.ρ σ z, archBlockExp c S.ρ σ (-z), ?_, ?_, ?_, ?_⟩
  · exact ⟨z, by rwa [Metric.mem_ball, dist_zero_right], rfl⟩
  · exact ⟨-z, by rwa [Metric.mem_ball, dist_zero_right], rfl⟩
  · rw [hlogNeg, hlog]
  · rw [hlog, hnorm]

end Masullo.ADIII
