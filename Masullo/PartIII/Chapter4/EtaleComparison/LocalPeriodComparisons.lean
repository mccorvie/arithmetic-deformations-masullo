module

public import Masullo.PartIV.Chapter2.PeriodSpecialization
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Masullo.PartIII.Chapter4.EtaleComparison.LocalPeriodComparisons_Imports

public section

namespace Masullo.ADIII

open NumberField IsDedekindDomain Masullo.PartIV.Shtukas

section

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {p : ℕ} [Fact p.Prime] {R : DeRhamPeriods p} {U : DivisionTower G v w p}

local instance instLocalPeriodPrimeNonunit (p : ℕ) [Fact p.Prime] :
    Fact (¬ IsUnit (p : PadicComplexInt p)) := ⟨period_prime_nonunit p⟩

/-- Reduction of the strict ramified Witt ring identifies its uniformizer quotient with
the tilt of the integers of the completed algebraic closure. The induced Witt Frobenius
is the residue-cardinality power map. -/
theorem localPeriod_reduction (W : RamifiedPeriods R U) :
    ∃ e : (W.P ⧸ Ideal.span {W.ol (canonicalLocalUniformizer v)}) ≃+*
        PreTilt (PadicComplexInt p) p,
      (∀ x : W.P, e (Ideal.Quotient.mk _ x) = W.modπ x) ∧
      (∀ x : W.P, e (Ideal.Quotient.mk _ (W.φ x)) =
        e (Ideal.Quotient.mk _ x) ^ v.asIdeal.absNorm) := by
  let e := (Ideal.quotEquivOfEq W.kernel.symm).trans
    (RingHom.quotientKerEquivOfSurjective W.onto)
  have he (x : W.P) : e (Ideal.Quotient.mk _ x) = W.modπ x := by
    simp only [e, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  exact ⟨e, he, fun x ↦ (he (W.φ x)).trans ((W.phi_mod x).trans (congrArg (· ^ _) (he x).symm))⟩

/-- Paper: Complete Theorem III.4.4.2.1, p. 338. On the ramified period ring
`𝒫 = W_L(𝒪_ℂ^♭)`, the ideals `(ϖ, ξ)` and `(ϖ, φ(ξ))` define the same adic topology
for any uniformizer `ϖ` of `𝒪_L` and any generator `ξ` of the kernel of Fontaine's map. -/
theorem localPeriod_frobenius_adicTopology_eq (W : RamifiedPeriods R U)
    (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (ξ : {x : W.P // Ideal.span {x} = RingHom.ker W.θL}) :
    (Ideal.span {W.ol ϖ, (ξ : W.P)}).adicTopology =
      (Ideal.span {W.ol ϖ, W.φ ξ}).adicTopology := by
  let I : Ideal W.P := Ideal.span {W.ol ϖ, (ξ : W.P)}
  let J : Ideal W.P := Ideal.span {W.ol ϖ, W.φ ξ}
  have hπ : RingHom.ker W.modπ = Ideal.span {W.ol ϖ} :=
    W.kernel.trans (Ideal.span_singleton_eq_span_singleton.mpr
      ((IsDiscreteValuationRing.associated_of_irreducible _
        (canonicalLocalUniformizer_irreducible v) hϖ).map W.ol))
  have hcongr : W.φ ξ - (ξ : W.P) ^ v.asIdeal.absNorm ∈ Ideal.span {W.ol ϖ} := by
    rw [← hπ, RingHom.mem_ker, map_sub, map_pow, W.phi_mod, sub_self]
  have hJI : J ≤ I := by
    apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hx]
      have hpow := Ideal.pow_mem_of_mem I
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton (ξ : W.P))))
        v.asIdeal.absNorm (Nat.pos_of_ne_zero (fun h ↦ v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)))
      have hsub := (Ideal.span_singleton_le_iff_mem (I := I)).mpr
        (Ideal.subset_span (Set.mem_insert (W.ol ϖ) {(ξ : W.P)})) hcongr
      change W.φ ξ ∈ I
      simpa only [sub_add_cancel] using I.add_mem hsub hpow
  have hIJ : I ≤ J.radical := by
    apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Ideal.le_radical (Ideal.subset_span (Set.mem_insert _ _))
    · rw [Set.mem_singleton_iff.mp hx]
      apply Ideal.mem_radical_iff.mpr
      have hf : W.φ ξ ∈ J :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hsub := (Ideal.span_singleton_le_iff_mem (I := J)).mpr
        (Ideal.subset_span (Set.mem_insert (W.ol ϖ) {W.φ ξ})) hcongr
      refine ⟨v.asIdeal.absNorm, ?_⟩
      simpa only [sub_sub_cancel] using J.sub_mem hf hsub
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hIJ
    (Submodule.fg_span (Set.toFinite _))
  apply TopologicalSpace.ext_nhds
  intro x
  refine (I.hasBasis_nhds_adic x).ext (J.hasBasis_nhds_adic x) ?_ ?_
  · exact fun m _ ↦ ⟨m, trivial, Set.image_mono (Ideal.pow_right_mono hJI m)⟩
  · exact fun m _ ↦ ⟨n * m, trivial, Set.image_mono (by
      rw [pow_mul]
      exact Ideal.pow_right_mono hn m)⟩

end

/-- The rational Lubin–Tate tower gives a period ring with a nonzero Fontaine parameter
and a Witt Frobenius that moves the first division point's lift. -/
theorem localPeriod_frobenius_adicTopology_witness (p : ℕ) [Fact p.Prime] :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (R : DeRhamPeriods p) (U : DivisionTower G v v p)
      (J : PeriodEvaluation R U) (ϖ : v.adicCompletionIntegers ℚ)
      (ξ : {x : J.W.P // Ideal.span {x} = RingHom.ker J.W.θL}),
      Irreducible ϖ ∧ (ξ : J.W.P) ≠ 0 ∧
      J.W.φ (J.i 1 (familyDivisionFactor G v v (𝓞 ℚ) 0)) ≠
        J.i 1 (familyDivisionFactor G v v (𝓞 ℚ) 0) ∧
      (Ideal.span {J.W.ol ϖ, (ξ : J.W.P)}).adicTopology =
        (Ideal.span {J.W.ol ϖ, J.W.φ ξ}).adicTopology := by
  obtain ⟨g, c, G, v, R, U, J, d, _, _, _, _, hξ, _⟩ := period_specialization_witness p
  let ϖ := canonicalLocalUniformizer v
  let ξ := J.i 1 (familyDivisionFactor G v v (𝓞 ℚ) 1)
  have hϖ := canonicalLocalUniformizer_irreducible v
  refine ⟨g, c, G, v, R, U, J, ϖ, ⟨ξ, J.first_parameter⟩, hϖ, ?_, ?_,
    localPeriod_frobenius_adicTopology_eq J.W ϖ hϖ ⟨ξ, J.first_parameter⟩⟩
  · intro h
    exact hξ ((congrArg d.toPlus h).trans (map_zero d.toPlus))
  · let h := familyDivisionFactor G v v (𝓞 ℚ) 0
    have hφ : J.W.φ (J.i 1 h) = J.i 0 h := by
      rw [PeriodEvaluation.i, PeriodEvaluation.i, pow_one, pow_zero]
      exact J.W.φ.apply_symm_apply (J.η h)
    rw [hφ]
    intro he
    have hθ := congrArg J.W.θL he
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, J.theta_i, J.theta_i] at hθ
    exact U.point_one_ne_zero (hθ.symm.trans U.point_zero)

end Masullo.ADIII
