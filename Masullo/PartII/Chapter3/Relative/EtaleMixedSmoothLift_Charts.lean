module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothLift_Ambient
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialDiagonal_Charts

/-!
# Smooth ambient lifts on the étale mixed charts

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15670–15698).

Let `C = (U, V)` be a base chart with `R = Γ(U)`, let `(D_n, J_n)` be the truncation of the divided power
envelope of its presentation with `a + 1` copies of `V`, and let `M = (U, V; W, Q)` be a mixed chart.

* `truncReduction C a n : D_n → R` is surjective with the nil kernel `J_n`;
* `ChartSection C a n`: the `A₀`-algebra sections `R → D_n`. They exist for every single `n`
  (`nonempty_chartSection`). No compatibility between different `n` is required or claimed;
* `chartAmbient M a n s`: the ambient algebra `Γ(W) ⊗_R D_n`, the ring of functions of
  `W ×_{Spec R} Spec D_n`, with the extended divided powers. It is smooth over `D_n`, its `n`-th
  factorial ideal vanishes, it is its own relative divided power envelope and is factorially complete;
* `chartAmbientLocal`: for an étale map `W₁ → W` of fibre charts the ambient algebra of `W₁` is the étale
  base change of the one of `W`;
* `ChartSection.change`: a section for `U` and an arrow of base charts determine a section for `U'`;
  `chartAmbientMap` is the induced map of ambient algebras, strictly compatible with composition.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline DividedPowers
open Masullo.PartII.Chapter2
open SpecialDiagonal SmoothLift

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}

/-! ### Maps of charts are étale -/

section Maps

/-- A ring map `q` is étale if `Spec q`, followed by an étale map, is étale. -/
theorem etale_of_comp {B B₁ : CommRingCat.{u}} {Z : Scheme.{u}} (q : B ⟶ B₁) (w : Spec B ⟶ Z)
    (hw : Etale w) (h : Etale (Spec.map q ≫ w)) : q.hom.Etale :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).1
    (MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) (Spec.map q) w hw h)

/-- The map `Γ(U) → Γ(U')` of an arrow of base charts is étale. -/
theorem baseChartMap_etale {C C₁ : Chart g} (t : C ⟶ C₁) : (baseChartMap t).toRingHom.Etale :=
  etale_of_comp t.base.left.unop C.U.hom C.U.prop
    ((congrArg (fun q => Etale q) (base_w t)).mpr C₁.U.prop)

/-- The map `Γ(W) → Γ(W')` of an arrow of mixed charts is étale, also if the base chart changes. -/
theorem pull_etale {M M₁ : MixedChart g f} (s : M ⟶ M₁) : s.pull.hom.Etale := by
  have : Etale M₁.fibre.U.hom := M₁.fibre.U.prop
  exact etale_of_comp s.pull M.fibre.U.hom M.fibre.U.prop
    ((congrArg (fun q => Etale q) s.w).mpr (comp_fibreSourceMap_etale f s.base M₁.fibre.U.hom))

/-- The pullback `Γ(U) → Γ(W)` as a map of the algebras of the two charts. -/
@[expose] def fibreFunctions (M : MixedChart g f) : baseChartRing M.base →+* M.functions :=
  M.baseFunctions.hom

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. For `f` smooth the ring `Γ(W)` is smooth over
`Γ(U)`. -/
theorem fibreFunctions_smooth [Smooth f] (M : MixedChart g f) : (fibreFunctions M).Smooth := by
  have : Etale M.fibre.U.hom := M.fibre.U.prop
  have h : Smooth (Spec.map M.baseFunctions) := by
    rw [MixedChart.baseFunctions_map]
    infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).1 h

/-- For `f` smooth the ring `Γ(W)` is flat over `Γ(U)`. -/
theorem fibreFunctions_flat [Smooth f] (M : MixedChart g f) : (fibreFunctions M).Flat := by
  have := fibreFunctions_smooth M
  algebraize [fibreFunctions M]
  exact inferInstanceAs (Module.Flat (baseChartRing M.base) M.functions)

/-- The pullbacks `Γ(U) → Γ(W)` commute with arrows of mixed charts. -/
theorem fibreFunctions_natural {M M₁ : MixedChart g f} (s : M ⟶ M₁) :
    s.pull.hom.comp (fibreFunctions M) =
      (fibreFunctions M₁).comp (baseChartMap s.base).toRingHom :=
  congrArg CommRingCat.Hom.hom (MixedChart.baseFunctions_naturality s)

end Maps

/-! ### The reduction and its sections -/

section Sections

variable [Smooth g] (C : Chart g) (a : ℕ) (n : ℕ+)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The reduction `D_n → R = Γ(U)`. -/
def truncReduction : truncation (baseEnvelope C a) n →+* baseChartRing C :=
  Ideal.Quotient.lift (order (baseEnvelope C a) n)
    (envelopeResidue (basePresentation C a).pdEnvelope (basePresentation C a).baseEval le_rfl)
    fun _ hx => ideal_le_ker_envelopeResidue (basePresentation C a).pdEnvelope _ le_rfl
      (order_le_ideal (baseEnvelope C a) n hx)

/-- The reduction on classes of elements of the envelope. -/
theorem chartReduction_mk (x : baseEnvelope C a) :
    truncReduction C a n (Ideal.Quotient.mk (order (baseEnvelope C a) n) x) =
      envelopeResidue (basePresentation C a).pdEnvelope (basePresentation C a).baseEval le_rfl x := by
  rfl

/-- The reduction on polynomials. -/
theorem chartReduction_algebraMap (x : MvPolynomial (C.Variables a) (A ⧸ G.I)) :
    truncReduction C a n (Ideal.Quotient.mk (order (baseEnvelope C a) n)
      ((basePresentation C a).pdEnvelope.algebraMap.toRingHom x)) =
        (basePresentation C a).baseEval x :=
  envelopeResidue_algebraMap (basePresentation C a).pdEnvelope _ le_rfl x

/-- The reduction `D_n → R` is surjective. -/
theorem chartReduction_surjective : Function.Surjective (truncReduction C a n) :=
  Ideal.Quotient.lift_surjective_of_surjective _ _ (envelopeResidue_surjective _ _ le_rfl
    (baseEval_surjective (basePresentation C a)))

/-- The kernel of the reduction `D_n → R` is `J_n`. -/
theorem ker_chartReduction :
    RingHom.ker (truncReduction C a n) = (truncation (baseEnvelope C a) n).ideal := by
  have h := ker_envelopeResidue (basePresentation C a).pdEnvelope (basePresentation C a).baseEval rfl
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  constructor
  · exact fun hx => Ideal.mem_map_of_mem _ (h.le hx)
  · intro hx
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
    exact RingHom.mem_ker.mpr ((congrArg (truncReduction C a n) hyx.symm).trans (h.ge hy))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "The ideal `J_n` is nil": the kernel of the
reduction `D_n → R` is contained in the nilradical. It is not claimed to be nilpotent. -/
theorem ker_chartReduction_le : RingHom.ker (truncReduction C a n) ≤
    nilradical (truncation (baseEnvelope C a) n) :=
  (ker_chartReduction C a n).le.trans (truncation_ideal_le_nilradical (baseEnvelope C a) n)

/-- The structure map `A₀ → D_n`. -/
@[expose] def chartTruncationScalars : A ⧸ G.I →+* truncation (baseEnvelope C a) n :=
  (Ideal.Quotient.mk (order (baseEnvelope C a) n)).comp
    ((basePresentation C a).pdEnvelope.algebraMap.toRingHom.comp MvPolynomial.C)

/-- The structure map `A₀ → R`. -/
@[expose] def baseChartScalars : A ⧸ G.I →+* baseChartRing C := algebraMap (A ⧸ G.I) (baseChartRing C)

/-- The reduction `D_n → R` is a map over `A₀`. -/
theorem chartReduction_scalars :
    (truncReduction C a n).comp (chartTruncationScalars C a n) = baseChartScalars C :=
  RingHom.ext fun x => (chartReduction_algebraMap C a n (MvPolynomial.C x)).trans
    (MvPolynomial.eval₂Hom_C _ _ x)

/-- The ring `R` is smooth over `A₀`. -/
theorem baseChartScalars_smooth : (baseChartScalars C).Smooth :=
  RingHom.smooth_algebraMap.mpr (etaleAlgebra_smooth g C.U)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The `A₀`-algebra sections `R → D_n` of the
reduction `D_n → R`, for a fixed `n`. -/
@[expose] def ChartSection : Type u :=
  NilSection (baseChartScalars C) (chartTruncationScalars C a n) (truncReduction C a n)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "Smoothness of `R` over `A₀` gives an
`A₀`-algebra section `R → D_n`." The section is obtained for each `n` separately. -/
theorem nonempty_chartSection : Nonempty (ChartSection C a n) :=
  nonempty_nilSection (baseChartScalars_smooth C) (chartReduction_surjective C a n)
    (ker_chartReduction_le C a n) (chartReduction_scalars C a n)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The step before formal smoothness: there is a
finitely generated nilpotent ideal `K ⊆ J_n` and a map `R → D_n/K` over `A₀` which lifts the identity of
`R`. -/
theorem exists_chartErrorIdeal :
    ∃ (K : Ideal (truncation (baseEnvelope C a) n)) (hK : K ≤ RingHom.ker (truncReduction C a n))
      (r : baseChartRing C →+* truncation (baseEnvelope C a) n ⧸ K), K.FG ∧ IsNilpotent K ∧
      r.comp (baseChartScalars C) = (Ideal.Quotient.mk K).comp (chartTruncationScalars C a n) ∧
      (Ideal.Quotient.lift K (truncReduction C a n) hK).comp r = RingHom.id (baseChartRing C) :=
  exists_errorIdeal (baseChartScalars_smooth C).finitePresentation _ _
    (chartReduction_surjective C a n) (ker_chartReduction_le C a n) _
    ((RingHom.id_comp _).trans (chartReduction_scalars C a n).symm)

end Sections

/-! ### Changes of the base chart -/

section BaseChange

variable [Smooth g] {C C₁ C₂ : Chart g} {a a₁ a₂ : SimplexCategory} {n n₁ n₂ : ℕ+}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map `D_n → D'_{n₁}`, `n₁ ≤ n`, given by an
arrow of base charts and a map of the simplicial degree `a`. -/
@[expose] def baseTruncationMap (t : C ⟶ C₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n) :
    DPMorphism (truncation (baseEnvelope C a.len) n).dividedPowers
      (truncation (baseEnvelope C₁ a₁.len) n₁).dividedPowers :=
  quotientMap (order_isSubDPIdeal (baseEnvelope C a.len) n) (pdChange (baseSubstitution t θ))
    (order_isSubDPIdeal (baseEnvelope C₁ a₁.len) n₁)
    ((order_antitone (baseEnvelope C a.len) hn).trans
      (pd_le (pdChange (baseSubstitution t θ)).isDPMorphism n₁))

/-- The map `D_n → D'_{n₁}` on classes. -/
theorem baseTruncationMap_mk (t : C ⟶ C₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n) (x : baseEnvelope C a.len) :
    (baseTruncationMap t θ hn).toRingHom (Ideal.Quotient.mk (order (baseEnvelope C a.len) n) x) =
      Ideal.Quotient.mk (order (baseEnvelope C₁ a₁.len) n₁)
        ((pdChange (baseSubstitution t θ)).toRingHom x) := by rfl

/-- The map `D_n → D'_{n₁}` on classes of polynomials. -/
theorem baseTruncationMap_algebraMap (t : C ⟶ C₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n)
    (x : MvPolynomial (C.Variables a.len) (A ⧸ G.I)) :
    (baseTruncationMap t θ hn).toRingHom (Ideal.Quotient.mk (order (baseEnvelope C a.len) n)
      ((basePresentation C a.len).pdEnvelope.algebraMap.toRingHom x)) =
      Ideal.Quotient.mk (order (baseEnvelope C₁ a₁.len) n₁)
        ((basePresentation C₁ a₁.len).pdEnvelope.algebraMap.toRingHom
          (MvPolynomial.rename (Chart.substitute t θ) x)) :=
  congrArg (Ideal.Quotient.mk (order (baseEnvelope C₁ a₁.len) n₁))
    (pdChange_algebraMap _ _ (baseSubstitution_hom t θ) x)

/-- The maps `D_n → D'_{n₁}` are those of the changes of mixed charts. -/
theorem chartChange_truncationMap [Smooth f] {M M₁ : MixedChart g f} {b b₁ : SimplexCategory}
    (s : M ⟶ M₁) (θ : a ⟶ a₁) (η : b ⟶ b₁) (hn : n₁ ≤ n) :
    (chartChange s θ η).truncationMap hn = baseTruncationMap s.base θ hn := by rfl

/-- The values of the variables commute with an arrow of base charts. -/
theorem baseEval_substitute (t : C ⟶ C₁) (θ : a ⟶ a₁) (x : MvPolynomial (C.Variables a.len) (A ⧸ G.I)) :
    (basePresentation C₁ a₁.len).baseEval (MvPolynomial.rename (Chart.substitute t θ) x) =
      baseChartMap t ((basePresentation C a.len).baseEval x) := by
  have h : ((basePresentation C₁ a₁.len).baseEval.comp
      (MvPolynomial.rename (R := A ⧸ G.I) (Chart.substitute t θ)).toRingHom) =
      (baseChartMap t).toRingHom.comp (basePresentation C a.len).baseEval := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · exact (congrArg (basePresentation C₁ a₁.len).baseEval (MvPolynomial.rename_C _ c)).trans
        ((MvPolynomial.eval₂Hom_C _ _ c).trans (((baseChartMap t).commutes c).symm.trans
          (congrArg (baseChartMap t) (MvPolynomial.eval₂Hom_C _ _ c).symm)))
    · exact (congrArg (basePresentation C₁ a₁.len).baseEval (MvPolynomial.rename_X _ i)).trans
        ((MvPolynomial.eval₂Hom_X' _ _ _).trans
          (congrArg (baseChartMap t) (MvPolynomial.eval₂Hom_X' (algebraMap (A ⧸ G.I) (baseChartRing C))
            (basePresentation C a.len).gen i).symm))
  exact RingHom.congr_fun h x

/-- The reductions commute with the maps `D_n → D'_{n₁}`. -/
theorem chartReduction_natural (t : C ⟶ C₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n) :
    (truncReduction C₁ a₁.len n₁).comp (baseTruncationMap t θ hn).toRingHom =
      (baseChartMap t).toRingHom.comp (truncReduction C a.len n) := by
  have h : (residueHom (basePresentation C₁ a₁.len).pdEnvelope (basePresentation C₁ a₁.len).baseEval
      le_rfl).comp (pdChange (baseSubstitution t θ)) =
      (DPMorphism.mk' (bot_isDPMorphism (T := botDPRing (baseChartRing C₁))
        (baseChartMap t).toRingHom)).comp (residueHom (basePresentation C a.len).pdEnvelope
          (basePresentation C a.len).baseEval le_rfl) := by
    refine envelope_hom_ext (T := botDPRing (baseChartRing C₁)) (basePresentation C a.len).pdEnvelope
      fun x => ?_
    have h₁ := congrArg (residueHom (basePresentation C₁ a₁.len).pdEnvelope
      (basePresentation C₁ a₁.len).baseEval le_rfl).toRingHom
        (pdChange_algebraMap _ _ (baseSubstitution_hom t θ) x)
    have h₂ := residueHom_algebraMap (basePresentation C₁ a₁.len).pdEnvelope
      (basePresentation C₁ a₁.len).baseEval le_rfl (MvPolynomial.rename (Chart.substitute t θ) x)
    have h₃ := congrArg (baseChartMap t) (residueHom_algebraMap (basePresentation C a.len).pdEnvelope
      (basePresentation C a.len).baseEval le_rfl x)
    exact h₁.trans (h₂.trans ((baseEval_substitute t θ x).trans h₃.symm))
  exact Ideal.Quotient.ringHom_ext (congrArg DPMorphism.toRingHom h)

/-- The maps `D_n → D'_{n₁}` are maps over `A₀`. -/
theorem baseTruncationMap_scalars (t : C ⟶ C₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n) :
    (baseTruncationMap t θ hn).toRingHom.comp (chartTruncationScalars C a.len n) =
      chartTruncationScalars C₁ a₁.len n₁ :=
  RingHom.ext fun x => (baseTruncationMap_algebraMap t θ hn (MvPolynomial.C x)).trans
    (congrArg (fun y => Ideal.Quotient.mk (order (baseEnvelope C₁ a₁.len) n₁)
      ((basePresentation C₁ a₁.len).pdEnvelope.algebraMap.toRingHom y)) (MvPolynomial.rename_C _ x))

/-- The identity induces the identity of `D_n`. -/
theorem baseTruncationMap_id : baseTruncationMap (𝟙 C) (𝟙 a) (le_refl n) = .id _ := by
  refine quotientRing_hom_ext (order_isSubDPIdeal (baseEnvelope C a.len) n) fun x => ?_
  have h : pdChange (baseSubstitution (𝟙 C) (𝟙 a)) = .id (baseEnvelope C a.len).dividedPowers :=
    envelope_hom_ext (basePresentation C a.len).pdEnvelope fun x =>
      (pdChange_algebraMap _ _ (baseSubstitution_hom (𝟙 C) (𝟙 a)) x).trans
        (congrArg (basePresentation C a.len).pdEnvelope.algebraMap.toRingHom
          (MvPolynomial.rename_id_apply x))
  exact congrArg (fun q => Ideal.Quotient.mk (order (baseEnvelope C a.len) n) (q.toRingHom x)) h

/-- The maps `D_n → D'_{n₁}` compose strictly. -/
theorem baseTruncationMap_comp (t : C ⟶ C₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n) (t₁ : C₁ ⟶ C₂) (θ₁ : a₁ ⟶ a₂)
    (hn₁ : n₂ ≤ n₁) : (baseTruncationMap t₁ θ₁ hn₁).comp (baseTruncationMap t θ hn) =
      baseTruncationMap (t ≫ t₁) (θ ≫ θ₁) (hn₁.trans hn) := by
  refine quotientRing_hom_ext (order_isSubDPIdeal (baseEnvelope C a.len) n) fun x => ?_
  have h : (pdChange (baseSubstitution t₁ θ₁)).comp (pdChange (baseSubstitution t θ)) =
      pdChange (baseSubstitution (t ≫ t₁) (θ ≫ θ₁)) := by
    refine envelope_hom_ext (basePresentation C a.len).pdEnvelope fun x => ?_
    have h₁ := congrArg (pdChange (baseSubstitution t₁ θ₁)).toRingHom
      (pdChange_algebraMap _ _ (baseSubstitution_hom t θ) x)
    have h₂ := pdChange_algebraMap _ _ (baseSubstitution_hom t₁ θ₁)
      (MvPolynomial.rename (Chart.substitute t θ) x)
    have h₃ := pdChange_algebraMap _ _ (baseSubstitution_hom (t ≫ t₁) (θ ≫ θ₁)) x
    exact h₁.trans (h₂.trans ((congrArg (basePresentation C₂ a₂.len).pdEnvelope.algebraMap.toRingHom
      (MvPolynomial.rename_rename (Chart.substitute t θ) (Chart.substitute t₁ θ₁) x)).trans h₃.symm))
  exact congrArg (fun q => Ideal.Quotient.mk (order (baseEnvelope C₂ a₂.len) n₂) (q.toRingHom x)) h

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "For a map between divided power charts over
`U' → U` we choose a section on the source of the ring map. Its composite `R → D_n → D'_n` lifts along
the étale map `R → R'` to `R' → D'_n` with prescribed reduction." The lift is unique. -/
theorem existsUnique_chartSection (s : ChartSection C a.len n) (t : C ⟶ C₁) (θ : a ⟶ a₁)
    (hn : n₁ ≤ n) : ∃! s₁ : ChartSection C₁ a₁.len n₁,
      s₁.hom.comp (baseChartMap t).toRingHom = (baseTruncationMap t θ hn).toRingHom.comp s.hom :=
  s.existsUnique_extend _ _ (baseChartMap_etale t) (chartReduction_surjective C₁ a₁.len n₁)
    (ker_chartReduction_le C₁ a₁.len n₁) (RingHom.ext (baseChartMap t).commutes)
    (baseTruncationMap_scalars t θ hn) (chartReduction_natural t θ hn)

/-- The section for the target of an arrow of base charts determined by a section for the source. -/
def ChartSection.change (s : ChartSection C a.len n) (t : C ⟶ C₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n) :
    ChartSection C₁ a₁.len n₁ := (existsUnique_chartSection s t θ hn).choose

/-- The characterizing square of `ChartSection.change`. -/
theorem ChartSection.change_comp (s : ChartSection C a.len n) (t : C ⟶ C₁) (θ : a ⟶ a₁)
    (hn : n₁ ≤ n) : (s.change t θ hn).hom.comp (baseChartMap t).toRingHom =
      (baseTruncationMap t θ hn).toRingHom.comp s.hom :=
  (existsUnique_chartSection s t θ hn).choose_spec.1

/-- The section `ChartSection.change` is the only one with this square. -/
theorem ChartSection.eq_change (s : ChartSection C a.len n) (t : C ⟶ C₁) (θ : a ⟶ a₁)
    (hn : n₁ ≤ n) {s₁ : ChartSection C₁ a₁.len n₁} (h : s₁.hom.comp (baseChartMap t).toRingHom =
      (baseTruncationMap t θ hn).toRingHom.comp s.hom) : s₁ = s.change t θ hn :=
  (existsUnique_chartSection s t θ hn).choose_spec.2 s₁ h

/-- The change of sections along the composite of two arrows of base charts. -/
theorem ChartSection.change_change (s : ChartSection C a.len n) (t : C ⟶ C₁) (θ : a ⟶ a₁)
    (hn : n₁ ≤ n) (t₁ : C₁ ⟶ C₂) (θ₁ : a₁ ⟶ a₂) (hn₁ : n₂ ≤ n₁) :
    (s.change t θ hn).change t₁ θ₁ hn₁ = s.change (t ≫ t₁) (θ ≫ θ₁) (hn₁.trans hn) := by
  refine s.eq_change _ _ _ ?_
  have h₁ := (s.change t θ hn).change_comp t₁ θ₁ hn₁
  have h₂ := s.change_comp t θ hn
  have h₃ := congrArg DPMorphism.toRingHom (baseTruncationMap_comp t θ hn t₁ θ₁ hn₁)
  exact RingHom.ext fun x => (RingHom.congr_fun h₁ (baseChartMap t x)).trans
    ((congrArg (baseTruncationMap t₁ θ₁ hn₁).toRingHom (RingHom.congr_fun h₂ x)).trans
      (RingHom.congr_fun h₃ (s.hom x)))

end BaseChange

/-! ### The ambient algebra of a mixed chart -/

section Ambient

variable [Smooth g] [Smooth f] (M : MixedChart g f) (a : ℕ) (n : ℕ+) (s : ChartSection M.base a n)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The ring of functions of the affine scheme
`W ×_{Spec R} Spec D_n`, with the ideal generated by `J_n` and the divided powers extended by
flatness. -/
@[expose] def chartAmbient : DividedPowerRing.{u} :=
  ambient (truncation (baseEnvelope M.base a) n) s.hom (fibreFunctions_flat M)

/-- The structure map `D_n → Γ(W) ⊗_R D_n`, a map of divided power rings. -/
@[expose] def chartAmbientStructure :
    DPMorphism (truncation (baseEnvelope M.base a) n).dividedPowers (chartAmbient M a n s).dividedPowers :=
  ambientStructure _ s.hom (fibreFunctions_flat M)

/-- The reduction `Γ(W) ⊗_R D_n → Γ(W)`. -/
@[expose] def chartAmbientResidue : chartAmbient M a n s →+* M.functions :=
  ambientResidue (truncReduction M.base a n) s.hom (fibreFunctions M) s.reduce

/-- The inclusion `Γ(W) → Γ(W) ⊗_R D_n` given by the section. -/
@[expose] def chartAmbientFibre : M.functions →+* chartAmbient M a n s :=
  ambientFibre s.hom (fibreFunctions M)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The ambient scheme is smooth over `D_n`. -/
theorem chartAmbient_smooth : (chartAmbientStructure M a n s).toRingHom.Smooth :=
  ambientBase_smooth s.hom (fibreFunctions_smooth M)

/-- The reduction on `D_n`. -/
theorem chartAmbientResidue_structure : (chartAmbientResidue M a n s).comp
    (chartAmbientStructure M a n s).toRingHom = (fibreFunctions M).comp (truncReduction M.base a n) :=
  ambientResidue_base _ _ _ _

/-- The inclusion of `Γ(W)` is a section of the reduction. -/
theorem chartAmbientResidue_fibre :
    (chartAmbientResidue M a n s).comp (chartAmbientFibre M a n s) = RingHom.id M.functions :=
  ambientResidue_fibre _ _ _ _

/-- The reduction is surjective. -/
theorem chartAmbientResidue_surjective : Function.Surjective (chartAmbientResidue M a n s) :=
  ambientResidue_surjective _ _ _ _

/-- The divided power ideal is the extension of `J_n`. -/
theorem chartAmbient_ideal_eq : (chartAmbient M a n s).ideal =
    (truncation (baseEnvelope M.base a) n).ideal.map (chartAmbientStructure M a n s).toRingHom := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "`X_U ↪ Z_n` is cut out by `J_n O_{Z_n}`." -/
theorem ker_chartAmbientResidue :
    RingHom.ker (chartAmbientResidue M a n s) = (chartAmbient M a n s).ideal :=
  (ambient_ideal _ s.hom (fibreFunctions_flat M) (ker_chartReduction M.base a n) s.reduce).symm

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "Flatness extends the base divided powers to this
ideal." On images of `J_n` the divided powers are those of `D_n`. -/
theorem chartAmbient_dpow (k : ℕ) {x : truncation (baseEnvelope M.base a) n}
    (hx : x ∈ (truncation (baseEnvelope M.base a) n).ideal) :
    (chartAmbient M a n s).dividedPowers.dpow k ((chartAmbientStructure M a n s).toRingHom x) =
      (chartAmbientStructure M a n s).toRingHom
        ((truncation (baseEnvelope M.base a) n).dividedPowers.dpow k x) :=
  (chartAmbientStructure M a n s).dpow_comp x hx

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "`n! (J_n O_{Z_n})^{[n]} = 0`." -/
theorem chartAmbient_order : order (chartAmbient M a n s) n = ⊥ :=
  ambient_order _ s.hom (fibreFunctions_flat M) (truncation_order (baseEnvelope M.base a) n)

/-- The ideal of `W` in the ambient scheme is nil. -/
theorem chartAmbient_ideal_le : (chartAmbient M a n s).ideal ≤ nilradical (chartAmbient M a n s) :=
  ideal_le_nilradical_of_order _ (chartAmbient_order M a n s)

/-- The divided power ideal of `D_n` extends into the kernel of the reduction. -/
theorem chartAmbient_map_le : (truncation (baseEnvelope M.base a) n).ideal.map
    (chartAmbientStructure M a n s).toRingHom ≤ RingHom.ker (chartAmbientResidue M a n s) :=
  (ker_chartAmbientResidue M a n s).ge

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "Hence `Z_n` itself is the relative divided power
envelope." On an affine étale `W → X_U` the ring `Γ(W) ⊗_R D_n` is the divided power envelope of
`Γ(W) ⊗_R D_n → Γ(W)` relative to `(D_n, J_n)`. -/
@[expose] def chartAmbientEnvelope : DividedPowerEnvelope (truncation (baseEnvelope M.base a) n)
    (chartAmbientStructure M a n s).toRingHom (RingHom.ker (chartAmbientResidue M a n s))
    (chartAmbient_map_le M a n s) :=
  ambientSelfEnvelope _ s.hom (fibreFunctions_flat M) (ker_chartReduction M.base a n) s.reduce

/-- The divided power ring of this envelope is the ambient algebra. -/
theorem chartAmbientEnvelope_object :
    (chartAmbientEnvelope M a n s).object = chartAmbient M a n s := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The ambient algebra "is already factorially
complete". -/
@[expose] def chartAmbientCompletion : chartAmbient M a n s ≃+*
    (pdSystem (chartAmbient M a n s).dividedPowers).limit :=
  factorialEquiv (chartAmbient M a n s) (chartAmbient_order M a n s)

/-- The comparison with the factorial completion is the canonical map. -/
theorem chartAmbientCompletion_apply (x : chartAmbient M a n s) : chartAmbientCompletion M a n s x =
    (pdSystem (chartAmbient M a n s).dividedPowers).of x := by rfl

end Ambient

/-! ### Maps of ambient algebras -/

section AmbientMaps

variable [Smooth g] [Smooth f] {M M₁ M₂ : MixedChart g f} {a a₁ a₂ : SimplexCategory} {n n₁ n₂ : ℕ+}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "The chosen lift on the source thus pulls back to
the indicated lift on the target": the map of ambient algebras given by an arrow of mixed charts, a map
of the simplicial degree and a decrease of `n`, for two sections which are compatible. -/
@[expose] def chartAmbientMap (e : M ⟶ M₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n)
    (s : ChartSection M.base a.len n) (s₁ : ChartSection M₁.base a₁.len n₁)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom) :
    DPMorphism (chartAmbient M a.len n s).dividedPowers (chartAmbient M₁ a₁.len n₁ s₁).dividedPowers :=
  ambientMap (fibreFunctions_flat M) (fibreFunctions_flat M₁) (baseTruncationMap e.base θ hn)
    (baseChartMap e.base).toRingHom e.pull.hom h.symm (fibreFunctions_natural e)

/-- The map of ambient algebras on `D_n`. -/
theorem chartAmbientMap_structure (e : M ⟶ M₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n)
    (s : ChartSection M.base a.len n) (s₁ : ChartSection M₁.base a₁.len n₁)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom) :
    (chartAmbientMap e θ hn s s₁ h).toRingHom.comp (chartAmbientStructure M a.len n s).toRingHom =
      (chartAmbientStructure M₁ a₁.len n₁ s₁).toRingHom.comp
        (baseTruncationMap e.base θ hn).toRingHom := ambientRingMap_base _ _ _ _ _

/-- The map of ambient algebras on `Γ(W)`. -/
theorem chartAmbientMap_fibre (e : M ⟶ M₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n)
    (s : ChartSection M.base a.len n) (s₁ : ChartSection M₁.base a₁.len n₁)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom) :
    (chartAmbientMap e θ hn s s₁ h).toRingHom.comp (chartAmbientFibre M a.len n s) =
      (chartAmbientFibre M₁ a₁.len n₁ s₁).comp e.pull.hom := ambientRingMap_fibre _ _ _ _ _

/-- The map of ambient algebras induces the map `Γ(W) → Γ(W')` on the reductions. -/
theorem chartAmbientMap_residue (e : M ⟶ M₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n)
    (s : ChartSection M.base a.len n) (s₁ : ChartSection M₁.base a₁.len n₁)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom) :
    (chartAmbientResidue M₁ a₁.len n₁ s₁).comp (chartAmbientMap e θ hn s s₁ h).toRingHom =
      e.pull.hom.comp (chartAmbientResidue M a.len n s) :=
  ambientResidue_map _ _ _ _ _ s.reduce s₁.reduce (chartReduction_natural e.base θ hn)

/-- The maps of ambient algebras compose strictly. -/
theorem chartAmbientMap_comp (e : M ⟶ M₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n) (e₁ : M₁ ⟶ M₂) (θ₁ : a₁ ⟶ a₂)
    (hn₁ : n₂ ≤ n₁) (s : ChartSection M.base a.len n) (s₁ : ChartSection M₁.base a₁.len n₁)
    (s₂ : ChartSection M₂.base a₂.len n₂)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom)
    (h₁ : s₂.hom.comp (baseChartMap e₁.base).toRingHom =
      (baseTruncationMap e₁.base θ₁ hn₁).toRingHom.comp s₁.hom)
    (h₂ : s₂.hom.comp (baseChartMap (e ≫ e₁).base).toRingHom =
      (baseTruncationMap (e ≫ e₁).base (θ ≫ θ₁) (hn₁.trans hn)).toRingHom.comp s.hom) :
    (chartAmbientMap e₁ θ₁ hn₁ s₁ s₂ h₁).comp (chartAmbientMap e θ hn s s₁ h) =
      chartAmbientMap (e ≫ e₁) (θ ≫ θ₁) (hn₁.trans hn) s s₂ h₂ := by
  refine dpMorphism_ext (ambient_hom_ext ?_ ?_)
  · have h₃ := congrArg DPMorphism.toRingHom
      (baseTruncationMap_comp e.base θ hn e₁.base θ₁ hn₁)
    refine RingHom.ext fun x => ?_
    exact (congrArg (chartAmbientMap e₁ θ₁ hn₁ s₁ s₂ h₁).toRingHom
      (RingHom.congr_fun (chartAmbientMap_structure e θ hn s s₁ h) x)).trans
      ((RingHom.congr_fun (chartAmbientMap_structure e₁ θ₁ hn₁ s₁ s₂ h₁) _).trans
        ((congrArg (chartAmbientStructure M₂ a₂.len n₂ s₂).toRingHom (RingHom.congr_fun h₃ x)).trans
          (RingHom.congr_fun (chartAmbientMap_structure (e ≫ e₁) (θ ≫ θ₁) (hn₁.trans hn) s s₂ h₂)
            x).symm))
  · refine RingHom.ext fun x => ?_
    exact (congrArg (chartAmbientMap e₁ θ₁ hn₁ s₁ s₂ h₁).toRingHom
      (RingHom.congr_fun (chartAmbientMap_fibre e θ hn s s₁ h) x)).trans
      ((RingHom.congr_fun (chartAmbientMap_fibre e₁ θ₁ hn₁ s₁ s₂ h₁) _).trans
        (RingHom.congr_fun (chartAmbientMap_fibre (e ≫ e₁) (θ ≫ θ₁) (hn₁.trans hn) s s₂ h₂) x).symm)

end AmbientMaps

/-! ### Étale maps of fibre charts -/

section Local

variable [Smooth g] [Smooth f] (C : Chart g) {W W₁ W₂ : Chart (fibreStructure f C)} (a : ℕ) (n : ℕ+)
  (s : ChartSection C a n)

/-- The map `Γ(W) → Γ(W₁)` of an arrow of fibre charts over a fixed base chart. -/
@[expose] def fibrePull (h : W ⟶ W₁) :
    (⟨C, W⟩ : MixedChart g f).functions →+* (⟨C, W₁⟩ : MixedChart g f).functions := h.base.left.unop.hom

omit [Smooth g] [Smooth f] in
/-- The map `Γ(W) → Γ(W₁)` is étale. -/
theorem fibrePull_etale (h : W ⟶ W₁) : (fibrePull C h).Etale :=
  pull_etale ((fibreInclusion f C).map h)

omit [Smooth g] [Smooth f] in
/-- The map `Γ(W) → Γ(W₁)` is a map over `Γ(U)`. -/
theorem fibrePull_functions (h : W ⟶ W₁) :
    (fibrePull C h).comp (fibreFunctions ⟨C, W⟩) = fibreFunctions ⟨C, W₁⟩ :=
  (fibreFunctions_natural ((fibreInclusion f C).map h)).trans
    (RingHom.ext fun _ => rfl)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The pullback to an étale chart `W₁ → W`: the map
`Γ(W) ⊗_R D_n → Γ(W₁) ⊗_R D_n`, for one section, as a map of divided power rings. -/
@[expose] def chartAmbientLocal (h : W ⟶ W₁) : DPMorphism (chartAmbient ⟨C, W⟩ a n s).dividedPowers
    (chartAmbient ⟨C, W₁⟩ a n s).dividedPowers :=
  ambientLocalMap s.hom (fibreFunctions_flat _) (fibreFunctions_flat _) (fibrePull C h)
    (fibrePull_functions C h)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The scheme `W ×_{Spec R} Spec D_n` "is étale over
`Z_n`", on affine charts. -/
theorem chartAmbientLocal_etale (h : W ⟶ W₁) : (chartAmbientLocal C a n s h).toRingHom.Etale :=
  ambientLocal_etale s.hom _ _ (fibrePull_etale C h)

/-- The ambient algebra of `W₁` is the base change of the one of `W` along `Γ(W) → Γ(W₁)`. -/
theorem chartAmbientLocal_isPushout (h : W ⟶ W₁) :
    IsPushout (CommRingCat.ofHom (ambientFibre s.hom (fibreFunctions (⟨C, W⟩ : MixedChart g f))))
      (CommRingCat.ofHom (fibrePull C h))
      (CommRingCat.ofHom (ambientLocal s.hom (fibrePull C h) (fibrePull_functions C h)))
      (CommRingCat.ofHom (ambientFibre s.hom (fibreFunctions (⟨C, W₁⟩ : MixedChart g f)))) :=
  ambientLocal_isPushout s.hom _ _

/-- The divided power ideal of the étale pullback is the extension of the divided power ideal. -/
theorem chartAmbientLocal_ideal (h : W ⟶ W₁) : (chartAmbient ⟨C, W⟩ a n s).ideal.map
    (chartAmbientLocal C a n s h).toRingHom = (chartAmbient ⟨C, W₁⟩ a n s).ideal :=
  ambientLocal_ideal s.hom (fibreFunctions_flat _) (fibreFunctions_flat _) _ _

/-- The étale pullback commutes with the comparison with the factorial completions. -/
theorem chartAmbientLocal_completion (h : W ⟶ W₁) (x : chartAmbient (⟨C, W⟩ : MixedChart g f) a n s) :
    (pdSystem (chartAmbient (⟨C, W⟩ : MixedChart g f) a n s).dividedPowers).map
      (pdSystem (chartAmbient (⟨C, W₁⟩ : MixedChart g f) a n s).dividedPowers)
      (chartAmbientLocal C a n s h).toRingHom id monotone_id
      (pd_le (chartAmbientLocal C a n s h).isDPMorphism) (chartAmbientCompletion ⟨C, W⟩ a n s x) =
      chartAmbientCompletion ⟨C, W₁⟩ a n s ((chartAmbientLocal C a n s h).toRingHom x) :=
  factorialEquiv_natural (chartAmbientLocal C a n s h) (chartAmbient_order ⟨C, W⟩ a n s)
    (chartAmbient_order ⟨C, W₁⟩ a n s) x

/-- The étale pullback along an identity is the identity. -/
theorem chartAmbientLocal_id : chartAmbientLocal C a n s (𝟙 W) = .id _ :=
  dpMorphism_ext (ambientLocal_id s.hom (fibrePull_functions C (𝟙 W)))

/-- The étale pullbacks compose strictly. -/
theorem chartAmbientLocal_comp (h : W ⟶ W₁) (h₁ : W₁ ⟶ W₂) :
    (chartAmbientLocal C a n s h₁).comp (chartAmbientLocal C a n s h) =
      chartAmbientLocal C a n s (h ≫ h₁) :=
  dpMorphism_ext (ambientLocal_comp s.hom _ (fibrePull_functions C h) _ (fibrePull_functions C h₁)
    (fibrePull_functions C (h ≫ h₁)))

variable (f) in
/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. For one section the ambient algebras form a
functor on the fibre charts over `U`, with values in divided power rings. -/
@[expose] def chartAmbientFunctor : Chart (fibreStructure f C) ⥤ DividedPowerRing.{u} where
  obj W := chartAmbient ⟨C, W⟩ a n s
  map h := chartAmbientLocal C a n s h
  map_id _ := chartAmbientLocal_id C a n s
  map_comp h h₁ := (chartAmbientLocal_comp C a n s h h₁).symm

end Local

end Masullo.PartII.Chapter3.EtaleMixed
