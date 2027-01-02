module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_Reduction
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialDiagonal_Cofinal
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialDiagonal_Envelope

/-!
# The special fibre of the mixed diagonal on étale charts

Complete, Part II, Definition II.3.5.2.1 and Theorem II.3.5.2.2, proof, pp. 187–189
(TeX 15575–15670).

Let `M = (U, V; W, Q)` be a pair of a base chart and a fibre chart and let `a`, `b` be the two
simplicial degrees. On the special fibre we have

* `(D, J) = baseEnvelope M.base a`, the divided power envelope of `A₀[T_{i,v}] → Γ(U)`;
* `(L, H) = mixedEnvelope M a b`, the one of `A₀[T_{i,v}, Z_{j,w}] → Γ(W)`;
* `baseToMixedEnvelope M a b : D → L`, the inclusion of the `T`-variables.

The results on two orders apply: `chartRelativeEnvelope` is the identification of `L/(n! J^{[n]} L)`
with the envelope of `D_n[Z_{j,w}] → Γ(W)` relative to `(D_n, J_n)`, and `chartTwoOrderEquiv` the
cofinality of the diagonal. Every arrow of pairs of charts and all maps of both simplicial degrees give
a change of divided power rings (`chartChange`), strictly compatible with composition. So the quotients
by the two independent orders form one functor (`chartTwoOrders`).
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline DividedPowers
open Masullo.PartII.Chapter2
open Masullo.ADIV.AllOrders (Substitution)
open SpecialDiagonal

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}

/-! ### Presentations of the special fibre -/

section Presentations

variable {R R₁ : Type u} [CommRing R] [CommRing R₁] [Algebra (A ⧸ G.I) R] [Algebra (A ⧸ G.I) R₁]
  {σ σ₁ : Type u} {P : ADIV.AllOrders.Presentation G R σ} {P₁ : ADIV.AllOrders.Presentation G R₁ σ₁}

variable (P) in
/-- The presentation of the special fibre is surjective. -/
theorem baseEval_surjective : Function.Surjective P.baseEval := fun x => by
  have h : x ∈ Algebra.adjoin (A ⧸ G.I) (Set.range P.gen) := P.adjoin.ge trivial
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  exact h

/-- On the special fibre a substitution which renames the variables is the renaming. -/
theorem reducedHom_rename (s : Substitution P P₁) (ρ : σ → σ₁)
    (hs : s.hom = MvPolynomial.rename ρ) (x : MvPolynomial σ (A ⧸ G.I)) :
    s.reducedHom x = MvPolynomial.rename ρ x := by
  refine RingHom.congr_fun (f := s.reducedHom) (g := (MvPolynomial.rename ρ).toRingHom)
    (MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_) x
  · exact (s.reducedHom_C c).trans (MvPolynomial.rename_C ρ c).symm
  · have h₁ : s.reducedHom (MvPolynomial.X i) =
        MvPolynomial.map (Ideal.Quotient.mk G.I) (s.hom (MvPolynomial.X i)) :=
      MvPolynomial.eval₂Hom_X' _ _ _
    have h₂ : MvPolynomial.rename ρ (MvPolynomial.X i : MvPolynomial σ (A ⧸ G.I)) =
        MvPolynomial.X (ρ i) := MvPolynomial.rename_X ρ i
    rw [h₁, hs, MvPolynomial.rename_X, MvPolynomial.map_X]
    exact h₂.symm

/-- The map of divided power envelopes of a substitution, as a map of divided power rings. -/
@[expose] def pdChange (s : Substitution P P₁) :
    DPMorphism P.pdEnvelope.object.dividedPowers P₁.pdEnvelope.object.dividedPowers :=
  .mk' s.pdMap_isDPMorphism

/-- The map of divided power envelopes of a renaming, on the presentation. -/
theorem pdChange_algebraMap (s : Substitution P P₁) (ρ : σ → σ₁)
    (hs : s.hom = MvPolynomial.rename ρ) (x : MvPolynomial σ (A ⧸ G.I)) :
    (pdChange s).toRingHom (P.pdEnvelope.algebraMap.toRingHom x) =
      P₁.pdEnvelope.algebraMap.toRingHom (MvPolynomial.rename ρ x) :=
  (RingHom.congr_fun s.pdMap_comp_algebraMap x).trans
    (congrArg P₁.pdEnvelope.algebraMap.toRingHom (reducedHom_rename s ρ hs x))

end Presentations

/-! ### The presentation of a base chart -/

section Base

/-- The ring `Γ(U)` of a base chart as an algebra over `A₀`. -/
@[expose] def baseChartRing (C : Chart g) : CommAlgCat.{u} (A ⧸ G.I) :=
  letI := (chartScalars g C.U).toAlgebra
  CommAlgCat.of (A ⧸ G.I) C.U.left.unop

/-- The map `Γ(U) → Γ(U')` of an arrow of base charts, over `A₀`. -/
@[expose] def baseChartMap {C C' : Chart g} (t : C ⟶ C') : baseChartRing C →ₐ[A ⧸ G.I] baseChartRing C' :=
  { t.base.left.unop.hom with
    commutes' := fun c => RingHom.congr_fun (chartScalars_comp g t.base) c }

/-- The values of the variables `T_{i,v}` in `Γ(U)`. -/
@[expose] def baseChartValues (C : Chart g) (a : ℕ) : C.Variables a → baseChartRing C := fun i => i.2.val

/-- The values of the variables `T_{i,v}` generate `Γ(U)`. -/
theorem baseChartValues_adjoin (C : Chart g) (a : ℕ) :
    Algebra.adjoin (A ⧸ G.I) (Set.range (baseChartValues C a)) = ⊤ := by
  let := (chartScalars g C.U).toAlgebra
  have h : Algebra.adjoin (A ⧸ G.I) (Set.range (Subtype.val : C.V → C.U.left.unop)) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact top_unique fun x _ => C.generates x
  refine top_unique (h.symm.trans_le (Algebra.adjoin_mono ?_))
  rintro _ ⟨v, rfl⟩
  exact ⟨(0, v), rfl⟩

variable [Smooth g]

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The presentation of `Γ(U)` over `A₀` by `a + 1`
copies of `V`. -/
@[expose] def basePresentation (C : Chart g) (a : ℕ) :
    ADIV.AllOrders.Presentation G (baseChartRing C) (C.Variables a) where
  finite := inferInstanceAs (Finite (Fin (a + 1) × C.V))
  gen := baseChartValues C a
  adjoin := baseChartValues_adjoin C a
  smooth := etaleAlgebra_smooth g C.U

/-- The ideal of the presentation is that of the base chart. -/
theorem basePresentation_K (C : Chart g) (a : ℕ) : (basePresentation C a).K = C.kernel a := by rfl

/-- The change of variables along an arrow of base charts as a substitution of presentations. -/
@[expose] def baseSubstitution {C C' : Chart g} {a a' : SimplexCategory} (t : C ⟶ C') (θ : a ⟶ a') :
    Substitution (basePresentation C a.len) (basePresentation C' a'.len) :=
  Substitution.rename (baseChartMap t) (Chart.substitute t θ) fun _ => rfl

end Base

/-! ### The two envelopes -/

section Envelopes

variable [Smooth g] [Smooth f]

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The ordinary divided power envelope `D` of the
presentation of `Γ(U)` with `a + 1` copies of `V`, on the special fibre, with its ideal `J`. -/
@[expose] def baseEnvelope (C : Chart g) (a : ℕ) : DividedPowerRing.{u} :=
  (basePresentation C a).pdEnvelope.object

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The ordinary divided power envelope `(L, H)` on
one mixed chart. -/
@[expose] def mixedEnvelope (M : MixedChart g f) (a b : ℕ) : DividedPowerRing.{u} :=
  (M.presentation a b).pdEnvelope.object

/-- Paper: Complete Equation (II.3.5.2.1), p. 187. The presentation `A₀[T_{i,v}, Z_{j,w}] → Γ(W)` on the
special fibre. -/
@[expose] def mixedEvaluation (M : MixedChart g f) (a b : ℕ) :
    MvPolynomial (M.base.Variables a ⊕ M.fibre.Variables b) (A ⧸ G.I) →+* M.functions :=
  (M.presentation a b).baseEval

/-- The presentation of the mixed chart restricts to the one of the base chart on the variables
`T_{i,v}`. -/
theorem mixedEvaluation_rename (M : MixedChart g f) (a b : ℕ)
    (x : MvPolynomial (M.base.Variables a) (A ⧸ G.I)) :
    mixedEvaluation M a b (MvPolynomial.rename Sum.inl x) =
      M.baseFunctions.hom ((basePresentation M.base a).baseEval x) := by
  refine RingHom.congr_fun (f := (mixedEvaluation M a b).comp
      (MvPolynomial.rename (R := A ⧸ G.I) Sum.inl).toRingHom)
    (g := (M.baseFunctions.hom : baseChartRing M.base →+* M.functions).comp
      (basePresentation M.base a).baseEval)
    (MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_) x
  · have h₁ := congrArg (mixedEvaluation M a b) (MvPolynomial.rename_C
      (Sum.inl : M.base.Variables a → M.base.Variables a ⊕ M.fibre.Variables b) c)
    have h₂ : mixedEvaluation M a b (MvPolynomial.C c) =
        chartScalars (fibreStructure f M.base) M.fibre.U c := MvPolynomial.eval₂Hom_C _ _ _
    have h₃ : (basePresentation M.base a).baseEval (MvPolynomial.C c) =
        chartScalars g M.base.U c := MvPolynomial.eval₂Hom_C _ _ _
    exact h₁.trans (h₂.trans ((RingHom.congr_fun M.baseFunctions_scalars c).symm.trans
      (congrArg M.baseFunctions.hom h₃).symm))
  · have h₁ := congrArg (mixedEvaluation M a b) (MvPolynomial.rename_X (R := A ⧸ G.I)
      (Sum.inl : M.base.Variables a → M.base.Variables a ⊕ M.fibre.Variables b) i)
    have h₂ : mixedEvaluation M a b (MvPolynomial.X (Sum.inl i)) = M.baseFunctions.hom i.2.val :=
      MvPolynomial.eval₂Hom_X' _ _ _
    have h₃ : (basePresentation M.base a).baseEval (MvPolynomial.X i) = i.2.val :=
      MvPolynomial.eval₂Hom_X' _ _ _
    exact h₁.trans (h₂.trans (congrArg M.baseFunctions.hom h₃).symm)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. On the special fibre the inclusion of the
`T`-variables preserves the presentation ideals. -/
theorem baseKernel_le (M : MixedChart g f) (a b : ℕ) :
    (basePresentation M.base a).baseKernel ≤ (RingHom.ker (mixedEvaluation M a b)).comap
      (MvPolynomial.rename (R := A ⧸ G.I) Sum.inl) := fun x hx =>
  (mixedEvaluation_rename M a b x).trans
    ((congrArg M.baseFunctions.hom (RingHom.mem_ker.mp hx)).trans (map_zero _))

/-- The mixed envelope, with the index set of the variables written as a disjoint union. -/
@[expose] def mixedEnvelopeData (M : MixedChart g f) (a b : ℕ) :
    DividedPowerEnvelope (botDPRing (A ⧸ G.I))
      (MvPolynomial.C (σ := M.base.Variables a ⊕ M.fibre.Variables b))
      (RingHom.ker (mixedEvaluation M a b)) ((M.presentation a b).bot_map_le_baseKernel) :=
  (M.presentation a b).pdEnvelope

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map `D → L` given by the inclusion of the
variables `T_{i,v}`. It "sends `J` to `H` and respects divided powers". -/
@[expose] def baseToMixedEnvelope (M : MixedChart g f) (a b : ℕ) :
    DPMorphism (baseEnvelope M.base a).dividedPowers (mixedEnvelope M a b).dividedPowers :=
  inclusion (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (mixedEnvelopeData M a b) (baseKernel_le M a b)

/-- The map `D → L` on the presentation of the base chart. -/
theorem baseToMixedEnvelope_algebraMap (M : MixedChart g f) (a b : ℕ)
    (x : MvPolynomial (M.base.Variables a) (A ⧸ G.I)) :
    (baseToMixedEnvelope M a b).toRingHom
      ((basePresentation M.base a).pdEnvelope.algebraMap.toRingHom x) =
        (M.presentation a b).pdEnvelope.algebraMap.toRingHom
          (MvPolynomial.rename (M.inBase a b) x) :=
  inclusion_algebraMap (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (mixedEnvelopeData M a b) (baseKernel_le M a b) x

end Envelopes

/-! ### The results at one chart -/

section Chart

variable [Smooth g] [Smooth f] (M : MixedChart g f) (a b : ℕ)

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. "In particular `D_{c,1} = R`." -/
@[expose] def chartTruncationOne (C : Chart g) : truncation (baseEnvelope C a) 1 ≃+* baseChartRing C :=
  truncationOneEquiv (basePresentation C a).pdEnvelope (basePresentation C a).baseEval rfl
    (baseEval_surjective (basePresentation C a))

/-- The isomorphism `D_1 = Γ(U)` on the presentation. -/
theorem chartTruncationOne_mk (C : Chart g) (x : MvPolynomial (C.Variables a) (A ⧸ G.I)) :
    chartTruncationOne a C (Ideal.Quotient.mk (order (baseEnvelope C a) 1)
      ((basePresentation C a).pdEnvelope.algebraMap.toRingHom x)) =
        (basePresentation C a).baseEval x :=
  truncationOneEquiv_mk (basePresentation C a).pdEnvelope (basePresentation C a).baseEval rfl
    (baseEval_surjective (basePresentation C a)) x

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The presentation `D_n[Z_{j,w}] → Γ(W)`. -/
@[expose] def chartEvaluation (n : ℕ+) :
    MvPolynomial (M.fibre.Variables b) (truncation (baseEnvelope M.base a) n) →+* M.functions :=
  relativeEvaluation (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (baseKernel_le M a b) (truncationReduction (baseEnvelope M.base a) n)

/-- The presentation `D_n[Z_{j,w}] → Γ(W)` sends `Z_{j,w}` to `w`. -/
theorem chartEvaluation_X (n : ℕ+) (z : M.fibre.Variables b) :
    chartEvaluation M a b n (MvPolynomial.X z) = z.2.val :=
  (MvPolynomial.eval₂Hom_X' _ _ _).trans (MvPolynomial.eval₂Hom_X' _ _ _)

/-- The presentation `D_n[Z_{j,w}] → Γ(W)` on a class of a polynomial in the variables `T_{i,v}`. -/
theorem chartEvaluation_C (n : ℕ+) (x : MvPolynomial (M.base.Variables a) (A ⧸ G.I)) :
    chartEvaluation M a b n (MvPolynomial.C (Ideal.Quotient.mk (order (baseEnvelope M.base a) n)
      ((basePresentation M.base a).pdEnvelope.algebraMap.toRingHom x))) =
        M.baseFunctions.hom ((basePresentation M.base a).baseEval x) :=
  (relativeEvaluation_C _ _ _ _ _).trans ((baseValue_algebraMap
    (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b) (baseKernel_le M a b)
      (truncationReduction (baseEnvelope M.base a) n) x).trans (mixedEvaluation_rename M a b x))

/-- The presentation `D_n[Z_{j,w}] → Γ(W)` is surjective. -/
theorem chartEvaluation_surjective (n : ℕ+) : Function.Surjective (chartEvaluation M a b n) :=
  relativeEvaluation_surjective (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (baseKernel_le M a b) _ (baseEval_surjective (M.presentation a b))

/-- The ideal `J_n` extends into the kernel of `D_n[Z_{j,w}] → Γ(W)`. -/
theorem chartEvaluation_ideal (n : ℕ+) :
    (truncation (baseEnvelope M.base a) n).ideal.map (MvPolynomial.C (σ := M.fibre.Variables b)) ≤
      RingHom.ker (chartEvaluation M a b n) :=
  ideal_map_le_relativeKernel (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (baseKernel_le M a b) (truncationReduction (baseEnvelope M.base a) n)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. On a mixed chart the ring
`L_n = L/(n! J^{[n]} L)` is the divided power envelope of `D_n[Z_{j,w}] → Γ(W)` relative to
`(D_n, J_n)`. -/
@[expose] def chartRelativeEnvelope (n : ℕ+) :
    DividedPowerEnvelope (truncation (baseEnvelope M.base a) n)
      (MvPolynomial.C (σ := M.fibre.Variables b)) (RingHom.ker (chartEvaluation M a b n))
      (chartEvaluation_ideal M a b n) :=
  relativeEnvelope (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (mixedEnvelopeData M a b) (baseKernel_le M a b) n

/-- The divided power ring of the relative envelope is `L_n`. -/
theorem chartRelativeEnvelope_object (n : ℕ+) : (chartRelativeEnvelope M a b n).object =
    relativeQuotient (baseToMixedEnvelope M a b) n := by rfl

/-- The base `D_n` acts on the relative envelope through the map `D_n → L_n` induced by `D → L`. -/
theorem chartRelativeEnvelope_structureMap (n : ℕ+) : (chartRelativeEnvelope M a b n).structureMap =
    relativeStructure (baseToMixedEnvelope M a b) n :=
  relativeEnvelope_structureMap (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (mixedEnvelopeData M a b) (baseKernel_le M a b) n

/-- The actual map on generators sends `Z_{j,w}` to the class of `Z_{j,w}`. -/
theorem chartRelativeEnvelope_X (n : ℕ+) (z : M.fibre.Variables b) :
    (chartRelativeEnvelope M a b n).algebraMap.toRingHom (MvPolynomial.X z) =
      Ideal.Quotient.mk (baseIdeal (baseToMixedEnvelope M a b) n)
        ((M.presentation a b).pdEnvelope.algebraMap.toRingHom
          (MvPolynomial.X (M.inFibre a b z))) :=
  relativeEnvelope_X (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (mixedEnvelopeData M a b) (baseKernel_le M a b) n z

/-- The actual map on generators sends `T_{i,v}` to the class of `T_{i,v}`. -/
theorem chartRelativeEnvelope_T (n : ℕ+) (i : M.base.Variables a) :
    (chartRelativeEnvelope M a b n).algebraMap.toRingHom
      (MvPolynomial.C (Ideal.Quotient.mk (order (baseEnvelope M.base a) n)
        ((basePresentation M.base a).pdEnvelope.algebraMap.toRingHom (MvPolynomial.X i)))) =
      Ideal.Quotient.mk (baseIdeal (baseToMixedEnvelope M a b) n)
        ((M.presentation a b).pdEnvelope.algebraMap.toRingHom (MvPolynomial.X (M.inBase a b i))) := by
  have h₁ := relativeEnvelope_C (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (mixedEnvelopeData M a b) (baseKernel_le M a b) n
      ((basePresentation M.base a).pdEnvelope.algebraMap.toRingHom (MvPolynomial.X i))
  have h₂ := (baseToMixedEnvelope_algebraMap M a b (MvPolynomial.X i)).trans
    (congrArg (M.presentation a b).pdEnvelope.algebraMap.toRingHom
      (MvPolynomial.rename_X (M.inBase a b) i))
  exact h₁.trans (congrArg (Ideal.Quotient.mk (baseIdeal (baseToMixedEnvelope M a b) n)) h₂)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. On a mixed chart the completion
`L̂ = lim_k L/(k! H^{[k]})` is the limit of `L/(n! J^{[n]} L + k! H^{[k]})` over independent `n`
and `k`. -/
@[expose] def chartTwoOrderEquiv :
    (M.presentation a b).pdLevels.limit ≃+* twoOrderLimit (baseToMixedEnvelope M a b) :=
  twoOrderEquiv (baseToMixedEnvelope M a b)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. On a mixed chart the completion `L̂` is the limit
over `n` of the factorial completions of the relative envelopes `L_n`. -/
@[expose] def chartIteratedEquiv :
    (M.presentation a b).pdLevels.limit ≃+* iteratedLimit (baseToMixedEnvelope M a b) :=
  iteratedEquiv (baseToMixedEnvelope M a b)

end Chart

/-! ### Substitutions -/

section Substitutions

variable [Smooth g] [Smooth f] {M M₁ M₂ : MixedChart g f} {a a₁ a₂ b b₁ b₂ : SimplexCategory}

/-- The base substitution renames the variables. -/
theorem baseSubstitution_hom {C C₁ : Chart g} (t : C ⟶ C₁) (θ : a ⟶ a₁) :
    (baseSubstitution t θ).hom = MvPolynomial.rename (Chart.substitute t θ) := by rfl

/-- The mixed substitution renames the variables. -/
theorem mixedSubstitution_hom (s : M ⟶ M₁) (θ : a ⟶ a₁) (η : b ⟶ b₁) :
    (MixedChart.substitution s θ η).hom = MvPolynomial.rename (MixedChart.substitute s θ η) := by rfl

/-- Paper: Complete Definition II.3.5.2.1, p. 188. An arrow of pairs of charts and maps of the two
simplicial degrees give a map `D → D'` and a map `L → L'` of divided power rings which commute with
the inclusion of the base variables. -/
@[expose] def chartChange (s : M ⟶ M₁) (θ : a ⟶ a₁) (η : b ⟶ b₁) :
    Change (baseToMixedEnvelope M a.len b.len) (baseToMixedEnvelope M₁ a₁.len b₁.len) where
  base := pdChange (baseSubstitution s.base θ)
  total := pdChange (MixedChart.substitution s θ η)
  comm := by
    refine congrArg DPMorphism.toRingHom (envelope_hom_ext (basePresentation M.base a.len).pdEnvelope
      (f := (pdChange (MixedChart.substitution s θ η)).comp (baseToMixedEnvelope M a.len b.len))
      (g := (baseToMixedEnvelope M₁ a₁.len b₁.len).comp (pdChange (baseSubstitution s.base θ)))
      fun x => ?_)
    have h₁ := congrArg (pdChange (MixedChart.substitution s θ η)).toRingHom
      (baseToMixedEnvelope_algebraMap M a.len b.len x)
    have h₂ := pdChange_algebraMap (MixedChart.substitution s θ η) _
      (mixedSubstitution_hom s θ η) (MvPolynomial.rename (M.inBase a.len b.len) x)
    have h₃ := congrArg (baseToMixedEnvelope M₁ a₁.len b₁.len).toRingHom
      (pdChange_algebraMap (baseSubstitution s.base θ) _ (baseSubstitution_hom s.base θ) x)
    have h₄ := baseToMixedEnvelope_algebraMap M₁ a₁.len b₁.len
      (MvPolynomial.rename (Chart.substitute s.base θ) x)
    have h₅ : MvPolynomial.rename (MixedChart.substitute s θ η)
        (MvPolynomial.rename (M.inBase a.len b.len) x) =
        MvPolynomial.rename (M₁.inBase a₁.len b₁.len)
          (MvPolynomial.rename (Chart.substitute s.base θ) x) :=
      (MvPolynomial.rename_rename (M.inBase a.len b.len) (MixedChart.substitute s θ η) x).trans
        (MvPolynomial.rename_rename (Chart.substitute s.base θ) (M₁.inBase a₁.len b₁.len) x).symm
    exact h₁.trans (h₂.trans ((congrArg (M₁.presentation a₁.len b₁.len).pdEnvelope.algebraMap.toRingHom
      h₅).trans (h₃.trans h₄).symm))

/-- The change of the mixed envelopes on the presentation. -/
theorem chartChange_total_algebraMap (s : M ⟶ M₁) (θ : a ⟶ a₁) (η : b ⟶ b₁)
    (x : MvPolynomial (M.Variables a.len b.len) (A ⧸ G.I)) :
    (chartChange s θ η).total.toRingHom
      ((M.presentation a.len b.len).pdEnvelope.algebraMap.toRingHom x) =
        (M₁.presentation a₁.len b₁.len).pdEnvelope.algebraMap.toRingHom
          (MvPolynomial.rename (MixedChart.substitute s θ η) x) :=
  pdChange_algebraMap _ _ (mixedSubstitution_hom s θ η) x

/-- The change of the base envelopes on the presentation. -/
theorem chartChange_base_algebraMap (s : M ⟶ M₁) (θ : a ⟶ a₁) (η : b ⟶ b₁)
    (x : MvPolynomial (M.base.Variables a.len) (A ⧸ G.I)) :
    (chartChange s θ η).base.toRingHom
      ((basePresentation M.base a.len).pdEnvelope.algebraMap.toRingHom x) =
        (basePresentation M₁.base a₁.len).pdEnvelope.algebraMap.toRingHom
          (MvPolynomial.rename (Chart.substitute s.base θ) x) :=
  pdChange_algebraMap _ _ (baseSubstitution_hom s.base θ) x

/-- The identity arrow gives the identity change. -/
theorem chartChange_id (M : MixedChart g f) (a b : SimplexCategory) :
    chartChange (𝟙 M) (𝟙 a) (𝟙 b) = Change.refl (baseToMixedEnvelope M a.len b.len) := by
  refine Change.ext (envelope_hom_ext (basePresentation M.base a.len).pdEnvelope fun x => ?_)
    (envelope_hom_ext (M.presentation a.len b.len).pdEnvelope fun x => ?_)
  · have h : Chart.substitute (𝟙 M : M ⟶ M).base (𝟙 a) = id := rfl
    refine (chartChange_base_algebraMap (𝟙 M) (𝟙 a) (𝟙 b) x).trans ?_
    rw [h, MvPolynomial.rename_id_apply]
    rfl
  · have h : MixedChart.substitute (𝟙 M) (𝟙 a) (𝟙 b) = id :=
      funext fun i => by rcases i with i | j <;> rfl
    refine (chartChange_total_algebraMap (𝟙 M) (𝟙 a) (𝟙 b) x).trans ?_
    rw [h, MvPolynomial.rename_id_apply]
    rfl

/-- Paper: Complete Definition II.3.5.2.1, p. 188. "These operations compose." -/
theorem chartChange_comp (s : M ⟶ M₁) (t : M₁ ⟶ M₂) (θ : a ⟶ a₁) (θ₁ : a₁ ⟶ a₂) (η : b ⟶ b₁)
    (η₁ : b₁ ⟶ b₂) : chartChange (s ≫ t) (θ ≫ θ₁) (η ≫ η₁) =
      (chartChange s θ η).trans (chartChange t θ₁ η₁) := by
  refine Change.ext (envelope_hom_ext (basePresentation M.base a.len).pdEnvelope fun x => ?_)
    (envelope_hom_ext (M.presentation a.len b.len).pdEnvelope fun x => ?_)
  · have h : Chart.substitute (s ≫ t).base (θ ≫ θ₁) =
        Chart.substitute t.base θ₁ ∘ Chart.substitute s.base θ := rfl
    have h₁ := congrArg (chartChange t θ₁ η₁).base.toRingHom (chartChange_base_algebraMap s θ η x)
    have h₂ := chartChange_base_algebraMap t θ₁ η₁ (MvPolynomial.rename (Chart.substitute s.base θ) x)
    refine (chartChange_base_algebraMap (s ≫ t) (θ ≫ θ₁) (η ≫ η₁) x).trans ?_
    rw [h, ← MvPolynomial.rename_rename]
    exact (h₁.trans h₂).symm
  · have h : MixedChart.substitute (s ≫ t) (θ ≫ θ₁) (η ≫ η₁) =
        MixedChart.substitute t θ₁ η₁ ∘ MixedChart.substitute s θ η :=
      funext fun i => by rcases i with i | j <;> rfl
    have h₁ := congrArg (chartChange t θ₁ η₁).total.toRingHom (chartChange_total_algebraMap s θ η x)
    have h₂ := chartChange_total_algebraMap t θ₁ η₁
      (MvPolynomial.rename (MixedChart.substitute s θ η) x)
    refine (chartChange_total_algebraMap (s ≫ t) (θ ≫ θ₁) (η ≫ η₁) x).trans ?_
    rw [h, ← MvPolynomial.rename_rename]
    exact (h₁.trans h₂).symm

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The identification of `L_n` with the relative
envelope commutes with all substitutions and with the decrease of `n`. On `D_n[Z_{j,w}]` the map acts
by `D_n → D'_{n₁}` on coefficients and by `Z_{j,w} ↦ Z_{η(j), h^* w}`. -/
theorem chartRelativeEnvelope_natural (s : M ⟶ M₁) (θ : a ⟶ a₁) (η : b ⟶ b₁) {n n₁ : ℕ+}
    (hn : n₁ ≤ n)
    (x : MvPolynomial (M.fibre.Variables b.len) (truncation (baseEnvelope M.base a.len) n)) :
    ((chartChange s θ η).relativeMap hn).toRingHom
      ((chartRelativeEnvelope M a.len b.len n).algebraMap.toRingHom x) =
        (chartRelativeEnvelope M₁ a₁.len b₁.len n₁).algebraMap.toRingHom
          (MvPolynomial.rename (fun j : M.fibre.Variables b.len =>
            ((η.toOrderHom j.1, ⟨s.pull j.2.val, s.labels _ j.2.property⟩) :
              M₁.fibre.Variables b₁.len))
            (MvPolynomial.map ((chartChange s θ η).truncationMap hn).toRingHom x)) :=
  relativeEnvelope_natural (F := mixedEnvelopeData M a.len b.len)
    (F₁ := mixedEnvelopeData M₁ a₁.len b₁.len) (chartChange s θ η) _
    (fun z => (chartChange_total_algebraMap s θ η (MvPolynomial.X (Sum.inr z))).trans
      (congrArg (M₁.presentation a₁.len b₁.len).pdEnvelope.algebraMap.toRingHom
        (MvPolynomial.rename_X _ _))) hn x

variable (g f) in
/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The rings `L/(n! J^{[n]} L + k! H^{[k]})` as one
functor of the pair of charts, the two simplicial degrees and the two independent orders. It contains
all substitutions and all transition maps. -/
@[expose] def chartTwoOrders :
    ((MixedChart g f × SimplexCategory) × SimplexCategory) × (ℕ+ × ℕ+)ᵒᵈ ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (mixedEnvelope i.1.1.1 i.1.1.2.len i.1.2.len ⧸
    mixedOrderIdeal (baseToMixedEnvelope i.1.1.1 i.1.1.2.len i.1.2.len)
      (OrderDual.ofDual i.2).1 (OrderDual.ofDual i.2).2)
  map s := CommRingCat.ofHom ((chartChange s.1.1.1 s.1.1.2 s.1.2).twoOrderMap
    (leOfHom s.2).1 (leOfHom s.2).2)
  map_id i := CommRingCat.hom_ext ((congrArg (fun c : Change _ _ => c.twoOrderMap le_rfl le_rfl)
    (chartChange_id i.1.1.1 i.1.1.2 i.1.2)).trans
      (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)))
  map_comp s t := CommRingCat.hom_ext ((congrArg (fun c : Change _ _ =>
    c.twoOrderMap ((leOfHom t.2).1.trans (leOfHom s.2).1) ((leOfHom t.2).2.trans (leOfHom s.2).2))
      (chartChange_comp s.1.1.1 t.1.1.1 s.1.1.2 t.1.1.2 s.1.2 t.1.2)).trans
        (Change.twoOrderMap_trans _ _ (leOfHom s.2).1 (leOfHom t.2).1 (leOfHom s.2).2
          (leOfHom t.2).2))

/-- The functor on classes. -/
theorem chartTwoOrders_map_mk {n n₁ k k₁ : ℕ+} (s : M ⟶ M₁) (θ : a ⟶ a₁) (η : b ⟶ b₁)
    (h : OrderDual.toDual (n, k) ⟶ OrderDual.toDual (n₁, k₁)) (x : mixedEnvelope M a.len b.len) :
    ((chartTwoOrders g f).map (X := (((M, a), b), OrderDual.toDual (n, k)))
      (Y := (((M₁, a₁), b₁), OrderDual.toDual (n₁, k₁))) (((s, θ), η), h)).hom
        (Ideal.Quotient.mk (mixedOrderIdeal (baseToMixedEnvelope M a.len b.len) n k) x) =
      Ideal.Quotient.mk (mixedOrderIdeal (baseToMixedEnvelope M₁ a₁.len b₁.len) n₁ k₁)
        ((chartChange s θ η).total.toRingHom x) := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The cofinality of the diagonal is compatible
with all substitutions: the map of `L̂` induced by a substitution is the map of the limits over the
two independent orders. -/
theorem chartTwoOrderEquiv_natural (s : M ⟶ M₁) (θ : a ⟶ a₁) (η : b ⟶ b₁)
    (x : (M.presentation a.len b.len).pdLevels.limit) :
    letI := (M.presentation a.len b.len).pdLimitAlgebra
    letI := (M₁.presentation a₁.len b₁.len).pdLimitAlgebra
    chartTwoOrderEquiv M₁ a₁.len b₁.len ((MixedChart.substitution s θ η).pdLimitMap x) =
      (chartChange s θ η).limitMap (chartTwoOrderEquiv M a.len b.len x) :=
  twoOrderEquiv_natural (chartChange s θ η) x

end Substitutions

end Masullo.PartII.Chapter3.EtaleMixed
