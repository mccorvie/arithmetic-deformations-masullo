module

public import Masullo.AppendixA.AffineDiagram.MixedEvaluation
import Masullo.AppendixA.AffineDiagram.IntegralRecovery_Imports

/-! Complete, Appendix A.

ADI v1, §4.2.2, pp. 53–55: Propositions 4.2.20 (`prop:affcomp-recovery`, TeX lines 3495–3574)
and 4.2.21 (`prop:affcomp-transport`, TeX lines 3578–3679), comparison of the arithmetic diagram
with the integral affine pullback.

Proposition 4.2.20 is stated as the equality (4.2.41) of morphisms of `D(S_m)` for every arrow
(`recovery_finite`, `allArrows`), for independently chosen charts (`recovery_finite_charts`) and
for independently chosen arithmetic diagrams (`independent`), together with the comparison of the
two spans as towers in `m` (`SpanComparison`, `towerSpan`). Proposition 4.2.21 is stated for an
arbitrary strict model `K` of Proposition 4.2.12 with a coherent unit, through the completed
strict diagram of `Sec4n`, with the specified limit components (`isLimitComponent`).

This module also re-exports the whole of ADI §4 (`Sec4a`–`Sec4p`, `Sec4o`–`Sec4o2`) through its
imports.

Deviation (whole file): the printed `𝒦^aff` is a functor of `∞`-categories obtained by
transport along (4.2.48); we record the strict representative `completedCh K` with its specified
vertex equivalences, and its image in the homotopy category `D(Ŝ)`, whose arrows are prescribed by
(4.2.46). -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory Limits
open Masullo.ADII (h)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings ZeroObject
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

section Sec4Helpers

/-- The arithmetic diagram vanishes on the singleton string of an algebra with empty special
fibre. -/
private theorem sec4_isZero_arith (Ch : Choices) (m : ℕ) (R : AffObj) (hR : ¬ SpecialNonempty R) :
    IsZero ((arithDiagram m Ch).obj (singleton R)) :=
  DerivedCategory.Q.map_isZero (isZero_fiberFunctor m Ch (singleton R) hR)

/-- The completed chart complex vanishes when `R/hR = 0`. -/
private theorem sec4_isZero_chartComplex {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (hR : hIdeal R = ⊤) : IsZero g.complex := by
  have hsub : Subsingleton (AdicCompletion (hIdeal R) R) :=
    ⟨fun _ _ ↦ AdicCompletion.ext fun n ↦
      @Subsingleton.elim _ (Submodule.Quotient.subsingleton_iff.mpr (by
        rw [hR, Ideal.top_pow, Submodule.top_smul])) _ _⟩
  rw [IsZero.iff_id_eq_zero]
  ext i x
  exact funext fun _ ↦ Subsingleton.elim _ _

/-- The derived reduction of `L_R` vanishes when `R/hR = 0`. -/
private theorem sec4_isZero_reduction (Ch : Choices) (m : ℕ) (R : AffObj)
    (hR : ¬ SpecialNonempty R) :
    IsZero ((derivedReduction m).obj (overHat.obj (Ch.chart R).complex)) := by
  have htop : hIdeal R.ring = ⊤ := by
    rw [← Ideal.Quotient.subsingleton_iff]
    exact not_nontrivial_iff_subsingleton.mp hR
  have hc := sec4_isZero_chartComplex (Ch.chart R) htop
  have hpz : (toSmC m).PreservesZeroMorphisms :=
    inferInstanceAs ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).mapHomologicalComplex
      (.up ℕ)).PreservesZeroMorphisms
  have h1 : IsZero ((toSmC m).obj (Ch.chart R).complex) := (toSmC m).map_isZero hc
  have h2 : IsZero ((extZ m).obj (lComplex m (Ch.chart R))) := (extZ m).map_isZero h1
  exact (DerivedCategory.Q.map_isZero h2).of_iso (redIso m (Ch.chart R))

/-- Conjugating an identity by an isomorphism and transport gives an identity. -/
private theorem sec4_conj_id {K K' A : DerivedCategory (ModuleCat.{0} Sh)} (e : K' = K)
    (j : A ⟶ K) [IsIso j] (M : A ⟶ A) (hM : M = 𝟙 A) :
    eqToHom e ≫ inv j ≫ M ≫ j ≫ eqToHom e.symm = 𝟙 K' := by
  subst e hM
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, IsIso.inv_hom_id]

/-- Conjugation by isomorphisms and transports is compatible with composition. -/
private theorem sec4_conj_comp {K₁ K₁' K₂ K₂' K₃ K₃' A₁ A₂ A₃ : DerivedCategory (ModuleCat.{0} Sh)}
    (e₁ : K₁' = K₁) (e₂ : K₂' = K₂) (e₃ : K₃' = K₃)
    (j₁ : A₁ ⟶ K₁) (j₂ : A₂ ⟶ K₂) (j₃ : A₃ ⟶ K₃) [IsIso j₁] [IsIso j₂]
    (M₁₂ : A₁ ⟶ A₂) (M₂₃ : A₂ ⟶ A₃) (M₁₃ : A₁ ⟶ A₃) (hM : M₁₃ = M₁₂ ≫ M₂₃) :
    eqToHom e₁ ≫ inv j₁ ≫ M₁₃ ≫ j₃ ≫ eqToHom e₃.symm =
      (eqToHom e₁ ≫ inv j₁ ≫ M₁₂ ≫ j₂ ≫ eqToHom e₂.symm) ≫
        (eqToHom e₂ ≫ inv j₂ ≫ M₂₃ ≫ j₃ ≫ eqToHom e₃.symm) := by
  subst e₁ e₂ e₃ hM
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc,
    IsIso.hom_inv_id_assoc]

end Sec4Helpers

/-! ### Proposition 4.2.20: recovery of the integral affine pullbacks -/

section Comparison

variable (Ch : Choices)

/-- Paper: Complete Proposition A.4.2.23, p. 525. The chosen coordinates make every object of `𝒞` an affine
chart in the sense of §3.4; arrows are all `S`-algebra maps on both sides. -/
@[expose] def toAffineChart : AffObj ⥤ AffineChart where
  obj R := ⟨R.ring, Ch.dim R, Ch.chart R⟩
  map f := toAlg f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Proposition A.4.2.22, p. 524, display (A.4.2.41). For every `S`-algebra homomorphism
`f : R₁ → R₂` of `𝒞` (with `R₂/hR₂ ≠ 0`; otherwise both sides vanish) the integral pullback
reduces to the arithmetic pullback:
`f*_int ⊗^L_Ŝ S_m = f*_{ar,m}` in `Hom_{D(S_m)}(L_{1,m}, L_{2,m})`, with the term identifications
`η_{i,m}` of Definition 4.2.17. For independently chosen charts on source and target (including
the change of étale coordinates when `f` is the identity) see `recovery_finite_charts`; for all
arrows including those with empty special fibre of the target see `allArrows`; for the comparison
between independently chosen arithmetic diagrams see `independent`; the second sentence of
Proposition 4.2.20 (compatibility of the comparison of spans with reduction in `m`, (4.2.42)–(4.2.43))
is `towerSpan`. -/
theorem recovery_finite (m : ℕ) (hm : 1 ≤ m) {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂)
    (h₂ : SpecialNonempty R₂) :
    (derivedReduction m).map
        (AffineChart.map (X := (toAffineChart Ch).obj R₁) (Y := (toAffineChart Ch).obj R₂) (toAlg f)) =
      arPullback m Ch f h₂ := by
  sorry

/-- Paper: Complete Proposition A.4.2.22, p. 524, display (A.4.2.41), for independently chosen charts on source
and target (including the change of étale coordinates when `f = 𝟙 R`): the reduction of the
integral pullback between arbitrary charts `g₁`, `g₂` is the arithmetic pullback conjugated by the
changes of étale coordinates to and from the chosen charts. -/
theorem recovery_finite_charts (m : ℕ) (hm : 1 ≤ m) (Ch : Choices)
    {R₁ R₂ : AffObj} {d₁ d₂ : ℕ} (g₁ : Chart S R₁.ring d₁) (g₂ : Chart S R₂.ring d₂)
    (f : R₁ ⟶ R₂) (h₂ : SpecialNonempty R₂) :
    (derivedReduction m).map
        (AffineChart.map (X := ⟨R₁.ring, d₁, g₁⟩) (Y := ⟨R₂.ring, d₂, g₂⟩) (toAlg f)) =
      (derivedReduction m).map (AffineChart.change g₁ (Ch.chart R₁)) ≫
        arPullback m Ch f h₂ ≫
        (derivedReduction m).map (AffineChart.change (Ch.chart R₂) g₂) := by
  have hnat := AffineChart.change_natural (toAlg f) g₁ (Ch.chart R₁) g₂ (Ch.chart R₂)
  have hcoc : AffineChart.change g₂ (Ch.chart R₂) ≫ AffineChart.change (Ch.chart R₂) g₂ = 𝟙 _ := by
    rw [AffineChart.change_cocycle]
    exact AffineChart.map_id ⟨R₂.ring, d₂, g₂⟩
  have hkey : AffineChart.map (X := ⟨R₁.ring, d₁, g₁⟩) (Y := ⟨R₂.ring, d₂, g₂⟩) (toAlg f) =
      AffineChart.change g₁ (Ch.chart R₁) ≫
        AffineChart.map (X := ⟨R₁.ring, Ch.dim R₁, Ch.chart R₁⟩)
          (Y := ⟨R₂.ring, Ch.dim R₂, Ch.chart R₂⟩) (toAlg f) ≫
        AffineChart.change (Ch.chart R₂) g₂ := by
    rw [← Category.assoc, ← hnat, Category.assoc, hcoc, Category.comp_id]
  rw [hkey, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact congrArg (fun t ↦ (derivedReduction m).map (AffineChart.change g₁ (Ch.chart R₁)) ≫ t ≫
    (derivedReduction m).map (AffineChart.change (Ch.chart R₂) g₂)) (recovery_finite Ch m hm f h₂)

/-- Paper: Complete Proposition A.4.2.22, p. 524. Non-vacuity: on the polynomial line the arithmetic pullback
of the identity at precision `h` is the identity of a nonzero object. -/
theorem recovery_witness : ∃ (R : AffObj) (hR : SpecialNonempty R),
    arPullback 1 Ch (𝟙 R) hR = 𝟙 _ ∧
      ¬ IsZero ((derivedReduction 1).obj (overHat.obj (Ch.chart R).complex)) := by
  obtain ⟨R, hne⟩ := edgePullback_witness Ch
  have hR : SpecialNonempty R := by
    by_contra hR
    exact hne ((sec4_isZero_arith Ch 1 R hR).eq_of_src _ _)
  refine ⟨R, hR, ?_, fun hz ↦ hne ((hz.of_iso (etaR 1 Ch R hR).symm).eq_of_src _ _)⟩
  have hσ : SpecialNonempty (last.obj (ofHom (𝟙 R))) := hR
  have hsrc : IsIso ((arithDiagram 1 Ch).map (sourceFace (𝟙 R))) := by
    have hi := isIso_faceFiber_of_last 1 Ch (sourceFace (𝟙 R)) hσ rfl (last_endpoints (𝟙 R)).1
    show IsIso (DerivedCategory.Q.map ((fiberFunctor 1 Ch).map (sourceFace (𝟙 R))))
    rw [fiberFunctor_map 1 Ch (sourceFace (𝟙 R)) hσ, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    infer_instance
  have htgt := isIso_targetFace 1 Ch (𝟙 R)
  have hT : IsIso (edgePullback 1 Ch (𝟙 R)) := by
    show IsIso ((arithDiagram 1 Ch).map (sourceFace (𝟙 R)) ≫
      @inv _ _ _ _ ((arithDiagram 1 Ch).map (targetFace (𝟙 R))) htgt)
    infer_instance
  have hidem : edgePullback 1 Ch (𝟙 R) ≫ edgePullback 1 Ch (𝟙 R) = edgePullback 1 Ch (𝟙 R) := by
    have h2 := edgePullback_comp 1 Ch (𝟙 R) (𝟙 R)
    rw [Category.comp_id] at h2
    exact h2.symm
  have hone : edgePullback 1 Ch (𝟙 R) = 𝟙 _ := by
    rw [← cancel_mono (edgePullback 1 Ch (𝟙 R)), hidem, Category.id_comp]
  rw [arPullback_eq_edge, hone, Category.id_comp, Iso.hom_inv_id]

variable {Ch} (K : KanModel Ch)

/-- Paper: Complete Proposition A.4.2.23, p. 525, display (A.4.2.47), reduced modulo `hᵐ`. The term
identification `e_R` modulo `hᵐ`:
`𝒬(R) ⊗^L S_m ≃ 𝒬_m(R) ≃ F_m((R)) ≃ L_m(R, g_R) ≃ L_R ⊗^L S_m`, through the reduction (4.2.30), the
singleton unit of Proposition 4.2.12 and the term comparison of Lemma 4.2.11. -/
def termRed (H : Coherent K) (m : ℕ) (R : AffObj) (hR : SpecialNonempty R) :
    (derivedReduction m).obj ((completedDiagram K).obj R) ≅
      (derivedReduction m).obj (overHat.obj (Ch.chart R).complex) :=
  (completedReduction K m).app R ≪≫ ((qmUnit K H m).app (singleton R)).symm ≪≫ (etaR m Ch R hR).symm

/-- Paper: Complete Proposition A.4.2.23, p. 525, display (A.4.2.47). The `m`th component of the map from the
termwise completion of the chart complex into the tower: the termwise reduction
`S_m ⊗_Ŝ L̂_R → L_m(R, g_R)`, the canonical map into `F_m((R))` of Lemma 4.2.11, and the unit
`F_m((R)) → 𝒬_m(R)` of the strict model. -/
def unitToG (m : ℕ) (R : AffObj) (hr : SpecialNonempty R) :=
  redCochain m (Ch.chart R) ≫ lastObjectMap m Ch (singleton R) hr ≫
    eqToHom (fiberFunctor_obj m Ch (singleton R) hr).symm ≫ K.unit m (singleton R)

open CochainComplex.HomComplex in
/-- Paper: Complete Propositions A.4.2.22–A.4.2.23, pp. 524, 525, `eq:affcomp-vertexchange`, display (A.4.2.47),
TeX lines 3622–3627. The component `a : 𝒬(R) ≅ L_R` is the specified one: its inverse is induced
on the Milnor fibre `fib(1 − shift)` by an actual cochain map `u : L̂_R → ∏_m 𝒬_m(R)` whose `m`th
component transposes to `unitToG`, compatible with the tower (`(1 − shift) u = 0` strictly, with
the zero nullhomotopy). (Agreement of all finite reductions alone does not pin down a map in
`D(Ŝ)`: `lim¹`-type off-diagonal maps between derived complete complexes can vanish at every
finite reduction.) -/
@[expose] def isLimitComponent (R : AffObj) (hr : SpecialNonempty R)
    (a : (completedDiagram K).obj R ≅ overHat.obj (Ch.chart R).complex) : Prop :=
  let X := (towerSh K).flip.obj R
  ∃ (u : hatZ (Ch.chart R).complex ⟶ towerProd X)
    (hu : δ (-1) 0 (0 : Cochain _ _ (-1)) + Cochain.ofHom (u ≫ towerShift X) = 0),
    (∀ m, extTranspose m (Y := (K.G m).obj R)
        (u ≫ Pi.π (fun i : ℕ ↦ X.obj (Opposite.op i)) m) = unitToG K m R hr) ∧
      a.inv = DerivedCategory.Q.map (CochainComplex.mappingCocone.lift (towerShift X) u 0 hu)

/-- Paper: Complete Propositions A.4.2.22 and A.4.2.23, pp. 524, 525 (consequence of the specified components).
If the components of `a : 𝒬 ≅ (R ↦ L_R, f ↦ f*_int)` are the specified limit components
(`isLimitComponent`), then they reduce modulo every `hᵐ` to the term identifications
`termRed`. -/
theorem transport_reduction (H : Coherent K)
    (a : completedDiagram K ≅ toAffineChart Ch ⋙ AffineChart.functor)
    (ha : ∀ R hr, isLimitComponent K R hr (a.app R)) (m : ℕ) (R : AffObj)
    (hR : SpecialNonempty R) :
    (derivedReduction m).map (a.hom.app R) = (termRed K H m R hR).hom := by
  sorry

end Comparison

/-! ### Proposition 4.2.20: comparison of spans as towers; all arrows; independent choices -/

section Arrows

variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y)

/-- Paper: Complete Proposition A.4.2.22, p. 524, displays (A.4.2.42)–(A.4.2.43). The comparison of the
integral span `L_{1,m} → M_m ← L_{2,m}` (a tower in `m` with transitions `dM`) with the arithmetic
span `L_{1,m} → F_m((f)) ← L_{2,m}` through a common fibre `B_m` (4.2.42): quasi-isomorphisms
`l : M_m → B_m` and `r : F_m((f)) → B_m` commuting with the transitions in `m`, agreeing strictly
on the target, and a homotopy on the source compatible with the transitions. -/
@[expose] def SpanComparison (hy : SpecialNonempty Y) (M : ∀ m, CochainComplex (ModuleCat.{0} (Sm m)) ℤ)
    (dM : ∀ m, M (m+1) ⟶ (resStepZ m).obj (M m))
    (j₁ : ∀ m, (extZ m).obj (lComplex m (Ch.chart X)) ⟶ M m)
    (j₂ : ∀ m, (extZ m).obj (lComplex m (Ch.chart Y)) ⟶ M m) : Prop :=
  ∃ (B : ∀ m, CochainComplex (ModuleCat.{0} (Sm m)) ℤ) (d : ∀ m, B (m+1) ⟶ (resStepZ m).obj (B m))
    (l : ∀ m, M m ⟶ B m) (r : ∀ m, fiber m Ch (ofHom f) hy ⟶ B m)
    (H : ∀ m, Homotopy (j₁ m ≫ l m)
      (lastObjectMap m Ch (singleton X) (specialNonempty_of_hom f hy) ≫
        faceFiber m Ch (sourceFace f) hy ≫ r m)),
    ∀ m, QuasiIso (l m) ∧ QuasiIso (r m) ∧
      l (m+1) ≫ d m = dM m ≫ (resStepZ m).map (l m) ∧
      r (m+1) ≫ d m = faceFiberStep m Ch (ofHom f) hy ≫ (resStepZ m).map (r m) ∧
      j₂ m ≫ l m = lastObjectMap m Ch (singleton Y) hy ≫ faceFiber m Ch (targetFace f) hy ≫ r m ∧
      ∀ i j, (H (m+1)).hom i j ≫ (d m).f j =
        (lStep m (Ch.chart X)).f i ≫ (ModuleCat.restrictScalars (smStep m)).map ((H m).hom i j)

/-- Paper: Complete Proposition A.4.2.22, p. 524, second sentence, displays (A.4.2.42)–(A.4.2.43): the
comparison of the integral span (through the presentation complex `K^M` of the graph with its
chosen equations, enlarged by the source variables, e.g. `FramedPresentation.adjoin_lift` with
`extra = false`) with the arithmetic span is compatible with reduction in `m`. -/
theorem towerSpan (hy : SpecialNonempty Y) (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f)) :
    SpanComparison Ch f hy (fun m ↦ (extZ m).obj ((toSmC m).obj U.complex))
      (fun m ↦ (extZ (m+1)).map ((toSmStep m).app U.complex) ≫ (extResIso m _).hom)
      (fun m ↦ (extZ m).map ((toSmC m).map (jM1 T U l)))
      (fun m ↦ (extZ m).map ((toSmC m).map U.j)) := by sorry

end Arrows

/-- Paper: Complete Proposition A.4.2.22, p. 524, display (A.4.2.41), with Definition 4.2.17 and Lemma 4.2.14,
p. 50 (the common enlarged diagram). For two independently chosen arithmetic diagrams `A` and `B`
(independent presentations and étale coordinates), the strict roof of objectwise
quasi-isomorphisms between `F_m^A` and `F_m^B` identifies, simultaneously for all arrows, the
arithmetic comparison with the reduction of the integral pullback between the respective charts:
for the identity this is the change of étale coordinates (e.g. for the line, `y = x + 1` sends
`y dy` to `(x + 1 − h/2) dx` after inverting `2` modulo `h²`). -/
theorem independent (m : ℕ) (hm : 1 ≤ m) (A B : Choices) :
    ∃ (Z : Str ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ)
      (l : Z ⟶ fiberFunctor m A) (r : Z ⟶ fiberFunctor m B),
      (∀ σ, QuasiIso (l.app σ) ∧ QuasiIso (r.app σ)) ∧
      ∀ {X Y : AffObj} (f : X ⟶ Y) (hy : SpecialNonempty Y),
        DerivedCategory.Q.map (l.app (singleton X)) ≫
          (etaR m A X (specialNonempty_of_hom f hy)).inv ≫
          (derivedReduction m).map
            (AffineChart.map (X := (toAffineChart A).obj X) (Y := (toAffineChart B).obj Y) (toAlg f)) ≫
          (etaR m B Y hy).hom =
        DerivedCategory.Q.map (r.app (singleton X)) ≫ edgePullback m B f := by sorry

/-- Paper: Complete Proposition A.4.2.22, p. 524 ("if `R/hR = 0` both sides vanish"). For an algebra with
empty special fibre (e.g. `S[1/h]`, a smooth nonzero étale `S`-algebra, or `0`) the derived
reduction of `L_R` and the arithmetic complex of its singleton string vanish. -/
theorem emptyTarget (Ch : Choices) (m : ℕ) (R : AffObj) (hR : ¬ SpecialNonempty R) :
    IsZero ((derivedReduction m).obj (overHat.obj (Ch.chart R).complex)) ∧
    IsZero ((arithDiagram m Ch).obj (singleton R)) :=
  ⟨sec4_isZero_reduction Ch m R hR, sec4_isZero_arith Ch m R hR⟩

open scoped Classical in
/-- Paper: Complete Proposition A.4.2.22, p. 524, display (A.4.2.41), for every arrow of `𝒞`: the reduction of
the integral pullback is the arithmetic pullback when the target has nonempty special fibre, and
zero otherwise. -/
theorem allArrows (Ch : Choices) (m : ℕ) (hm : 1 ≤ m) {X Y : AffObj} (f : X ⟶ Y) :
    (derivedReduction m).map
        (AffineChart.map (X := (toAffineChart Ch).obj X) (Y := (toAffineChart Ch).obj Y) (toAlg f)) =
      if hy : SpecialNonempty Y then arPullback m Ch f hy else 0 := by
  by_cases hy : SpecialNonempty Y
  · rw [dif_pos hy]
    exact recovery_finite Ch m hm f hy
  · rw [dif_neg hy]
    exact (emptyTarget Ch m Y hy).1.eq_of_tgt _ _


/-! ### Proposition 4.2.21: the coherent affine functor on the presentation complexes -/

section Transport

variable (Ch : Choices)

open scoped Classical in
/-- Paper: Complete Proposition A.4.2.23, p. 525, display (A.4.2.44). `K_R = Ω^•_{qD(v_R)}^∧`, the completed
complex of the chosen presentation of `R ≠ 0`, and `0` when `R = 0`. -/
@[expose] def kAffObj (R : AffObj) : DerivedCategory (ModuleCat.{0} Sh) :=
  if hR : Nontrivial R.ring then overHat.obj (Ch.pres R hR).complex else 0

/-- Paper: Complete Proposition A.4.2.23, p. 525. `K_R` for `R ≠ 0`. -/
theorem kAffObj_pos (R : AffObj) (hR : Nontrivial R.ring) :
    kAffObj Ch R = overHat.obj (Ch.pres R hR).complex := by
  simp only [kAffObj, hR, ↓reduceDIte]

open scoped Classical in
/-- Paper: Complete Proposition A.4.2.23, p. 525, display (ADI 4.2.46). The arrow
`𝒦^aff(f) = j_{g_{R₂}} f*_int j_{g_{R₁}}⁻¹ : K_{R₁} → K_{R₂}` (and `0` when `R₂ = 0`). -/
@[expose] def kAffMap {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) : kAffObj Ch R₁ ⟶ kAffObj Ch R₂ :=
  if h₂ : Nontrivial R₂.ring then
    eqToHom (kAffObj_pos Ch R₁ (nontrivial_of_hom f h₂)) ≫
      @inv _ _ _ _ (overHat.map (Ch.pres R₁ (nontrivial_of_hom f h₂)).j)
        (Ch.pres R₁ (nontrivial_of_hom f h₂)).isIso_j ≫
      AffineChart.map (X := (toAffineChart Ch).obj R₁) (Y := (toAffineChart Ch).obj R₂) (toAlg f) ≫
      overHat.map (Ch.pres R₂ h₂).j ≫ eqToHom (kAffObj_pos Ch R₂ h₂).symm
  else 0

/-- Paper: Complete Proposition A.4.2.23, p. 525. `𝒦^aff` preserves identities. -/
theorem kAffMap_id (R : AffObj) : kAffMap Ch (𝟙 R) = 𝟙 (kAffObj Ch R) := by
  by_cases hR : Nontrivial R.ring
  · unfold kAffMap
    rw [dif_pos hR]
    exact @sec4_conj_id _ _ _ (kAffObj_pos Ch R hR) (overHat.map (Ch.pres R hR).j)
      (Ch.pres R hR).isIso_j _ (AffineChart.map_id ((toAffineChart Ch).obj R))
  · have hz : IsZero (kAffObj Ch R) := by
      unfold kAffObj
      rw [dif_neg hR]
      exact isZero_zero _
    exact hz.eq_of_src _ _

/-- Paper: Complete Proposition A.4.2.23, p. 525. `𝒦^aff` preserves composition. -/
theorem kAffMap_comp {R₁ R₂ R₃ : AffObj} (f : R₁ ⟶ R₂) (g : R₂ ⟶ R₃) :
    kAffMap Ch (f ≫ g) = kAffMap Ch f ≫ kAffMap Ch g := by
  by_cases h₃ : Nontrivial R₃.ring
  · have h₂ : Nontrivial R₂.ring := nontrivial_of_hom g h₃
    have h₁ : Nontrivial R₁.ring := nontrivial_of_hom f h₂
    unfold kAffMap
    simp only [dif_pos h₃, dif_pos h₂]
    exact @sec4_conj_comp _ _ _ _ _ _ _ _ _ (kAffObj_pos Ch R₁ h₁) (kAffObj_pos Ch R₂ h₂)
      (kAffObj_pos Ch R₃ h₃) (overHat.map (Ch.pres R₁ h₁).j) (overHat.map (Ch.pres R₂ h₂).j)
      (overHat.map (Ch.pres R₃ h₃).j) (Ch.pres R₁ h₁).isIso_j (Ch.pres R₂ h₂).isIso_j _ _ _
      (AffineChart.map_comp (X := (toAffineChart Ch).obj R₁) (Y := (toAffineChart Ch).obj R₂)
        (Z := (toAffineChart Ch).obj R₃) (toAlg f) (toAlg g))
  · unfold kAffMap
    simp only [dif_neg h₃, comp_zero]

/-- Paper: Complete Proposition A.4.2.23, p. 525, displays (A.4.2.44)–(ADI 4.2.46). The transported functor
`𝒦^aff : 𝒞 → D(Ŝ)` on the completed presentation complexes. -/
@[expose] def kAff : AffObj ⥤ DerivedCategory (ModuleCat.{0} Sh) where
  obj := kAffObj Ch
  map := kAffMap Ch
  map_id := kAffMap_id Ch
  map_comp := kAffMap_comp Ch

/-- Paper: Complete Proposition A.4.2.23, p. 525, display (ADI 4.2.46). On passing to the homotopy category the
arrow of `𝒦^aff` at `f : R₁ → R₂` is `j_{g_{R₂}} f*_int j_{g_{R₁}}⁻¹`. -/
theorem kAff_map {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) (h₂ : Nontrivial R₂.ring) :
    (kAff Ch).map f =
      eqToHom (kAffObj_pos Ch R₁ (nontrivial_of_hom f h₂)) ≫
        @inv _ _ _ _ (overHat.map (Ch.pres R₁ (nontrivial_of_hom f h₂)).j)
          (Ch.pres R₁ (nontrivial_of_hom f h₂)).isIso_j ≫
        AffineChart.map (X := (toAffineChart Ch).obj R₁) (Y := (toAffineChart Ch).obj R₂) (toAlg f) ≫
        overHat.map (Ch.pres R₂ h₂).j ≫ eqToHom (kAffObj_pos Ch R₂ h₂).symm := by
  simp only [kAff, kAffMap, h₂, ↓reduceDIte]

/-- Paper: Complete Proposition A.4.2.23, p. 525. Non-vacuity: `𝒦^aff` is not the zero functor; for any
choices, some algebra (for instance the polynomial line, whose completed presentation complex
has `H⁰ ⊇ Ŝ`) has nonzero `K_R` in `D(Ŝ)`. -/
theorem kAff_witness : ∃ R : AffObj, ¬ IsZero ((kAff Ch).obj R) := by
  obtain ⟨g, -, -, -, -, -, hnz⟩ := AffineChart.translation_witness
  let R : AffObj := ⟨CommAlgCat.of S P[1], ⟨1, ⟨g⟩⟩⟩
  have hR : Nontrivial R.ring := inferInstanceAs (Nontrivial P[1])
  refine ⟨R, fun hz ↦ hnz ?_⟩
  have hz' : IsZero (overHat.obj (Ch.pres R hR).complex) := by
    rw [← kAffObj_pos Ch R hR]
    exact hz
  have hz'' : IsZero (overHat.obj (Ch.chart R).complex) :=
    hz'.of_iso (@asIso _ _ _ _ (overHat.map (Ch.pres R hR).j) (Ch.pres R hR).isIso_j)
  exact hz''.of_iso (@asIso _ _ _ _ (AffineChart.change (R := R.ring) g (Ch.chart R))
    (AffineChart.change_isIso (R := R.ring) g (Ch.chart R)))

variable {Ch} (K : KanModel Ch)

/-- Paper: Complete Proposition A.4.2.22 and Proposition A.4.2.23, pp. 524–525, `prop:affcomp-transport`, displays (A.4.2.45)–(A.4.2.48),
TeX lines 3578–3679. For a strict model with a coherent unit there is a natural isomorphism
`a : 𝒬 = R lim_m 𝒬_m ≅ (R ↦ L_R, f ↦ f*_int)` whose components are the specified limit components
(`isLimitComponent`), and the equivalence of diagrams `e : 𝒬 ≃ 𝒦^aff` whose component at
`R ≠ 0` is `j_{g_R} ∘ a_R` (4.2.47). The completed strict diagram `completedCh K` is thus a strict
representative of the transported diagram `𝒦^aff`, whose homotopy-category arrows are (4.2.46)
(`kAff_map`). -/
theorem transport (H : Coherent K) :
    ∃ (a : completedDiagram K ≅ toAffineChart Ch ⋙ AffineChart.functor)
      (e : completedDiagram K ≅ kAff Ch),
      (∀ R hr, isLimitComponent K R hr (a.app R)) ∧
      ∀ R hR, e.hom.app R ≫ eqToHom (kAffObj_pos Ch R hR) =
        a.hom.app R ≫ overHat.map (Ch.pres R hR).j := by sorry

/-- Paper: Complete Proposition A.4.2.23, p. 525 ("by changing the chosen étale coordinates and presentations
we obtain an equivalent diagram"). For two choices with strict models and coherent units, the
completed strict diagrams are joined by a strict roof `completedCh K ← B → completedCh K'` of
objectwise quasi-isomorphisms which induces, under the specified limit components, the completed
change of étale coordinates `AffineChart.change` at every algebra. -/
theorem transportChoices (H : Coherent K) {Ch' : Choices} (K' : KanModel Ch') (H' : Coherent K')
    (a : completedDiagram K ≅ toAffineChart Ch ⋙ AffineChart.functor)
    (a' : completedDiagram K' ≅ toAffineChart Ch' ⋙ AffineChart.functor)
    (ha : ∀ R hr, isLimitComponent K R hr (a.app R))
    (ha' : ∀ R hr, isLimitComponent K' R hr (a'.app R)) :
    ∃ (B : AffObj ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
      (l : B ⟶ completedCh K) (r : B ⟶ completedCh K'), ∀ R,
      QuasiIso (l.app R) ∧ QuasiIso (r.app R) ∧
      DerivedCategory.Q.map (l.app R) ≫ a.hom.app R ≫ AffineChart.change (Ch.chart R) (Ch'.chart R) =
        DerivedCategory.Q.map (r.app R) ≫ a'.hom.app R := by sorry

end Transport

section Sec4WitnessHelpers

/-- `h = q − 1` is nonzero in `ℤ[q]`. -/
private theorem sec4_h_ne_zero : (h : S) ≠ 0 := by
  intro h0
  have h1 := congrArg (Polynomial.eval 0) h0
  simp [Masullo.ADII.h] at h1

/-- `S[1/h]` is étale over `S` in dimension zero. -/
private def sec4_awayChart : Chart S (Localization.Away (h : S)) 0 :=
  letI : Algebra.Etale S (Localization.Away (h : S)) := Algebra.Etale.of_isLocalizationAway h
  { tower := inferInstance
    flatBase := inferInstance
    smooth := inferInstance
    map := (Algebra.ofId S (Localization.Away (h : S))).comp
      (MvPolynomial.isEmptyAlgEquiv S (Fin 0)).toAlgHom
    etale := RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective (MvPolynomial.isEmptyAlgEquiv S (Fin 0)).bijective)
      (RingHom.etale_algebraMap.mpr inferInstance) }

/-- The identity parameter lift of a polynomial presentation. -/
private theorem sec4_exists_idLift {R : Type} [CommRing R] [Algebra S R]
    (T : PolynomialPresentation R) :
    Nonempty (ParameterLift T T (AlgHom.id S R)) := by
  refine ⟨⟨Function.Embedding.refl _, ?_⟩⟩
  refine AlgHom.ext fun x ↦ ?_
  simp only [AlgHom.comp_apply, AlgHom.id_apply]
  rw [show (⇑(Function.Embedding.refl (Fin T.vars)) : Fin T.vars → Fin T.vars) = id from rfl,
    MvPolynomial.rename_id_apply]

/-- A nonzero value of `𝒬₁` forces a nonempty special fibre. -/
private theorem sec4_special_of_qm {Ch : Choices} (K : KanModel Ch) (H : Coherent K) (X : AffObj)
    (hX : ¬ IsZero ((qm K 1).obj X)) : SpecialNonempty X := by
  by_contra hx
  exact hX ((sec4_isZero_arith Ch 1 X hx).of_iso ((qmUnit K H 1).app (singleton X)).symm)

end Sec4WitnessHelpers

/-! ### Joint non-vacuity witnesses for §4.2 -/

section Witnesses

section JointWitnessHelpers

private theorem sw339_46_constant_tmul_ne_zero (p : Nat.Primes) (M : ModuleCat.{0} (Sm 2))
    (ω : M) (lam : M →+ ℤ) (hω : lam ω ≠ 0) (r : ℚ) (hr : r ≠ 0) :
    ((AdicCompletion.of (Ideal.span {((p.val : ℕ) : Sm 2)}) M ω) ⊗ₜ[ℤ] r :
      AdicCompletion (Ideal.span {((p.val : ℕ) : Sm 2)}) M ⊗[ℤ] ℚ) ≠ 0 := by
  let I : Ideal (Sm 2) := Ideal.span {((p.val : ℕ) : Sm 2)}
  intro hz
  have he := congrArg (TensorProduct.comm ℤ (AdicCompletion I M) ℚ) hz
  rw [TensorProduct.comm_tmul, map_zero] at he
  have ht := congrArg (fun x : ℚ ⊗[ℤ] AdicCompletion I M ↦ r⁻¹ • x) he
  rw [TensorProduct.smul_tmul', smul_eq_mul, inv_mul_cancel₀ hr, smul_zero] at ht
  obtain ⟨d, hd⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ (AdicCompletion I M) 1)).1 ht
  have hd' : AdicCompletion.of I M ((d : ℤ) • ω) = 0 := (map_zsmul _ _ _).trans hd
  have hdvd (k : ℕ) : ((p.val ^ k : ℕ) : ℤ) ∣ (d : ℤ) * lam ω := by
    have hk := congrArg (AdicCompletion.eval I M k) hd'
    rw [AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      show I = Ideal.span {((p.val : ℕ) : Sm 2)} from rfl, Ideal.span_singleton_pow,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hk
    obtain ⟨y, -, hy⟩ := hk
    have h2 := congrArg lam hy
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, map_zsmul, nsmul_eq_mul, smul_eq_mul] at h2
    exact ⟨lam y, h2.symm⟩
  let z := (d : ℤ) * lam ω
  have hz' : z ≠ 0 := mul_ne_zero (nonZeroDivisors.coe_ne_zero d) hω
  have habs := Int.natAbs_dvd_natAbs.2 (hdvd z.natAbs)
  rw [Int.natAbs_natCast] at habs
  exact (not_le_of_gt (Nat.lt_pow_self (n := z.natAbs) p.prop.one_lt))
    (Nat.le_of_dvd (Int.natAbs_pos.2 hz') habs)

private theorem sw339_46_zero_form_eval {A B M : Type} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module B M] (ε : A →+* B) (φ : B →+* ℤ)
    (f : Fin 0 → M) (n : ℕ) :
    φ (exteriorPower.zeroEquiv B M ((ε (n : A)) • exteriorPower.ιMulti B 0 f)) = n := by
  rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one, map_natCast, map_natCast]

private theorem sw339_46_eval_constant_nonzero (Ch : Choices) (p : Nat.Primes) (σ : Str)
    (hs : SpecialNonempty (last.obj σ)) (φ : (last.obj σ).ring →+* ℤ)
    (hφ : hIdeal (last.obj σ).ring ≤ RingHom.ker φ) (N : ℕ) (hN : N ≠ 0) :
    (N : ℤ) • evalP Ch p 2 σ hs ≠ 0 := by
  let J : Fin 0 ↪o Fin (vars Ch σ hs) := OrderEmbedding.ofIsEmpty
  let y : Rm P[vars Ch σ hs] 2 := (taylorDenom 2 : ℕ)
  let w := polyForm Ch p 2 σ hs 1 J
  have hy : rmLocOf _ 2 y = (taylorDenom 2 : RmLoc P[vars Ch σ hs] 2) *
      taylorSetInv (Graph.identityChart (vars Ch σ hs)) 2 J (rmLocOf _ 2 (rmMk _ 2 1)) := by
    simp only [y, map_natCast, taylorSetInv, List.ofFn_zero, List.prod_nil, map_one]
    exact (mul_one _).symm
  let B := Rm (last.obj σ).ring 2
  let φm : B →+* ℤ := Ideal.Quotient.lift _ φ
    (fun _ ht ↦ hφ (Ideal.pow_le_self two_ne_zero ht))
  let lam : ((dFunctor 2).obj (last.obj σ)).X 0 →+ ℤ :=
    φm.toAddMonoidHom.comp (exteriorPower.zeroEquiv B (Ω[B⁄Sm 2])).toLinearMap.toAddMonoidHom
  let ω := evalForm Ch 2 σ hs J y
  have hω : lam ω ≠ 0 := by
    have he : lam ω = (taylorDenom 2 : ℤ) :=
      sw339_46_zero_form_eval (rmMap (aug Ch σ hs) 2).toRingHom φm _ (taylorDenom 2)
    exact he ▸ (Nat.cast_ne_zero.mpr (by decide : taylorDenom 2 ≠ 0))
  let x := AdicCompletion.of (Ideal.span {((p.val : ℕ) : Sm 2)}) _ ω
  let r : ℚ := (taylorDenom 2 : ℚ)⁻¹
  have hvalue : (evalP Ch p 2 σ hs).f 0 w = x ⊗ₜ[ℤ] r :=
    (evalP_spec Ch p 2 σ hs).1 0 1 J y hy
  intro hz
  have hz' : (N : ℤ) • (evalP Ch p 2 σ hs).f 0 w = 0 :=
    congrArg (fun k ↦ k.f 0 w) hz
  have hzero : x ⊗ₜ[ℤ] ((N : ℤ) • r) = 0 := (TensorProduct.tmul_smul _ _ _).trans
    ((congrArg ((N : ℤ) • ·) hvalue).symm.trans hz')
  exact (sw339_46_constant_tmul_ne_zero p _ ω lam hω _ (by
    rw [zsmul_eq_mul]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hN))
      (inv_ne_zero (Nat.cast_ne_zero.mpr (by decide))))) hzero

private theorem sw339_46_eval_product_nonzero (Ch : Choices) (p : Nat.Primes) (σ : Str)
    (hs : SpecialNonempty (last.obj σ)) (hn : evalP Ch p 2 σ hs ≠ 0) :
    evalProd 2 Ch σ hs ≠ 0 := by
  have : (resC 2).Additive := inferInstanceAs
    ((ModuleCat.restrictScalars (algebraMap S (Sm 2))).mapHomologicalComplex (.up ℕ)).Additive
  have hSm : evalSm 2 Ch p σ hs ≠ 0 := by
    intro hz
    apply hn
    rw [← evalSm_spec, hz, Functor.map_zero, comp_zero]
  let E := fun q ↦ (toSmC 2).obj (primeComplex Ch q 2 σ hs)
  let D := fun q ↦ (ratCC 2).obj ((dpFunctor 2 q).obj (last.obj σ))
  intro hz
  let k : wComplex 2 (last.obj σ) ⟶ ∏ᶜ D :=
    piComparison (ratCC 2) (fun q ↦ (dpFunctor 2 q).obj (last.obj σ))
  have hprod : Limits.Pi.map (f := E) (g := D) (fun q ↦ evalSm 2 Ch q σ hs) = 0 :=
    (evalProd_spec 2 Ch σ hs).symm.trans ((congrArg (· ≫ k) hz).trans zero_comp)
  have he := congrArg (fun u ↦ Pi.ι E p ≫ u ≫ Pi.π D p) hprod
  exact hSm (by simpa only [Limits.Pi.map_π, Pi.ι_π_eq_id_assoc, zero_comp, comp_zero] using he)

end JointWitnessHelpers

/-- Paper: ADI Definitions 4.2.1–4.2.3, Lemmas 4.2.4, 4.2.6, 4.2.8, Definition 4.2.9, pp. 45–48.
Joint non-vacuity on the identity of the polynomial line at `p = m = 2` (where a denominator is
possible): choices with a strict model and coherent unit exist; the target face of `(1_R)`
induces the identity on the last algebra and a nonzero face map of primewise complexes; the
product evaluation is nonzero; and the evaluation `e_{2,2}` has a nonzero continuous integral
representative after clearing a power of `2`. -/
theorem joint :
    let R : AffObj := ⟨CommAlgCat.of S P[1], ⟨1, ⟨Graph.identityChart 1⟩⟩⟩
    let σ := ofHom (𝟙 R)
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    ∃ (Ch : Choices) (K : KanModel Ch) (_ : Coherent K) (hs : SpecialNonempty (last.obj σ)),
      last.map (targetFace (𝟙 R)) = 𝟙 R ∧
      faceHPrecStr Ch p 2 (targetFace (𝟙 R)) hs ≠ 0 ∧
      evalProd 2 Ch σ hs ≠ 0 ∧
      ∃ (k : ℕ) (e : primeComplex Ch p 2 σ hs ⟶ (resC 2).obj ((dpFunctor 2 p).obj (last.obj σ))),
        IsContinuousEval Ch p 2 σ hs e ∧ e ≠ 0 ∧
        (((p.val ^ k : ℕ) : ℤ) • evalP Ch p 2 σ hs = e ≫ (resC 2).map (ratUnitC 2 _)) := by
  intro R σ p
  obtain ⟨Ch⟩ := choices_nonempty
  obtain ⟨K, ⟨H⟩⟩ := kan Ch
  let φ : R.ring →+* ℤ := MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ ↦ 0)
  have hφ : hIdeal R.ring ≤ RingHom.ker φ := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    change MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ : Fin 1 ↦ (0 : ℤ))
      (MvPolynomial.C h) = 0
    rw [MvPolynomial.eval₂Hom_C]
    simp only [Masullo.ADII.h, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, sub_self]
  have hs : SpecialNonempty (last.obj σ) :=
    (Ideal.Quotient.lift _ φ (fun _ hx ↦ hφ hx)).domain_nontrivial
  let ι := targetFace (𝟙 R)
  have hlast : last.map ι = 𝟙 R := (last_endpoints (𝟙 R)).2
  have hnonzero : evalP Ch p 2 σ hs ≠ 0 := by
    simpa only [Nat.cast_one, one_zsmul] using sw339_46_eval_constant_nonzero Ch p σ hs φ hφ 1 one_ne_zero
  have hface : faceHPrecStr Ch p 2 ι hs ≠ 0 := by
    have hsingle : evalP Ch p 2 (singleton R) (specialNonempty_face ι hs) ≠ 0 := by
      simpa only [Nat.cast_one, one_zsmul] using
        sw339_46_eval_constant_nonzero Ch p (singleton R) (specialNonempty_face ι hs) φ hφ 1 one_ne_zero
    let G := dpFunctor 2 p ⋙ ratCC 2 ⋙ resC 2
    have hψ : G.map (last.map ι) = 𝟙 (G.obj R) :=
      (congrArg G.map hlast).trans (G.map_id R)
    intro hz
    let a := evalP Ch p 2 (singleton R) (specialNonempty_face ι hs)
    let b := evalP Ch p 2 σ hs
    have he : faceHPrecStr Ch p 2 ι hs ≫ b = a ≫ G.map (last.map ι) := evalP_face Ch p 2 ι hs
    have he₁ : a ≫ G.map (last.map ι) = a :=
      (congrArg (a ≫ ·) hψ).trans (Category.comp_id a)
    exact hsingle (he₁.symm.trans (he.symm.trans ((congrArg (· ≫ b) hz).trans zero_comp)))
  obtain ⟨k, -, e, he, hcont⟩ := (evalP_spec Ch p 2 σ hs).2
  refine ⟨Ch, K, H, hs, hlast, hface, sw339_46_eval_product_nonzero Ch p σ hs hnonzero,
    k, e, hcont, ?_, he⟩
  intro hz
  rw [hz, zero_comp] at he
  exact sw339_46_eval_constant_nonzero Ch p σ hs φ hφ _ (pow_ne_zero k p.prop.ne_zero) he

/-- Paper: Complete Lemma A.4.2.4, p. 513 (strings with empty special fibre), with Definition 4.2.1. Joint
non-vacuity for the empty-fibre case with a chart and a presenting surjection: `S[1/h]` (a
nonzero smooth algebra with `R/hR = 0`) is presented by `S[x] → R`, `x ↦ 1/h`, whose kernel
contains `1 − h x`. -/
theorem emptyChart :
    ∃ R : AffObj, Nontrivial R.ring ∧ ¬ SpecialNonempty R ∧
      ∃ ε : P[1] →ₐ[S] R.ring, Function.Surjective ε ∧
        ε (1 - MvPolynomial.C h * MvPolynomial.X 0) = 0 := by
  let R : AffObj := ⟨CommAlgCat.of S (Localization.Away (h : S)), ⟨0, ⟨sec4_awayChart⟩⟩⟩
  have hinj : Function.Injective (algebraMap S (Localization.Away (h : S))) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors sec4_h_ne_zero)
  have hnt : Nontrivial (Localization.Away (h : S)) :=
    ⟨⟨algebraMap S _ 0, algebraMap S _ 1, fun he ↦ zero_ne_one (hinj he)⟩⟩
  have htop : hIdeal (Localization.Away (h : S)) = ⊤ :=
    Ideal.span_singleton_eq_top.mpr (IsLocalization.Away.algebraMap_isUnit (h : S))
  let ε : P[1] →ₐ[S] Localization.Away (h : S) :=
    MvPolynomial.aeval (fun _ ↦ IsLocalization.Away.invSelf (h : S))
  refine ⟨R, hnt, ?_, ε, ?_, ?_⟩
  · intro hsp
    exact not_subsingleton_iff_nontrivial.mpr hsp (Ideal.Quotient.subsingleton_iff.mpr htop)
  · intro z
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (h : S) z
    refine ⟨MvPolynomial.C a * MvPolynomial.X 0 ^ n, ?_⟩
    rw [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, ← ha, mul_assoc, ← mul_pow,
      IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  · rw [map_sub, map_one, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      IsLocalization.Away.mul_invSelf, sub_self]

/-- Paper: ADI Propositions 4.2.20–21, pp. 53–55. Joint data for the span and transport,
with a nonzero term at the same object. -/
theorem spanTransportJoint :
    ∃ (A B : Choices) (K : KanModel A) (K' : KanModel B)
      (_ : Coherent K) (_ : Coherent K')
      (a : completedDiagram K ≅ toAffineChart A ⋙ AffineChart.functor)
      (a' : completedDiagram K' ≅ toAffineChart B ⋙ AffineChart.functor),
      (∀ R hr, isLimitComponent K R hr (a.app R)) ∧
      (∀ R hr, isLimitComponent K' R hr (a'.app R)) ∧
      ∃ (X : AffObj) (hx : SpecialNonempty X)
        (T : FramedPresentation (A.chart X)) (U : FramedPresentation (A.chart X))
        (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg (𝟙 X))),
        ¬ IsZero ((qm K 1).obj X) ∧
        SpanComparison A (𝟙 X) hx (fun m ↦ (extZ m).obj ((toSmC m).obj U.complex))
          (fun m ↦ (extZ (m+1)).map ((toSmStep m).app U.complex) ≫ (extResIso m _).hom)
          (fun m ↦ (extZ m).map ((toSmC m).map (jM1 T U l)))
          (fun m ↦ (extZ m).map ((toSmC m).map U.j)) := by
  obtain ⟨A⟩ := choices_nonempty
  obtain ⟨K, ⟨H⟩⟩ := kan A
  obtain ⟨a, -, ha, -⟩ := transport K H
  obtain ⟨X, hX⟩ := qm_witness K
  have hx : SpecialNonempty X := sec4_special_of_qm K H X hX
  obtain ⟨l⟩ := sec4_exists_idLift (A.pres X (nontrivial_of_specialNonempty hx)).toPolynomialPresentation
  exact ⟨A, A, K, K, H, H, a, a, ha, ha, X, hx, A.pres X (nontrivial_of_specialNonempty hx),
    A.pres X (nontrivial_of_specialNonempty hx), l, hX,
    towerSpan A (𝟙 X) hx _ _ l⟩

section InheritedWitnessHelpers

private theorem sw339_46_choices_with_vars :
    ∃ Ch : Choices, ∀ (R : AffObj) (hr : Nontrivial R.ring), 0 < (Ch.pres R hr).vars := by
  classical
  let d : AffObj → ℕ := fun R ↦ R.admits.choose
  let chart : ∀ R : AffObj, Chart S R.ring (d R) := fun R ↦ R.admits.choose_spec.some
  have hex (R : AffObj) (hr : Nontrivial R.ring) :
      ∃ T : FramedPresentation (chart R), 0 < T.data.arity := by
    let _ : Nontrivial R.ring := hr
    exact FramedPresentation.exists_of_chart (chart R)
  let Ch : Choices := ⟨d, chart, fun R hr ↦ (hex R hr).choose⟩
  refine ⟨Ch, fun R hr ↦ ?_⟩
  let j := ((Ch.pres R hr).auxiliary ⟨0, (hex R hr).choose_spec⟩).val
  exact (Nat.zero_le j.val).trans_lt j.isLt

private theorem sw339_46_edge_lifts (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y)
    (p : Nat.Primes) (hs : SpecialNonempty (last.obj (ofHom f)))
    (hpos : 0 < posVars Ch (ofHom f) hs 0) :
    ∃ (n : ℕ) (κ : Fin n ↪o Fin (vars Ch (ofHom f) hs))
      (a : Fin n → MvPolynomial (Fin (posVars Ch (ofHom f) hs 1)) (Sp p)),
      0 < n ∧
      (∀ t, t ∈ Set.range κ ↔ t ∉ Set.range (blockEmb Ch (ofHom f) hs 1)) ∧
      (∀ t, epsAt p (posPres Ch (ofHom f) hs 1).toPolynomialPresentation (a t) =
        augAt Ch p (ofHom f) hs (MvPolynomial.X (κ t))) := by
  let σ := ofHom f
  let κ := blockEmb Ch σ hs (0 : Fin 2)
  have hsplit (t : Fin (vars Ch σ hs)) :
      t ∈ Set.range κ ↔ t ∉ Set.range (blockEmb Ch σ hs (1 : Fin 2)) := by
    constructor
    · rintro ⟨i, rfl⟩ ⟨j, hj⟩
      have he := (blockEmb_apply Ch σ hs (1 : Fin 2) j).symm.trans
        (hj.trans (blockEmb_apply Ch σ hs (0 : Fin 2) i))
      exact (by decide : (1 : Fin 2) ≠ 0)
        (congrArg Sigma.fst (finSigmaFinEquiv.injective he))
    · intro ht
      obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective t
      fin_cases i
      · exact ⟨j, blockEmb_apply Ch σ hs 0 j⟩
      · exact (ht ⟨j, blockEmb_apply Ch σ hs 1 j⟩).elim
  let U := posPres Ch σ hs (1 : Fin 2)
  have hLift (i : Fin (posVars Ch σ hs 0)) :
      ∃ a : P[U.vars], U.data.ε a = aug Ch σ hs (MvPolynomial.X (κ i)) := U.data.onto _
  choose a ha using hLift
  refine ⟨_, κ, fun i ↦ toSp p _ (a i), hpos, hsplit, fun i ↦ ?_⟩
  have hbase : ((epsAt p U.toPolynomialPresentation).restrictScalars S).comp (toSp p U.vars) =
      (Algebra.TensorProduct.includeRight (R := S) (A := Sp p)).comp U.data.ε := by
    apply MvPolynomial.algHom_ext
    intro j
    have hX : toSp p U.vars (MvPolynomial.X j) = MvPolynomial.X j :=
      MvPolynomial.map_X _ _
    exact (congrArg (epsAt p U.toPolynomialPresentation) hX).trans (MvPolynomial.aeval_X _ _)
  have he : augAt Ch p σ hs (MvPolynomial.X (κ i)) =
      (1 : Sp p) ⊗ₜ[S] aug Ch σ hs (MvPolynomial.X (κ i)) := MvPolynomial.aeval_X _ _
  exact (AlgHom.congr_fun hbase (a i)).trans ((congrArg ((1 : Sp p) ⊗ₜ[S] ·) (ha i)).trans he.symm)

private theorem sw339_46_special_of_eval (R : AffObj) (φ : R.ring →+* ℤ)
    (hφ : φ (algebraMap S R.ring h) = 0) : SpecialNonempty R := by
  have hker : hIdeal R.ring ≤ RingHom.ker φ := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact hφ
  exact (Ideal.Quotient.lift _ φ (fun _ hx ↦ hker hx)).domain_nontrivial

private theorem sw339_46_nbhd_face_id {σ : Str} (N : Nbhd 1 σ) : IsNbFace (𝟙 σ) N N := by
  intro k j
  rfl

/-- The initial vertex of an étale edge inherits the parameters of the edge. -/
private theorem sw339_46_nbhd_edge {X Y : AffObj} (f : X ⟶ Y)
    (g : Chart S X.ring 1) (hu : (toAlg f).toRingHom.Etale) :
    ∃ (N₀ : Nbhd 1 (singleton X)) (N₁ : Nbhd 1 (ofHom f)),
      IsNbFace (sourceFace f) N₀ N₁ := by
  let u := toAlg f
  let g' := g.inherit u hu
  let τ := singleton X
  let σ := ofHom f
  let ι := sourceFace f
  let hτ : Nbhd 1 τ := by
    refine ⟨fun _ ↦ g, fun i j hij k ↦ ?_⟩
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    have hi : τ.arr.map (homOfLE hij) = 𝟙 (τ.arr.obj i) :=
      (congrArg τ.arr.map (Subsingleton.elim (homOfLE hij) (𝟙 i))).trans (τ.arr.map_id i)
    exact congrArg (fun f' ↦ toAlg f' ((g.map (MvPolynomial.X k)))) hi
  let hσ : Nbhd 1 σ := by
    let c : ∀ i : Fin 2, Chart S (σ.arr.obj i).ring 1 :=
      Fin.cases g (fun i ↦ by
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
        exact g')
    refine ⟨c, fun i j hij k ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · rfl
    · exact (congrArg (fun m ↦ m (MvPolynomial.X k)) (g.inherit_map u hu)).symm
    · exact ((by decide : ¬ (1 : Fin 2) ≤ 0) hij).elim
    · rfl
  refine ⟨hτ, hσ, ?_⟩
  intro k j
  obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) k 0
  have key (i : Fin 2) (hi : i = 0) (e : τ.arr.obj 0 = σ.arr.obj i) :
      toAlg (eqToHom e) ((hτ.chart 0).map (MvPolynomial.X j)) =
        (hσ.chart i).map (MvPolynomial.X j) := by
    subst i
    rfl
  exact key _ (sourceFace_pos f) (face_obj ι 0)

/-- Inverting the coordinate on the polynomial line gives a proper restriction. -/
private theorem sw339_46_laurent_not_surjective :
    ¬ Function.Surjective (algebraMap P[1] (Localization.Away (MvPolynomial.X 0 : P[1]))) := by
  let x : P[1] := MvPolynomial.X 0
  let L := Localization.Away x
  intro hsurj
  obtain ⟨b, hb⟩ := hsurj (IsLocalization.Away.invSelf x)
  have hb' : algebraMap P[1] L b = IsLocalization.Away.invSelf x := hb
  have hx : x ≠ 0 := MvPolynomial.X_ne_zero _
  have hi' := IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  have hxb : x * b = 1 := hi' (by rw [map_mul, hb', IsLocalization.Away.mul_invSelf, map_one])
  have hc := congrArg (MvPolynomial.eval₂Hom (RingHom.id S) (fun _ : Fin 1 ↦ (0 : S))) hxb
  simp only [x, map_mul, MvPolynomial.eval₂Hom_X', zero_mul, map_one] at hc
  exact zero_ne_one hc

end InheritedWitnessHelpers

/-- Paper: Complete Lemma A.4.1.3, p. 506, and Lemma 4.2.14, p. 50. An entire diagram of
inherited faces containing a genuine restriction, with a nonempty list of lifts. -/
theorem liftsInheritedJoint :
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    ∃ (Ch : Choices) (J : Type 1) (inst : Category.{0} J) (F : J ⥤ Str)
      (N : ∀ j, Nbhd 1 (F.obj j)),
      (∀ {i j} (f : i ⟶ j), IsNbFace (F.map f) (N i) (N j)) ∧
      ∃ (i j : J) (f : i ⟶ j) (hs : SpecialNonempty (last.obj (F.obj j)))
        (n : ℕ) (κ : Fin n ↪o Fin (vars Ch (F.obj j) hs))
        (a : Fin n → MvPolynomial (Fin (posVars Ch (F.obj j) hs (Fin.last (F.obj j).len))) (Sp p)),
        ¬ IsIso (last.map (F.map f)) ∧ 0 < n ∧
        (∀ t, t ∈ Set.range κ ↔ t ∉ Set.range (blockEmb Ch (F.obj j) hs (Fin.last (F.obj j).len))) ∧
        (∀ t, epsAt p (posPres Ch (F.obj j) hs (Fin.last (F.obj j).len)).toPolynomialPresentation
          (a t) = augAt Ch p (F.obj j) hs (MvPolynomial.X (κ t))) := by
  intro p
  let x : P[1] := MvPolynomial.X 0
  let L := Localization.Away x
  let g := Graph.identityChart 1
  let u : P[1] →ₐ[S] L := IsScalarTower.toAlgHom S P[1] L
  have hu : u.toRingHom.Etale := RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway x)
  let g' := g.inherit u hu
  let X : AffObj := ⟨CommAlgCat.of S P[1], 1, ⟨g⟩⟩
  let Y : AffObj := ⟨CommAlgCat.of S L, 1, ⟨g'⟩⟩
  let f : X ⟶ Y := u
  have hnoniso : ¬ IsIso f := by
    intro hi
    have hsurj : Function.Surjective u := fun z ↦ ⟨toAlg (inv f) z, by
      have he := congrArg (fun l : Y ⟶ Y ↦ toAlg l z) (IsIso.inv_hom_id f)
      exact he⟩
    exact sw339_46_laurent_not_surjective hsurj
  have hs : SpecialNonempty Y := by
    let ev : P[1] →+* ℤ := MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ ↦ 1)
    have hx : IsUnit (ev x) := by
      rw [show ev x = 1 from MvPolynomial.eval₂Hom_X' _ _ _]
      exact isUnit_one
    let φ : L →+* ℤ := IsLocalization.Away.lift x hx
    apply sw339_46_special_of_eval Y φ
    rw [IsScalarTower.algebraMap_apply S P[1] L h, IsLocalization.Away.lift_eq x hx]
    rw [MvPolynomial.algebraMap_eq, show ev (MvPolynomial.C h) = Polynomial.eval 1 h
      from MvPolynomial.eval₂Hom_C _ _ _]
    simp only [Masullo.ADII.h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
  let σ := ofHom f
  let ι := sourceFace f
  obtain ⟨hτ, hσ, hι⟩ := sw339_46_nbhd_edge f g hu
  let J := ULift.{1} (Fin 2)
  let instJ : Category.{0} J := uliftCategory (Fin 2)
  let F : J ⥤ Str := ULift.downFunctor ⋙ ComposableArrows.mk₁ ι
  let N : ∀ j, Nbhd 1 (F.obj j) := fun j ↦
    Fin.cases (motive := fun i ↦ Nbhd 1 (F.obj (ULift.up i))) hτ (fun i ↦ by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      exact hσ) j.down
  have hfaces : ∀ {i j : J} (l : i ⟶ j), IsNbFace (F.map l) (N i) (N j) := by
    rintro ⟨i⟩ ⟨j⟩ l
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact sw339_46_nbhd_face_id hτ
    · exact hι
    · let dl : (1 : Fin 2) ⟶ 0 := ULift.downFunctor.map l
      exact ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom dl)).elim
    · exact sw339_46_nbhd_face_id hσ
  obtain ⟨Ch, hCh⟩ := sw339_46_choices_with_vars
  have hpos : 0 < posVars Ch σ hs 0 :=
    hCh X (nontrivial_of_specialNonempty (specialNonempty_of_hom f hs))
  obtain ⟨n, κ, a, hn, hκ, ha⟩ := sw339_46_edge_lifts Ch f p hs hpos
  refine ⟨Ch, J, inferInstance, F, N, hfaces, ⟨0⟩, ⟨1⟩,
    ULift.upFunctor.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)), hs, n, κ, a, ?_, hn, hκ, ha⟩
  change ¬ IsIso (last.map (sourceFace f))
  rw [(last_endpoints f).1]
  exact hnoniso


end Witnesses

end Masullo.ADI.AffineDiagram
