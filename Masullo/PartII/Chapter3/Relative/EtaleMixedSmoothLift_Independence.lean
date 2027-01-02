module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothLift_Charts
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothLift_Compare
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothLift_Points

/-!
# Independence of the section on the étale mixed charts

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15640–15698). "The comparison map itself was
obtained from crystalline resolutions before choosing sections."

Let `M = (U, V; W, Q)` be a mixed chart. A `ChartThickening M a n` is a divided power ring `T` over
`(D_n, J_n)` with `T/J_T = Γ(W)`. The definition contains no section. Every section `s : R → D_n` gives the
thickening `ChartThickening.ofSection`, with `T = Γ(W) ⊗_R D_n`.

* `ChartThickening.eval`: for every family `l` of lifts of the `Z`-variables a map
  `L_n → T` of divided power rings from the relative envelope of `D_n[Z_{j,w}] → Γ(W)`, defined for all
  simplicial degrees `b`. It is the only map over `D_n` with `Z_{j,w} ↦ l_{j,w}` (`eval_unique`).
* `eval_simplicial`, `eval_map`: compatibility with all maps of the simplicial degree `b` and with all maps
  of thickenings.
* `exists_eval_simplex`: any `b + 1` families of lifts at one vertex are the vertices of one map in degree
  `b`. So two choices of lifts give maps which are joined by a map in degree one.
* `exists_section_homotopy`: for two sections and any comparison `e` of the ambient algebras, the map
  `L_n → Γ(W) ⊗_{R,s} D_n` followed by `e` and the map `L_n → Γ(W) ⊗_{R,s₁} D_n` are joined in this way.
* `chartComparison_localize`: on the étale charts over `W` the comparison of two sections is
  determined by the one on `W`.

The statements are about rings and single charts. The passage to the de Rham complexes and the
equality of the resulting maps in the derived category are not contained in this file.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline DividedPowers
open Masullo.PartII.Chapter2
open SpecialDiagonal SmoothLift

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]

/-! ### The presentation on the base -/

section Presentation

variable (M : MixedChart g f) (a b : ℕ) (n : ℕ+)

/-- The presentation `D_n[Z_{j,w}] → Γ(W)` on `D_n` is the reduction `D_n → Γ(U)` followed by the pullback
to `Γ(W)`. -/
theorem chartEvaluation_base (v : truncation (baseEnvelope M.base a) n) :
    chartEvaluation M a b n (MvPolynomial.C v) =
      fibreFunctions M (truncReduction M.base a n v) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective v
  have h : residueHom (basePresentation M.base a).pdEnvelope (baseEvaluation (mixedEvaluation M a b))
      (le_ker_baseEvaluation (mixedEvaluation M a b) (baseKernel_le M a b)) =
      (DPMorphism.mk' (bot_isDPMorphism (T := botDPRing M.functions) (fibreFunctions M))).comp
        (residueHom (basePresentation M.base a).pdEnvelope (basePresentation M.base a).baseEval
          le_rfl) := by
    refine envelope_hom_ext (T := botDPRing M.functions) (basePresentation M.base a).pdEnvelope
      fun x => ?_
    have h₁ := residueHom_algebraMap (basePresentation M.base a).pdEnvelope
      (baseEvaluation (mixedEvaluation M a b))
      (le_ker_baseEvaluation (mixedEvaluation M a b) (baseKernel_le M a b)) x
    have h₂ := congrArg (fibreFunctions M) (residueHom_algebraMap
      (basePresentation M.base a).pdEnvelope (basePresentation M.base a).baseEval le_rfl x)
    exact h₁.trans ((mixedEvaluation_rename M a b x).trans h₂.symm)
  have h₃ := relativeEvaluation_C (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (baseKernel_le M a b) (truncationReduction (baseEnvelope M.base a) n)
    (Ideal.Quotient.mk (order (baseEnvelope M.base a) n) x)
  have h₄ := baseValue_proj (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (baseKernel_le M a b) (truncationReduction (baseEnvelope M.base a) n) x
  have h₅ : envelopeResidue (basePresentation M.base a).pdEnvelope
      (baseEvaluation (mixedEvaluation M a b))
      (le_ker_baseEvaluation (mixedEvaluation M a b) (baseKernel_le M a b)) x =
      fibreFunctions M (envelopeResidue (basePresentation M.base a).pdEnvelope
        (basePresentation M.base a).baseEval le_rfl x) := congrArg (fun q => q.toRingHom x) h
  exact h₃.trans (h₄.trans (h₅.trans
    (congrArg (fibreFunctions M) (chartReduction_mk M.base a n x)).symm))

end Presentation

/-! ### Thickenings without a section -/

/-- A divided power ring `T` over `(D_n, J_n)` with an isomorphism `T/J_T = Γ(W)` over `D_n`, given as a
map `T → Γ(W)` with kernel `J_T`. No section `R → D_n` is part of the data. -/
structure ChartThickening (M : MixedChart g f) (a : ℕ) (n : ℕ+) where
  ring : DividedPowerRing.{u}
  base : DPMorphism (truncation (baseEnvelope M.base a) n).dividedPowers ring.dividedPowers
  residue : ring →+* M.functions
  ker_eq : RingHom.ker residue = ring.ideal
  comm : residue.comp base.toRingHom = (fibreFunctions M).comp (truncReduction M.base a n)

namespace ChartThickening

variable {M : MixedChart g f} {a : ℕ} {n : ℕ+}

variable (M a n) in
/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The thickening `Γ(W) ⊗_R D_n` of a section. -/
@[expose] def ofSection (s : ChartSection M.base a n) : ChartThickening M a n where
  ring := chartAmbient M a n s
  base := chartAmbientStructure M a n s
  residue := chartAmbientResidue M a n s
  ker_eq := ker_chartAmbientResidue M a n s
  comm := chartAmbientResidue_structure M a n s

/-- A family of lifts to `T` of the values `w` of the variables `Z_{j,w}`. -/
@[expose] def Lifts (T : ChartThickening M a n) (b : ℕ) : Type u :=
  {l : M.fibre.Variables b → T.ring // ∀ z, T.residue (l z) = z.2.val}

/-- The family of lifts carries the kernel of the presentation into the divided power ideal. -/
theorem lifts_le (T : ChartThickening M a n) {b : ℕ} (l : T.Lifts b) :
    RingHom.ker (chartEvaluation M a b n) ≤
      T.ring.ideal.comap (MvPolynomial.eval₂Hom T.base.toRingHom l.val) :=
  ker_le_comap_eval T.ker_eq T.base l.val
    (fun v => (RingHom.congr_fun T.comm v).trans (chartEvaluation_base M a b n v).symm)
    fun z => (l.property z).trans (chartEvaluation_X M a b n z).symm

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map `L_n → T`, `Z_{j,w} ↦ l_{j,w}`, of divided
power rings over `D_n`. It uses only the universal property of the relative envelope. -/
@[expose] def eval (T : ChartThickening M a n) {b : ℕ} (l : T.Lifts b) :
    DPMorphism (chartRelativeEnvelope M a b n).object.dividedPowers T.ring.dividedPowers :=
  pointMap (chartRelativeEnvelope M a b n) T.base l.val (T.lifts_le l)

/-- The evaluation is a map over `D_n`. -/
theorem eval_structure (T : ChartThickening M a n) {b : ℕ} (l : T.Lifts b) :
    (T.eval l).comp (chartRelativeEnvelope M a b n).structureMap = T.base :=
  pointMap_structure _ _ _ _

/-- The evaluation sends `Z_{j,w}` to the chosen lift. -/
theorem eval_X (T : ChartThickening M a n) {b : ℕ} (l : T.Lifts b) (z : M.fibre.Variables b) :
    (T.eval l).toRingHom ((chartRelativeEnvelope M a b n).algebraMap.toRingHom (MvPolynomial.X z)) =
      l.val z := pointMap_X _ _ _ _ z

/-- The evaluation is the only map of divided power rings over `D_n` with these values. -/
theorem eval_unique (T : ChartThickening M a n) {b : ℕ} (l : T.Lifts b)
    (q : DPMorphism (chartRelativeEnvelope M a b n).object.dividedPowers T.ring.dividedPowers)
    (hq : ∀ v, q.toRingHom ((chartRelativeEnvelope M a b n).algebraMap.toRingHom (MvPolynomial.C v)) =
      T.base.toRingHom v)
    (hX : ∀ z, q.toRingHom ((chartRelativeEnvelope M a b n).algebraMap.toRingHom (MvPolynomial.X z)) =
      l.val z) : q = T.eval l :=
  pointMap_unique _ _ _ _ q hq hX

/-- If `n! J_T^{[n]} = 0`, then the evaluation factors through the quotient of `L_n` by its own ideal
`n! H_n^{[n]}`. This holds for the thickening of every section. -/
theorem order_le_ker_eval (T : ChartThickening M a n) {b : ℕ} (l : T.Lifts b)
    (hT : order T.ring n = ⊥) :
    order (chartRelativeEnvelope M a b n).object n ≤ RingHom.ker (T.eval l).toRingHom :=
  order_le_ker_of_order _ hT

/-- A map of thickenings: a map of divided power rings over `D_n` and over `Γ(W)`. -/
structure Hom (T T₁ : ChartThickening M a n) where
  map : DPMorphism T.ring.dividedPowers T₁.ring.dividedPowers
  base : map.toRingHom.comp T.base.toRingHom = T₁.base.toRingHom
  residue : T₁.residue.comp map.toRingHom = T.residue

/-- The image of a family of lifts under a map of thickenings. -/
@[expose] def Lifts.push {T T₁ : ChartThickening M a n} {b : ℕ} (l : T.Lifts b) (q : Hom T T₁) :
    T₁.Lifts b :=
  ⟨fun z => q.map.toRingHom (l.val z), fun z => (RingHom.congr_fun q.residue _).trans (l.property z)⟩

/-- The evaluation is compatible with maps of thickenings. -/
theorem eval_map {T T₁ : ChartThickening M a n} {b : ℕ} (l : T.Lifts b) (q : Hom T T₁) :
    q.map.comp (T.eval l) = T₁.eval (l.push q) :=
  pointMap_comp _ _ _ _ _ (RingHom.congr_fun q.base) (fun _ => rfl) _

end ChartThickening

/-! ### The simplicial degree -/

namespace ChartThickening

section Simplicial

variable {M : MixedChart g f} {a : SimplexCategory} {n : ℕ+}

/-- Restriction of a family of lifts along a map of the simplicial degree. -/
@[expose] def Lifts.restrict {T : ChartThickening M a.len n} {b b₁ : SimplexCategory}
    (l : T.Lifts b₁.len) (η : b ⟶ b₁) : T.Lifts b.len :=
  ⟨fun z => l.val (η.toOrderHom z.1, z.2), fun z => l.property (η.toOrderHom z.1, z.2)⟩

variable (M a n) in
/-- The map `L_n^{(b)} → L_n^{(b₁)}` of a map of the simplicial degree `b`, for a fixed mixed chart. -/
@[expose] def simplicialMap {b b₁ : SimplexCategory} (η : b ⟶ b₁) :
    DPMorphism (chartRelativeEnvelope M a.len b.len n).object.dividedPowers
      (chartRelativeEnvelope M a.len b₁.len n).object.dividedPowers :=
  (chartChange (𝟙 M) (𝟙 a) η).relativeMap le_rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The evaluations are compatible with all maps of the
simplicial degree `b` of the mixed diagonal. -/
theorem eval_simplicial (T : ChartThickening M a.len n) {b b₁ : SimplexCategory}
    (l : T.Lifts b₁.len) (η : b ⟶ b₁) :
    (T.eval l).comp (simplicialMap M a n η) = T.eval (l.restrict η) := by
  have hδ (v : truncation (baseEnvelope M.base a.len) n) :
      ((chartChange (𝟙 M) (𝟙 a) η).truncationMap le_rfl).toRingHom v = v :=
    congrArg (fun q => q.toRingHom v) (baseTruncationMap_id (C := M.base) (a := a) (n := n))
  refine T.eval_unique (l.restrict η) _ (fun v => ?_) fun z => ?_
  · refine (congrArg (T.eval l).toRingHom (chartRelativeEnvelope_natural (𝟙 M) (𝟙 a) η le_rfl
      (MvPolynomial.C v))).trans ?_
    rw [MvPolynomial.map_C, MvPolynomial.rename_C, hδ]
    exact (pointMap_algebraMap _ _ _ _ _).trans (MvPolynomial.eval₂Hom_C _ _ _)
  · refine (congrArg (T.eval l).toRingHom (chartRelativeEnvelope_natural (𝟙 M) (𝟙 a) η le_rfl
      (MvPolynomial.X z))).trans ?_
    rw [MvPolynomial.map_X, MvPolynomial.rename_X]
    exact T.eval_X l _

/-- The family in degree `b` whose vertices are `b + 1` given families in degree zero. -/
@[expose] def Lifts.simplex {T : ChartThickening M a.len n} {b : SimplexCategory}
    (l : Fin (b.len + 1) → T.Lifts (SimplexCategory.mk 0).len) : T.Lifts b.len :=
  ⟨fun z => (l z.1).val (0, z.2), fun z => (l z.1).property (0, z.2)⟩

/-- The comparison maps do not depend on the choice of lifts, up to the simplicial structure: any
`b + 1` families of lifts in degree zero are the vertices of one map `L_n^{(b)} → T`. For `b = 1` the
maps of any two choices are joined by a map in degree one. -/
theorem exists_eval_simplex (T : ChartThickening M a.len n) {b : SimplexCategory}
    (l : Fin (b.len + 1) → T.Lifts (SimplexCategory.mk 0).len) :
    ∃ H : DPMorphism (chartRelativeEnvelope M a.len b.len n).object.dividedPowers
        T.ring.dividedPowers,
      H.comp (chartRelativeEnvelope M a.len b.len n).structureMap = T.base ∧
      ∀ i : Fin (b.len + 1),
        H.comp (simplicialMap M a n (SimplexCategory.const (SimplexCategory.mk 0) b i)) =
          T.eval (l i) := by
  refine ⟨T.eval (Lifts.simplex l), T.eval_structure _, fun i => ?_⟩
  rw [T.eval_simplicial]
  refine congrArg T.eval (Subtype.ext (funext fun z => ?_))
  obtain ⟨j, z⟩ := z
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

end Simplicial

end ChartThickening

/-! ### Two sections -/

section Sections

variable (M : MixedChart g f)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The lifts `Z_{j,w} ↦ w ⊗ 1` in `Γ(W) ⊗_R D_n`. -/
@[expose] def sectionLifts (a b : ℕ) (n : ℕ+) (s : ChartSection M.base a n) :
    (ChartThickening.ofSection M a n s).Lifts b :=
  ⟨fun z => chartAmbientFibre M a n s z.2.val,
    fun z => RingHom.congr_fun (chartAmbientResidue_fibre M a n s) z.2.val⟩

/-- The evaluation of a section factors through the quotient of `L_n` by `n! H_n^{[n]}`. -/
theorem order_le_ker_sectionEval (a b : ℕ) (n : ℕ+) (s : ChartSection M.base a n)
    (l : (ChartThickening.ofSection M a n s).Lifts b) :
    order (chartRelativeEnvelope M a b n).object n ≤
      RingHom.ker ((ChartThickening.ofSection M a n s).eval l).toRingHom :=
  ChartThickening.order_le_ker_eval _ l (chartAmbient_order M a n s)

/-- The comparisons of the ambient algebras of two sections on a mixed chart. -/
@[expose] def ChartComparison (a : ℕ) (n : ℕ+) (s s₁ : ChartSection M.base a n) : Type u :=
  SectionComparison (truncReduction M.base a n) s.hom s₁.hom (fibreFunctions M) s.reduce s₁.reduce

/-- Any two sections give isomorphic ambient algebras over an affine étale `W → X_U`. -/
theorem nonempty_chartComparison (a : ℕ) (n : ℕ+) (s s₁ : ChartSection M.base a n) :
    Nonempty (ChartComparison M a n s s₁) :=
  nonempty_sectionComparison s.hom s₁.hom (fibreFunctions_smooth M) (ker_chartReduction_le M.base a n)
    s.reduce s₁.reduce

/-- A comparison of two sections is a map of thickenings. -/
@[expose] def ChartComparison.toHom {a : ℕ} {n : ℕ+} {s s₁ : ChartSection M.base a n}
    (e : ChartComparison M a n s s₁) :
    (ChartThickening.ofSection M a n s).Hom (ChartThickening.ofSection M a n s₁) where
  map := SectionComparison.dpMap (D := truncation (baseEnvelope M.base a) n) e (fibreFunctions_flat M)
  base := SectionComparison.base e
  residue := SectionComparison.residue e

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. Independence of the section at the level of
resolutions. For two sections `s`, `s₁` and any comparison `e` the two maps from `L_n^{(0)}` to
`Γ(W) ⊗_{R,s₁} D_n`, the one of `s` followed by `e` and the one of `s₁`, are the two vertices of one map
of divided power rings over `D_n` from `L_n^{(1)}`. -/
theorem exists_section_homotopy (a : SimplexCategory) (n : ℕ+) (s s₁ : ChartSection M.base a.len n)
    (e : ChartComparison M a.len n s s₁) :
    ∃ H : DPMorphism (chartRelativeEnvelope M a.len (SimplexCategory.mk 1).len n).object.dividedPowers
        (chartAmbient M a.len n s₁).dividedPowers,
      H.comp (chartRelativeEnvelope M a.len (SimplexCategory.mk 1).len n).structureMap =
        chartAmbientStructure M a.len n s₁ ∧
      H.comp (ChartThickening.simplicialMap M a n
        (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 0)) =
        (e.toHom M).map.comp ((ChartThickening.ofSection M a.len n s).eval
          (sectionLifts M a.len (SimplexCategory.mk 0).len n s)) ∧
      H.comp (ChartThickening.simplicialMap M a n
        (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 1)) =
        (ChartThickening.ofSection M a.len n s₁).eval
          (sectionLifts M a.len (SimplexCategory.mk 0).len n s₁) := by
  obtain ⟨H, h, hH⟩ := (ChartThickening.ofSection M a.len n s₁).exists_eval_simplex
    (b := SimplexCategory.mk 1) ![(sectionLifts M a.len (SimplexCategory.mk 0).len n s).push (e.toHom M),
      sectionLifts M a.len (SimplexCategory.mk 0).len n s₁]
  exact ⟨H, h, (hH 0).trans (ChartThickening.eval_map _ _).symm, hH 1⟩

end Sections

/-! ### Comparisons on étale charts -/

section Local

variable (C : Chart g) {W W₁ W₂ : Chart (fibreStructure f C)} (a : ℕ) (n : ℕ+)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. For an étale map `W₁ → W` a comparison of two
sections on `W` extends in exactly one way to `W₁`. -/
theorem chartComparison_localize {s s₁ : ChartSection C a n}
    (e : ChartComparison (⟨C, W⟩ : MixedChart g f) a n s s₁) (h : W ⟶ W₁) :
    ∃! e₁ : ChartComparison (⟨C, W₁⟩ : MixedChart g f) a n s s₁,
      (e₁.toHom _).map.comp (chartAmbientLocal C a n s h) =
        (chartAmbientLocal C a n s₁ h).comp (e.toHom _).map := by
  obtain ⟨e₁, h₁, hu⟩ := SectionComparison.existsUnique_localize e (fibrePull C h)
    (fibrePull_functions C h) (fibrePull_etale C h) (ker_chartReduction_le C a n)
  exact ⟨e₁, dpMorphism_ext h₁, fun e₂ h₂ => hu e₂ (congrArg DPMorphism.toRingHom h₂)⟩

/-- On the étale charts `W₁ → W` of an affine étale `W` two sections give isomorphic diagrams of
ambient algebras: there is a family of comparisons which commutes with all étale pullbacks under `W`. -/
theorem exists_chartComparison_family (s s₁ : ChartSection C a n) :
    ∃ e : ∀ i : Under W, ChartComparison (⟨C, i.right⟩ : MixedChart g f) a n s s₁,
      ∀ {i j : Under W} (h : i ⟶ j),
        ((e j).toHom _).map.comp (chartAmbientLocal C a n s h.right) =
          (chartAmbientLocal C a n s₁ h.right).comp ((e i).toHom _).map := by
  obtain ⟨e⟩ := nonempty_chartComparison (⟨C, W⟩ : MixedChart g f) a n s s₁
  have hloc (i : Under W) := chartComparison_localize C a n e i.hom
  refine ⟨fun i => (hloc i).choose, fun {i j} h => ?_⟩
  obtain ⟨e₁, h₁, -⟩ := chartComparison_localize C a n (hloc i).choose h.right
  have h₂ : e₁ = (hloc j).choose := by
    refine (hloc j).choose_spec.2 e₁ ?_
    have hw : i.hom ≫ h.right = j.hom := Under.w h
    have h₃ := (hloc i).choose_spec.1
    dsimp only at h₁ h₃ ⊢
    rw [← hw, ← chartAmbientLocal_comp C a n s i.hom h.right,
      ← chartAmbientLocal_comp C a n s₁ i.hom h.right]
    refine dpMorphism_ext (RingHom.ext fun x => ?_)
    have h₄ := congrArg (fun q => q.toRingHom ((chartAmbientLocal C a n s i.hom).toRingHom x)) h₁
    have h₅ := congrArg (fun q => (chartAmbientLocal C a n s₁ h.right).toRingHom (q.toRingHom x)) h₃
    exact h₄.trans h₅
  exact (congrArg (fun q : ChartComparison (⟨C, j.right⟩ : MixedChart g f) a n s s₁ =>
    (q.toHom _).map.comp (chartAmbientLocal C a n s h.right)) h₂).symm.trans h₁

end Local

end Masullo.PartII.Chapter3.EtaleMixed
