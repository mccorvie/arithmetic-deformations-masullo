module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_HorizontalCocycle

/-!
# Gaussian c5: `taylorQ` on the degree-0 Taylor classes of `1` and `z`

Paper: Complete, Theorems I.3.5.3.1 and I.3.5.3.2 c5, pp. 102–104; BS Remark 16.16 and
Theorem 17.2. Task 2511 (Release Wave 5o-2, right half of I.3.5.3.2 c5).
-/

public section
noncomputable section

namespace Masullo.ADII.Scholze.ToricNerve

open CategoryTheory Limits ModuleCat
open _root_.Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section Paste

/-- Abstract pasting for the evaluation of `finitePeriodComparison` on a map of complexes. -/
private theorem rightEval_paste {𝒞 : Type*} [Category* 𝒞] (H : 𝒞 ⥤ 𝒞) (η : 𝟭 𝒞 ⟶ H)
    {A B0 B1 B2 C1 C2 D1 D2 E1 E Z R : 𝒞} (u : A ⟶ B0) (a : B0 ⟶ B1) (F : B1 ⟶ B2)
    (i1 : B1 ⟶ C1) (i2 : B2 ⟶ C2) (F' : C1 ⟶ C2) (n1 : C1 ⟶ D1) (n2 : C2 ⟶ D2)
    (F'' : D1 ⟶ D2) (t : D2 ⟶ E) (t' : D1 ⟶ E) (nn1 : D1 ⟶ E1) (nnE : E ⟶ R)
    (Kg : E1 ⟶ R) (Rm : R ⟶ Z) (dc : H.obj E ⟶ Z)
    (hi : F ≫ i2 = i1 ≫ F') (hn : F' ≫ n2 = n1 ≫ F'') (ht : F'' ≫ t = t')
    (hnn : t' ≫ nnE = nn1 ≫ Kg) (hdc : η.app E ≫ dc = nnE ≫ Rm) :
    u ≫ (a ≫ F) ≫ η.app B2 ≫ (H.map i2 ≫ H.map n2 ≫ H.map t ≫ dc) =
      (u ≫ a ≫ i1 ≫ n1 ≫ nn1) ≫ Kg ≫ Rm := by
  have h1 : η.app B2 ≫ H.map i2 ≫ H.map n2 ≫ H.map t ≫ dc = (i2 ≫ n2 ≫ t) ≫ η.app E ≫ dc := by
    have hnat : η.app B2 ≫ H.map (i2 ≫ n2 ≫ t) = (i2 ≫ n2 ≫ t) ≫ η.app E :=
      (η.naturality (i2 ≫ n2 ≫ t)).symm
    rw [Functor.map_comp, Functor.map_comp] at hnat
    calc η.app B2 ≫ H.map i2 ≫ H.map n2 ≫ H.map t ≫ dc
        = (η.app B2 ≫ H.map i2 ≫ H.map n2 ≫ H.map t) ≫ dc := by simp only [Category.assoc]
      _ = ((i2 ≫ n2 ≫ t) ≫ η.app E) ≫ dc := by rw [hnat]
      _ = (i2 ≫ n2 ≫ t) ≫ η.app E ≫ dc := Category.assoc _ _ _
  rw [h1, hdc]
  simp only [Category.assoc]
  rw [reassoc_of% hi, reassoc_of% hn, reassoc_of% ht, reassoc_of% hnn]

/-- `eqToHom` along an equality of parameters of a family of functors is natural. -/
private theorem rightEval_eqToHom_natural {ι 𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]
    (F : ι → 𝒞 ⥤ 𝒟) {i j : ι} (h : i = j) {X Y : 𝒞} (g : X ⟶ Y) :
    (F i).map g ≫ eqToHom (congrArg (fun k => (F k).obj Y) h) =
      eqToHom (congrArg (fun k => (F k).obj X) h) ≫ (F j).map g := by
  subst h
  simp

end Paste

section PeriodEval

open Masullo.Foundations.PrismaticSite Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension
  Cyclo.nonunit Cyclo.adic

local instance rightEvalNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance rightEvalComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "PI" => Ideal.span {(p.val : W), xi p.val c.C c.ε c.roots}
local notation "β" => periodPadicBase p.val c.C c.ε c.roots
local notation "b" => toPadicTaylor p.val
local notation "emb" => ComplexShape.embeddingUpNat
local notation "Kb" =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars b) (ComplexShape.up ℕ)
local notation "Kβ" =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars β) (ComplexShape.up ℕ)
local notation "QW" => Functor.comp
  (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat W)) DerivedCategory.Q
local notation "Qh" => Functor.comp
  (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat Sh)) DerivedCategory.Q
local notation "S₀" => Functor.obj (CochainComplex.single₀ (ModuleCat Sh)) (ModuleCat.of Sh Sh)

/-- Paper: Complete I.3.5.3.1, p. 102 (degree-0 evaluation). The part of
`taylorUnitExtension ≫ (finitePeriodComparison ∘ completion unit)` that does not depend on the
degree-0 class: from `W[0]` to the iterated termwise extension `Kβ (Kb Ŝ[0])` of the unit complex. -/
@[expose] def rightEvalPrefix : CoherentChange.unitSingle W ⟶ (QW).obj ((Kβ).obj ((Kb).obj S₀)) :=
  PeriodLabels.taylorUnitExtension c ≫
    (totalDerivedExtensionScalars.{0,0,0} PB).functor.map
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} Sh) 0).hom.app (ModuleCat.of Sh Sh) ≫
        DerivedCategory.Q.map (HomologicalComplex.extendSingleIso emb (ModuleCat.of Sh Sh) 0 0
          rfl).inv) ≫
    eqToHom (congrArg (fun g => (totalDerivedExtensionScalars.{0,0,0} g).functor.obj ((Qh).obj S₀))
      (periodPadicBase_comp_toPadicTaylor p.val c.C c.ε c.roots).symm) ≫
    (totalDerivedExtensionScalarsComp.{0,0} b β).inv.app ((Qh).obj S₀) ≫
    (totalDerivedExtensionScalars.{0,0,0} β).functor.map
      ((nonnegativeExtensionIso b (padic_flat p)).hom.app S₀) ≫
    (nonnegativeExtensionIso β (PeriodEnvelope.padicBase_flat p c.C c.ε c.roots)).hom.app
      ((Kb).obj S₀)

variable {k : ℕ} {T : Type} [CommRing T] [Algebra (Polynomial ℤ) T] {U : ToricPresentation k T}

/-- Paper: Complete I.3.5.3.1, p. 102, lines 7921–7950. The chain-level part of the evaluation:
termwise extension along `Dp → A_inf` of `Kb f ≫ toPrime`, termwise completion and
`normalizedComparison`. -/
@[expose] def rightEvalChain (q : Equations U) (f : S₀ ⟶ normalize (finiteCech U)) :
    (Kβ).obj ((Kb).obj S₀) ⟶ (periodCochains p c.C c.ε c.roots).obj (cech q) :=
  (Kβ).map ((Kb).map f ≫ toPrime p q) ≫
    (NatTrans.mapHomologicalComplex (unit PI) (ComplexShape.up ℕ)).app
      ((Kβ).obj ((primeCochains p).obj (cech q))) ≫
    (normalizedComparison p c.C c.ε c.roots).hom.app (cech q)

/-- Paper: Complete I.3.5.3.1, p. 102, lines 7921–7950. The derived class of a horizontal
degree-0 element through the unit comparison, derived extension of scalars, completion unit and
`finitePeriodComparison` is the common prefix `rightEvalPrefix` followed by the chain map
`rightEvalChain` of the element. -/
theorem rightEval_finitePeriodComparison (q : Equations U) (x : (finiteCech U).obj ⦋0⦌)
    (hx : ((finiteCech U).map (SimplexCategory.δ 0)).hom x =
      ((finiteCech U).map (SimplexCategory.δ 1)).hom x) :
    PeriodLabels.taylorUnitExtension c ≫
        (totalDerivedExtensionScalars.{0,0,0} PB).functor.map (toricZeroClass U x hx) ≫
        (derivedCompletionUnit W PJ).app _ ≫ (finitePeriodComparison p c.C c.ε q c.roots).hom =
      rightEvalPrefix c ≫ (QW).map (rightEvalChain c q (toricZeroChain U x hx)) := by
  let ch := toricZeroChain U x hx
  let N := normalize (finiteCech U)
  let LB := (totalDerivedExtensionScalars.{0,0,0} PB).functor
  let Lb := (totalDerivedExtensionScalars.{0,0,0} b).functor
  let Lβ := (totalDerivedExtensionScalars.{0,0,0} β).functor
  let c₀ := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} Sh) 0).hom.app (ModuleCat.of Sh Sh) ≫
    DerivedCategory.Q.map (HomologicalComplex.extendSingleIso emb (ModuleCat.of Sh Sh) 0 0 rfl).inv
  have hcls : toricZeroClass U x hx = c₀ ≫ (Qh).map ch := by
    change _ ≫ DerivedCategory.Q.map (_ ≫ _) = _
    rw [Functor.map_comp, Category.assoc]
    rfl
  have hcomp := periodPadicBase_comp_toPadicTaylor p.val c.C c.ε c.roots
  have hi : LB.map ((Qh).map ch) ≫
      (eqToHom (congrArg (fun g => (totalDerivedExtensionScalars.{0,0,0} g).functor.obj ((Qh).obj N))
          hcomp.symm) ≫ (totalDerivedExtensionScalarsComp.{0,0} b β).inv.app ((Qh).obj N)) =
      (eqToHom (congrArg (fun g => (totalDerivedExtensionScalars.{0,0,0} g).functor.obj ((Qh).obj S₀))
          hcomp.symm) ≫ (totalDerivedExtensionScalarsComp.{0,0} b β).inv.app ((Qh).obj S₀)) ≫
        Lβ.map (Lb.map ((Qh).map ch)) := by
    rw [← Category.assoc, rightEval_eqToHom_natural
      (fun g => (totalDerivedExtensionScalars.{0,0,0} g).functor) hcomp.symm ((Qh).map ch),
      Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) ((totalDerivedExtensionScalarsComp.{0,0} b β).inv.naturality _)
  have hn : Lβ.map (Lb.map ((Qh).map ch)) ≫
      Lβ.map ((nonnegativeExtensionIso b (padic_flat p)).hom.app N) =
      Lβ.map ((nonnegativeExtensionIso b (padic_flat p)).hom.app S₀) ≫
        Lβ.map ((Functor.comp (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat
          (ModuleCat (PowerSeries ℤ_[p.val]))) DerivedCategory.Q).map ((Kb).map ch)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg Lβ.map ((nonnegativeExtensionIso b (padic_flat p)).hom.naturality ch)
  have ht : Lβ.map ((Functor.comp (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat
          (ModuleCat (PowerSeries ℤ_[p.val]))) DerivedCategory.Q).map ((Kb).map ch)) ≫
        Lβ.map ((Functor.comp (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat
          (ModuleCat (PowerSeries ℤ_[p.val]))) DerivedCategory.Q).map (toPrime p q)) =
      Lβ.map ((Functor.comp (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat
          (ModuleCat (PowerSeries ℤ_[p.val]))) DerivedCategory.Q).map ((Kb).map ch ≫ toPrime p q)) := by
    rw [Functor.map_comp, Functor.map_comp]
  have hnn := (nonnegativeExtensionIso β (PeriodEnvelope.padicBase_flat p c.C c.ε c.roots)).hom.naturality
    ((Kb).map ch ≫ toPrime p q)
  have hdc := derivedComparison_unit p c.C c.ε c.roots (cech q)
  rw [hcls]
  erw [finitePeriodComparison_hom p c.C c.ε q c.roots, Functor.map_comp]
  refine (rightEval_paste (derivedCompletionFunctor W PJ) (derivedCompletionUnit W PJ)
    (PeriodLabels.taylorUnitExtension c) (LB.map c₀) (LB.map ((Qh).map ch)) _ _ _ _ _ _ _ _ _ _ _ _ _
    hi hn ht hnn hdc).trans ?_
  simp only [rightEvalPrefix, rightEvalChain, Category.assoc, Functor.map_comp]
  rfl

section RankOne

local notation "K₀" => Functor.obj (Kβ) (Functor.obj (Kb) S₀)

/-- The generator `1 ⊗ 1 ⊗ 1` of the degree-0 term of the iterated extension of `Ŝ[0]`. -/
@[expose] def rightEvalGen : (K₀).X 0 :=
  ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} β).unit.app _).hom
    (((ModuleCat.extendRestrictScalarsAdj.{0,0,0} b).unit.app (ModuleCat.of Sh Sh)).hom (1 : Sh))

/-- The degree-0 map `Kβ (Kb Ŝ) ⟶ W`, `a ⊗ d ⊗ s ↦ a β(d b(s))`. -/
@[expose] def rightEvalCounitZero : (K₀).X 0 ⟶ ModuleCat.of W W :=
  ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} β).homEquiv _ _).symm
    (((ModuleCat.extendRestrictScalarsAdj.{0,0,0} b).homEquiv _ _).symm
      (ModuleCat.ofHom (Y := (ModuleCat.restrictScalars.{0} b).obj
          ((ModuleCat.restrictScalars.{0} β).obj (ModuleCat.of W W)))
        (@LinearMap.toSpanSingleton Sh ((ModuleCat.restrictScalars.{0} b).obj
          ((ModuleCat.restrictScalars.{0} β).obj (ModuleCat.of W W))) _ _
          (ModuleCat.isModule _) (1 : W))))

theorem rightEvalCounitZero_gen : (rightEvalCounitZero c) (rightEvalGen c) = (1 : W) := by
  unfold rightEvalCounitZero rightEvalGen
  erw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply,
    ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
  erw [← ModuleCat.extendRestrictScalarsAdj_homEquiv_apply, Equiv.apply_symm_apply]
  erw [← ModuleCat.extendRestrictScalarsAdj_homEquiv_apply, Equiv.apply_symm_apply]
  exact @LinearMap.toSpanSingleton_apply_one Sh ((ModuleCat.restrictScalars.{0} b).obj
    ((ModuleCat.restrictScalars.{0} β).obj (ModuleCat.of W W))) _ _ (ModuleCat.isModule _) (1 : W)

/-- The chain map `Kβ (Kb Ŝ[0]) ⟶ W[0]` given in degree `0` by `rightEvalCounitZero`. -/
@[expose] def rightEvalCounit : K₀ ⟶ (CochainComplex.single₀ (ModuleCat W)).obj (ModuleCat.of W W) :=
  (CochainComplex.toSingle₀Equiv _ _).symm (rightEvalCounitZero c)

/-- Chain maps out of `Kβ (Kb Ŝ[0])` are determined by the image of the generator. -/
theorem rightEval_hom_ext {Z : CochainComplex (ModuleCat W) ℕ} {g g' : K₀ ⟶ Z}
    (h : (g.f 0) (rightEvalGen c) = (g'.f 0) (rightEvalGen c)) : g = g' := by
  apply HomologicalComplex.hom_ext
  intro n
  rcases n with _ | k
  · let e₁ := (ModuleCat.extendRestrictScalarsAdj.{0,0,0} β).homEquiv ((Functor.obj (Kb) S₀).X 0)
      (Z.X 0)
    let e₂ := (ModuleCat.extendRestrictScalarsAdj.{0,0,0} b).homEquiv (ModuleCat.of Sh Sh)
      ((ModuleCat.restrictScalars.{0} β).obj (Z.X 0))
    apply e₁.injective
    apply e₂.injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact h
  · apply IsZero.eq_of_src
    exact Functor.map_isZero (ModuleCat.extendScalars.{0,0,0} β)
      (Functor.map_isZero (ModuleCat.extendScalars.{0,0,0} b)
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 (ModuleCat.of Sh Sh) (k + 1)
        (Nat.succ_ne_zero k)))

end RankOne

section Scalar

local notation "K₀" => Functor.obj (Kβ) (Functor.obj (Kb) S₀)
local notation "W₀" => Functor.obj (CochainComplex.single₀ (ModuleCat W)) (ModuleCat.of W W)

/-- The identification of `W[0]` with the extended single complex, as in `qSiteSourceIso`. -/
@[expose] def rightEvalUnitIso : (QW).obj (W₀) ≅ CoherentChange.unitSingle W :=
  DerivedCategory.Q.mapIso (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
      (ModuleCat.of W W) 0 0 rfl) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} W) 0).app (ModuleCat.of W W)).symm

/-- The prefix followed by the counit is a scalar multiple of the unit identification. -/
theorem rightEval_exists_smul : ∃ w : W,
    rightEvalPrefix c ≫ (QW).map (rightEvalCounit c) =
      (w • 𝟙 (CoherentChange.unitSingle W)) ≫ (rightEvalUnitIso c).inv := by
  obtain ⟨w, hw⟩ := CoherentChange.unitSingle_endo_eq_smul W
    (rightEvalPrefix c ≫ (QW).map (rightEvalCounit c) ≫ (rightEvalUnitIso c).hom)
  refine ⟨w, ?_⟩
  rw [← hw, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Paper: Complete I.3.5.3.1, p. 102. The universal scalar of the degree-0 evaluation: it
depends only on the cyclotomic data, not on the presentation or on the degree-0 class. -/
@[expose] def rightEvalScalar : W := (rightEval_exists_smul c).choose

theorem rightEvalScalar_spec :
    rightEvalPrefix c ≫ (QW).map (rightEvalCounit c) =
      (rightEvalScalar c • 𝟙 (CoherentChange.unitSingle W)) ≫ (rightEvalUnitIso c).inv :=
  (rightEval_exists_smul c).choose_spec

/-- A chain map out of `Kβ (Kb Ŝ[0])` factors through the counit by its value on the generator. -/
theorem rightEval_factor {Z : CochainComplex (ModuleCat W) ℕ} (g : K₀ ⟶ Z) (a : W₀ ⟶ Z)
    (ha : (g.f 0) (rightEvalGen c) = (a.f 0) (1 : W)) : g = rightEvalCounit c ≫ a := by
  apply rightEval_hom_ext c
  rw [ha, HomologicalComplex.comp_f]
  change _ = (a.f 0) ((rightEvalCounitZero c) (rightEvalGen c))
  rw [rightEvalCounitZero_gen]

variable {k : ℕ} {T : Type} [CommRing T] [Algebra (Polynomial ℤ) T] {U : ToricPresentation k T}

/-- Paper: Complete I.3.5.3.1, p. 102, lines 7921–7950 (degree-0 evaluation). If the chain map
`rightEvalChain` of a horizontal degree-0 element sends the generator to `a 1`, the derived class
of the element through `finitePeriodComparison` is `rightEvalScalar c` times `a`. -/
theorem rightEval_finitePeriodComparison_eq (q : Equations U) (x : (finiteCech U).obj ⦋0⦌)
    (hx : ((finiteCech U).map (SimplexCategory.δ 0)).hom x =
      ((finiteCech U).map (SimplexCategory.δ 1)).hom x)
    (a : W₀ ⟶ (periodCochains p c.C c.ε c.roots).obj (cech q))
    (ha : ((rightEvalChain c q (toricZeroChain U x hx)).f 0) (rightEvalGen c) = (a.f 0) (1 : W)) :
    PeriodLabels.taylorUnitExtension c ≫
        (totalDerivedExtensionScalars.{0,0,0} PB).functor.map (toricZeroClass U x hx) ≫
        (derivedCompletionUnit W PJ).app _ ≫ (finitePeriodComparison p c.C c.ε q c.roots).hom =
      (rightEvalScalar c • 𝟙 (CoherentChange.unitSingle W)) ≫ (rightEvalUnitIso c).inv ≫
        (QW).map a := by
  rw [rightEval_finitePeriodComparison, rightEval_factor c _ a ha, Functor.map_comp,
    ← Category.assoc, rightEvalScalar_spec, Category.assoc]

end Scalar

end PeriodEval

end Masullo.ADII.Scholze.ToricNerve

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.ChartSite
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open AOmega AOmega.GaussianSplit AOmega.InvertMu
open scoped NormedField Valued TensorProduct Simplicial

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "GaussA" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "gaussZ" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)

section LabelledEval

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)

local instance rightEvalLabelledNonunit : Fact ¬IsUnit (l.val : valuationRing c.C) := c.nonunit
local instance rightEvalLabelledComplete :
    IsAdicComplete (Ideal.span {(l.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector l.val (PreTilt (valuationRing c.C) l.val)

attribute [local instance] chosenSmallEnvelopes

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, lines 7921–7950. The cone-leg condition: the
degree-0 element of the chain-level evaluation `rightEvalChain` of the horizontal toric element
`xt` of `gaussianToric`, on the generator, is the zeroth leg of `gaussianBlockCone x` at `1`. -/
@[expose] def RightEvalLeg (hl : l.val = 3) (x : GaussA)
    (xt : (Affine.finiteCech gaussianToric).obj ⦋0⦌)
    (hxt : ((Affine.finiteCech gaussianToric).map (SimplexCategory.δ 0)).hom xt =
      ((Affine.finiteCech gaussianToric).map (SimplexCategory.δ 1)).hom xt) : Prop :=
  (((rightEvalChain c gaussianEquations (toricZeroChain gaussianToric xt hxt)).f 0)
      (rightEvalGen c)).val = ((gaussianBlockCone c hl x).π.app ⦋0⦌).hom (1 : (QBase.period c).ring)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. If the degree-0 element of
the chain-level evaluation of a horizontal toric element `xt` of `gaussianToric` is the zeroth
leg of `gaussianBlockCone x`, then the labelled comparison of the corresponding degree-0 Taylor
morphism is `rightEvalScalar c` times the toric augmentation of `gaussianBlockCone x`. -/
theorem gaussian_labelledComparison_eval (hl : l.val = 3) (x : GaussA)
    (xt : (Affine.finiteCech gaussianToric).obj ⦋0⦌)
    (hxt : ((Affine.finiteCech gaussianToric).map (SimplexCategory.δ 0)).hom xt =
      ((Affine.finiteCech gaussianToric).map (SimplexCategory.δ 1)).hom xt)
    (y : PeriodLabels.taylorZeroCocycles Gaussian.algebra)
    (hy : ((Affine.liftMap gaussianToric Gaussian.algebra gaussianBaseEquiv).app ⦋0⦌).hom
      xt = y.val.val)
    (hC : RightEvalLeg c hl x xt hxt) :
    (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
        (PeriodLabels.taylorDegZeroMorph c Gaussian.algebra y) ≫
      (labelledComparison c gaussianEquations Gaussian.algebra gaussianBaseEquiv).hom =
    (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
        ((rightEvalScalar c • 𝟙 (CoherentChange.unitSingle W)) ≫ (rightEvalUnitIso c).inv) ≫
      toricAugmentation (period l c.C c.ε c.roots) (cech gaussianEquations)
        (gaussianBlockCone c hl x) := by
  let a := NormalizedLimit.augment (gaussianBlockCone c hl x)
  have ha : ((rightEvalChain c gaussianEquations (toricZeroChain gaussianToric xt hxt)).f 0)
      (rightEvalGen c) = (a.f 0) (1 : W) := by
    apply Subtype.ext
    refine hC.trans ?_
    exact (ConcreteCategory.congr_hom (NormalizedLimit.augment_f (gaussianBlockCone c hl x))
      (1 : (QBase.period c).ring)).symm
  have hT := taylorDegZeroMorph_commonPeriodComparison c gaussianEquations Gaussian.algebra
    gaussianBaseEquiv xt hxt y hy
  have hE := rightEval_finitePeriodComparison_eq c gaussianEquations xt hxt a ha
  refine ((CategoryTheory.Functor.map_comp _ _ _).symm.trans ?_).trans
    (CategoryTheory.Functor.map_comp _ _ _)
  exact congrArg (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
    (hT.trans (hE.trans (Category.assoc _ _ _).symm))

end LabelledEval

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

local instance rightEvalPrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

section TaylorQEval

open CoherentChange

variable (d : PeriodData 2 three)

local instance rightEvalW : CommRing d.W := PeriodData.instCommRingW d

/-- The canonical period pair `instPeriodPairCyclo`, pinned for the cyclotomic data at `p = 3`. -/
local instance rightEvalPeriodPair : PeriodPair (cyclo d) := instPeriodPairCyclo (cyclo d)

local notation "T₃" => Localization.Away d.μ

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The scalar `rightEvalScalar` of the cyclotomic period
data, as an element of `d.W`. -/
@[expose] def rightEvalScalarW : d.W := rightEvalScalar (cyclo d)

attribute [local instance] chosenSmallEnvelopes

/-- Abstract assembly of the source isomorphism, the scalar and the labelled evaluation. -/
private theorem rightEval_assemble {𝒞 : Type*} [Category 𝒞] {A B D E : 𝒞} (s : A ⟶ B)
    (T : B ⟶ D) (lab : D ⟶ E) (w : B ⟶ B) (V : B ⟶ A) (aug : A ⟶ E) (m : A ⟶ A)
    (hD : T ≫ lab = (w ≫ V) ≫ aug) (hS : m ≫ s = s ≫ w) (hU : s ≫ V = 𝟙 A) :
    (s ≫ T) ≫ lab = m ≫ aug := by
  rw [Category.assoc, hD, ← Category.assoc, ← Category.assoc, ← hS, Category.assoc,
    Category.assoc, ← Category.assoc s, hU, Category.id_comp]

/-- `qSiteSourceIso` is the lift of `rightEvalUnitIso`. -/
theorem qSiteSourceIso_eq_rightEvalUnitIso :
    qSiteSourceIso d = (liftW d).mapIso (rightEvalUnitIso (cyclo d)) := rfl

/-- The scalar action of `W` on the degree-0 class of a map out of `qSiteSource d`. -/
private theorem rightEval_class_smul_source (w : d.W) {K : DerivedCategory (ModuleCat.{1} d.W)}
    (r : qSiteSource d ⟶ K) :
    ((ProperBetaMaster.localized d 0).map ((NormalizedLimit.liftComplex d.W).map
        ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map (w • 𝟙 (ModuleCat.of d.W d.W))) ≫
        r)).hom (qSiteUnitGen d) =
      algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map r).hom (qSiteUnitGen d) := by
  have h := qSiteUnitGen_smul d w
  dsimp only at h
  have hc := ConcreteCategory.congr_hom ((ProperBetaMaster.localized d 0).map_comp
    ((NormalizedLimit.liftComplex d.W).map
      ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map (w • 𝟙 (ModuleCat.of d.W d.W)))) r)
    (qSiteUnitGen d)
  exact hc.trans ((congrArg (((ProperBetaMaster.localized d 0).map r).hom) h).trans
    (map_smul _ _ _))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104; BS Theorem 17.2. If the
degree-0 element of the chain-level evaluation of a horizontal toric element `xt` with image the
Taylor cocycle `y` is the zeroth leg of `gaussianBlockCone x`, then, as morphisms out of
`qSiteSource d`, the lifted degree-0 Taylor morphism of `y` followed by `taylorQ` is
`rightEvalScalar` times `qSiteMorph x`. -/
theorem gaussian_right_eval_morph_of_leg
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra
      (framePolynomial (QBase.period (cyclo d)) Gaussian.frame)]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra
      (framePolynomial (QBase.period (cyclo d)) Gaussian.frame))] (x : GaussA)
    (xt : (Affine.finiteCech gaussianToric).obj ⦋0⦌)
    (hxt : ((Affine.finiteCech gaussianToric).map (SimplexCategory.δ 0)).hom xt =
      ((Affine.finiteCech gaussianToric).map (SimplexCategory.δ 1)).hom xt)
    (y : PeriodLabels.taylorZeroCocycles Gaussian.algebra)
    (hy : ((Affine.liftMap gaussianToric Gaussian.algebra gaussianBaseEquiv).app ⦋0⦌).hom
      xt = y.val.val)
    (hC : RightEvalLeg (cyclo d) rfl x xt hxt) :
    ((qSiteSourceIso d).hom ≫ (liftW d).map (PeriodLabels.taylorDegZeroMorph (cyclo d)
        Gaussian.algebra y)) ≫ (taylorQ (cyclo d)).hom.app Gaussian.algebra =
      (NormalizedLimit.liftComplex d.W).map ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map
        (rightEvalScalarW d • 𝟙 (ModuleCat.of d.W d.W))) ≫ qSiteMorph (cyclo d) rfl x := by
  refine (taylorQ_eval_iff_labelled (cyclo d) rfl x _ _).mpr ?_
  have hD := gaussian_labelledComparison_eval (cyclo d) rfl x xt hxt y hy hC
  have hU : (qSiteSourceIso d).hom ≫ (liftW d).map (rightEvalUnitIso (cyclo d)).inv = 𝟙 _ := by
    rw [qSiteSourceIso_eq_rightEvalUnitIso]
    exact ((liftW d).mapIso (rightEvalUnitIso (cyclo d))).hom_inv_id
  exact rightEval_assemble _ _ _ _ _ _ _
    (hD.trans (congrArg (· ≫ _) ((liftW d).map_comp _ _))) (qSiteSourceIso_smul d _) hU

/-- The class form of `gaussian_right_eval_morph_of_leg`. -/
theorem gaussian_right_eval_of_leg
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra
      (framePolynomial (QBase.period (cyclo d)) Gaussian.frame)]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra
      (framePolynomial (QBase.period (cyclo d)) Gaussian.frame))] (x : GaussA)
    (xt : (Affine.finiteCech gaussianToric).obj ⦋0⦌)
    (hxt : ((Affine.finiteCech gaussianToric).map (SimplexCategory.δ 0)).hom xt =
      ((Affine.finiteCech gaussianToric).map (SimplexCategory.δ 1)).hom xt)
    (y : PeriodLabels.taylorZeroCocycles Gaussian.algebra)
    (hy : ((Affine.liftMap gaussianToric Gaussian.algebra gaussianBaseEquiv).app ⦋0⦌).hom
      xt = y.val.val)
    (hC : RightEvalLeg (cyclo d) rfl x xt hxt) :
    ((ProperBetaMaster.localized d 0).map ((taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
        (taylorDegZeroClass d y) =
      algebraMap d.W T₃ (rightEvalScalarW d) • ((ProperBetaMaster.localized d 0).map
        (qSiteMorph (cyclo d) rfl x)).hom (qSiteUnitGen d) := by
  have h := congrArg (fun f => ((ProperBetaMaster.localized d 0).map f).hom (qSiteUnitGen d))
    (gaussian_right_eval_morph_of_leg d x xt hxt y hy hC)
  refine Eq.trans ?_ (h.trans (rightEval_class_smul_source d _ _))
  exact (ConcreteCategory.congr_hom ((ProperBetaMaster.localized d 0).map_comp _ _)
    (qSiteUnitGen d)).symm

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104; BS Theorem 17.2. Given the
cone-leg conditions for `1` and for the Gaussian root, `taylorQ` sends the localized degree-0
classes of the unit cocycle and of `gaussianZeroZ` to one common scalar `rightEvalScalarW d`
times the q-site classes of `1` and `z`. -/
theorem gaussian_right_eval_taylorQ_of_legs
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra
      (framePolynomial (QBase.period (cyclo d)) Gaussian.frame)]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra
      (framePolynomial (QBase.period (cyclo d)) Gaussian.frame))]
    (h₁ : RightEvalLeg (cyclo d) rfl 1 1 (one_horizontal gaussianToric))
    (hz : RightEvalLeg (cyclo d) rfl gaussZ gaussianToricZ gaussianToricZ_horizontal) :
    ((ProperBetaMaster.localized d 0).map ((taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
        (taylorDegZeroClass d ⟨PeriodLabels.taylorZeroOne Gaussian.algebra,
          PeriodLabels.taylorZeroOne_mem Gaussian.algebra⟩) =
      algebraMap d.W T₃ (rightEvalScalarW d) • ((ProperBetaMaster.localized d 0).map
        (qSiteMorph (cyclo d) rfl 1)).hom (qSiteUnitGen d) ∧
    ((ProperBetaMaster.localized d 0).map ((taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
        (taylorDegZeroClass d gaussianZeroZ) =
      algebraMap d.W T₃ (rightEvalScalarW d) • ((ProperBetaMaster.localized d 0).map
        (qSiteMorph (cyclo d) rfl gaussZ)).hom (qSiteUnitGen d) :=
  ⟨gaussian_right_eval_of_leg d 1 1 (one_horizontal gaussianToric) _ (map_one _) h₁,
    gaussian_right_eval_of_leg d gaussZ gaussianToricZ gaussianToricZ_horizontal _
      liftMap_gaussianToricZ hz⟩

end TaylorQEval

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
