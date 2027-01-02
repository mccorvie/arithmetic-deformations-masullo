module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Gaussian
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison

/-!
# Geometric split points of the Gaussian fibre at 3: the right-hand leg

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104; BMS Theorem 5.7; Sch1 Theorem 9.3;
SGA 4 XVI Théorème 4.1. Over `𝒪[ℂ₃]` the integral model of `Spec ℤ[1/2][i]` has two
sections. We fix the root of `-1` in `ℚ̄` that the complex embedding sends to `i`, and send
`z` to its `3`-adic image (`pPlus`) or to the negative of that image (`pMinus`). These match
the first and second Betti coordinates of `gaussianV`.

This file builds the formal and analytic parts of the right-hand leg:

* `pointModel`: a public one-chart model of `Spec 𝒪[C]`.
* `splitPoint`, `pPlus`, `pMinus`: the split points, as sections of the structure map of the
  integral model.
* `splitPull`: the geometric pullback of localized formal degree-zero cohomology along a
  split point, with target the localized formal degree-zero cohomology of the point.
* `splitPull_analyticToFormal`: under the BMS 5.7 comparison this pullback is the analytic
  pullback. This is `analyticToFormal_natural` at the split point.
* `targetMap_witt`: every such pullback, written through the actual pullback of the derived
  Witt limits.
* `projection_analyticMap_etaleToIntegral`: at each finite level in degree zero, the analytic
  pullback of the unconditional integral étale comparison along any model morphism is the
  ordinary pullback of the corresponding constant-sheaf section on the rigid charts.

The scalar evaluations `splitEval₁`, `splitEval₂ : formalH → T₃` and their ratio conditions
are not constructed here. They need the degree-zero formal cohomology of the point,
identified with `T₃`. They also need the value at the point of the rigid section attached to
a Betti class.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open scoped NormedField Valued TensorProduct
open EtaleComparison

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section PointModel

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)

/-- The one-chart model of the point `Spec 𝒪[C]`, with parameter `l`. This is the public
version of the auxiliary base model used for scalar naturality. -/
def pointModel : ModelCover (𝟙 (Spec (CommRingCat.of 𝒪[c.C]))) := by
  have hp : TauCeti.Huber.IsPseudoUniformizer ((l.val : 𝒪[c.C]) : c.C) := by
    rw [Subring.coe_natCast]
    exact Period.pseudo c
  refine ModelCover.ofAffineCover _ (l.val : 𝒪[c.C]) hp
    (fun _ : Unit => CommRingCat.of 𝒪[c.C]) (fun _ => 𝟙 _) (fun _ => ?_)
    (fun x => ⟨(), x, rfl⟩)
  rw [Category.id_comp]
  exact (AlgebraicGeometry.Spec.map_id _).symm

end PointModel

section TargetWitt

variable {N : ℕ+} {l : Nat.Primes} [Fact l.val.Prime] (d : PeriodData N l)
  {Y Z : Scheme.{0}} {a : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  {b : Z ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  (D : ModelCover a) (E : ModelCover b) [IsProper a] [Smooth a] [IsProper b]

local notation "Tₗ" => Localization.Away d.μ

/-- Paper: Complete I.3.5.3.2, p. 103. The pullback on the localized formal target along any
model morphism, written through localized generic sections and the actual pullback of
derived Witt limits. -/
theorem targetMap_witt (f : Y ⟶ Z) (hf : f ≫ b = a) (i : ℤ) :
    targetMap d D E f hf i =
      (DerivedCategory.homologyFunctor (ModuleCat Tₗ) i).map
        ((formalGenericLarge d E).hom ≫
          (largeLocalization d).map ((targetIso (cyclo d) E).inv ≫
            wittPullback (cyclo d) D E f hf ≫ (targetIso (cyclo d) D).hom) ≫
          (formalGenericLarge d D).inv) :=
  rfl

end TargetWitt

section ChartSections

open CategoryTheory.Abelian Opposite
open ProEtale AnalyticSite AnalyticEtale ProperBeta IntegralEtale FiniteStage ConstantsArrow

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
variable {Y Z : Scheme.{0}} {a : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  {b : Z ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  (D : ModelCover a) (E : ModelCover b)

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "S(" D ")" => ProEtale.analyticData (ModelCover.rigid D) (rigid_analytic D)
local notation "I(" D ")" => InjectiveResolution.of (constantTower S(D) p.val)
local notation "Sec(" D "," k ")" => Functor.obj
  (Functor.obj (sheafSections (Chart.J (rigidChart d D)) Ab₁) (op (Chart.T (rigidChart d D))))
  (Functor.obj (constantSheaf (Chart.J (rigidChart d D)) Ab₁) (coefficients p k))

/-- A section of the constant sheaf on the rigid chart of any model, as a degree-zero class
of the derived evaluation at level `k`. For the model of a smooth scheme this is
`stageSection`. -/
@[expose] def chartSection (k : ℕ) (x : (Sec(D,k) : Ab₁)) : stage d D 0 k :=
  letI := finiteLimits (rigid_analytic D)
  sectionClass S(D) p.val I(D) k x

local notation "Cst(" D "," k ")" =>
  Functor.obj (constantSheaf (Chart.J (rigidChart d D)) Ab₁) (coefficients p k)

private theorem rigidLevel_chartSection (k : ℕ) (x : (Sec(D,k) : Ab₁)) :
    rigidLevel d D k 0 (chartSection d D k x) =
      Ext.mk₀.{2} ((evaluate (rigidChart d D).J (rigidChart d D).terminal Cst(D,k)).symm x) := by
  let := finiteLimits (rigid_analytic D)
  exact towerEquiv_sectionClass S(D) p.val I(D) k x

/-- `Chart.readZero_pull`, stated through `Ext.mk₀` and evaluation at the terminal object. -/
private theorem pull_mk₀ {V W : TauCeti.AdicSpace.{0}} (A : Chart V) (B : Chart W)
    (f : W ⟶ V) (Z₀ : Ab₁)
    (x : (Functor.obj (Functor.obj (sheafSections A.J Ab₁) (op A.T))
      (Functor.obj (constantSheaf A.J Ab₁) Z₀) : Ab₁)) :
    (A.pull B f 0).app Z₀
        (Ext.mk₀.{2} ((evaluate A.J A.terminal ((constantSheaf A.J Ab₁).obj Z₀)).symm x)) =
      Ext.mk₀.{2} ((evaluate B.J B.terminal ((constantSheaf B.J Ab₁).obj Z₀)).symm
        (A.pullSection B f Z₀ x)) := by
  have := finiteLimits A.analytic
  have := A.continuous B f
  have := baseChange_preservesFiniteLimits f A.analytic B.analytic
  let U := baseChange f B.analytic
  let a := (A.terminal.isTerminalObj U _).from B.T
  let g := (U.sheafAdjunctionContinuous Ab₁ A.J B.J).homEquiv _ _
    ((constantIso A.J B.J U A.terminal B.terminal).hom.app Z₀)
  have h := evaluate_pull A.J B.J A.terminal B.terminal U
    ((evaluate A.J A.terminal ((constantSheaf A.J Ab₁).obj Z₀)).symm x) g a
  dsimp only [g] at h
  rw [Equiv.symm_apply_apply, AddEquiv.apply_symm_apply] at h
  change (ProperBeta.siteMap A.J B.J U A.terminal B.terminal 0).app Z₀
    (Ext.mk₀.{2} ((evaluate A.J A.terminal _).symm x)) = _
  rw [ProperBeta.siteMap_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  congr 1
  apply (evaluate B.J B.terminal ((constantSheaf B.J Ab₁).obj Z₀)).injective
  erw [Equiv.apply_symm_apply]
  exact h

local notation "m" f:max hf:max => (D.map E Side.formal f hf : D.rigid ⟶ E.rigid)
local notation "u" f:max hf:max => baseChange (X := E.rigid) (Y := D.rigid) (m f hf)
  (rigid_analytic D)

private theorem rigidLevel_stagePull [IsProper b] (f : Y ⟶ Z) (hf : f ≫ b = a) (k n : ℕ)
    (x : stage d E n k) :
    rigidLevel d D k n (stagePull d D E f hf n k x) =
      ((rigidChart d E).pull (rigidChart d D) (m f hf) n).app (coefficients p k)
        (rigidLevel d E k n x) := by
  let := finiteLimits (rigid_analytic E)
  let := finiteLimits (rigid_analytic D)
  have := chartContinuous (X := E.rigid) (Y := D.rigid) (m f hf) (rigid_analytic E) (rigid_analytic D)
  have := baseChange_preservesFiniteLimits (X := E.rigid) (Y := D.rigid) (m f hf)
    (rigid_analytic E) (rigid_analytic D)
  have := flat_of_preservesFiniteLimits (u f hf)
  exact towerEquiv_pull S(E) S(D) p.val I(E) I(D) (u f hf) (terminalMap (cyclo d) D E f hf) k n x

/-- Pullback of degree-zero section classes along a model morphism is the ordinary
pullback of sections of the constant sheaf along the rigid chart map. -/
theorem stagePull_chartSection [IsProper b] (f : Y ⟶ Z) (hf : f ≫ b = a) (k : ℕ)
    (x : (Sec(E,k) : Ab₁)) :
    stagePull d D E f hf 0 k (chartSection d E k x) =
      chartSection d D k ((rigidChart d E).pullSection (rigidChart d D) (m f hf)
        (coefficients p k) x) := by
  apply (rigidLevel d D k 0).injective
  refine (rigidLevel_stagePull d D E f hf k 0 (chartSection d E k x)).trans ?_
  rw [rigidLevel_chartSection, rigidLevel_chartSection]
  exact pull_mk₀ (rigidChart d E) (rigidChart d D) (m f hf) (coefficients p k) x

/-- Paper: Complete I.3.5.3.2, p. 103. At level `k` and in degree zero, the analytic
pullback along any model morphism is ordinary pullback of constant-sheaf sections on the
rigid charts. -/
theorem projection_analyticMap_chartSection [IsProper b] (f : Y ⟶ Z) (hf : f ≫ b = a)
    (k : ℕ) (z : analyticH d E 0) (x : (Sec(E,k) : Ab₁))
    (hz : projection d E 0 k z = chartSection d E k x) :
    projection d D 0 k (analyticMap d D E f hf 0 z) =
      chartSection d D k ((rigidChart d E).pullSection (rigidChart d D) (m f hf)
        (coefficients p k) x) := by
  have h := ConcreteCategory.congr_hom (projection_natural d D E f hf 0 k) z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hz] at h
  rw [h]
  exact stagePull_chartSection d D E f hf k x

local notation "Base(" N ")" => Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ)))

/-- For the model of a smooth scheme, `stageSection` is `chartSection`. -/
theorem stageSection_eq_chartSection {W : Scheme.{0}} (g : W ⟶ Base(N)) (s : Smooth g) (k : ℕ)
    (x : (Sec(model d g s,k) : Ab₁)) :
    stageSection d g s k x = chartSection d (model d g s) k x :=
  rfl

/-- Paper: Complete I.3.5.3.2, p. 103. Degree-zero evaluation of the integral étale
comparison at an arbitrary model point. Let `x` be the rigid section whose generic pullback is
the analytified level-`k` class of `y`. Then the level-`k` projection of the analytic pullback of
the integral comparison of `y` along any model morphism `f` into the model of `g` is the class of
the ordinary pullback of `x` along the rigid chart map of `f`. -/
theorem projection_analyticMap_etaleToIntegral {W : Scheme.{0}} (g : W ⟶ Base(N))
    (s : Smooth g) (h : IsProper g) (f : Y ⟶ Limits.pullback g (base d))
    (hf : f ≫ structureMap d g = a) (k : ℕ) (y : etaleCohomology p g 0)
    (x : (Sec(model d g s,k) : Ab₁)) :
    letI := properStructure d g h
    (genericChart d (model d g s)).readZero (coefficients p k)
        (finiteMap d g s k 0 (actualPi p g 0 k y)) =
      (rigidChart d (model d g s)).pullSection (genericChart d (model d g s))
        (ModelCover.properGenericIso (model d g s)).inv (coefficients p k) x →
    projection d D 0 k (analyticMap d D (model d g s) f hf 0
        (etaleToIntegral d g s (unconditionalRealization d) h 0 y)) =
      chartSection d D k ((rigidChart d (model d g s)).pullSection (rigidChart d D)
        (D.map (model d g s) Side.formal f hf) (coefficients p k) x) := by
  have := properStructure d g h
  intro hx
  exact projection_analyticMap_chartSection d D (model d g s) f hf k _ x
    ((projection_etaleToIntegral_zero_iff d g s h k y x).mpr hx)

end ChartSections

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "G(" R ")" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial R)

local instance geomPrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

local notation "Qbar" => AlgebraicClosure ℚ

section Roots

private theorem exists_qbar_sqrt : ∃ r : Qbar, r ^ 2 = -1 :=
  IsAlgClosed.exists_pow_nat_eq (-1) two_pos

/-- The square root of `-1` in `ℚ̄` that the complex embedding sends to `i`. -/
def qbarRoot (e : Embeddings three) : Qbar :=
  if e.complex exists_qbar_sqrt.choose = Complex.I then exists_qbar_sqrt.choose
  else -exists_qbar_sqrt.choose

/-- `qbarRoot e` is a square root of `-1`. -/
theorem qbarRoot_sq (e : Embeddings three) : qbarRoot e ^ 2 = -1 := by
  unfold qbarRoot
  split_ifs
  · exact exists_qbar_sqrt.choose_spec
  · rw [neg_sq]; exact exists_qbar_sqrt.choose_spec

/-- The complex embedding sends `qbarRoot e` to `i`. -/
theorem complex_qbarRoot (e : Embeddings three) : e.complex (qbarRoot e) = Complex.I := by
  have h := exists_qbar_sqrt.choose_spec
  have hc : e.complex exists_qbar_sqrt.choose ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, h, map_neg, map_one, Complex.I_sq]
  unfold qbarRoot
  split_ifs with hI
  · exact hI
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with h' | h'
    · exact absurd h' hI
    · rw [map_neg, h', neg_neg]

/-- Through the complex embedding, `qbarRoot e` is the coordinate of the first Gaussian
complex point, the one indexing the first Betti coordinate of `gaussianV`. -/
theorem complex_qbarRoot_eq_first (e : Embeddings three) :
    e.complex (qbarRoot e) = gaussianRoot (gaussianPoints 0) := by
  rw [gaussianPoints_eval, ite_eq_left rfl, complex_qbarRoot]

/-- Through the complex embedding, `-qbarRoot e` is the coordinate of the second Gaussian
complex point. -/
theorem complex_neg_qbarRoot_eq_second (e : Embeddings three) :
    e.complex (-qbarRoot e) = gaussianRoot (gaussianPoints 1) := by
  rw [gaussianPoints_eval, ite_eq_right (by decide), map_neg, complex_qbarRoot]

/-- The `3`-adic image of `qbarRoot`. -/
def padicRoot (e : Embeddings three) : ℂ_[3] := e.padic (qbarRoot e)

/-- `padicRoot e` is a square root of `-1`. -/
theorem padicRoot_sq (e : Embeddings three) : padicRoot e ^ 2 = -1 := by
  rw [padicRoot, ← map_pow, qbarRoot_sq, map_neg, map_one]

/-- `padicRoot e` has norm one, so it lies in the valuation ring. -/
theorem norm_padicRoot (e : Embeddings three) : ‖padicRoot e‖ = 1 := by
  have h : ‖padicRoot e‖ ^ 2 = 1 := by rw [← norm_pow, padicRoot_sq, norm_neg, norm_one]
  have h0 : 0 ≤ ‖padicRoot e‖ := norm_nonneg _
  nlinarith [h, h0]

end Roots

variable (d : PeriodData 2 three)

local instance geomW : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local instance geomPadicT : Algebra ℤ_[3] T₃ := (ProperBeta.padicScalars d).toAlgebra
local notation "O₃" => 𝒪[ℂ_[3]]

section Points

variable (e : Embeddings three)

/-- The chosen square root of `-1` as an element of the valuation ring. -/
def integralRoot : O₃ :=
  ⟨padicRoot e, by
    show NormedField.valuation (padicRoot e) ≤ 1
    rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnNorm, norm_padicRoot,
      NNReal.coe_one]⟩

/-- `integralRoot e` is a root of `X² + 1`. -/
theorem integralRoot_sq : integralRoot e ^ 2 + 1 = 0 := by
  apply Subtype.ext
  change padicRoot e ^ 2 + 1 = 0
  rw [padicRoot_sq, neg_add_cancel]

/-- The ring map of the base point, read off from `base d`. -/
def baseRing : B₂ →+* O₃ := (AlgebraicGeometry.Spec.preimage (base d)).hom

/-- The ring map of a point of the Gaussian scheme with coordinate `r`. -/
def pointRing (r : O₃) (hr : r ^ 2 + 1 = 0) : G(B₂) →+* O₃ :=
  AdjoinRoot.lift (baseRing d) r (by
    rwa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one])

/-- The point ring map sends the universal root to `r`. -/
theorem pointRing_root (r : O₃) (hr : r ^ 2 + 1 = 0) :
    pointRing d r hr (AdjoinRoot.root _) = r := AdjoinRoot.lift_root _

/-- The point of the integral model of the Gaussian scheme with coordinate `r`. -/
def splitPoint (r : O₃) (hr : r ^ 2 + 1 = 0) :
    Spec (CommRingCat.of O₃) ⟶ pullback gaussian.hom (base d) :=
  pullback.lift (Spec.map (CommRingCat.ofHom (pointRing d r hr))) (𝟙 _) (by
    rw [Category.id_comp]
    change Spec.map (CommRingCat.ofHom (pointRing d r hr)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B₂ G(B₂))) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (pointRing d r hr).comp (algebraMap B₂ G(B₂)) = baseRing d := AdjoinRoot.lift_comp_of _
    rw [h]
    exact AlgebraicGeometry.Spec.map_preimage _)

/-- A split point is a section of the integral structure map. -/
theorem splitPoint_over (r : O₃) (hr : r ^ 2 + 1 = 0) :
    splitPoint d r hr ≫ structureMap d gaussian.hom = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The split point matched with `i`, and so with the
first Betti coordinate, through the embeddings. -/
def pPlus : Spec (CommRingCat.of O₃) ⟶ pullback gaussian.hom (base d) :=
  splitPoint d (integralRoot e) (integralRoot_sq e)

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The split point matched with `-i`, and so with the
second Betti coordinate, through the embeddings. -/
def pMinus : Spec (CommRingCat.of O₃) ⟶ pullback gaussian.hom (base d) :=
  splitPoint d (-integralRoot e) (by rw [neg_sq]; exact integralRoot_sq e)

/-- The coordinate of `pPlus` is the `3`-adic image of `qbarRoot e`. -/
theorem pPlus_coordinate :
    ((pointRing d (integralRoot e) (integralRoot_sq e) (AdjoinRoot.root _) : O₃) : ℂ_[3]) =
      e.padic (qbarRoot e) := by
  rw [pointRing_root]; rfl

/-- The coordinate of `pMinus` is the `3`-adic image of `-qbarRoot e`. -/
theorem pMinus_coordinate :
    ((pointRing d (-integralRoot e) (by rw [neg_sq]; exact integralRoot_sq e)
        (AdjoinRoot.root _) : O₃) : ℂ_[3]) = e.padic (-qbarRoot e) := by
  rw [pointRing_root, map_neg]; rfl

/-- The first component of a split point is the spectrum of its ring map. -/
theorem splitPoint_fst (r : O₃) (hr : r ^ 2 + 1 = 0) :
    splitPoint d r hr ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (pointRing d r hr)) :=
  pullback.lift_fst _ _ _

/-- The base point `base d` is the spectrum of its ring map `baseRing d`. -/
theorem base_eq_spec_baseRing : base d = Spec.map (CommRingCat.ofHom (baseRing d)) :=
  (AlgebraicGeometry.Spec.map_preimage _).symm

end Points

section Pull

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The geometric pullback of localized formal
degree-zero cohomology of the Gaussian scheme along the split point with coordinate `r`. -/
def splitPull (r : O₃) (hr : r ^ 2 + 1 = 0) :
    formalH d gaussian.hom gs gp 0 →ₗ[T₃] modelTarget d (pointModel (cyclo d)) 0 :=
  have := properStructure d gaussian.hom gp
  (targetMap d (pointModel (cyclo d)) (model d gaussian.hom gs) (splitPoint d r hr)
    (splitPoint_over d r hr) 0).hom

/-- Paper: Complete I.3.5.3.2, p. 103; BMS Theorem 5.7. The geometric pullback along a
split point, read on the analytic source through the BMS comparison. -/
theorem splitPull_analyticToFormalOf (r : O₃) (hr : r ^ 2 + 1 = 0)
    (x : T₃ ⊗[ℤ_[3]] integralH d gaussian.hom gs 0) :
    have := properStructure d gaussian.hom gp
    have := smoothStructure d gaussian.hom gs
    splitPull d r hr ((analyticToFormalOf d (model d gaussian.hom gs) (arithmeticWitt d gaussian.hom gs gp) 0).hom x) =
      (analyticToFormalOf d (pointModel (cyclo d)) (valuationPointWitt d (pointModel (cyclo d))) 0).hom
        ((analyticMap d (pointModel (cyclo d)) (model d gaussian.hom gs) (splitPoint d r hr)
          (splitPoint_over d r hr) 0).hom.baseChange T₃ x) := by
  have := properStructure d gaussian.hom gp
  have := smoothStructure d gaussian.hom gs
  have h := analyticToFormalOf_natural d (pointModel (cyclo d)) (model d gaussian.hom gs)
    (valuationPointWitt d (pointModel (cyclo d))) (arithmeticWitt d gaussian.hom gs gp)
    (splitPoint d r hr) (splitPoint_over d r hr) 0
  exact (ConcreteCategory.congr_hom h x).symm

/-- Paper: Complete I.3.5.3.2, p. 103; BMS Theorem 5.7. The geometric pullback along a
split point, read on the analytic source through the BMS comparison. -/
theorem splitPull_analyticToFormal (r : O₃) (hr : r ^ 2 + 1 = 0)
    (x : T₃ ⊗[ℤ_[3]] integralH d gaussian.hom gs 0) :
    have := properStructure d gaussian.hom gp
    have := smoothStructure d gaussian.hom gs
    splitPull d r hr ((analyticToFormal d (model d gaussian.hom gs) 0).hom x) =
      (analyticToFormal d (pointModel (cyclo d)) 0).hom
        ((analyticMap d (pointModel (cyclo d)) (model d gaussian.hom gs) (splitPoint d r hr)
          (splitPoint_over d r hr) 0).hom.baseChange T₃ x) := by
  have := properStructure d gaussian.hom gp
  have := smoothStructure d gaussian.hom gs
  have h := analyticToFormal_natural d (pointModel (cyclo d)) (model d gaussian.hom gs)
    (splitPoint d r hr) (splitPoint_over d r hr) 0
  exact (ConcreteCategory.congr_hom h x).symm

/-- Defining formula for `splitPull` as `targetMap` along `splitPoint`. -/
theorem splitPull_eq (r : O₃) (hr : r ^ 2 + 1 = 0) :
    have := properStructure d gaussian.hom gp
    splitPull d r hr =
      (targetMap d (pointModel (cyclo d)) (model d gaussian.hom gs) (splitPoint d r hr)
        (splitPoint_over d r hr) 0).hom := by
  rfl

end Pull

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
