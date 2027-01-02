module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedProperFinal
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Ends
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Models
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Betti
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticModelGluing

/-!
# The proper period comparison via ordered descent

Paper: Complete I.3.5.3.2–3, pp. 103–104. Compare the two integral groups
directly through their projections to the same analytic cohomology groups.
Finite Artin comparison supplies finiteness for the derived limit and the
final Betti comparison. The localized q-comparison and Witt annihilation of
the constants comparison cone are explicit inputs.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing.OrderedProperBeta

open CategoryTheory Limits AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open AOmega.IntegralQPeriod (Marked)
open ProperBetaBMS57 IntegralEtale EtaleComparison
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "Base(" N ")" => Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ)))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {Z : Scheme.{0}} (g : Z ⟶ Base(N)) {X Y : Over Base(N)}

local notation "C" => finiteComparison d
local notation "π(" s "," k "," n ")" => projection d (model d g s) n k

section Integral

private theorem finite_bijective (s : Smooth g) (h : IsProper g)
    (covers : ∀ X, Marked.CoverCriterion (cyclo d) X) (k n : ℕ) :
    Function.Bijective (finiteMap d g s k n) := by
  let E := ProperBeta.schemeCover (pullback.snd g (padicSpec p N))
  have hf := OrderedProperModel.finiteComparison_of_covers g d s E n covers
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    ((AnalyticModel.finiteMap_iff g d s E k n).mpr (hf k))

private theorem stage_finite (s : Smooth g) (h : IsProper g)
    (covers : ∀ X, Marked.CoverCriterion (cyclo d) X) (A : ArtinFiniteComparison p)
    (k n : ℕ) : Finite (stage d (model d g s) n k) := by
  have := ProperBeta.finiteEtale p A s h k n
  have := Finite.of_surjective _ (finite_bijective d g s h covers k n).surjective
  exact Finite.of_equiv _ ((C).atLevel g s h k n).symm.toEquiv

-- The algebraic and rigid systems are compared in the coordinates of the generic cover.
local notation "read(" s "," h "," k "," n ")" => ProperBetaBMS57.FiniteComparison.atLevel C g s h k n

private theorem algebraic_lift (s : Smooth g) (h : IsProper g)
    (covers : ∀ X, Marked.CoverCriterion (cyclo d) X) (n : ℕ)
    (y : integralH d g s n) :
    ∃! x, ∀ k, analyticPi d g s k n x = read(s,h,k,n) (π(s,k,n) y) := by
  have bij := fun k => finite_bijective d g s h covers k n
  choose z hz using fun k => (bij k).surjective (read(s,h,k,n) (π(s,k,n) y))
  have hr (k : ℕ) : (etaleFunctor (padicFiber p g) n).map (IntegralEtale.reduce p k) (z (k+1)) = z k := by
    apply (bij k).injective
    rw [← ConcreteCategory.comp_apply, finiteMap_reduce, ConcreteCategory.comp_apply, hz, hz,
      (C).reduction]
    exact congrArg read(s,h,k,n) (ConcreteCategory.congr_hom (projection_reduce d (model d g s) n k) y)
  obtain ⟨x,hx,hu⟩ := actualPi_lift p g n z hr
  refine ⟨x, fun k => ?_, fun a ha => hu a fun k => (bij k).injective ?_⟩
  · rw [analyticPi_apply, hx, hz]
  · exact (analyticPi_apply d g s k n a).symm.trans ((ha k).trans (hz k).symm)

private theorem rigid_lift (s : Smooth g) (h : IsProper g)
    (covers : ∀ X, Marked.CoverCriterion (cyclo d) X) (A : ArtinFiniteComparison p)
    (n : ℕ) (x : etaleCohomology p g n) :
    ∃! y : integralH d g s n, ∀ k, read(s,h,k,n) (π(s,k,n) y) = analyticPi d g s k n x := by
  let z := fun k => (read(s,h,k,n)).symm (analyticPi d g s k n x)
  have hz (k : ℕ) : stageReduce d (model d g s) n k (z (k+1)) = z k := by
    apply (read(s,h,k,n)).injective
    rw [← (C).reduction]
    simp only [z, AddEquiv.apply_symm_apply, analyticPi_reduce]
  obtain ⟨y,hy,hu⟩ := projection_lift d (model d g s) n (stage_finite d g s h covers A) z hz
  exact ⟨y, fun k => (read(s,h,k,n)).eq_symm_apply.mp (hy k),
    fun w hw => hu w fun k => (read(s,h,k,n)).eq_symm_apply.mpr (hw k)⟩

private def matchedEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {F : ℕ → Type*} [∀ k, AddCommGroup (F k)]
    (a : ∀ k, G →+ F k) (b : ∀ k, H →+ F k)
    (toRight : ∀ x, ∃! y, ∀ k, b k y = a k x)
    (toLeft : ∀ y, ∃! x, ∀ k, a k x = b k y) : G ≃+ H where
  toFun x := (toRight x).choose
  invFun y := (toLeft y).choose
  left_inv x := (toLeft _).unique (toLeft _).choose_spec.1
    (fun k => ((toRight x).choose_spec.1 k).symm)
  right_inv y := (toRight _).unique (toRight _).choose_spec.1
    (fun k => ((toLeft y).choose_spec.1 k).symm)
  map_add' x y := by
    refine (toRight (x+y)).unique (toRight (x+y)).choose_spec.1 ?_
    intro k
    rw [map_add, (toRight x).choose_spec.1, (toRight y).choose_spec.1, map_add]

private theorem matchedLinearEquiv {R : Type*} [CommRing R]
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Module R G] [Module R H]
    {F : ℕ → Type*} [∀ k, AddCommGroup (F k)]
    (a : ∀ k, G →+ F k) (b : ∀ k, H →+ F k)
    (toRight : ∀ x, ∃! y, ∀ k, b k y = a k x)
    (toLeft : ∀ y, ∃! x, ∀ k, a k x = b k y)
    (linear : ∀ (e : G ≃+ H) (r : R) (x : G), e (r • x) = r • e x) :
    ∃ e : H ≃ₗ[R] G, ∀ x k, a k (e x) = b k x := by
  let e := matchedEquiv a b toRight toLeft
  exact ⟨(e.toLinearEquiv (linear e)).symm, fun x => (toLeft x).choose_spec.1⟩

private theorem existsIntegralEquiv (s : Smooth g) (h : IsProper g)
    (covers : ∀ X, Marked.CoverCriterion (cyclo d) X) (A : ArtinFiniteComparison p) (n : ℕ) :
    ∃ e : etaleCohomology p g n ≃ₗ[ℤ_[p.val]] integralH d g s n, ∀ x k,
      read(s,h,k,n) (π(s,k,n) (e x)) = analyticPi d g s k n x :=
  matchedLinearEquiv (G := integralH d g s n) (H := etaleCohomology p g n) (R := ℤ_[p.val])
    (fun k => (read(s,h,k,n)).toAddMonoidHom.comp (π(s,k,n)).hom.toAddMonoidHom)
    (fun k => analyticPi d g s k n) (algebraic_lift d g s h covers n)
    (rigid_lift d g s h covers A n) (etale_linear g n)

/-- Paper: Complete I.3.5.3.2, p. 103. Integral comparison to the derived
limit of the rigid tower, with its original scalar action. -/
def integralEquiv (s : Smooth g) (h : IsProper g)
    (covers : ∀ X, Marked.CoverCriterion (cyclo d) X) (A : ArtinFiniteComparison p)
    (n : ℕ) : etaleCohomology p g n ≃ₗ[ℤ_[p.val]] integralH d g s n :=
  (existsIntegralEquiv d g s h covers A n).choose

/-- Every projection is the specified comparison on the actual finite coordinate. -/
theorem integralEquiv_apply (s : Smooth g) (h : IsProper g)
    (covers : ∀ X, Marked.CoverCriterion (cyclo d) X) (A : ArtinFiniteComparison p)
    (n k : ℕ) (x : etaleCohomology p g n) :
    read(s,h,k,n) (π(s,k,n) (integralEquiv d g s h covers A n x)) =
      finiteMap d g s k n (actualPi p g n k x) :=
  ((existsIntegralEquiv d g s h covers A n).choose_spec x k).trans (analyticPi_apply d g s k n x)

private theorem integral_natural
    (covers : ∀ X, Marked.CoverCriterion (cyclo d) X) (A : ArtinFiniteComparison p)
    (u : Smooth X.hom) (v : Smooth Y.hom) (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (f : X ⟶ Y) (n : ℕ) (x : etaleCohomology p Y.hom n) :
    integralEquiv d X.hom u hX covers A n (IntegralEtale.etalePullback p n f x) =
      integralPull d u v hY f n (integralEquiv d Y.hom v hY covers A n x) := by
  have := properStructure d Y.hom hY
  let z := IntegralEtale.etalePullback p n f x
  apply (rigid_lift d X.hom u hX covers A n z).unique
  · exact fun k => (integralEquiv_apply d X.hom u hX covers A n k z).trans
      (analyticPi_apply d X.hom u k n z).symm
  intro k
  let y := integralEquiv d Y.hom v hY covers A n x
  have hp := ConcreteCategory.congr_hom (projection_natural d (model d X.hom u)
    (model d Y.hom v) (modelMap d f) (modelMap_over d f) n k) y
  have he := (integralEquiv_apply d Y.hom v hY covers A n k x).trans
    (analyticPi_apply d Y.hom v k n x).symm
  exact (congrArg ((C).atLevel X.hom u hX k n) hp).trans
    (((C).natural u v hX hY f k n (projection d (model d Y.hom v) n k y)).trans
      ((congrArg (finitePullback d u v f k n) he).trans (analyticPi_natural d u v f k n x).symm))

end Integral

section Periods

local notation "T" => Localization.Away d.μ
local notation "L" => LaurentSeries (Localization.Away (N : ℤ))
local instance orderedPadic : Algebra ℤ_[p.val] T := (ProperBeta.padicScalars d).toAlgebra
local instance orderedLaurent : Algebra L T := d.toTp.toAlgebra
local notation "H(" i ")" => DerivedCategory.homologyFunctor (ModuleCat T : Type 2) (i : ℤ)

section Constants

variable {V W : Scheme.{0}} {a : V ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  {b : W ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  (U : ModelCover a) (R : ModelCover b) [IsProper a] [IsProper b]

/-- The constants comparison on cohomology of the specified model, with
the cone hypothesis supplied at that model. -/
@[expose] def constantsIso (hU : WittAnnihilation (cyclo d) U) (n : ℕ) :
    ModuleCat.of T (T ⊗[ℤ_[p.val]] analyticH d U n) ≅
      (H(n)).obj ((invertMuLarge d).obj (formalSections (cyclo d) U)) :=
  sourceIso d U n ≪≫ (H(n)).mapIso (localizedIsoLarge d U hU)

private theorem constantsIso_natural
    (hU : WittAnnihilation (cyclo d) U) (hR : WittAnnihilation (cyclo d) R)
    (f : V ⟶ W) (hf : f ≫ b = a) (n : ℕ) :
    ModuleCat.ofHom ((analyticMap d U R f hf n).hom.baseChange T) ≫ (constantsIso d U hU n).hom =
      (constantsIso d R hR n).hom ≫ (H(n)).map (formalPullback d U R f hf) := by
  rw [constantsIso, constantsIso, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc, sourceIso_natural, Category.assoc, Category.assoc,
    Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp,
    localizedIsoLarge_naturality, Functor.map_comp]

end Constants

/-- Paper: Complete I.3.5.3.2, p. 103. The localized étale comparison via
the canonical constants map, assuming Witt annihilation on this model. -/
def etaleToFormal (s : Smooth g) (h : IsProper g)
    (covers : ∀ X, Marked.CoverCriterion (cyclo d) X) (A : ArtinFiniteComparison p)
    (w : WittAnnihilation (cyclo d) (model d g s)) (n : ℕ) :
    (T ⊗[ℤ_[p.val]] etaleCohomology p g n) ≃ₗ[T] formalH d g s h n :=
  have := properStructure d g h
  (integralEquiv d g s h covers A n).baseChange ℤ_[p.val] T _ _ ≪≫ₗ
    (constantsIso d (model d g s) w n).toLinearEquiv

theorem etaleToFormal_apply (s : Smooth g) (h : IsProper g)
    (covers : ∀ X, Marked.CoverCriterion (cyclo d) X) (A : ArtinFiniteComparison p)
    (w : WittAnnihilation (cyclo d) (model d g s)) (n : ℕ)
    (x : T ⊗[ℤ_[p.val]] etaleCohomology p g n) :
    have := properStructure d g h
    etaleToFormal d g s h covers A w n x =
      (constantsIso d (model d g s) w n).hom
        ((integralEquiv d g s h covers A n).baseChange ℤ_[p.val] T _ _ x) := by rfl

private theorem etaleToFormal_natural
    (covers : ∀ X, Marked.CoverCriterion (cyclo d) X) (A : ArtinFiniteComparison p)
    (u : Smooth X.hom) (v : Smooth Y.hom) (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (wx : WittAnnihilation (cyclo d) (model d X.hom u))
    (wy : WittAnnihilation (cyclo d) (model d Y.hom v))
    (f : X ⟶ Y) (n : ℕ) (x : T ⊗[ℤ_[p.val]] etaleCohomology p Y.hom n) :
    etaleToFormal d X.hom u hX covers A wx n ((IntegralEtale.etalePullback p n f).baseChange T x) =
      formalPull d u v hX hY f n (etaleToFormal d Y.hom v hY covers A wy n x) := by
  have := properStructure d X.hom hX
  have := properStructure d Y.hom hY
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t x =>
    change (constantsIso d (model d X.hom u) wx n).hom
      (t ⊗ₜ[ℤ_[p.val]] integralEquiv d X.hom u hX covers A n (IntegralEtale.etalePullback p n f x)) = _
    rw [integral_natural d covers A u v hX hY]
    exact ConcreteCategory.congr_hom (constantsIso_natural d (model d X.hom u) (model d Y.hom v)
      wx wy (modelMap d f) (modelMap_over d f) n) (t ⊗ₜ[ℤ_[p.val]] integralEquiv d Y.hom v hY covers A n x)

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The crystalline-to-étale
family uses the localized q-comparison and inverts the étale comparison
on the same formal cohomology group. -/
def comparison (covers : ∀ X, Marked.CoverCriterion (cyclo d) X)
    (A : ArtinFiniteComparison p) (q : LocalizedQ d)
    (w : ∀ {V : Scheme.{0}} (a : V ⟶ Base(N)) (t : Smooth a), IsProper a →
      WittAnnihilation (cyclo d) (model d a t)) : ProperBeta.Comparison d where
  beta g s h n := (qToFormal d g s q h n).trans (etaleToFormal d g s h covers A (w g s h) n).symm
  natural u v hX hY n f := by
    apply LinearMap.ext
    intro x
    apply (etaleToFormal d _ u hX covers A (w _ u hX) n).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    rw [etaleToFormal_natural d covers A u v hX hY _ (w _ v hY) f,
      LinearEquiv.apply_symm_apply, qToFormal_natural d u v q hX hY f]

theorem comparison_apply (covers : ∀ X, Marked.CoverCriterion (cyclo d) X)
    (A : ArtinFiniteComparison p) (q : LocalizedQ d)
    (w : ∀ {V : Scheme.{0}} (a : V ⟶ Base(N)) (t : Smooth a), IsProper a →
      WittAnnihilation (cyclo d) (model d a t))
    (s : Smooth g) (h : IsProper g) (n : ℕ) (x : T ⊗[L] QY g s n) :
    etaleToFormal d g s h covers A (w g s h) n ((comparison d covers A q w).beta g s h n x) =
      qToFormal d g s q h n x :=
  (etaleToFormal d g s h covers A (w g s h) n).apply_symm_apply _

/-- Paper: Complete I.3.5.3.2, p. 104, (I.3.5.3.6). Attach the integral
Artin comparison for the fixed embeddings to the ordered comparison.
The same finite Artin input was used for the derived limit. -/
theorem beta_natural (covers : ∀ X, Marked.CoverCriterion (cyclo d) X)
    (A : ArtinFiniteComparison p) (q : LocalizedQ d)
    (w : ∀ {V : Scheme.{0}} (a : V ⟶ Base(N)) (t : Smooth a), IsProper a →
      WittAnnihilation (cyclo d) (model d a t))
    (e : Embeddings p) (u : Smooth X.hom) (v : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (i : ℤ) (f : X ⟶ Y) :
    (ProperBetaMaster.beta d X.hom (comparison d covers A q w) e A u hX i).toLinearMap ∘ₗ
        (fQStar u v i f).baseChange T =
      (fBStar i f).baseChange T ∘ₗ
        (ProperBetaMaster.beta d Y.hom (comparison d covers A q w) e A v hY i).toLinearMap :=
  ProperBetaMaster.beta_natural d (comparison d covers A q w) e A u v hX hY i f

end Periods

end Masullo.Complete.BettiLattices.FormalGluing.OrderedProperBeta
