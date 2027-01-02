module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Models
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinPrimePower_Integral
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ModP
import Masullo.PartI.Chapter3.Periods.BettiFiniteness

/-!
# Reduction of BMS 5.7 on the proper models

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The hypotheses on the other two comparisons refer to the actual maps
at finite coefficients. The extra input local to BMS 5.7 is a single
characteristic-p statement about the derived reduction of its own cone.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

section Limits

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {A B : ℕ → Type*} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    (s : ∀ i : ℕ, A (i+1) → A i) (t : ∀ i : ℕ, B (i+1) → B i)
    (u : ∀ i, X →+ A i) (v : ∀ i, Y →+ B i)

/-- Paper: Complete I.3.5.3.2, p. 103. Transport between two presentations
of compatible families by an equivalence at each finite level. -/
private def compatibleFamiliesEquiv
    (hs : ∀ i x, s i (u (i+1) x) = u i x) (ht : ∀ i y, t i (v (i+1) y) = v i y)
    (hX : ∀ a : ∀ i, A i, (∀ i, s i (a (i+1)) = a i) → ∃! x, ∀ i, u i x = a i)
    (hY : ∀ b : ∀ i, B i, (∀ i, t i (b (i+1)) = b i) → ∃! y, ∀ i, v i y = b i)
    (e : ∀ i, A i ≃+ B i)
    (he : ∀ i x, t i (e (i+1) x) = e i (s i x)) : X ≃+ Y := by
  have toY (x : X) : ∃! y, ∀ i, v i y = e i (u i x) :=
    hY _ fun i => (he i _).trans (congrArg (e i) (hs i x))
  have toX (y : Y) : ∃! x, ∀ i, u i x = (e i).symm (v i y) := by
    apply hX
    intro i
    apply (e i).injective
    rw [← he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ht]
  exact {
    toFun := fun x => (toY x).choose
    invFun := fun y => (toX y).choose
    left_inv := fun x => (toX _).unique (toX _).choose_spec.1 fun i =>
      ((e i).eq_symm_apply.mpr ((toY x).choose_spec.1 i).symm)
    right_inv := fun y => (toY _).unique (toY _).choose_spec.1 fun i =>
      ((e i).symm_apply_eq.mp ((toX y).choose_spec.1 i).symm)
    map_add' := fun x x' => (toY _).unique (toY _).choose_spec.1 fun i => by
      rw [map_add, (toY x).choose_spec.1, (toY x').choose_spec.1, map_add, map_add]
  }

end Limits

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open IntegralEtale ProperBeta AnalyticSite
open scoped NormedField Valued TensorProduct
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
    {Z : Scheme.{0}} (g : Z ⟶ Base(N))

local notation "Rₚ" => (ULift ℤ_[p.val] : Type 1)
local notation "F(" n ")" => etaleFunctor (padicFiber p g) n
local notation "L(" n "," k ")" => (Functor.obj (F(n)) (coefficients p k) : (AddCommGrpCat : Type 3))

private def primitiveFibreEquiv {U W : Scheme.{0}} (e : U ≅ W) (n : ℕ) :
    etaleFunctor W n ≅ etaleFunctor U n where
  hom := finiteEtaleMap e.hom n
  inv := finiteEtaleMap e.inv n
  hom_inv_id := by rw [← finiteEtaleMap_comp, Iso.inv_hom_id, finiteEtaleMap_id]
  inv_hom_id := by rw [← finiteEtaleMap_comp, Iso.hom_inv_id, finiteEtaleMap_id]

private theorem finiteMap_bijective (s : Smooth g)
    (hcmp : ∀ k n : ℕ, IsIso (algToAnEtale (model d g s).genericCover k n)) (k n : ℕ) :
    Function.Bijective (finiteMap d g s k n) := by
  let e := (primitiveFibreEquiv (fibreIso d g) n).app (coefficients p k) ≪≫
    @asIso _ _ _ _ (algToAnEtale (model d g s).genericCover k n) (hcmp k n)
  exact ConcreteCategory.bijective_of_isIso e.hom

/-- Finite analytic sections correspond to the algebraic classes via the
actual fibre map and the change of coefficients and site. -/
private def primitiveStage (s : Smooth g) (h : IsProper g)
    (hcmp : ∀ k n : ℕ, IsIso (algToAnEtale (model d g s).genericCover k n))
    (k n : ℕ) : L(n,k) ≃+ stage d (model d g s) n k :=
  (AddEquiv.ofBijective (finiteMap d g s k n).hom (finiteMap_bijective d g s hcmp k n)).trans
    ((finiteComparison d).atLevel g s h k n).symm

private theorem primitiveStage_reduce (s : Smooth g) (h : IsProper g)
    (hcmp : ∀ k n : ℕ, IsIso (algToAnEtale (model d g s).genericCover k n))
    (k n : ℕ) (x : L(n,k+1)) :
    stageReduce d (model d g s) n k (primitiveStage d g s h hcmp (k+1) n x) =
      primitiveStage d g s h hcmp k n ((F(n)).map (reduce p k) x) := by
  apply ((finiteComparison d).atLevel g s h k n).injective
  rw [← (finiteComparison d).reduction]
  simp only [primitiveStage, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    AddEquiv.ofBijective_apply]
  exact (ConcreteCategory.congr_hom (finiteMap_reduce d g s k n) x).symm

/-- Finiteness on both sides of the tower, including degree zero and precision zero. -/
theorem stage_finite_of_comparisons (s : Smooth g) (h : IsProper g)
    (hcmp : ∀ k n : ℕ, IsIso (algToAnEtale (model d g s).genericCover k n))
    (a : EtaleComparison.ArtinFiniteComparison p) (k n : ℕ) :
    Finite (stage d (model d g s) n k) :=
  @Finite.of_equiv _ _ (finiteEtale p a s h k n) (primitiveStage d g s h hcmp k n).toEquiv

/-- Paper: Complete I.3.5.3.2, p. 103. The étale and analytic towers recover
isomorphic integral groups when the finite comparisons hold. -/
private def primitiveIntegralAdd (s : Smooth g) (h : IsProper g)
    (hcmp : ∀ k n : ℕ, IsIso (algToAnEtale (model d g s).genericCover k n))
    (a : EtaleComparison.ArtinFiniteComparison p) (n : ℕ) :
    etaleCohomology p g n ≃+ analyticH d (model d g s) n :=
  compatibleFamiliesEquiv
    (fun k => ⇑((F(n)).map (reduce p k))) (fun k => ⇑(stageReduce d (model d g s) n k))
    (actualPi p g n) (fun k => (projection d (model d g s) n k).hom.toAddMonoidHom)
    (actualPi_reduce p g n) (fun k x => ConcreteCategory.congr_hom (projection_reduce d (model d g s) n k) x)
    (actualPi_lift p g n) (projection_lift d (model d g s) n (stage_finite_of_comparisons d g s h hcmp a))
    (fun k => primitiveStage d g s h hcmp k n)
    (fun k => primitiveStage_reduce d g s h hcmp k n)

/-- Paper: Complete I.3.5.3.2, p. 103. The integral finite comparisons
give finite generation for the analytic limit as a p-adic module. -/
theorem analytic_finite_nonneg (s : Smooth g) (h : IsProper g)
    (hcmp : ∀ k n : ℕ, IsIso (algToAnEtale (model d g s).genericCover k n))
    (a : EtaleComparison.ArtinFiniteComparison p) (n : ℕ) :
    Module.Finite ℤ_[p.val] (analyticH d (model d g s) n) := by
  obtain ⟨e⟩ := EtaleComparison.Embeddings.nonempty p
  have := Masullo.ADI.Scholze.bettiCoh_finite_int g s h n
  have := Module.Finite.equiv (EtaleComparison.etaleBetti e a s h n).symm
  let b := (primitiveIntegralAdd d g s h hcmp a n).symm
  exact Module.Finite.equiv (b.toLinearEquiv (etale_linear g n b)).symm

/-- In negative degrees the analytic group vanishes. -/
theorem analytic_finite (s : Smooth g) (h : IsProper g)
    (hcmp : ∀ k n : ℕ, IsIso (algToAnEtale (model d g s).genericCover k n))
    (a : EtaleComparison.ArtinFiniteComparison p) (i : ℤ) :
    Module.Finite ℤ_[p.val] (analyticH d (model d g s) i) := by
  by_cases hi : i < 0
  · have := ModuleCat.subsingleton_of_isZero (analyticH_negative d (model d g s) i hi)
    infer_instance
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
    exact analytic_finite_nonneg d g s h hcmp a n

private theorem finite_up (q : Nat.Primes) [Fact q.val.Prime]
    (M : ModuleCat.{1} (ULift.{1} ℤ_[q.val])) (h : Module.Finite ℤ_[q.val] ((lower q).obj M)) :
    Module.Finite (ULift.{1} ℤ_[q.val]) M := by
  let f := (ULift.ringEquiv (R := ℤ_[q.val])).symm.toRingHom
  let := f.toAlgebra
  let : Module ℤ_[q.val] M := (Module.compHom M f)
  have ht : IsScalarTower ℤ_[q.val] (ULift.{1} ℤ_[q.val]) M :=
    ⟨fun r x y => mul_smul (f r) x y⟩
  exact @Module.Finite.of_restrictScalars_finite ℤ_[q.val] _ M _ _ _ _ _ _ ht h

/-- Paper: Complete I.3.5.3.2, p. 103. Finiteness of the cohomology of the
actual derived inverse limit of the constant analytic sheaves. -/
theorem primitive_source_finite (s : Smooth g) (h : IsProper g)
    (hcmp : ∀ k n : ℕ, IsIso (algToAnEtale (model d g s).genericCover k n))
    (a : EtaleComparison.ArtinFiniteComparison p) (i : ℤ) :
    Module.Finite Rₚ ((DerivedCategory.homologyFunctor (ModuleCat.{1} Rₚ) i).obj
      (etaleLimit (cyclo d) (model d g s))) :=
  finite_up p _ (analytic_finite d g s h hcmp a i)

/-- Paper: Complete I.3.5.3.2, p. 103, BMS Theorem 5.7, p. 47.
The two finite comparison maps and the characteristic-p cone condition
imply the integral Witt annihilator on the given proper smooth model. -/
theorem wittAnnihilation_on_model (s : Smooth g) (h : IsProper g)
    (hcmp : ∀ k n : ℕ, IsIso (algToAnEtale (model d g s).genericCover k n))
    (a : EtaleComparison.ArtinFiniteComparison p)
    (ha : PrimitiveConeModP (cyclo d) (model d g s)) : WittAnnihilation (cyclo d) (model d g s) :=
  wittAnnihilation_of_finite_primitive _ _ (primitive_source_finite d g s h hcmp a) ha

/-- Paper: Complete I.3.5.3.2, p. 103. For the Artin input it is enough
to work on the complex fibres with prime coefficients. -/
theorem wittAnnihilation_on_model_of_prime (s : Smooth g) (h : IsProper g)
    (hcmp : ∀ k n : ℕ, IsIso (algToAnEtale (model d g s).genericCover k n))
    (a : EtaleComparison.PrimePowerArtin.OnFibres p)
    (ha : PrimitiveConeModP (cyclo d) (model d g s)) : WittAnnihilation (cyclo d) (model d g s) :=
  wittAnnihilation_on_model d g s h hcmp (EtaleComparison.PrimePowerArtin.ofPrime p a) ha

end Masullo.Complete.BettiLattices.ProperBetaBMS57
