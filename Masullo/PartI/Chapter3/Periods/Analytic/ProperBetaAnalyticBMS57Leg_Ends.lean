module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Formal
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.IntegralEtaleBettiUnconditional

/-!
# Localized q-cohomology and Betti scalar extension
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

local notation "Tₚ" => Localization.Away d.μ
local notation "Oₚ" => (Masullo.ADII.Scholze.valuationRing ℂ_[p.val])
local notation "Rₚ" => (ULift ℤ_[p.val] : Type 1)
local notation "H₁(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
local instance padicEnds : Algebra ℤ_[p.val] Tₚ := (ProperBeta.padicScalars d).toAlgebra
local instance laurentT : Algebra L(N) Tₚ := d.toTp.toAlgebra
local notation "TpE(" g "," n ")" => Tₚ ⊗[ℤ_[p.val]] etaleCohomology p g n
local notation "TpV(" g "," n ")" => Tₚ ⊗[L(N)] VY g n
local notation "TpQ(" g "," s "," n ")" => Tₚ ⊗[L(N)] QY g s n

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
    {X Y : Over Base(N)} (u : Smooth X.hom) (v : Smooth Y.hom)


open IntegralEtale EtaleComparison

/-- The left-hand endpoint after completing and inverting μ. -/
@[expose] def localizedQH (i : ℤ) : ModuleCat.{0} Tₚ :=
  Hmod i (d.invertMu.obj (completedDW d (siteD g s)))

/-- Pull back on the completed complex, then invert μ. -/
@[expose] def localizedQMap (f : X ⟶ Y) (i : ℤ) :
    localizedQH d Y.hom v i ⟶ localizedQH d X.hom u i :=
  (DerivedCategory.homologyFunctor (ModuleCat.{0} Tₚ) i).map
    (d.invertMu.map (completedDWPullback d u v f))

/-- Paper: Complete I.3.5.3.2, p. 103. The only comparison required on
the q-side is on cohomology after localizing. -/
structure LocalizedQ where
  compare : ∀ {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) (h : IsProper g) (n : ℕ),
    localizedQH d g s n ≃ₗ[Tₚ] formalH d g s h n
  natural : ∀ {X Y : Over Base(N)} (u : Smooth X.hom) (v : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) (n : ℕ)
    (x : localizedQH d Y.hom v n),
    compare X.hom u hX n (localizedQMap d u v f n x) =
      formalPull d u v hX hY f n (compare Y.hom v hY n x)

/-- Scalar extension of crystalline cohomology, including the completion unit. -/
def qIso (h : IsProper g) (i : ℤ) :
    ModuleCat.of Tₚ TpQ(g,s,i) ≅ localizedQH d g s i :=
  completedLocalizedHOfIso d g s h i (Iso.refl _)

theorem qIso_natural (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) (i : ℤ) :
    ModuleCat.ofHom ((fQStar u v i f).baseChange Tₚ) ≫ (qIso d X.hom u hX i).hom =
      (qIso d Y.hom v hY i).hom ≫ localizedQMap d u v f i :=
  completedLocalizedHOfIso_naturality d u v hX hY i f (Iso.refl _) (Iso.refl _)
    (completedDWPullback d u v f) (by rw [Iso.refl_hom, Iso.refl_hom,
      Category.comp_id, Category.id_comp])

variable (q : LocalizedQ d)

/-- The left leg through the completed and localized q-complex. -/
def qToFormal (h : IsProper g) (n : ℕ) : TpQ(g,s,n) ≃ₗ[Tₚ] formalH d g s h n :=
  (qIso d g s h n).toLinearEquiv.trans (q.compare g s h n)

theorem qToFormal_natural (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y)
    (n : ℕ) (x : TpQ(Y.hom,v,n)) :
    qToFormal d X.hom u q hX n ((fQStar u v n f).baseChange Tₚ x) =
      formalPull d u v hX hY f n (qToFormal d Y.hom v q hY n x) :=
  (congrArg (q.compare X.hom u hX n)
    (ConcreteCategory.congr_hom (qIso_natural d u v hX hY f n) x)).trans
    (q.natural u v hX hY f n _)

section Betti

open TensorProduct.AlgebraTensorModule
open Masullo.ADI.Scholze

section Cancel

variable (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
    (H : Type) [AddCommGroup H] [mH : Module ℤ H]

private def cancelInt :
    (T ⊗[R] (R ⊗[ℤ] H)) ≃ₗ[T] (T ⊗[ℤ] H) := by
  obtain rfl : mH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  have : IsScalarTower ℤ R T := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact cancelBaseChange ℤ R T T H

private theorem cancelInt_tmul (a : T) (b : R) (x : H) :
    cancelInt R T H (a ⊗ₜ[R] (b ⊗ₜ[ℤ] x)) = (b • a) ⊗ₜ[ℤ] x := by
  obtain rfl : mH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  rfl

private theorem cancelInt_symm_tmul (a : T) (x : H) :
    (cancelInt R T H).symm (a ⊗ₜ[ℤ] x) = a ⊗ₜ[R] (1 ⊗ₜ[ℤ] x) := by
  obtain rfl : mH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  rfl

end Cancel

variable (e : Embeddings p)

/-- Paper: Complete I.3.5.3.2, p. 103. Artin comparison with the specified
embeddings, over the original (unlifted) coefficient ring. -/
def etaleToBetti (h : IsProper g) (n : ℕ) : TpE(g,n) ≃ₗ[Tₚ] TpV(g,n) :=
  (etaleBetti_unconditional e s h n).baseChange ℤ_[p.val] Tₚ _ _ ≪≫ₗ
    cancelInt ℤ_[p.val] Tₚ (bettiCoh g n) ≪≫ₗ
    (cancelInt L(N) Tₚ (bettiCoh g n)).symm

private theorem cancel_natural (n : ℕ) (f : X ⟶ Y) (a : Tₚ)
    (x : ℤ_[p.val] ⊗[ℤ] bettiCoh Y.hom n) :
    (cancelInt L(N) Tₚ (bettiCoh X.hom n)).symm
      (cancelInt ℤ_[p.val] Tₚ (bettiCoh X.hom n) (a ⊗ₜ[ℤ_[p.val]] (bettiPullback n f).lTensor ℤ_[p.val] x)) =
    (fBStar n f).baseChange Tₚ
      ((cancelInt L(N) Tₚ (bettiCoh Y.hom n)).symm
        (cancelInt ℤ_[p.val] Tₚ (bettiCoh Y.hom n) (a ⊗ₜ[ℤ_[p.val]] x))) := by
  induction x using TensorProduct.inductionOn with
  | tmul b y =>
    simp only [LinearMap.lTensor_tmul, cancelInt_tmul, cancelInt_symm_tmul]
    rfl
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, hx, hy]
    exact (map_add ((fBStar n f).baseChange Tₚ) _ _).symm

theorem etaleToBetti_natural (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y)
    (n : ℕ) (x : TpE(Y.hom,n)) :
    etaleToBetti d X.hom u e hX n ((IntegralEtale.etalePullback p n f).baseChange Tₚ x) =
      (fBStar n f).baseChange Tₚ (etaleToBetti d Y.hom v e hY n x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a x =>
    have he : etaleBetti_unconditional e u hX n (IntegralEtale.etalePullback p n f x) =
        (bettiPullback n f).lTensor ℤ_[p.val] (etaleBetti_unconditional e v hY n x) :=
      LinearMap.congr_fun (etaleBetti_naturality_unconditional e u v hX hY f n) x
    change (cancelInt L(N) Tₚ (bettiCoh X.hom n)).symm
      (cancelInt ℤ_[p.val] Tₚ (bettiCoh X.hom n)
        (a ⊗ₜ[ℤ_[p.val]] etaleBetti_unconditional e u hX n
          (IntegralEtale.etalePullback p n f x))) = _
    rw [he]
    exact cancel_natural d n f a (etaleBetti_unconditional e v hY n x)

/-- On a pure Betti class, the inverse localized Artin comparison is the scalar extension of
the inverse integral comparison. -/
theorem etaleToBetti_symm_tmul (h : IsProper g) (n : ℕ) (b : bettiCoh g n) :
    (etaleToBetti d g s e h n).symm ((1 : Tₚ) ⊗ₜ[L(N)] ((1 : L(N)) ⊗ₜ[ℤ] b)) =
      (1 : Tₚ) ⊗ₜ[ℤ_[p.val]] (etaleBetti_unconditional e s h n).symm (1 ⊗ₜ[ℤ] b) := by
  apply (etaleToBetti d g s e h n).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = (cancelInt L(N) Tₚ (bettiCoh g n)).symm (cancelInt ℤ_[p.val] Tₚ (bettiCoh g n)
    ((1 : Tₚ) ⊗ₜ[ℤ_[p.val]] (etaleBetti_unconditional e s h n)
      ((etaleBetti_unconditional e s h n).symm (1 ⊗ₜ[ℤ] b))))
  rw [LinearEquiv.apply_symm_apply, cancelInt_tmul, one_smul, cancelInt_symm_tmul]
  rfl

end Betti

/-- Scalar extension at the proper endpoint uses the completion unit. -/
theorem qIso_eq_completedLocalizedHOfIso (h : IsProper g) (i : ℤ) :
    qIso d g s h i = completedLocalizedHOfIso d g s h i (Iso.refl _) := by
  rfl

end Masullo.Complete.BettiLattices.ProperBetaBMS57
