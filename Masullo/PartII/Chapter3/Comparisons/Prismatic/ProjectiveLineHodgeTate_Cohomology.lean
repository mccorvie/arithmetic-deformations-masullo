module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Forms
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Line

/-!
# Hodge cohomology of the formal projective line

Complete, §II.3.8.1, p. 206, and Theorem II.3.8.3.1, pp. 209–210.

Let `P` be a bounded prism with residue ring `C` and let `k → C` be a ring map. Let `Y` be the
`p`-completion of the base change to `C` of the projective line over `k`. We compute the cohomology
of the sheaves `Ω̂^j` of continuous forms on the formal étale site of `Y`:

* `H⁰(Y, Ω̂⁰)` is the ring `C` of constants and `Hⁿ(Y, Ω̂⁰) = 0` for `n > 0`;
* `H¹(Y, Ω̂¹)` is free over `C` on the class of `dT / T`, and `Hⁿ(Y, Ω̂¹) = 0` for `n ≠ 1`;
* `Hⁿ(Y, Ω̂^j) = 0` for all `n` if `j ≥ 2`.

Here `T = X₁ / X₀`, the first chart is `X₀ ≠ 0`, and the class of a form `ω` on the overlap is the
class of the Čech cochain `c₀₁ = ω`, where the coboundary is `x₁ - x₀`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison.HodgeTateCup
open Masullo.Foundations.PrismaticSite.ContinuousForms
open scoped TensorProduct LaurentPolynomial

universe u

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p)

local notation "C" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "I" => Ideal.span {(p : C)}

variable (k : Type u) [CommRing k] [Algebra k (P.obj.carrier ⧸ P.obj.prism.ideal)]

local notation "Y" => completionOver P (projectiveLineMap k)

section Coefficients

/-- The residue ring is the completed base change of `k`, by `c ↦ c ⊗ 1`. -/
private def coefficients : C ≃ₗ[C] AdicCompletion I (C ⊗[k] k) :=
  have : IsAdicComplete I C := residue_complete P.obj.prism P.property
  (AdicCompletion.ofLinearEquiv I C).trans
    ((AdicCompletion.congr I (TensorProduct.AlgebraTensorModule.rid k C C).symm).restrictScalars C)

private theorem coefficients_apply (c : C) :
    coefficients P k c = AdicCompletion.of I _ (c ⊗ₜ[k] (1 : k)) := by rfl

/-- The comparison at one precision on constants. -/
private theorem levelComparison_constant {S R : Type u} [CommRing S] [Algebra k S] [CommRing R]
    [Algebra k R] (K : Ideal S) (s : S) :
    levelComparison (k := k) K R 0 (s ⊗ₜ[k] zeroForm k R 1) =
      zeroForm S ((S ⧸ K) ⊗[k] R) (algebraMap S _ s) := by
  rw [levelComparison_tmul, zeroForm_eq 1 Fin.elim0, one_smul, changeForms_ιMulti,
    zeroForm_eq _ (fun i => levelInclusion (k := k) K R (Fin.elim0 i)), algebraMap_smul]

/-- The constant functions on an induced chart. -/
private theorem induced_constant {U X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (a : U ⟶ X)
    [Etale a] (x : AffinePoint (a ≫ f)) [IsIso x.map] (c : C) :
    omegaHatInduced P 0 f a x (AdicCompletion.of I _ (c ⊗ₜ[k] zeroForm k x.ring 1)) =
      omegaHatZero (inducedChart P f a)
        (algebraMap C (continuousFunctions (inducedChart P f a).obj) c) := by
  let A := inducedPresentation P x
  let c' := algebraMap C (continuousFunctions (inducedChart P f a).obj) c
  apply (omegaHatEval 0 (inducedChart P f a) A).injective
  refine Subtype.ext (funext fun n => ?_)
  have h₁ := omegaHatInduced_of P 0 f a x (c ⊗ₜ[k] zeroForm k x.ring 1) n
  have h₂ := omegaHatZero_eval (inducedChart P f a) A c' n
  have h₃ : pointEval (A.point n) (c'.val n) = algebraMap C (A.point n).ring c :=
    (pointEval (A.point n)).commutes c
  exact h₁.trans ((levelComparison_constant k (I ^ (n + 1)) c).trans
    ((congrArg (zeroForm C (A.point n).ring) h₃).symm.trans h₂.symm))

end Coefficients

section Functions

private def functionsSections : SplitKernel
    ((omegaHat Y 0).obj.map (overlapZero P k).op).hom
    ((omegaHat Y 0).obj.map (overlapOne P k).op).hom
    ((chartForms P k 0 1 (by decide) 0).toLinearMap ∘ₗ hatMap I (constantForm k (Polynomial k)) ∘ₗ
      (coefficients P k).toLinearMap)
    ((chartForms P k 1 0 (by decide) 0).toLinearMap ∘ₗ hatMap I (constantForm k (Polynomial k)) ∘ₗ
      (coefficients P k).toLinearMap) :=
  ((zeroFormsSplit k).hat I).congr (chartForms P k 0 1 _ 0) (chartForms P k 1 0 _ 0)
    (overlapForms P k 0) (coefficients P k).symm (overlapForms_zero P k 0) (overlapForms_one P k 0)
    (fun x => congrArg (fun y => chartForms P k 0 1 _ 0 (hatMap I (constantForm k _) y))
      ((coefficients P k).apply_symm_apply x))
    (fun x => congrArg (fun y => chartForms P k 1 0 _ 0 (hatMap I (constantForm k _) y))
      ((coefficients P k).apply_symm_apply x))

/-- The constant functions on the formal projective line. -/
@[expose] def lineConstants : C →ₗ[C] (omegaHat Y 0).obj.obj (op (FormalEt.whole Y)) :=
  (omegaHatZero (FormalEt.whole Y)).toLinearMap ∘ₗ
    Algebra.linearMap C (continuousFunctions (FormalEt.whole Y).obj)

private theorem constants_chart (i l : Fin 2) (h : l ≠ i) (c : C) :
    (omegaHat Y 0).obj.map (formalChartWhole P k i l h).op (lineConstants P k c) =
      chartForms P k i l h 0 (hatMap I (constantForm k (Polynomial k)) (coefficients P k c)) := by
  have := lineChart_etale k i l h
  have := chartPoint_isIso k i l h
  refine (omegaHatZero_map (formalChartWhole P k i l h) _).trans ?_
  refine Eq.trans (congrArg (omegaHatZero (formalChart P k i l h)) ((continuousFunctionsPull
    (formalChartWhole P k i l h).left).commutes c)) ?_
  refine (induced_constant P k (projectiveLineMap k) (lineChart k i l h) (chartPoint k i l h)
    c).symm.trans (congrArg (chartForms P k i l h 0) ?_)
  rw [coefficients_apply, hatMap_of, LinearMap.baseChange_tmul]
  exact congrArg (fun y => AdicCompletion.of I _ (c ⊗ₜ[k] zeroForm k (Polynomial k) y))
    (map_one (algebraMap k (Polynomial k))).symm

/-- Paper: Complete §II.3.8.1, p. 206. The functions on the formal projective line over the residue
ring `C` are the constants: `H⁰(Y, 𝒪) = C`. -/
theorem lineConstants_bijective : Function.Bijective (lineConstants P k) := by
  obtain ⟨e, he⟩ := (lineCharts P k).exists_sections (omegaHat Y 0) (functionsSections P k)
  have h : lineConstants P k = e.toLinearMap := LinearMap.ext fun c => by
    have g := (lineCharts P k).glue (omegaHat Y 0) _ _
      (LinearMap.congr_fun (functionsSections P k).comm c)
    exact g.unique ⟨constants_chart P k 0 1 _ c, constants_chart P k 1 0 _ c⟩ (he c)
  rw [h]
  exact e.bijective

/-- Paper: Complete §II.3.8.1, p. 206. The structure sheaf of the formal projective line has no
higher cohomology. -/
theorem functions_higher_zero (n : ℕ) :
    IsZero (cohomologyAt (FormalEt.whole Y) (omegaHat Y 0) (n + 1)) := by
  have h₀ := omegaHat_acyclic Y 0 (formalChart_affine P k 0 1 (by decide))
  have h₁ := omegaHat_acyclic Y 0 (formalChart_affine P k 1 0 (by decide))
  have h₂ := omegaHat_acyclic Y 0 (formalOverlap_affine P k)
  cases n with
  | zero => exact (lineCharts P k).first_zero (omegaHat Y 0) (functionsSections P k) (h₀ 0) (h₁ 0)
  | succ n => exact twoChart_higher_zero (omegaHat Y 0) (lineCharts P k) h₀ h₁ h₂ n

end Functions

section Differentials

/-- The continuous form `c dT / T` on the overlap of the two charts. -/
@[expose] def logSection : C →ₗ[C] (omegaHat Y 1).obj.obj (op (formalOverlap P k)) :=
  LinearMap.toSpanSingleton C _
    (overlapForms P k 1 (AdicCompletion.of I _ ((1 : C) ⊗ₜ[k] logForm k)))

private theorem logSection_apply (c : C) : logSection P k c = overlapForms P k 1
    (hatMap I (LinearMap.toSpanSingleton k _ (logForm k)) (coefficients P k c)) := by
  rw [coefficients_apply, hatMap_of, LinearMap.baseChange_tmul, LinearMap.toSpanSingleton_apply,
    one_smul, logSection, LinearMap.toSpanSingleton_apply, ← map_smul, ← map_smul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private def differentialsSections : SplitCokernel
    ((omegaHat Y 1).obj.map (overlapZero P k).op).hom
    ((omegaHat Y 1).obj.map (overlapOne P k).op).hom (logSection P k) :=
  ((oneFormsSplit k).hat I).congr (chartForms P k 0 1 _ 1) (chartForms P k 1 0 _ 1)
    (overlapForms P k 1) (coefficients P k).symm (overlapForms_zero P k 1) (overlapForms_one P k 1)
    (fun x => (logSection_apply P k _).trans
      (congrArg (fun y => overlapForms P k 1
          (hatMap I (LinearMap.toSpanSingleton k _ (logForm k)) y))
        ((coefficients P k).apply_symm_apply x)))

/-- Paper: Complete §II.3.8.1, p. 206. The formal projective line has no global one-forms. -/
theorem differentials_sections_zero :
    IsZero ((omegaHat Y 1).obj.obj (op (FormalEt.whole Y))) :=
  (lineCharts P k).sections_zero (omegaHat Y 1) (differentialsSections P k)

/-- Paper: Complete §II.3.8.1, p. 206. The class of `dT / T` in `H¹(Y, Ω̂¹)`. Here `T = X₁ / X₀`,
and the class is that of the Čech cochain `c₀₁ = dT / T` for the charts `X₀ ≠ 0` and `X₁ ≠ 0`
in this order. -/
def lineClass : cohomologyAt (FormalEt.whole Y) (omegaHat Y 1) 1 :=
  twoChartClass (omegaHat Y 1) (lineCharts P k)
    (overlapForms P k 1 (AdicCompletion.of I _ ((1 : C) ⊗ₜ[k] logForm k)))

theorem lineClass_eq : lineClass P k = twoChartClass (omegaHat Y 1) (lineCharts P k)
    (overlapForms P k 1 (AdicCompletion.of I _ ((1 : C) ⊗ₜ[k] logForm k))) := by rfl

/-- Paper: Complete §II.3.8.1, p. 206. The first cohomology of the one-forms on the formal
projective line is free of rank one on the class of `dT / T`. -/
theorem lineClass_bijective :
    Function.Bijective (LinearMap.toSpanSingleton C _ (lineClass P k)) := by
  have h₀ := omegaHat_acyclic Y 1 (formalChart_affine P k 0 1 (by decide))
  have h₁ := omegaHat_acyclic Y 1 (formalChart_affine P k 1 0 (by decide))
  have h := (lineCharts P k).class_bijective (omegaHat Y 1) (differentialsSections P k)
    (h₀ 0) (h₁ 0)
  have e : LinearMap.toSpanSingleton C _ (lineClass P k) =
      twoChartClass (omegaHat Y 1) (lineCharts P k) ∘ₗ logSection P k :=
    LinearMap.ext fun c => ((twoChartClass (omegaHat Y 1) (lineCharts P k)).map_smul c _).symm
  rw [e]
  exact h

/-- Paper: Complete §II.3.8.1, p. 206. The cohomology of one-forms vanishes above degree one. -/
theorem differentials_higher_zero (n : ℕ) :
    IsZero (cohomologyAt (FormalEt.whole Y) (omegaHat Y 1) (n + 2)) :=
  twoChart_higher_zero (omegaHat Y 1) (lineCharts P k)
    (omegaHat_acyclic Y 1 (formalChart_affine P k 0 1 (by decide)))
    (omegaHat_acyclic Y 1 (formalChart_affine P k 1 0 (by decide)))
    (omegaHat_acyclic Y 1 (formalOverlap_affine P k)) n

end Differentials

section Higher

private theorem hat_subsingleton {M : Type u} [AddCommGroup M] [Module k M] (h : Subsingleton M) :
    Subsingleton (AdicCompletion I (C ⊗[k] M)) := by
  have h' : Subsingleton (C ⊗[k] M) := inferInstance
  refine ⟨fun x y => AdicCompletion.ext fun n => ?_⟩
  exact Subsingleton.elim (α := (C ⊗[k] M) ⧸ (I ^ n • (⊤ : Submodule C (C ⊗[k] M)))) _ _

private def higherSections (j : ℕ) : SplitKernel
    ((omegaHat Y (j + 2)).obj.map (overlapZero P k).op).hom
    ((omegaHat Y (j + 2)).obj.map (overlapOne P k).op).hom (0 : PUnit.{1} →ₗ[C] _) 0 :=
  have h := hat_subsingleton P k (polynomial_higher_forms k j)
  have h₀ := (chartForms P k 0 1 (by decide) (j + 2)).symm.injective.subsingleton
  have h₁ := (chartForms P k 1 0 (by decide) (j + 2)).symm.injective.subsingleton
  have h₂ := hat_subsingleton P k (laurent_higher_forms k j)
  have h₃ := (overlapForms P k (j + 2)).symm.injective.subsingleton
  { value := 0
    left := 0
    right := 0
    comm := LinearMap.ext fun _ => h₃.elim _ _
    value_incl := LinearMap.ext fun _ => rfl
    difference := LinearMap.ext fun _ => h₃.elim _ _
    left_zero := LinearMap.ext fun _ => h₀.elim _ _
    left_one := LinearMap.ext fun _ => h₀.elim _ _
    right_zero := LinearMap.ext fun _ => h₁.elim _ _
    right_one := LinearMap.ext fun _ => h₁.elim _ _ }

/-- Paper: Complete §II.3.8.1, p. 206. The continuous forms of degree at least two have no
cohomology on the formal projective line. -/
theorem higher_forms_zero (j n : ℕ) :
    IsZero (cohomologyAt (FormalEt.whole Y) (omegaHat Y (j + 2)) n) := by
  have h₀ := omegaHat_acyclic Y (j + 2) (formalChart_affine P k 0 1 (by decide))
  have h₁ := omegaHat_acyclic Y (j + 2) (formalChart_affine P k 1 0 (by decide))
  have h₂ := omegaHat_acyclic Y (j + 2) (formalOverlap_affine P k)
  match n with
  | 0 =>
    obtain ⟨e, _⟩ := (lineCharts P k).exists_sections _ (higherSections P k j)
    exact (ModuleCat.isZero_iff_subsingleton.mpr e.symm.injective.subsingleton).of_iso
      (cohomologyAtZero _ _).symm
  | 1 => exact (lineCharts P k).first_zero _ (higherSections P k j) (h₀ 0) (h₁ 0)
  | n + 2 => exact twoChart_higher_zero _ (lineCharts P k) h₀ h₁ h₂ n

end Higher

end Masullo.ADIV.PrimeComparison.LineCohomology
