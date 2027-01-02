module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Adams
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCup_Pairing
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# The wedge product of continuous forms

Complete, Theorem II.3.8.3.1, pp. 209–210, left side of (2:eq:p-ht-forms). The wedge product of
continuous relative forms on a formal scheme is formed at every precision, on every affine scheme
over the reductions. It is a bilinear map of sheaves on the formal étale site.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ContinuousForms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.ADIV.PrimeComparison.HodgeTateCup
open Masullo.ADIV.PrimeComparison.HodgeTateChart (pairs pairing ofBilinear)
open scoped TensorProduct

universe u

section Algebra

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

local notation "F" X:arg n:arg => ⋀[X]^n (KaehlerDifferential k X)

/-- The wedge product of relative forms, bilinear over the base. -/
@[expose] def formsWedge (i j : ℕ) : F R i →ₗ[k] F R j →ₗ[k] F R (i + j) :=
  (exteriorPower.wedge R (KaehlerDifferential k R) i j).restrictScalars₁₂ k k

variable {k R}

theorem formsWedge_apply {i j : ℕ} (x : F R i) (y : F R j) :
    formsWedge k R i j x y = exteriorPower.wedge R (KaehlerDifferential k R) i j x y := by rfl

theorem formsWedge_symbol {i j : ℕ} (s t : R) (v : Fin i → R) (w : Fin j → R) :
    formsWedge k R i j (s • exteriorPower.ιMulti R i (fun a => KaehlerDifferential.D k R (v a)))
        (t • exteriorPower.ιMulti R j (fun a => KaehlerDifferential.D k R (w a))) =
      (s * t) • exteriorPower.ιMulti R (i + j)
        (fun a => KaehlerDifferential.D k R (Fin.append v w a)) := by
  have h : Fin.append (fun a => KaehlerDifferential.D k R (v a))
      (fun a => KaehlerDifferential.D k R (w a)) =
        fun a => KaehlerDifferential.D k R (Fin.append v w a) := by
    funext a
    cases a using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
  rw [formsWedge_apply, map_smul, map_smul, LinearMap.smul_apply, exteriorPower.wedge_ιMulti, h,
    smul_smul, mul_comm]

/-- Maps of forms given on symbols by a ring map respect the wedge product. -/
theorem formsWedge_map {k' T : Type u} [CommRing k'] [CommRing T] [Algebra k' T] (ρ : R →+* T)
    (a : ∀ n, F R n →+ ⋀[T]^n (KaehlerDifferential k' T))
    (ha : ∀ n (t : R) (v : Fin n → R),
      a n (t • exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D k R (v i))) =
        ρ t • exteriorPower.ιMulti T n (fun i => KaehlerDifferential.D k' T (ρ (v i))))
    {i j : ℕ} (x : F R i) (y : F R j) :
    a (i + j) (formsWedge k R i j x y) = formsWedge k' T i j (a i x) (a j y) := by
  have h (t : R) (v : Fin i → R) :
      (a (i + j)).comp (formsWedge k R i j (t • exteriorPower.ιMulti R i
        (fun b => KaehlerDifferential.D k R (v b)))).toAddMonoidHom =
      (formsWedge k' T i j (a i (t • exteriorPower.ιMulti R i
        (fun b => KaehlerDifferential.D k R (v b))))).toAddMonoidHom.comp (a j) := by
    refine forms_ext j fun s w => ?_
    refine (congrArg (a (i + j)) (formsWedge_symbol t s v w)).trans ?_
    refine (ha _ _ _).trans (Eq.trans ?_ (congrArg₂ (fun b c => formsWedge k' T i j b c)
      (ha i t v) (ha j s w)).symm)
    refine Eq.trans ?_ (formsWedge_symbol (ρ t) (ρ s) _ _).symm
    have e : (fun b => ρ (Fin.append v w b)) =
        Fin.append (fun b => ρ (v b)) (fun b => ρ (w b)) := by
      funext b
      cases b using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    rw [map_mul, ← e]
  have h' : (a (i + j)).comp ((formsWedge k R i j).flip y).toAddMonoidHom =
      ((formsWedge k' T i j).flip (a j y)).toAddMonoidHom.comp (a i) :=
    forms_ext i fun t v => DFunLike.congr_fun (h t v) y
  exact DFunLike.congr_fun h' x

/-- Pullback of forms respects the wedge product. -/
theorem pullForms_wedge {T : Type u} [CommRing T] [Algebra k T] (φ : R →ₐ[k] T) {i j : ℕ}
    (x : F R i) (y : F R j) :
    pullForms φ (i + j) (formsWedge k R i j x y) =
      formsWedge k T i j (pullForms φ i x) (pullForms φ j y) :=
  formsWedge_map φ.toRingHom (fun n => (pullForms φ n).toAddMonoidHom) (fun n t v =>
    (pullForms_smul φ n t _).trans (congrArg (φ t • ·) (pullForms_apply φ n v))) x y

/-- Extension of the base and pullback of forms respect the wedge product. -/
theorem changeForms_wedge (S : Type u) [CommRing S] [Algebra k S] {T : Type u} [CommRing T]
    [Algebra k T] [Algebra S T] [IsScalarTower k S T] (φ : R →ₐ[k] T) {i j : ℕ} (x : F R i)
    (y : F R j) : changeForms S (i + j) φ (formsWedge k R i j x y) =
      formsWedge S T i j (changeForms S i φ x) (changeForms S j φ y) :=
  formsWedge_map φ.toRingHom (fun n => (changeForms S n φ).toAddMonoidHom) (fun n t v =>
    (changeForms_smul (S := S) n φ t _).trans
      (congrArg (φ t • ·) (changeForms_ιMulti (S := S) n φ v))) x y

end Algebra

section Schemes

variable {k : Type u} [CommRing k] {W W' : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of k))

/-- The wedge product of relative forms on a scheme over an affine base. -/
@[expose] def schemeWedge (i j : ℕ) :
    schemeForms g i →ₗ[k] schemeForms g j →ₗ[k] schemeForms g (i + j) :=
  LinearMap.mk₂ k (fun s t => ⟨fun x => formsWedge k x.ring i j (s.val x) (t.val x),
      fun _ y φ e => (pullForms_wedge φ _ _).trans
        (congrArg₂ (fun a b => formsWedge k y.ring i j a b) (schemeForms_map s φ e)
          (schemeForms_map t φ e))⟩)
    (fun s s' t => Subtype.ext (funext fun x =>
      LinearMap.map_add₂ (formsWedge k x.ring i j) (s.val x) (s'.val x) (t.val x)))
    (fun c s t => Subtype.ext (funext fun x =>
      LinearMap.map_smul₂ (formsWedge k x.ring i j) c (s.val x) (t.val x)))
    (fun s t t' => Subtype.ext (funext fun x =>
      map_add (formsWedge k x.ring i j (s.val x)) (t.val x) (t'.val x)))
    (fun c s t => Subtype.ext (funext fun x =>
      map_smul (formsWedge k x.ring i j (s.val x)) c (t.val x)))

theorem schemeWedge_val {i j : ℕ} (s : schemeForms g i) (t : schemeForms g j) (x : AffinePoint g) :
    (schemeWedge g i j s t).val x = formsWedge k x.ring i j (s.val x) (t.val x) := by rfl

end Schemes

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}

local notation "C" => P.obj.carrier ⧸ P.obj.prism.ideal

/-- The wedge product of continuous forms on a formal scheme, formed at every precision. -/
@[expose] def continuousWedge (X : PadicFormalTarget P) (i j : ℕ) :
    continuousForms X i →ₗ[C] continuousForms X j →ₗ[C] continuousForms X (i + j) :=
  LinearMap.mk₂ C (fun s t => ⟨fun n => schemeWedge (levelBase X n) i j (s.val n) (t.val n),
      fun n => congrArg₂ (fun a b => schemeWedge (levelBase X n) i j a b)
        (continuousForms_step s n) (continuousForms_step t n)⟩)
    (fun s s' t => Subtype.ext (funext fun n =>
      LinearMap.map_add₂ (schemeWedge (levelBase X n) i j) (s.val n) (s'.val n) (t.val n)))
    (fun c s t => Subtype.ext (funext fun n =>
      LinearMap.map_smul₂ (schemeWedge (levelBase X n) i j) c (s.val n) (t.val n)))
    (fun s t t' => Subtype.ext (funext fun n =>
      map_add (schemeWedge (levelBase X n) i j (s.val n)) (t.val n) (t'.val n)))
    (fun c s t => Subtype.ext (funext fun n =>
      map_smul (schemeWedge (levelBase X n) i j (s.val n)) c (t.val n)))

theorem continuousWedge_val (X : PadicFormalTarget P) {i j : ℕ} (s : continuousForms X i)
    (t : continuousForms X j) (n : ℕ) (x : AffinePoint (levelBase X n)) :
    ((continuousWedge X i j s t).val n).val x =
      formsWedge C x.ring i j ((s.val n).val x) ((t.val n).val x) := by rfl

/-- On an affine chart the wedge product is formed on the algebras of the reductions. -/
theorem omegaHatEval_wedge {Y : PadicFormalTarget P} {i j : ℕ} (V : FormalEt Y)
    (a : AffinePresentation V.obj) (s : continuousForms V.obj i) (t : continuousForms V.obj j)
    (n : ℕ) : (omegaHatEval (i + j) V a (continuousWedge V.obj i j s t)).val n =
      formsWedge C (a.point n).ring i j ((omegaHatEval i V a s).val n)
        ((omegaHatEval j V a t).val n) :=
  (omegaHatEval_val (i + j) V a _ n).trans
    (congrArg₂ (fun b c => formsWedge C (a.point n).ring i j b c)
      (omegaHatEval_val i V a s n).symm (omegaHatEval_val j V a t n).symm)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The wedge product of continuous forms, as a
bilinear map of sheaves on the formal étale site. -/
@[expose] def omegaWedge (Y : PadicFormalTarget P) (i j : ℕ) :
    pairs (omegaHat Y i).obj (omegaHat Y j).obj ⟶ (omegaHat Y (i + j)).obj :=
  ofBilinear (fun V => continuousWedge V.obj i j) (fun _ _ _ _ _ => rfl)

theorem omegaWedge_apply (Y : PadicFormalTarget P) {i j : ℕ} (V : FormalEt Y)
    (s : continuousForms V.obj i) (t : continuousForms V.obj j) :
    pairing (omegaWedge Y i j) V s t = continuousWedge V.obj i j s t := by rfl

end Masullo.Foundations.PrismaticSite.ContinuousForms
