module

public import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_Defs
public import Masullo.PartI.Chapter3.Periods.BettiPullbacksExact_Singular
public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact
import StacksFrontier.Homology.DerivedComplete.NakayamaModule

/-!
# Pullback maps before and after localization

Paper: Complete Theorem I.3.5.3.2, pp. 103–104.

Verbatim extraction of `qPullback`, `bettiPullback`, `fQStar`, `fBStar`,
`pullbacks_id`, and `pullbacks_comp` from `BettiPullbacksExact` to keep the
analytic comparison pipeline acyclic with the closing theorem proofs.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.CrystallineSite
open Masullo.ADI.Scholze
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {X Y Z : Over Base(N)}

/-! ### Pullback before localization -/

section Linearity

open PowerSeries
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

/-- An additive map commuting with the parameter commutes with every power series
when the recurrence defining the action has unique solutions in the target. -/
private theorem bpb347_linear {M P : Type} [AddCommGroup M] [AddCommGroup P]
    [Module D(N) M] [Module D(N) P] (f : M →+ P)
    (hc : Function.Injective (fun a : ℕ → P => fun n => a n - (PowerSeries.X : D(N)) • a (n + 1)))
    (hf : ∀ x, f ((PowerSeries.X : D(N)) • x) = (PowerSeries.X : D(N)) • f x)
    (r : D(N)) (x : M) : f (r • x) = r • f x := by
  have hC (b : B(N)) : f (C b • x) = C b • f x := by
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (N : ℤ) b
    have hu := (IsLocalization.Away.algebraMap_isUnit (S := B(N)) (N : ℤ)).pow n
    apply (hu.map (C : B(N) →+* D(N))).smul_left_cancel.mp
    have hh (z : M) : f (C (algebraMap ℤ B(N) N ^ n) • z) =
        C (algebraMap ℤ B(N) N ^ n) • f z := by
      rw [map_pow, map_natCast (algebraMap ℤ B(N)), map_natCast, ← Nat.cast_pow,
        Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]
    rw [← hh, ← mul_smul, ← mul_smul, ← map_mul, mul_comm, ha, eq_intCast (algebraMap ℤ B(N)),
      map_intCast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  let shift (t : D(N)) := PowerSeries.mk fun n => coeff (n + 1) t
  let a (n : ℕ) := shift^[n] r
  have e : (fun n => f (a n • x)) = fun n => a n • f x := by
    apply hc
    funext n
    have ha : a n - PowerSeries.X * a (n + 1) = C (constantCoeff (a n)) := by
      rw [show a (n + 1) = shift (a n) from Function.iterate_succ_apply' shift n r]
      exact sub_eq_iff_eq_add'.mpr (eq_X_mul_shift_add_const (a n))
    dsimp only
    rw [← hf, ← mul_smul, ← mul_smul, ← map_sub, ← sub_smul, ← sub_smul, ha, hC]
  exact congrFun e 0

private theorem bpb347_X (s : Smooth X.hom) (i : ℤ) (x : cohomologyD X.hom s i) :
    (PowerSeries.X : D(N)) • x = H • (show cohomologyHabiro X.hom s i from x) := by
  have hX : habiroToD N H = PowerSeries.X := by
    rw [h, map_sub, map_one, map_sub, map_one, habiroToD_q, add_sub_cancel_left]
  rw [← hX]
  exact habiroToD_smul _ s i H x

private theorem bpb347_recurrence (s : Smooth X.hom) (i : ℤ) :
    Function.Injective (fun a : ℕ → cohomologyD X.hom s i =>
      fun n => a n - (PowerSeries.X : D(N)) • a (n + 1)) := by
  let K := DerivedCategory.Plus.ι.obj (completedSiteCohomology (smoothScheme X.hom s))
  have : IsIso (oneSubSmulShift K H) :=
    (completedSiteCohomology_isCompletion (smoothScheme X.hom s)).1
  have hi := ((isIso_oneSubSmulShift_moduleCat_iff _ H).mp
    ((isIso_homology_map_oneSubSmulShift_iff Habiro K H i).mp inferInstance)).1
  intro a b e
  apply hi
  funext n
  have h' := congrFun e n
  dsimp only at h'
  rw [bpb347_X s i, bpb347_X s i] at h'
  exact h'

end Linearity

section Pullbacks

open PairedSite

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The integral pullback on
`Hⁱ(C)` is induced by the pullback on the completed structure sheaf. -/
def qPullback (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y) :
    cohomologyD Y.hom t i →ₗ[D(N)] cohomologyD X.hom s i :=
  let a : smoothScheme X.hom s ⟶ smoothScheme Y.hom t := ObjectProperty.homMk f.left
  let p : cohomologyHabiro Y.hom t i →ₗ[Habiro] cohomologyHabiro X.hom s i :=
    ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} Habiro) i).map (completedPullback a)).hom
  { toFun := p
    map_add' := p.map_add
    map_smul' := bpb347_linear (N := N) (M := cohomologyD Y.hom t i)
      (P := cohomologyD X.hom s i) p.toAddMonoidHom
      (bpb347_recurrence s i) (fun x => by
        rw [bpb347_X t i, bpb347_X s i]
        exact p.map_smul _ _) }

/-- On the underlying group this is exactly the cohomology map of the paired sites. -/
theorem qPullback_apply (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y)
    (x : cohomologyD Y.hom t i) :
    qPullback s t i f x =
      ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} Habiro) i).map (completedPullback
        (ObjectProperty.homMk f.left : smoothScheme X.hom s ⟶ smoothScheme Y.hom t))).hom x := by rfl

/-- The identity induces the identity before inverting `h`. -/
theorem qPullback_id (s : Smooth X.hom) (i : ℤ) : qPullback s s i (𝟙 X) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  change ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} Habiro) i).map
    (completedPullback (𝟙 (smoothScheme X.hom s)))).hom x = x
  rw [completedPullback_id, CategoryTheory.Functor.map_id]
  rfl

/-- Pullback on completed cohomology is contravariant. -/
theorem qPullback_comp (s : Smooth X.hom) (t : Smooth Y.hom) (v : Smooth Z.hom) (i : ℤ)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    qPullback s v i (f ≫ g) = qPullback s t i f ∘ₗ qPullback t v i g := by
  let a : smoothScheme X.hom s ⟶ smoothScheme Y.hom t := ObjectProperty.homMk f.left
  let b : smoothScheme Y.hom t ⟶ smoothScheme Z.hom v := ObjectProperty.homMk g.left
  apply LinearMap.ext
  intro x
  change ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} Habiro) i).map
    (completedPullback (a ≫ b))).hom x = _
  rw [completedPullback_comp, CategoryTheory.Functor.map_comp]
  rfl

end Pullbacks

/-! ### The single-arrow comparison -/

section Comparison

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The arrow `f_q^* : Q_Y → Q_X`
after inverting `h` in cohomology. -/
@[expose] def fQStar (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y) :
    QY Y.hom t i →ₗ[L(N)] QY X.hom s i :=
  (qPullback s t i f).baseChange L(N)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The arrow `f_B^* : V_Y → V_X`
after extending coefficients from `ℤ` to `L`. -/
@[expose] def fBStar (i : ℤ) (f : X ⟶ Y) : VY Y.hom i →ₗ[L(N)] VY X.hom i :=
  show (L(N) ⊗[ℤ] bettiCoh Y.hom i) →ₗ[L(N)] (L(N) ⊗[ℤ] bettiCoh X.hom i) from
  let p := (bettiPullback i f).lTensor L(N)
  { toFun := p
    map_add' := p.map_add
    map_smul' := fun k x => by
      change p (k • x) = k • p x
      induction x using TensorProduct.inductionOn with
      | tmul l y => rfl
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add] }

/-- The map on `Q` is the localization of the map on `Hⁱ(C)`. -/
theorem fQStar_toQY (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y)
    (x : cohomologyD Y.hom t i) :
    fQStar s t i f (toQY Y.hom t i x) = toQY X.hom s i (qPullback s t i f x) := by rfl

/-- The map on `V` sends `l ⊗ y` to `l ⊗ f^*(y)` for integral Betti classes `y`. -/
theorem fBStar_tmul (i : ℤ) (f : X ⟶ Y) (l : L(N)) (y : bettiCoh Y.hom i) :
    fBStar i f (l ⊗ₜ[ℤ] y) = l ⊗ₜ[ℤ] bettiPullback i f y := by rfl

end Comparison

/-- The two localized maps for an identity. -/
theorem pullbacks_id (s : Smooth X.hom) (i : ℤ) :
    fQStar s s i (𝟙 X) = LinearMap.id ∧ fBStar i (𝟙 X) = LinearMap.id := by
  constructor
  · rw [fQStar, qPullback_id]
    exact LinearMap.baseChange_id
  · apply LinearMap.ext
    intro x
    change (bettiPullback i (𝟙 X)).lTensor L(N) x = x
    rw [bettiPullback_id, LinearMap.lTensor_id]
    rfl

/-- Both localized pullbacks compose in reverse order. -/
theorem pullbacks_comp (s : Smooth X.hom) (t : Smooth Y.hom) (v : Smooth Z.hom)
    (i : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    fQStar s v i (f ≫ g) = fQStar s t i f ∘ₗ fQStar t v i g ∧
    fBStar i (f ≫ g) = fBStar i f ∘ₗ fBStar i g := by
  constructor
  · rw [fQStar, qPullback_comp s t v]
    exact LinearMap.baseChange_comp _ _
  · apply LinearMap.ext
    intro x
    change (bettiPullback i (f ≫ g)).lTensor L(N) x = _
    rw [bettiPullback_comp, LinearMap.lTensor_comp]
    rfl

end Masullo.Complete.BettiLattices
