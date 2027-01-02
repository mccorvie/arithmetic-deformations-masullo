module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedJointForms
public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientForms

/-!
# Changing the polynomial block of a mixed chart

Complete II.3.5.2.2, pp. 188–189. Only the comparison with evaluation
on a smooth lift uses a compatible pair of sections.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PolynomialChange

open AlgebraicGeometry CategoryTheory Crystalline DividedPowers
open Masullo.PartII.Chapter2 SpecialDiagonal SmoothLift CrisNerve JointForms
open AmbientForms (polynomial substitute label)

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]
  {M M₁ M₂ : MixedChart g f} {a a₁ a₂ : SimplexCategory} {n n₁ n₂ : ℕ+}
  (e : M ⟶ M₁) (θ : a ⟶ a₁)

attribute [local instance] CrisNerve.finiteType
local notation "Dn" => truncation (baseEnvelope M.base a.len) n
local notation "σ(" i ")" => DPMorphism.toRingHom (baseTruncationMap (MixedChart.Hom.base e) θ i)

/-- Paper: Complete II.3.5.2.2, p. 189. The map of crystalline bases
is the PD map of base truncations together with pullback on W. -/
@[expose] def baseMap (hn : n₁ ≤ n) : BaseMap (base M a n) (base M₁ a₁ n₁) where
  σ := σ(hn)
  pd := (baseTruncationMap e.base θ hn).isDPMorphism
  closed := e.pull.hom
  comm x := (RingHom.congr_fun (fibreFunctions_natural e) (truncReduction M.base a.len n x)).trans
    (congrArg (fibreFunctions M₁) (RingHom.congr_fun (chartReduction_natural e.base θ hn) x)).symm

theorem substitute_X (hn : n₁ ≤ n) (v : M.fibre.V) :
    substitute e θ hn (MvPolynomial.X v) = MvPolynomial.X (label e v) :=
  MvPolynomial.eval₂Hom_X' (MvPolynomial.C.comp σ(hn)) (MvPolynomial.X ∘ label e) v

theorem substitute_C (hn : n₁ ≤ n) (x : Dn) :
    substitute e θ hn (MvPolynomial.C x) = MvPolynomial.C (σ(hn) x) :=
  MvPolynomial.eval₂Hom_C (MvPolynomial.C.comp σ(hn)) (MvPolynomial.X ∘ label e) x

/-- Substitution commutes with the closed quotient, before choosing sections. -/
theorem substitute_over (hn : n₁ ≤ n) :
    (present M₁ a₁ n₁).toRingHom.comp (substitute e θ hn) =
      e.pull.hom.comp (present M a n).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun x ↦ ?_) (fun v ↦ ?_)
  · exact (congrArg (present M₁ a₁ n₁) (substitute_C e θ hn x)).trans
      (((present M₁ a₁ n₁).commutes _).trans (((baseMap e θ hn).comm x).symm.trans
        (congrArg e.pull.hom ((present M a n).commutes x)).symm))
  · exact (congrArg (present M₁ a₁ n₁) (substitute_X e θ hn v)).trans
      ((present_X M₁ a₁ n₁ _).trans (congrArg e.pull.hom (present_X M a n v)).symm)

/-- Paper: Complete II.3.5.2.2, pp. 188–189. Substitution of one polynomial block. -/
@[expose] def block (hn : n₁ ≤ n) :
    Change (baseMap e θ hn) (polynomial M a n) (polynomial M₁ a₁ n₁) where
  hom := substitute e θ hn
  base := substitute_C e θ hn
  «over» := RingHom.congr_fun (substitute_over e θ hn)

/-- Identity on coefficients and labels. -/
theorem block_id (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+) :
    (block (𝟙 M) (𝟙 a) (le_refl n)).hom = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun x ↦ ?_) (fun v ↦ ?_)
  · exact (substitute_C (𝟙 M) (𝟙 a) (le_refl n) x).trans
      (congrArg MvPolynomial.C (RingHom.congr_fun (congrArg DPMorphism.toRingHom
        (baseTruncationMap_id (C := M.base) (a := a) (n := n))) x))
  · exact substitute_X (𝟙 M) (𝟙 a) (le_refl n) v

/-- The two successive substitutions give the substitution of the composite. -/
theorem block_comp (hn : n₁ ≤ n) (e₁ : M₁ ⟶ M₂) (θ₁ : a₁ ⟶ a₂) (hn₁ : n₂ ≤ n₁) :
    (block e₁ θ₁ hn₁).hom.comp (block e θ hn).hom =
      (block (e ≫ e₁) (θ ≫ θ₁) (hn₁.trans hn)).hom := by
  refine MvPolynomial.ringHom_ext (fun x ↦ ?_) (fun v ↦ ?_)
  · exact (congrArg (substitute e₁ θ₁ hn₁) (substitute_C e θ hn x)).trans
      ((substitute_C e₁ θ₁ hn₁ _).trans ((congrArg MvPolynomial.C
        (RingHom.congr_fun (congrArg DPMorphism.toRingHom
          (baseTruncationMap_comp e.base θ hn e₁.base θ₁ hn₁)) x)).trans
        (substitute_C (e ≫ e₁) (θ ≫ θ₁) (hn₁.trans hn) x).symm))
  · exact (congrArg (substitute e₁ θ₁ hn₁) (substitute_X e θ hn v)).trans
      ((substitute_X e₁ θ₁ hn₁ _).trans
        (substitute_X (e ≫ e₁) (θ ≫ θ₁) (hn₁.trans hn) v).symm)

section Evaluation

open AmbientForms (T evaluate evaluate_over change_evaluate)

variable (s : ChartSection M.base a.len n) (s₁ : ChartSection M₁.base a₁.len n₁)

/-- The smooth lift gives a second presentation change over the same base square. -/
@[expose] def liftChange (hn : n₁ ≤ n)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom = (σ(hn)).comp s.hom) :
    Change (baseMap e θ hn) (T M a n s) (T M₁ a₁ n₁ s₁) where
  hom := (chartAmbientMap e θ hn s s₁ h).toRingHom
  base := RingHom.congr_fun (chartAmbientMap_structure e θ hn s s₁ h)
  «over» := RingHom.congr_fun (chartAmbientMap_residue e θ hn s s₁ h)

/-- Evaluation on compatible sections intertwines the two changes on completed forms. -/
theorem evaluate_natural (hn : n₁ ≤ n)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom = (σ(hn)).comp s.hom) :
    JointForms.map (evaluate M a n s) (evaluate_over M a n s) ≫
      (liftChange e θ s s₁ hn h).change =
    (block e θ hn).change ≫ (JointForms.restrict σ(hn)).map
      (JointForms.map (evaluate M₁ a₁ n₁ s₁) (evaluate_over M₁ a₁ n₁ s₁)) :=
  (block e θ hn).square (liftChange e θ s s₁ hn h) _ (evaluate_over M a n s)
    _ (evaluate_over M₁ a₁ n₁ s₁) (change_evaluate e θ s s₁ hn h)

end Evaluation
end Masullo.PartII.Chapter3.EtaleMixed.PolynomialChange
