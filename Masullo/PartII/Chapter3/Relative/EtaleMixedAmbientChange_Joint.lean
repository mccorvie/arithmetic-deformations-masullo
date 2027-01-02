module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientForms
public import Masullo.PartII.Chapter3.Relative.EtaleMixedJointForms

/-!
# Evaluation and change of the smooth ambient presentation

Complete II.3.5.2.2, pp. 189–190. The two constructions of the map on
the ambient limit agree on compatible families by projection to finite
orders. The presentation square then applies to the whole polynomial limit.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.AmbientChange

open AlgebraicGeometry CategoryTheory Limits Crystalline DividedPowers
open Masullo.PartII.Chapter2 SpecialDiagonal SmoothLift CrisNerve AmbientForms
open JointForms (BaseMap Change)

universe u

section Words

variable {R S : DividedPowerRing.{u}} {B : CrisBase R} {C : CrisBase S}
  [Algebra.FiniteType R B.R] [Algebra.FiniteType S C.R]
  {X : Cris B} {Y : Cris C} [Algebra.Smooth R X.B] [Algebra.Smooth S Y.B]
  {c : BaseMap B C}

private theorem joint_word (p : Change c (presentation X) (presentation Y))
    (h : X.B.ideal = R.ideal.map (algebraMap R X.B))
    (g : Y.B.ideal = S.ideal.map (algebraMap S Y.B))
    {k : ℕ} (m : X.B) (w : Fin k → X.B) :
    p.change.f k (limitWord X h m w) = limitWord Y g (p.hom m) (p.hom ∘ w) := by
  let E := HomologicalComplex.eval (ModuleCat.{u} S) (.up ℕ) k ⋙ forget (ModuleCat.{u} S)
  let F := JointForms.tower (presentation Y)
  let e := Types.isLimitEquivSections (isLimitOfPreserves E (limit.isLimit F))
  apply e.injective
  apply Subtype.ext
  funext i
  refine (ConcreteCategory.congr_hom (congrArg (fun z ↦ z.f k) (p.change_apply i))
    (limitWord X h m w)).trans ?_
  change (p.levels.app i).f k ((limit.π ((presentation X).factorialTower ⋙ VerticalForms.D B)
    i).f k (limitWord X h m w)) = (limit.π ((presentation Y).factorialTower ⋙ VerticalForms.D C)
      i).f k (limitWord Y g (p.hom m) (p.hom ∘ w))
  refine Eq.trans ?_ (limitWord_apply Y g i _ _).symm
  rw [limitWord_apply]
  refine (p.levels_word i _ _).trans ?_
  exact congrArg₂ (VerticalForms.word ((presentation Y).fiber i.unop))
    (p.level_parameter _ m) (funext fun j ↦ p.level_parameter _ (w j))

end Words

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]
  {M M₁ : MixedChart g f} {a a₁ : SimplexCategory} {n n₁ : ℕ+}
  (e : M ⟶ M₁) (θ : a ⟶ a₁) (s : ChartSection M.base a.len n)
  (s₁ : ChartSection M₁.base a₁.len n₁)

attribute [local instance] CrisNerve.finiteType ambientSmooth

local notation "σ(" i ")" => DPMorphism.toRingHom (baseTruncationMap (MixedChart.Hom.base e) θ i)
local notation "q(" i "," h ")" => DPMorphism.toRingHom (chartAmbientMap e θ i s s₁ h)
local notation "Z" => ambientObject M a n s
local notation "Z₁" => ambientObject M₁ a₁ n₁ s₁

/-- The change on the PD base and closed fibre of the two presentations. -/
@[expose] def baseMap (hn : n₁ ≤ n) : BaseMap (base M a n) (base M₁ a₁ n₁) where
  σ := σ(hn)
  pd := (baseTruncationMap e.base θ hn).isDPMorphism
  closed := e.pull.hom
  comm x := (RingHom.congr_fun (fibreFunctions_natural e) (truncReduction M.base a.len n x)).trans
    (congrArg (fibreFunctions M₁) (RingHom.congr_fun (chartReduction_natural e.base θ hn) x).symm)

/-- The ambient map as a substitution of smooth presentations. -/
@[expose] def ambient (hn : n₁ ≤ n)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom = (σ(hn)).comp s.hom) :
    Change (baseMap e θ hn) (T M a n s) (T M₁ a₁ n₁ s₁) where
  hom := q(hn,h)
  base x := RingHom.congr_fun (chartAmbientMap_structure e θ hn s s₁ h) x
  «over» x := RingHom.congr_fun (chartAmbientMap_residue e θ hn s s₁ h) x

/-- Paper: Complete II.3.5.2.2, pp. 189–190. The joint construction and the
stabilized pullback give the same morphism of completed complexes. -/
theorem ambient_change (hn : n₁ ≤ n)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom = (σ(hn)).comp s.hom) :
    (ambient e θ s s₁ hn h).change = AmbientForms.change e θ s s₁ hn h := by
  apply HomologicalComplex.Hom.ext
  funext k
  apply limitWord_ext (extended M a n s) (bound M a n s)
  intro m w
  exact (joint_word (X := Z) (Y := Z₁) (ambient e θ s s₁ hn h)
    (extended M a n s) (extended M₁ a₁ n₁ s₁) m w).trans
      (change_apply e θ s s₁ hn h m w).symm


section Polynomial

variable (c : BaseMap (base M a n) (base M₁ a₁ n₁))
  (p : Change c (polynomial M a n) (polynomial M₁ a₁ n₁))

/-- The coefficient and variable formulas determine the polynomial substitution. -/
theorem polynomial_hom (hn : n₁ ≤ n) (hσ : c.σ = σ(hn))
    (hX : ∀ v : M.fibre.V, p.hom (MvPolynomial.X v) = MvPolynomial.X (label e v)) :
    p.hom = substitute e θ hn := by
  refine MvPolynomial.ringHom_ext (fun x ↦ ?_) (fun v ↦ ?_)
  · refine (p.base x).trans ?_
    rw [hσ]
    exact (MvPolynomial.eval₂Hom_C (MvPolynomial.C.comp σ(hn)) (MvPolynomial.X ∘ label e) x).symm
  · exact (hX v).trans (MvPolynomial.eval₂Hom_X'
      (MvPolynomial.C.comp σ(hn)) (MvPolynomial.X ∘ label e) v).symm

section

private theorem paste {D E : Type*} [Category* D] [Category* E] (F : E ⥤ D)
    {x y z : D} {a b d : E} {i : x ⟶ y} {j : a ⟶ b} {l : y ⟶ z} {m : b ⟶ d}
    {p : x ⟶ F.obj a} {q : y ⟶ F.obj b} {r : z ⟶ F.obj d}
    (h : i ≫ q = p ≫ F.map j) (g : q ≫ F.map m = l ≫ r) :
    (i ≫ l) ≫ r = p ≫ F.map (j ≫ m) := by
  rw [Category.assoc, ← g, ← Category.assoc, h, Category.assoc, Functor.map_comp]

private theorem base_ext {R S : DividedPowerRing.{u}} {B : CrisBase R} {C : CrisBase S}
    {b c : BaseMap B C} (h : b.σ = c.σ) (h₁ : b.closed = c.closed) : b = c := by
  cases b
  cases c
  congr

private theorem base_eq (hn : n₁ ≤ n) (hσ : c.σ = σ(hn))
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom = (σ(hn)).comp s.hom)
    (hX : ∀ v : M.fibre.V, p.hom (MvPolynomial.X v) = MvPolynomial.X (label e v)) :
    c = baseMap e θ hn := by
  refine base_ext hσ (RingHom.ext fun x ↦ ?_)
  obtain ⟨z, rfl⟩ := present_surjective M a n x
  refine (p.over z).symm.trans ?_
  rw [polynomial_hom e θ c p hn hσ hX]
  exact (DFunLike.congr_fun (evaluate_over M₁ a₁ n₁ s₁) (substitute e θ hn z)).symm.trans
    ((congrArg (T M₁ a₁ n₁ s₁).π (change_evaluate e θ s s₁ hn h z).symm).trans
      (((ambient e θ s s₁ hn h).over (evaluate M a n s z)).trans
        (congrArg (baseMap e θ hn).closed (DFunLike.congr_fun (evaluate_over M a n s) z))))

end

/-- Paper: Complete II.3.5.2.2, pp. 189–190. Evaluation intertwines the map on the
entire completed polynomial complex with ordinary Kähler pullback. The map of
presentations is arbitrary subject to the given scalar and parameter formulas. -/
theorem polynomialForms_square (hn : n₁ ≤ n) (hσ : c.σ = σ(hn))
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom = (σ(hn)).comp s.hom)
    (hX : ∀ v : M.fibre.V, p.hom (MvPolynomial.X v) = MvPolynomial.X (label e v)) :
    polynomialForms M a n s ≫ pull (B := (Z).B) (C := (Z₁).B) c.σ q(hn,h)
      (by rw [hσ]; exact chartAmbientMap_structure e θ hn s s₁ h) =
    p.change ≫ (restrict c.σ).map (polynomialForms M₁ a₁ n₁ s₁) := by
  have hc := base_eq e θ s s₁ c p hn hσ h hX
  subst c
  have hs := p.square (ambient e θ s s₁ hn h) _ (evaluate_over M a n s)
    _ (evaluate_over M₁ a₁ n₁ s₁) (by
      intro x
      rw [polynomial_hom e θ _ p hn rfl hX]
      exact change_evaluate e θ s s₁ hn h x)
  refine paste (restrict σ(hn)) (l := (iso M a n s).hom) (m := (iso M₁ a₁ n₁ s₁).hom) hs ?_
  exact (congrArg (· ≫ (restrict σ(hn)).map (iso M₁ a₁ n₁ s₁).hom)
    (ambient_change e θ s s₁ hn h)).trans (change_natural e θ s s₁ hn h)

end Polynomial

end Masullo.PartII.Chapter3.EtaleMixed.AmbientChange
