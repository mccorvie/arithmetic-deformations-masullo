module

public import Masullo.ForMathlib.AlgebraicGeometry.Curves.PlaneMap_Infinity
public import Masullo.ForMathlib.AlgebraicGeometry.Curves.PlaneMap_Normalize
public import Masullo.ForMathlib.AlgebraicGeometry.Curves.PlaneMap_Extension
public import Masullo.ForMathlib.AlgebraicGeometry.Curves.PlaneMap_Pullback
public import Masullo.ForMathlib.AlgebraicGeometry.Curves.PlaneMap_Generic

/-!
# A finite affine projection with exactly the required poles

Normalize the affine curve, extend across the deleted points and
recognize the inverse image of the affine line by properness.
-/

public section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Masullo.PlaneMap

local notation "pt(" k ")" => Spec (CommRingCat.of k)
local notation "line(" k ")" => 𝔸(ULift (Fin 1); pt(k))

variable {k : Type u} [Field k] {U X V Y : Scheme.{u}}

/-- Nonconstancy can be witnessed on the affine open. -/
theorem map_nonconstant (p : U ⟶ pt(k)) [IsCurve k p] (j : U ⟶ X) (f : X ⟶ Y)
    (g : U ⟶ V) [IsFinite g] (a : V ⟶ Y) [IsOpenImmersion a] (e : j ≫ f = g ≫ a) :
    ¬ ∃ y : Y, ∀ x : X, f.base x = y := by
  rintro ⟨y, hy⟩
  have : IsIntegral U := IsCurve.toIsVariety.toIsIntegral (k := k) (f := p)
  let x := Classical.arbitrary U
  refine nonconstant p g ⟨g x, fun z => a.isOpenEmbedding.injective ?_⟩
  change (g ≫ a) z = (g ≫ a) x
  rw [← e]
  exact (hy _).trans (hy _).symm

/-- A finite projection to the line, extended to a finite map of smooth proper
curves with every puncture, and only the punctures, above the point at infinity. -/
theorem compactify (p : X ⟶ pt(k)) [IsCurve k p] [IsNormal X] [IsProper p]
    (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U] (hj : ¬ Function.Surjective j) :
    ∃ (Y : Scheme.{u}) (q : Y ⟶ pt(k)) (a : line(k) ⟶ Y) (o : closedPoints Y)
      (g : U ⟶ line(k)) (f : X ⟶ Y),
      IsCurve k q ∧ Smooth q ∧ IsProper q ∧ genus q = 0 ∧
      IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop) ∧
      IsOpenImmersion a ∧ a ≫ q = line(k) ↘ pt(k) ∧ (Set.range a)ᶜ = {o.val} ∧
      IsFinite g ∧ g ≫ line(k) ↘ pt(k) = j ≫ p ∧ IsFinite f ∧ f ≫ q = p ∧
      (¬ ∃ y : Y, ∀ x : X, f.base x = y) ∧
      IsPullback j g f a ∧ f ⁻¹' {o.val} = (Set.range j)ᶜ := by
  have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := k) (f := p)
  have := open_curve p j
  have := affine_curve p j hj
  obtain ⟨g, eg, hg⟩ := normalize (j ≫ p)
  obtain ⟨Y, q, a, o, cq, sq, pq, gq, eq, ha, ea, ho⟩ := infinity k
  obtain ⟨f, ef, e⟩ := extend p q j (g ≫ a) (by rw [Category.assoc, ea, eg])
  have hn := map_nonconstant (j ≫ p) j f g a e
  have hF := isFinite_of_not_constant k p q f ef hn
  have hb := pullback_open j g f a e
  refine ⟨Y, q, a, o, g, f, cq, sq, pq, gq, eq, ha, ea, ho, hg, eg, hF, ef, hn, hb, ?_⟩
  rw [inverse_range j g f a hb, ← ho]
  rfl

end Masullo.PlaneMap
