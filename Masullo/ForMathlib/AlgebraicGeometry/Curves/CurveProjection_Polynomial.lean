module

public import Masullo.ForMathlib.AlgebraicGeometry.Curves.CurveProjection_Coordinate
public import Masullo.ForMathlib.AlgebraicGeometry.Curves.CurveProjection_Exceptional

/-!
# A finite projection in polynomial coordinates

This is the input used in passing to the topological projection and
then to the Artin comparison.
-/

public section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PlaneMap

namespace Masullo.CurveProjection

local notation "pt(" k ")" => Spec (CommRingCat.of k)
local notation "line(" k ")" => 𝔸(ULift (Fin 1); pt(k))
local notation "poly(" k ")" => Spec (CommRingCat.of (Polynomial k))

/-- On the complement of a nonempty boundary, give a finite surjective function
over the prescribed field with an étale open and an integral bound on the total
loss of sheets. The coordinate is the ordinary polynomial variable. -/
theorem for_open {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {U X : Scheme.{u}}
    (p : X ⟶ pt(k)) [IsCurve k p] [Smooth p] [IsNormal X] [IsProper p]
    (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U] (hj : ¬ Function.Surjective j)
    {n : ℕ} (hn : n + 1 = 2 * genus p + Nat.card ↥((Set.range j)ᶜ)) :
    ∃ (Y : Scheme.{u}) (q : Y ⟶ pt(k)) (a : poly(k) ⟶ Y) (g : U ⟶ poly(k)) (f : X ⟶ Y)
      (S : Finset poly(k)) (W : poly(k).Opens) (d : ℕ),
      IsSeparated q ∧ IsPullback j g f a ∧ g ≫ Spec.algebraMap k (Polynomial k) = j ≫ p ∧
      f ≫ q = p ∧ a ≫ q = Spec.algebraMap k (Polynomial k) ∧ IsFinite g ∧
      Surjective g ∧ (∀ b ∈ S, IsClosed ({b} : Set poly(k))) ∧ (∀ b ∉ S, b ∈ W) ∧
      Etale (g ∣_ W) ∧
      (∀ b ∉ S, IsClosed ({b} : Set poly(k)) → Nat.card ↥(g ⁻¹' {b}) = d) ∧
      (∑ b ∈ S, ((d : ℤ) - Nat.card ↥(g ⁻¹' {b}))) + 1 ≤ (n : ℤ) + d := by
  obtain ⟨Y, q, a, o, g, f, cq, sq, pq, gq, -, ha, ea, ho, hg, eg, hF, ef, hnc, h, e⟩ :=
    compactify p j hj
  obtain ⟨t, ht⟩ := coordinate k
  let a' := t.hom ≫ a
  let g' := g ≫ t.inv
  have ha' : a' ≫ q = Spec.algebraMap k (Polynomial k) := by
    unfold a'
    rw [Category.assoc, ea, ht]
  have eg' : g' ≫ Spec.algebraMap k (Polynomial k) = j ≫ p := by
    unfold g'
    rw [← ht, Category.assoc, Iso.inv_hom_id_assoc, eg]
  have w : j ≫ f = g' ≫ a' := by
    change j ≫ f = (g ≫ t.inv) ≫ t.hom ≫ a
    rw [Category.assoc, Iso.inv_hom_id_assoc, h.w]
  have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := k) (f := p)
  have sq' := pullback_open j g' f a' w
  have ho' : (Set.range a')ᶜ = {o.val} := by
    change (Set.range (a ∘ t.hom))ᶜ = _
    have hs : Function.Surjective t.hom := (Scheme.homeoOfIso t).surjective
    rw [hs.range_comp, ho]
  rw [← e] at hn
  obtain ⟨S, W, d, hs, hc, hw, he, hr, hb⟩ :=
    exceptional p q j g' f a' sq' ef hnc gq o ho' hn
  exact ⟨Y, q, a', g', f, S, W, d, inferInstance, sq', eg', ef, ha', inferInstance,
    hs, hc, hw, he, hr, hb⟩

end Masullo.CurveProjection
