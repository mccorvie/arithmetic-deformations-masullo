module

public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_FiniteEtale
public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Pullback
import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Imports

/-!
# Adic generic fibres of smooth affine charts

Complete, Theorems I.3.5.3.1 and I.3.5.3.2, pp. 102–104. This module
collects the adic geometry of the completed scalar extension in (I.3.5.3.1).

* `genericAffineFunctor` realizes the charts contravariantly in adic spaces.
* `affineGeneric.principalAdicIso` identifies the principal charts with the
  rational restrictions, and `affinoid_isPullback` gives base change.
* `affineGenericMap_isFiniteEtale` and `affineGenericMap_isEtale` treat the
  two types of étale morphisms. For the latter we choose a standard étale
  chart at the centre of each valuation on the original algebra.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory TauCeti Huber ValuationSpectrum affineGeneric

local notation "SmoothZ" => smoothZ.FullSubcategory

section Centre

private theorem exists_centre {R D Γ : Type} [CommRing R] [CommRing D]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation D Γ) (i : R →+* D)
    (hi : ∀ r, v (i r) ≤ 1) :
    ∃ Q : Ideal R, Q.IsPrime ∧ ∀ r, r ∉ Q → v (i r) = 1 := by
  let Q : Ideal R :=
    { carrier := {r | v (i r) < 1}
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, zero_lt_one]
      add_mem' := by
        intro x y hx hy
        change v (i (x + y)) < 1
        rw [map_add]
        exact (map_add_le_max v _ _).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro x y hy
        change v (i (x * y)) < 1
        rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hi x)) hy }
  have hu (r : R) (hr : r ∉ Q) : v (i r) = 1 := (hi r).antisymm (le_of_not_gt hr)
  refine ⟨Q, ⟨?_, ?_⟩, hu⟩
  · intro h
    have h₁ : v (i 1) < 1 := (Ideal.eq_top_iff_one Q).mp h
    rw [map_one, map_one] at h₁
    exact lt_irrefl _ h₁
  · intro x y h
    by_contra! h'
    change v (i (x * y)) < 1 at h
    rw [map_mul, map_mul, hu x h'.1, hu y h'.2, one_mul] at h
    exact lt_irrefl _ h

end Centre

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c] {A B : SmoothZ}

section Local

private theorem standard_etale (u : A ⟶ B)
    (h : letI := u.hom.hom.toAlgebra
         Algebra.IsStandardEtale A.obj B.obj) :
    AdicSpace.IsEtaleLocalDescription (affineGenericMap c u) := by
  let := u.hom.hom.toAlgebra
  obtain ⟨P⟩ := h.nonempty_standardEtalePresentation
  exact Equation.Presents.isEtale (chart c A) (chart c B)
    (affinePair_sheafy c A) (affinePair_sheafy c B) (standard_presents c u P)
    P.monic_f p.val (affinePair_pseudoUniformizer c A)

private theorem etale_near_point (u : A ⟶ B) (he : u.hom.hom.Etale)
    (y : (affineGeneric c B).obj) :
    ∃ b : B.obj, y ∈ Set.range (affineGenericMap c (toAway B b)).hom.base ∧
      AdicSpace.IsEtaleLocalDescription
        (affineGenericMap c (toAway B b) ≫ affineGenericMap c u) := by
  let w := affineGenericPoints c B y
  have hbound (b : B.obj) : w.val.valuation (functionMap c B b) ≤ 1 := by
    have hb := ((mem_spa_iff _ _).mp w.property).2 _ (functionsPlus c B b).property
    rw [← valuation_le_iff, map_one] at hb
    exact hb
  obtain ⟨Q, hQ, hval⟩ := exists_centre _ _ hbound
  let := u.hom.hom.toAlgebra
  have : Algebra.Etale A.obj B.obj := he
  obtain ⟨b, hb, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A.obj) Q
  refine ⟨b, ?_, ?_⟩
  · rw [range_toAway]
    exact (mem_principalDomain c B _ w).mpr (hval b hb)
  · rw [← affineGenericMap_comp]
    apply standard_etale
    have hmap : (u ≫ toAway B b).hom.hom = algebraMap A.obj (Localization.Away b) :=
      (IsScalarTower.algebraMap_eq A.obj B.obj (Localization.Away b)).symm
    rw [hmap]
    change @Algebra.IsStandardEtale A.obj (Localization.Away b) _ _
      (algebraMap A.obj (Localization.Away b)).toAlgebra
    rw [toAlgebra_algebraMap]
    exact hstd

end Local

/-- Paper: Complete Theorems I.3.5.3.1–2, pp. 102–104. An étale map of smooth
affine charts induces an étale morphism of their adic generic fibres. -/
theorem affineGenericMap_isEtale (u : A ⟶ B) (he : u.hom.hom.Etale) :
    AdicSpace.IsEtaleLocalDescription (affineGenericMap c u) := by
  choose b hb he' using etale_near_point c u he
  let v := fun y => affineGenericMap c (toAway B (b y))
  have : ∀ y, PreAdicSpace.IsOpenImmersion (v y).hom := fun y => isOpenImmersion_toAway c B (b y)
  exact AdicSpace.IsEtaleLocalDescription.of_jointly_surjective
    (affineGeneric_isAnalytic c A) v (fun y => ⟨y, hb y⟩) he'

namespace affineGeneric

section Intersection

variable (A : SmoothZ) (f g : A.obj)

/-- Restriction from D(g) to D(fg), using the same product as `awayMul`. -/
def awayMulRight : smoothAway A g ⟶ smoothAway A (f * g) :=
  smoothAwayMap (toAway A f) g ≫ (awayMulIso A f g).inv

theorem toAway_mul_right : toAway A g ≫ awayMulRight A f g = toAway A (f * g) := by
  rw [awayMulRight, ← Category.assoc, toAway_naturality, Category.assoc, awayMulIso_inv,
    toAway_mul]

/-- On points the product chart is exactly the intersection of the two images. -/
theorem range_toAway_mul :
    Set.range (affineGenericMap c (toAway A (f * g))).hom.base =
      Set.range (affineGenericMap c (toAway A f)).hom.base ∩
        Set.range (affineGenericMap c (toAway A g)).hom.base := by
  rw [range_toAway, range_toAway, range_toAway, principalDomain_mul]
  rfl

/-- The product chart realizes the intersection as a pullback in adic spaces,
with the two original restriction maps as projections. -/
theorem awayMul_isPullback :
    IsPullback (affineGenericMap c (awayMul A f g)) (affineGenericMap c (awayMulRight A f g))
      (affineGenericMap c (toAway A f)) (affineGenericMap c (toAway A g)) := by
  have h := (toAway_isPullback c (toAway A f) g).flip
  refine h.of_iso' ((genericAffineFunctor c).mapIso (awayMulIso A f g).symm.op)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, ← awayMulIso_inv, affineGenericMap_comp]
    rfl
  · rw [Iso.refl_hom, Category.comp_id, awayMulRight, affineGenericMap_comp]
    rfl

end Intersection
end affineGeneric

end Masullo.Foundations.PrismaticSite
