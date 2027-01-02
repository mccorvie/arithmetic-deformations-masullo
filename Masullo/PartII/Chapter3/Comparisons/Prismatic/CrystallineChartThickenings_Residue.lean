module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings_Fibre

/-!
# The residue rings of the ordinary PD quotients

Complete, Theorem II.3.8.2.1, pp. 208–209.

The quotient of `Dᵃ/pⁿ⁺¹` by its divided power ideal is `R/p`, where `R` is the ring of functions
on the chart. The identification is compatible with the structure over `S/p`, with the changes of
precision, with the simplex maps, and with the refinement of charts.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening

open CategoryTheory AlgebraicGeometry Crystalline Opposite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G)
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "κ" => RingHom.comp (Ideal.Quotient.mk (pI S)) ρ
local notation:max "Rk" C:arg => Finite.sections C ⧸ pI (Finite.sections C)

variable [Smooth f]

section Augmentation

private theorem polynomial_test {σ R T D E : Type u} [CommRing R] [CommRing T] [CommRing D]
    [CommRing E] (i : MvPolynomial σ R →+* D) (t : D →+* E) (v : E →+* T)
    (w : MvPolynomial σ R →+* T) (hC : ∀ r, v (t (i (MvPolynomial.C r))) = w (MvPolynomial.C r))
    (hX : ∀ j, v (t (i (MvPolynomial.X j))) = w (MvPolynomial.X j)) (z : MvPolynomial σ R) :
    v (t (i z)) = w z :=
  RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (v.comp t).comp i) (g := w) hC hX) z

theorem evaluation_C (C : DiagonalChart f) (n : ℕ) (r : A₀) :
    evaluation C n (MvPolynomial.C r) = openScalars f C.U r :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem evaluation_X (C : DiagonalChart f) (n : ℕ) (i : Fin (n+1) × C.V) :
    evaluation C n (MvPolynomial.X i) = i.2.val :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- The augmentation is linear over `A/I`. -/
theorem augmentation_scalar (C : DiagonalChart f) (n : ℕ) (r : A₀) :
    augmentation C n ((C.pdEnvelope n).structureMap.toRingHom r) = openScalars f C.U r := by
  have h := RingHom.congr_fun (C.pdEnvelope n).algebraMap_comp r
  refine (congrArg (augmentation C n) h.symm).trans ?_
  exact (augmentation_polynomial C n (MvPolynomial.C r)).trans (evaluation_C C n r)

variable {C C' : DiagonalChart f} {a b : SimplexCategory}

private theorem augmentation_natural_aux (h : C ⟶ C') (t : a ⟶ b)
    (z : MvPolynomial (Fin (a.len+1) × C.V) A₀) :
    augmentation C' b.len (ordinaryPDMap (leOfHom h) t
      ((C.pdEnvelope a.len).algebraMap.toRingHom z)) = restriction h (evaluation C a.len z) := by
  refine polynomial_test (C.pdEnvelope a.len).algebraMap.toRingHom (ordinaryPDMap (leOfHom h) t)
    (augmentation C' b.len) ((restriction h).toRingHom.comp (evaluation C a.len))
    (fun r => ?_) (fun i => ?_) z
  · have e := RingHom.congr_fun (C.pdEnvelope a.len).algebraMap_comp r
    refine (congrArg (fun y => augmentation C' b.len (ordinaryPDMap (leOfHom h) t y)) e).trans ?_
    refine (congrArg (augmentation C' b.len) (ordinaryPDMap_scalar (leOfHom h) t r)).trans ?_
    refine (augmentation_scalar C' b.len r).trans (((restriction h).commutes r).symm.trans ?_)
    exact congrArg (restriction h) (evaluation_C C a.len r).symm
  · refine (congrArg (augmentation C' b.len) (ordinaryPDMap_X (leOfHom h) t i)).trans ?_
    refine (augmentation_polynomial C' b.len (MvPolynomial.X _)).trans ?_
    refine (evaluation_X C' b.len _).trans ?_
    exact congrArg (restriction h) (evaluation_X C a.len i).symm

/-- The augmentation commutes with the transitions of charts and simplices. -/
theorem augmentation_natural (h : C ⟶ C') (t : a ⟶ b)
    (x : DividedPowerEnvelope.object (C.pdEnvelope a.len)) :
    augmentation C' b.len (ordinaryPDMap (leOfHom h) t x) =
      restriction h (augmentation C a.len x) := by
  obtain ⟨z, hz⟩ := polynomial_add_ideal C a.len x
  have h₁ : augmentation C' b.len (ordinaryPDMap (leOfHom h) t
      (x - (C.pdEnvelope a.len).algebraMap.toRingHom z)) = 0 :=
    (augmentation_eq_zero_iff C' b.len).mpr
      ((ordinaryPDMap_dp (leOfHom h) t).ideal_comp (Ideal.mem_map_of_mem _ hz))
  have h₂ := (augmentation_eq_zero_iff C a.len).mpr hz
  rw [map_sub, map_sub, sub_eq_zero] at h₁
  rw [map_sub, sub_eq_zero] at h₂
  rw [h₁, h₂, augmentation_polynomial, augmentation_natural_aux]

end Augmentation

section Residue

variable (C : DiagonalChart f) (a n : ℕ)

local notation "D" => DividedPowerEnvelope.object (DiagonalChart.pdEnvelope C a)
local notation "Q" => finitePDQuotient p N (n+1) (ordinaryPDAlgebra C a)

/-- The map from `Dᵃ/pⁿ⁺¹` to the functions on the chart modulo `p`. -/
@[expose] def levelAugmentation : Q →+* Rk C :=
  Ideal.Quotient.lift (pI D ^ (n+1))
    ((Ideal.Quotient.mk (pI (Finite.sections C))).comp (augmentation C a)) (by
      intro x hx
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.pow_le_self (Nat.succ_ne_zero n) hx)
      refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
        ⟨augmentation C a y, ?_⟩)
      rw [map_mul, map_natCast])

theorem levelAugmentation_class (x : D) : levelAugmentation p N C a n (levelClass p N C a n x) =
    Ideal.Quotient.mk (pI (Finite.sections C)) (augmentation C a x) := rfl

theorem levelAugmentation_surjective : Function.Surjective (levelAugmentation p N C a n) := by
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, rfl⟩ := augmentation_surjective C a y
  exact ⟨levelClass p N C a n x, rfl⟩

/-- Its kernel is the whole divided power ideal, including `p`. -/
theorem ker_levelAugmentation :
    RingHom.ker (levelAugmentation p N C a n) = levelIdeal p N C a n := by
  ext z
  obtain ⟨x, rfl⟩ := levelClass_surjective p N C a n z
  refine Iff.trans ?_ (mk_mem_fullIdeal_iff (Nat.succ_ne_zero n)).symm
  rw [RingHom.mem_ker, levelAugmentation_class, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := augmentation_surjective C a y
    have h : x - p.val * w ∈ (D).ideal := by
      rw [← augmentation_eq_zero_iff, map_sub, hy, map_mul, map_natCast, sub_self]
    rw [← sub_add_cancel x (p.val * w)]
    exact Ideal.add_mem _ (Ideal.mem_sup_left h)
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨w, rfl⟩))
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
    exact ⟨augmentation C a w, by
      rw [map_add, (augmentation_eq_zero_iff C a).mpr hy, zero_add, map_mul, map_natCast]⟩

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The closed fibre of `Dᵃ/pⁿ⁺¹` is the ring of
functions on the chart modulo `p`. -/
@[expose] def residueEquiv : ((levelRing p N C a n : Type u) ⧸ (levelRing p N C a n).ideal) ≃+*
    Rk C :=
  (Ideal.quotEquivOfEq (ker_levelAugmentation p N C a n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (levelAugmentation_surjective p N C a n))

theorem residueEquiv_mk (z : Q) :
    residueEquiv p N C a n (Ideal.Quotient.mk (levelRing p N C a n).ideal z) =
      levelAugmentation p N C a n z := rfl

/-- The structure over `S` is reduction to `S/p` followed by the structure of `R/p`. -/
theorem levelAugmentation_base :
    (levelAugmentation p N C a n).comp (baseMap p N C a n) =
      (fibreScalars p N C).comp (Ideal.Quotient.mk (pI S)) := by
  have hT : (p.val : Rk C) ^ (n+1) = 0 := by
    have h : (p.val : Rk C) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (pI (Finite.sections C)))]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [h, zero_pow (Nat.succ_ne_zero n)]
  refine base_ext p N n hT fun r => ?_
  refine (congrArg (levelAugmentation p N C a n) (baseMap_scalar p N C a n r)).trans ?_
  refine Eq.trans ?_ (fibreScalars_scalar p N C r).symm
  exact congrArg (Ideal.Quotient.mk _) (augmentation_scalar C a r)

end Residue

section Naturality

variable {i j : DiagonalChart f × SimplexCategory} {m n : ℕ}

/-- Every transition induces restriction of functions on the closed fibres. -/
theorem levelAugmentation_natural (h : n ≤ m) (g : i ⟶ j)
    (z : finitePDQuotient p N (m+1) (ordinaryPDAlgebra i.1 i.2.len)) :
    levelAugmentation p N j.1 j.2.len n (levelMap p N h g z) =
      fibreRestriction p g.1 (levelAugmentation p N i.1 i.2.len m z) := by
  obtain ⟨x, rfl⟩ := levelClass_surjective p N i.1 i.2.len m z
  exact congrArg (Ideal.Quotient.mk _) (augmentation_natural g.1 g.2 x)

end Naturality

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
