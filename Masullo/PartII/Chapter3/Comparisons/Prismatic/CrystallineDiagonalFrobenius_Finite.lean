module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineDiagonalFrobenius
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings_Residue

/-! Complete II.3.8.2.1, p. 208. Reduction of the diagonal action at all precisions. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory AlgebraicGeometry Crystalline TauCeti
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

attribute [local instance] crystallineBaseFactPrime

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "Index" => DiagonalChart f × SimplexCategory

variable [Smooth f]
local notation:max "R" m:arg => S ⧸ pI S ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (pI S ^ m)

/-- Reduction of any endomorphism modulo a power of the prime. -/
def reduceEnd (m : ℕ) {T : Type u} [CommRing T] (φ : T →+* T) :
    (T ⧸ pI T ^ m) →+* (T ⧸ pI T ^ m) :=
  Ideal.quotientMap _ φ (primePow_le_comap p m φ)

theorem reduceEnd_mk (m : ℕ) {T : Type u} [CommRing T] (φ : T →+* T) (x : T) :
    reduceEnd p m φ (Ideal.Quotient.mk (pI T ^ m) x) =
      Ideal.Quotient.mk (pI T ^ m) (φ x) := by rfl

section Finite

variable (C : DiagonalChart f) (a m : ℕ)
local notation "T" => completedPD p N C a
local notation "Q" => finitePDQuotient p N m (ordinaryPDAlgebra C a)

/-- Reduction from the completion to the ordinary quotient. -/
@[expose] def projectPD : T →+* Q :=
  (precisionEquiv p N C a m).symm.toRingEquiv.toRingHom.comp (primePowerClass p m T)

theorem projectPD_surjective : Function.Surjective (projectPD p N C a m) :=
  (precisionEquiv p N C a m).symm.surjective.comp Ideal.Quotient.mk_surjective

theorem projectPD_apply (x : ordinaryPDAlgebra C a) :
    projectPD p N C a m (toCompletedPD p N C a x) = Ideal.Quotient.mk (pI (ordinaryPDAlgebra C a) ^ m) x :=
  precisionEquiv_symm_apply p N C a m x

theorem projectPD_scalar (s : S) :
    projectPD p N C a m (algebraMap S T s) = algebraMap (R m) Q (red m s) :=
  (precisionEquiv p N C a m).symm.commutes (red m s)

/-- Paper: Complete II.3.8.2.1, p. 208. The endomorphism of the ordinary quotient
induced by the PD lift. This definition uses no marked diagram. -/
def finitePhi : Q →+* Q :=
  let e := (precisionEquiv p N C a m).toRingEquiv
  e.symm.toRingHom.comp ((reduceEnd p m (diagonalPhi p N C a)).comp e.toRingHom)

theorem finitePhi_project (x : T) :
    finitePhi p N C a m (projectPD p N C a m x) = projectPD p N C a m (diagonalPhi p N C a x) := by
  let e := precisionEquiv p N C a m
  exact congrArg (fun y => e.symm (reduceEnd p m (diagonalPhi p N C a) y))
    (e.apply_symm_apply (primePowerClass p m T x))

theorem finitePhi_scalar (s : R m) :
    finitePhi p N C a m (algebraMap (R m) Q s) =
      algebraMap (R m) Q (reduceEnd p m (basePhi p N) s) := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [reduceEnd_mk, ← projectPD_scalar, ← projectPD_scalar, finitePhi_project, diagonalPhi_scalar]

theorem finitePhi_lift : DeltaRing.IsFrobeniusLift p.val (finitePhi p N C a m) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨y, rfl⟩ := projectPD_surjective p N C a m x
  have h := map_dvd (projectPD p N C a m) ((diagonalPhi_lift p N C a).dvd_sub_pow y)
  rwa [map_natCast, map_sub, map_pow, ← finitePhi_project] at h

end Finite

section Arrows

variable (m : ℕ)

theorem precisionIso_phi (i : Index) (z : primePowerQuotient p m (completedPD p N i.1 i.2.len)) :
    ((precisionIso p N f m).hom.app i).hom (reduceEnd p m (diagonalPhi p N i.1 i.2.len) z) =
      finitePhi p N i.1 i.2.len m (((precisionIso p N f m).hom.app i).hom z) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (congrArg ((precisionIso p N f m).hom.app i).hom
    (reduceEnd_mk p m (diagonalPhi p N i.1 i.2.len) x)).trans
    (finitePhi_project p N i.1 i.2.len m x).symm

/-- The arrow of the ordinary quotient diagram on its explicit carriers. -/
@[expose] def finiteArrow {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j) :
    finitePDQuotient p N m (ordinaryPDAlgebra i.1 i.2.len) →ₐ[R m]
    finitePDQuotient p N m (ordinaryPDAlgebra j.1 j.2.len) :=
  ((finitePDQuotientAlgebras p N f m).map (X := i) (Y := j) g).hom

theorem projectPD_natural {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j) (x : completedPD p N i.1 i.2.len) :
    finiteArrow p N m g (projectPD p N i.1 i.2.len m x) =
      projectPD p N j.1 j.2.len m (completedPDMap p N (i := i) (j := j) g x) := by
  have h := (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ((precisionIso p N f m).hom.naturality g))
    (primePowerClass p m (completedPD p N i.1 i.2.len) x)).symm
  exact h

theorem finitePhi_natural {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j) (x : finitePDQuotient p N m (ordinaryPDAlgebra i.1 i.2.len)) :
    finiteArrow p N m g (finitePhi p N i.1 i.2.len m x) =
      finitePhi p N j.1 j.2.len m (finiteArrow p N m g x) := by
  obtain ⟨y, rfl⟩ := projectPD_surjective p N i.1 i.2.len m x
  rw [finitePhi_project, projectPD_natural, projectPD_natural, finitePhi_project, diagonalPhi_natural]

variable {m} {n : ℕ}

theorem projectPD_step (h : n ≤ m) (C : DiagonalChart f) (a : ℕ) (x : completedPD p N C a) :
    Ideal.Quotient.factorPow (pI (ordinaryPDAlgebra C a)) h (projectPD p N C a m x) =
      projectPD p N C a n x := by
  apply (precisionEquiv p N C a n).injective
  refine Eq.trans ?_ ((precisionEquiv p N C a n).apply_symm_apply (primePowerClass p n _ x)).symm
  refine Eq.trans ?_ (congrArg (primePowerStep p h (completedPD p N C a))
    ((precisionEquiv p N C a m).apply_symm_apply (primePowerClass p m _ x)))
  change _ = primePowerStep p h (completedPD p N C a)
    (precisionEquiv p N C a m (projectPD p N C a m x))
  generalize projectPD p N C a m x = z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

theorem finitePhi_step (h : n ≤ m) (i : Index) (x : finitePDQuotient p N m (ordinaryPDAlgebra i.1 i.2.len)) :
    Ideal.Quotient.factorPow (pI (ordinaryPDAlgebra i.1 i.2.len)) h (finitePhi p N i.1 i.2.len m x) =
      finitePhi p N i.1 i.2.len n
        (Ideal.Quotient.factorPow (pI (ordinaryPDAlgebra i.1 i.2.len)) h x) := by
  obtain ⟨y, rfl⟩ := projectPD_surjective p N i.1 i.2.len m x
  rw [finitePhi_project, projectPD_step, projectPD_step, finitePhi_project]

end Arrows

namespace MarkedFamily

variable {p N} (M : MarkedFamily p N f) (m : ℕ)

/-- Quotient of the marked δ-ring action. -/
@[expose] def quotientPhi (i : Index) : (M.quotients m).obj i →+* (M.quotients m).obj i :=
  reduceEnd p m (markedPhi (M.diagram i.1) i.2)

theorem quotientPhi_class (i : Index) (x : (M.diagram i.1).algebras.obj i.2) :
    M.quotientPhi m i (M.quotientClass m i x) =
      M.quotientClass m i ((M.diagram i.1).cosimplicialFrobenius.app i.2 x) :=
  (reduceEnd_mk p m (markedPhi (M.diagram i.1) i.2) _).trans
    (congrArg (primePowerClass p m _) (markedPhi_class (M.diagram i.1) i.2 x))

theorem quotientIso_phi (i : Index) (x : (M.quotients m).obj i) :
    ((M.quotientIso m).hom.app i).hom (M.quotientPhi m i x) =
      finitePhi p N i.1 i.2.len m (((M.quotientIso m).hom.app i).hom x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine (congrArg ((M.quotientIso m).hom.app i).hom
    (reduceEnd_mk p m (markedPhi (M.diagram i.1) i.2) y)).trans ?_
  exact (congrArg (projectPD p N i.1 i.2.len m) (M.fibreIso_phi i y)).trans
    (finitePhi_project p N i.1 i.2.len m _).symm

end MarkedFamily

open ChartThickening in
/-- Paper: Complete II.3.8.2.1, p. 208. On the closed subscheme of every
positive precision thickening the action induces absolute Frobenius. -/
theorem finitePhi_closed (C : DiagonalChart f) (a n : ℕ)
    (x : finitePDQuotient p N (n+1) (ordinaryPDAlgebra C a)) :
    levelAugmentation p N C a n (finitePhi p N C a (n+1) x) =
      levelAugmentation p N C a n x ^ p.val := by
  have h := map_dvd (levelAugmentation p N C a n) ((finitePhi_lift p N C a (n+1)).dvd_sub_pow x)
  have hz : (p.val : Finite.sections C ⧸ pI (Finite.sections C)) = 0 :=
    (map_natCast (Ideal.Quotient.mk (pI (Finite.sections C))) p.val).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  rwa [map_natCast, hz, map_sub, map_pow, zero_dvd_iff, sub_eq_zero] at h

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
