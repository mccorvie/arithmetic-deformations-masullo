module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineTower
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBase
public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBAffineEtaleComparison_Descent
public import Masullo.PartII.Chapter3.PrimewiseComparison.Frob
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Inverse

/-!
# Frobenius on the completed ordinary diagonals

Complete II.3.8.2.1, pp. 208–209. The polynomial prescription is made before
choosing any marked family. The variable is unraised. Its Frobenius is the
marked lift, so applying Frobenius to the lift itself raises it once more.
-/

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

/-- Paper: Complete II.3.8.2.1, p. 208. The Frobenius of the coefficient prism. -/
def basePhi : S →+* S :=
  letI := (crystallineBase_prism p N (crystallineBasePowers p N)).choose
  DeltaRing.frobenius p.val S

theorem basePhi_mk (b : B) :
    basePhi p N (Ideal.Quotient.mk IB b) = Ideal.Quotient.mk IB (completedFrobenius p N b) :=
  ((crystallineBase_prism p N (crystallineBasePowers p N)).choose_spec.choose_spec.2.2.2.1 b).symm

theorem basePhi_lift : DeltaRing.IsFrobeniusLift p.val (basePhi p N) :=
  letI := (crystallineBase_prism p N (crystallineBasePowers p N)).choose
  DeltaRing.isFrobeniusLift_frobenius p.val S

section Completed

variable [Smooth f] (C : DiagonalChart f) (n : ℕ)
local notation "T" => completedPD p N C n
local notation "ι" => algebraMap S T

private theorem polynomial_constant (s : A₀) :
    completedPolynomial p C n (MvPolynomial.C s) = ι (ρ s) :=
  (congrArg (toCompletedPD p N C n)
    (RingHom.congr_fun (C.pdEnvelope n).algebraMap_comp s)).trans (toCompletedPD_scalar p N C n s)

private def prescription : MvPolynomial (Fin (n+1) × C.V) A₀ →+* T :=
  MvPolynomial.eval₂Hom ((ι).comp ((basePhi p N).comp (ρ)))
    (fun v => completedVariable p N C n v ^ p.val)

private theorem existsPhi :
    ∃ φ : T →+* T, DeltaRing.IsFrobeniusLift p.val φ ∧
      φ.comp (completedPolynomial p C n) = prescription p N C n ∧
      (C.pdEnvelope n).object.ideal.map (φ.comp (toCompletedPD p N C n)) ≤ pI T := by
  apply pdEnvelope_frobenius (C.pdEnvelope n) (completedPD_regular p N C n)
  apply frobenius_congruence (completedPolynomial p C n) (prescription p N C n)
  · intro s
    have h := map_dvd (ι) ((basePhi_lift p N).dvd_sub_pow (ρ s))
    rw [map_natCast, map_sub, map_pow] at h
    have e : prescription p N C n (MvPolynomial.C s) = ι (basePhi p N (ρ s)) :=
      MvPolynomial.eval₂Hom_C _ _ _
    erw [polynomial_constant p N C n s, e]
    exact h
  · intro v
    have e : prescription p N C n (MvPolynomial.X v) =
        completedPolynomial p C n (MvPolynomial.X v) ^ p.val :=
      MvPolynomial.eval₂Hom_X' _ _ _
    erw [e, sub_self]
    exact dvd_zero _

/-- Paper: Complete II.3.8.2.1, p. 208. Extend coefficient Frobenius and the toric
power substitution by the PD envelope property and completion. -/
def diagonalPhi : T →+* T := (existsPhi p N C n).choose

theorem diagonalPhi_lift : DeltaRing.IsFrobeniusLift p.val (diagonalPhi p N C n) :=
  (existsPhi p N C n).choose_spec.1

theorem diagonalPhi_ideal :
    (C.pdEnvelope n).object.ideal.map
      ((diagonalPhi p N C n).comp (toCompletedPD p N C n)) ≤ pI T :=
  (existsPhi p N C n).choose_spec.2.2

theorem diagonalPhi_variable (v : Fin (n+1) × C.V) :
    diagonalPhi p N C n (completedVariable p N C n v) = completedVariable p N C n v ^ p.val :=
  (RingHom.congr_fun (existsPhi p N C n).choose_spec.2.1 (MvPolynomial.X v)).trans
    (MvPolynomial.eval₂Hom_X' _ _ _)

theorem diagonalPhi_scalar (s : S) :
    diagonalPhi p N C n (ι s) = ι (basePhi p N s) := by
  refine RingHom.congr_fun (baseHom_ext p N (completedPD_complete p C n)
    (g := (diagonalPhi p N C n).comp (ι)) (h := (ι).comp (basePhi p N)) fun b => ?_) s
  refine (congrArg (diagonalPhi p N C n) (polynomial_constant p N C n b).symm).trans ?_
  exact (RingHom.congr_fun (existsPhi p N C n).choose_spec.2.1 (MvPolynomial.C b)).trans
    (MvPolynomial.eval₂Hom_C _ _ _)

/-- Uniqueness for semilinear maps. The base endomorphism need not be invertible. -/
theorem diagonal_ext {U : Type u} [CommRing U] (hu : IsAdicComplete (pI U) U)
    (hr : IsLeftRegular (p.val : U)) {g h : T →+* U}
    (hs : ∀ s : S, g (ι s) = h (ι s))
    (hx : ∀ v, g (completedVariable p N C n v) = h (completedVariable p N C n v)) : g = h := by
  refine completedPDHom_ext p C n hu hr (fun b => ?_) hx
  exact (congrArg g (polynomial_constant p N C n b)).trans
    ((hs _).trans (congrArg h (polynomial_constant p N C n b)).symm)

theorem diagonalPhi_natural {i j : Index} (g : i ⟶ j) (x : completedPD p N i.1 i.2.len) :
    completedPDMap p N g (diagonalPhi p N i.1 i.2.len x) =
      diagonalPhi p N j.1 j.2.len (completedPDMap p N g x) := by
  let k := completedPDMap p N g
  refine RingHom.congr_fun (diagonal_ext p N i.1 i.2.len (completedPD_complete p j.1 j.2.len)
    (completedPD_regular p N j.1 j.2.len)
    (g := k.toRingHom.comp (diagonalPhi p N i.1 i.2.len))
    (h := (diagonalPhi p N j.1 j.2.len).comp k.toRingHom) (fun s => ?_) fun v => ?_) x
  · exact (congrArg k (diagonalPhi_scalar p N i.1 i.2.len s)).trans
      ((k.commutes _).trans ((congrArg (diagonalPhi p N j.1 j.2.len) (k.commutes s)).trans
        (diagonalPhi_scalar p N j.1 j.2.len s)).symm)
  · have hv : k (completedVariable p N i.1 i.2.len v) =
        completedVariable p N j.1 j.2.len (movedVariable g v) :=
      completedPDAlgebras_variable p N g v
    exact (congrArg k (diagonalPhi_variable p N i.1 i.2.len v)).trans
      ((map_pow k _ _).trans ((congrArg (· ^ p.val) hv).trans
        ((congrArg (diagonalPhi p N j.1 j.2.len) hv).trans
          (diagonalPhi_variable p N j.1 j.2.len _)).symm))

end Completed

section MarkedAction

variable {p N} [Smooth f] {C : DiagonalChart f}
  (D : MarkedDiagram N (Finite.chart N C) p) (a : SimplexCategory)

local notation "U" => D.algebras.obj a

private theorem stable :
    Ideal.map (algebraMap B U) IB ≤ (Ideal.map (algebraMap B U) IB).comap (@DeltaRing.frobenius p.val U _ _ (D.point a).delta) := by
  have h : IB ≤ (IB).comap (completedFrobenius p N) := by
    intro b hb
    change completedFrobenius p N b ∈ IB
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← basePhi_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map,
    show (@DeltaRing.frobenius p.val U _ _ (D.point a).delta).comp (algebraMap B U) = (algebraMap B U).comp (completedFrobenius p N) from
      RingHom.ext (D.frobenius_algebraMap a), ← Ideal.map_map]
  exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr h)

/-- The actual marked δ-ring Frobenius descends modulo the extended ideal of the base. -/
def markedPhi : markedTerm D a →+* markedTerm D a :=
  Ideal.quotientMap _ (@DeltaRing.frobenius p.val U _ _ (D.point a).delta) (stable D a)

theorem markedPhi_class (x : U) :
    markedPhi D a (markedClass D a x) = markedClass D a ((@DeltaRing.frobenius p.val U _ _ (D.point a).delta) x) := by rfl

theorem markedPhi_scalar (s : S) :
    markedPhi D a (algebraMap S (markedTerm D a) s) =
      algebraMap S (markedTerm D a) (basePhi p N s) := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [basePhi_mk]
  exact congrArg (markedClass D a) (D.frobenius_algebraMap a b)

theorem markedPhi_variable (hD : D.IsAdamsDiagonal) (v : Fin (a.len+1) × C.V) :
    markedPhi D a (markedClass D a (D.polynomialMap hD a (MvPolynomial.X v))) =
      markedClass D a (D.lift a v) := by
  rw [markedPhi_class, CrystallineTarget.polynomial_frobenius D hD a v,
    map_pow, markedClass_lift D hD]

/-- Paper: Complete II.3.8.2.1, p. 208. The marked and PD actions agree by
uniqueness on coefficients and unraised variables in the torsion-free completion. -/
theorem markedTermEquiv_phi (hD : D.IsAdamsDiagonal) (x : markedTerm D a) :
    markedTermEquiv D hD a (markedPhi D a x) =
      diagonalPhi p N C a.len (markedTermEquiv D hD a x) := by
  let e := markedTermEquiv D hD a
  let g := e.toRingEquiv.toRingHom.comp ((markedPhi D a).comp e.symm.toRingEquiv.toRingHom)
  have hg : g = diagonalPhi p N C a.len := by
    refine diagonal_ext p N C a.len (completedPD_complete p C a.len)
      (completedPD_regular p N C a.len) (fun s => ?_) fun v => ?_
    · exact (congrArg (fun t => e (markedPhi D a t)) (e.symm.commutes s)).trans
        ((congrArg e (markedPhi_scalar D a s)).trans
          ((e.commutes _).trans (diagonalPhi_scalar p N C a.len s).symm))
    · exact (congrArg (fun t => e (markedPhi D a t))
        (markedTermEquiv_symm_variable D hD a v)).trans
        ((congrArg e (markedPhi_variable D a hD v)).trans
          ((markedTermEquiv_lift D hD a v).trans (diagonalPhi_variable p N C a.len v).symm))
  exact (congrArg (fun t => e (markedPhi D a t)) (e.symm_apply_apply x)).symm.trans
    (RingHom.congr_fun hg (e x))

theorem MarkedFamily.fibreIso_phi (M : MarkedFamily p N f) (i : Index) (x : M.fibre.obj i) :
    (M.fibreIso.hom.app i).hom (markedPhi (M.diagram i.1) i.2 x) =
      diagonalPhi p N i.1 i.2.len ((M.fibreIso.hom.app i).hom x) :=
  markedTermEquiv_phi _ _ (M.adams i.1) x

end MarkedAction

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
