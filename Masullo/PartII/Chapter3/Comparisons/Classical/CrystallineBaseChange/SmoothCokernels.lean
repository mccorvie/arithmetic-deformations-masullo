module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.FlatChange
public import TauCeti.RingTheory.Prismatic.Crystalline
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.SmoothFlat
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Smooth
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.RingTheory.Prismatic.Orientation
import TauCeti.RingTheory.WittVector.AdicLift

/-! Complete II.3.8.2.5, p. 208. The closed fibre of the Čech–Alexander
complex of a smooth algebra over an arbitrary crystalline prism has flat terms
and flat cokernels. For a polynomial algebra the complex comes by change of
prism from the ring of Witt vectors of the prime field, whose residue ring is a
field. The general case follows by étale coordinates and a Zariski cover. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.FlatCokernels

open CategoryTheory TauCeti DeltaRing EtaleModel
open Masullo.ADIV.Interpolation.CrystallinePullback
open scoped Simplicial TensorProduct

universe u

section PrimeField

variable (p : ℕ) [Fact p.Prime]

private theorem residue_map (A : Type u) [CommRing A] (h : (p : A) = 0) :
    Nonempty (ULift.{u} (ZMod p) →+* A) := by
  let f : ℤ ⧸ Ideal.span {(p : ℤ)} →+* A := Ideal.Quotient.lift _ (Int.castRingHom A) (by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    simp [h])
  exact ⟨(f.comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom).comp ULift.ringEquiv.toRingHom⟩

/-- The Witt vectors of the prime field map to every crystalline prism, and the
map respects the δ-structures. -/
private theorem exists_scalar {T : Type u} [CommRing T] [DeltaRing p T] {P : Prism p T}
    (hP : P.IsCrystalline) : ∃ b : WittVector p (ULift.{u} (ZMod p)) →+* T, IsDeltaMap p b := by
  let I := Ideal.span {(p : T)}
  have : IsAdicComplete I T := hP.isAdicComplete
  have hp : (p : T) ∈ I := Ideal.mem_span_singleton_self _
  obtain ⟨φ⟩ := residue_map p (T ⧸ I)
    ((map_natCast (Ideal.Quotient.mk I) p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hp))
  let b := TauCeti.WittVector.adicLift I φ
  refine ⟨b, (isDeltaMap_iff_comp_frobenius hP.isRegular_natCast b).mpr ?_⟩
  apply TauCeti.WittVector.eq_of_mk_comp_eq hp
  ext x
  have h (y : T) : Ideal.Quotient.mk I (DeltaRing.frobenius p T y) = Ideal.Quotient.mk I y ^ p := by
    rw [← map_pow, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact Ideal.mem_span_singleton.mpr (DeltaRing.natCast_dvd_frobenius_sub_pow y)
  simp only [RingHom.comp_apply]
  rw [h, frobenius_wittVector, TauCeti.WittVector.mk_adicLift, TauCeti.WittVector.mk_adicLift,
    WittVector.coeff_frobenius_charP, map_pow]

private theorem residue_flat (M : Type u) [AddCommGroup M]
    [Module (WittVector p (ULift.{u} (ZMod p)) ⧸ (Prism.wittVector (p := p) (k := ULift.{u} (ZMod p))).ideal) M] :
    Module.Flat (WittVector p (ULift.{u} (ZMod p)) ⧸ (Prism.wittVector (p := p) (k := ULift.{u} (ZMod p))).ideal) M := by
  have hm : (Prism.wittVector (p := p) (k := ULift.{u} (ZMod p))).ideal.IsMaximal := by
    rw [Prism.wittVector_ideal, ← WittVector.ker_constantCoeff]
    exact RingHom.ker_isMaximal_of_surjective _ (WittVector.constantCoeff_surjective p)
  let := Ideal.Quotient.field (Prism.wittVector (p := p) (k := ULift.{u} (ZMod p))).ideal
  exact Module.Flat.of_free

end PrimeField

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {P : Prism p.val T}

private theorem flat_of_etale {A B : Type u} [CommRing A] [CommRing B] {f : A →+* B} (h : f.Etale) :
    f.Flat := by
  algebraize [f]
  exact (inferInstance : Module.Flat A B)

/-- Polynomial algebras: the family is a base change from the Witt vectors. -/
private theorem polynomial_flat (hP : P.IsCrystalline) (n : ℕ) :
    ∃ (I : Type u) (v : I → CommAlgCat.of (T ⧸ P.ideal) (MvPolynomial (Fin n) (T ⧸ P.ideal)))
      (E : Family p v), Flat P.ideal E.rings := by
  let T₀ := WittVector p.val (ULift.{u} (ZMod p.val))
  let P₀ : Prism p.val T₀ := Prism.wittVector
  have hP₀ : P₀.IsCrystalline := Prism.isCrystalline_wittVector
  obtain ⟨b, hb⟩ := exists_scalar.{u} p.val hP
  have hi : P₀.ideal.map b = P.ideal := by
    rw [P₀.isCrystalline_iff.mp hP₀, P.isCrystalline_iff.mp hP, Ideal.map_span,
      Set.image_singleton, map_natCast]
  let ρ := Ideal.quotientMap P.ideal b (Ideal.map_le_iff_le_comap.mp hi.le)
  let R₀ := CommAlgCat.of (T₀ ⧸ P₀.ideal) (MvPolynomial (Fin n) (T₀ ⧸ P₀.ideal))
  let Y := CommAlgCat.of (T ⧸ P.ideal) (MvPolynomial (Fin n) (T ⧸ P.ideal))
  obtain ⟨F⟩ := Change.of_tensor (p := p) hb hi ρ (fun _ => rfl) R₀ Y
    (letI := ρ.toAlgebra; (MvPolynomial.algebraTensorAlgEquiv _ _).symm)
  have : Algebra.Smooth (T₀ ⧸ P₀.ideal) R₀ :=
    inferInstanceAs (Algebra.Smooth (T₀ ⧸ P₀.ideal) (MvPolynomial (Fin n) (T₀ ⧸ P₀.ideal)))
  obtain ⟨s, D, _, hD⟩ := smooth_family p (Prism.Orientation.crystalline hP₀)
    Prism.isBounded_wittVector R₀
  have hr (a) : letI := b.toAlgebra; IsRegular (p.val : T ⊗[T₀] (D.atDeg a).ring) := by
    let := b.toAlgebra
    have := hD a
    have : Module.Flat T (T ⊗[T₀] (D.atDeg a).ring) := inferInstance
    have h := IsSMulRegular.of_flat (S := T ⊗[T₀] (D.atDeg a).ring)
      (x := (p.val : T)) hP.isRegular_natCast.left
    rw [map_natCast] at h
    exact ⟨h, fun x y hxy => h (by simpa only [smul_eq_mul, mul_comm] using hxy)⟩
  obtain ⟨E, i, hi', hn, hE⟩ := TensorModel.exists_family F (P.isCrystalline_iff.mp hP) D hr
  exact ⟨_, _, E, flat_change F D E i hi' hn hE
    ⟨fun _ => residue_flat p.val _, fun _ => residue_flat p.val _⟩⟩

/-- Paper: Complete Theorem II.3.8.2.5, p. 208. Over an arbitrary crystalline
prism, the closed fibre of a Čech–Alexander family of a smooth algebra has flat
terms and flat cokernels as soon as its terms are flat. -/
theorem flat_smooth (hP : P.IsCrystalline) (R : CommAlgCat.{u} (T ⧸ P.ideal))
    [Algebra.Smooth (T ⧸ P.ideal) R] {I : Type u} {v : I → R} (D : Family p v)
    (hD : ∀ a, Module.Flat (T ⧸ P.ideal) (Fibre P.ideal (D.rings.obj a))) :
    Flat P.ideal D.rings := by
  have hI := P.isCrystalline_iff.mp hP
  obtain ⟨s, hs, h⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth (T ⧸ P.ideal) R
  refine flat_of_cover s hs D hD fun r => ?_
  let R' := CommAlgCat.of (T ⧸ P.ideal) (Localization.Away r.val)
  let w : R ⟶ R' := CommAlgCat.ofHom (IsScalarTower.toAlgHom (T ⧸ P.ideal) R (Localization.Away r.val))
  have hw : w.hom.toRingHom.Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway r.val)
  obtain ⟨E, τ, hE⟩ := EtaleModel.exists_family hI w hw D
  refine ⟨_, _, E, τ, fun a => (hE a).2, ?_⟩
  have hf : w.hom.toRingHom.Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat _ (Submonoid.powers r.val))
  obtain ⟨n, g, hg, hge⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial
    (RingHom.isStandardSmooth_algebraMap.mpr (h r.val r.property))
  obtain ⟨J, x, E₀, hE₀⟩ := polynomial_flat hP n
  let g' : CommAlgCat.of (T ⧸ P.ideal) (MvPolynomial (Fin n) (T ⧸ P.ideal)) ⟶ R' :=
    CommAlgCat.ofHom { g with commutes' := fun a => RingHom.congr_fun hg a }
  obtain ⟨E₁, σ, hσ⟩ := EtaleModel.exists_family hI g' hge E₀
  have h₁ : Flat P.ideal E₁.rings := flat_etale g' (flat_of_etale hge) E₀ E₁ σ (fun a => (hσ a).2) hE₀
  exact flat_of_family E E₁ (terms_flat w hf D E τ (fun a => (hE a).2) hD) h₁

end Masullo.ADIV.PrimeComparison.FlatCokernels
