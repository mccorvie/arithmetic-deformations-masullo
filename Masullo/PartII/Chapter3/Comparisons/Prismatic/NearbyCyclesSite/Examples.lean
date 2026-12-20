module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Compatibility
public import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.Prismatic.QDeRham
import Mathlib.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.Huber.Padic.Basic
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-! # A mixed characteristic chart with a genuine adic point -/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory TauCeti Opposite

private theorem plus_padicInt (p : ℕ) [Fact p.Prime] : PlusRing p (PadicInt p) := by
  refine ⟨?_, PadicInt.isRegular_natCast_p, ?_⟩
  · rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  · exact IsIntegrallyClosedIn.of_isLocalization_of_le_nonZeroDivisors
      (powers_le_nonZeroDivisors_of_noZeroDivisors PadicInt.prime_p.ne_zero)

private theorem two_point :
    letI := DeltaRing.qDeRham 2
    Nonempty ((PowerSeries (PadicInt 2) ⧸ (Prism.qDeRham 2).ideal) →+* PadicInt 2) := by
  let := DeltaRing.qDeRham 2
  have ha : PowerSeries.HasEval (-(2 : PadicInt 2)) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    rw [norm_neg]
    exact PadicInt.not_isUnit_iff.mp (show ¬ IsUnit ((2 : ℕ) : PadicInt 2) from
      PadicInt.prime_p.not_isUnit)
  let q := PowerSeries.eval₂Hom (φ := RingHom.id (PadicInt 2)) continuous_id ha
  have hx : q PowerSeries.X = -(2 : PadicInt 2) := by
    rw [show ⇑q = _ from PowerSeries.coe_eval₂Hom _ _, PowerSeries.eval₂_X]
  refine ⟨Ideal.Quotient.lift _ q ?_⟩
  apply (show (Prism.qDeRham 2).ideal ≤ RingHom.ker q from ?_)
  rw [Prism.qDeRham_ideal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  simp [QCrys.qInteger_succ, hx]
  ring

private theorem two_nonzero :
    letI := DeltaRing.qDeRham 2
    (0 : PowerSeries (PadicInt 2)) ∉ finiteDenoms (Prism.qDeRham 2) := by
  let := DeltaRing.qDeRham 2
  let S := PowerSeries (ZMod 2)
  let f := PowerSeries.map (PadicInt.toZMod (p := 2))
  let g := algebraMap S (FractionRing S)
  have h₂ : ((2 : ℕ) : S) = 0 := by
    rw [← map_natCast (PowerSeries.C (R := ZMod 2)), ZMod.natCast_self, map_zero]
  have hn : IsNilpotent ((2 : ℕ) : FractionRing S) := by
    rw [← map_natCast g, h₂, map_zero]
    exact IsNilpotent.zero
  let o := Prism.Orientation.qDeRham 2
  have ho : f o.gen = PowerSeries.X := by
    have h : (1 : S) + 1 = 0 := by simpa only [Nat.cast_ofNat, one_add_one_eq_two] using h₂
    simp [o, Prism.Orientation.qDeRham_gen, QCrys.qInteger_succ, f, ← add_assoc, h]
  have hu : IsUnit ((g.comp f) o.gen) := by
    rw [RingHom.comp_apply, ho]
    apply isUnit_iff_ne_zero.mpr
    exact fun h => PowerSeries.X_ne_zero ((IsFractionRing.injective S (FractionRing S))
      (h.trans (map_zero g).symm))
  intro h
  exact (h _ (g.comp f) hn o hu).ne_zero (map_zero _)

/-- At p = 2 evaluate q−1 at −2 so that [2]q vanishes. The resulting
formal affine chart has plus ring ℤ₂ and an adic point valued in ℤ₂.
Its Laurent denominators avoid zero, as seen over Frac(𝔽₂⟦X⟧).
This instance of the analytic construction does not require a perfect base. -/
theorem analytic_example :
    ∃ (Q : BP.{0} 2) (Y : PadicFormalTarget Q) (U : AdicEt (eta Y)),
      (0 : Q.obj.carrier) ∉ finiteDenoms Q.obj.prism ∧
      PlusRing 2 (ULift.down U.unop).obj.obj ∧
      Nonempty ((ULift.down U.unop).obj.obj →+* PadicInt 2) ∧
      (2 : PadicInt 2) ≠ 0 ∧ ¬ IsUnit (2 : PadicInt 2) ∧
      IsHausdorff (Ideal.span {(2 : PadicInt 2)}) (PadicInt 2) := by
  let := DeltaRing.qDeRham 2
  let Q : BP.{0} 2 := ⟨PrismCat.of (Prism.qDeRham 2), Prism.isBounded_qDeRham⟩
  let R := Q.obj.carrier ⧸ Q.obj.prism.ideal
  obtain ⟨f⟩ := two_point
  let : Algebra R (PadicInt 2) := f.toAlgebra
  let S := CommAlgCat.of R (PadicInt 2)
  let Y := (models Q).obj (op S)
  have h := plus_padicInt 2
  have hu := eta_basis_of_plusRing Q Y S h (𝟙 Y) (fun n =>
    AlgebraicGeometry.IsOpenImmersion.of_isIso (𝟙 (Y.level n)))
  let U : (eta Y).basis.FullSubcategory := ⟨_, hu⟩
  refine ⟨Q, Y, op (AsSmall.up.obj U), two_nonzero, h, ⟨RingHom.id _⟩, ?_, ?_, ?_⟩
  · exact_mod_cast (PadicInt.prime_p (p := 2)).ne_zero
  · exact_mod_cast (PadicInt.prime_p (p := 2)).not_isUnit
  · have := h.1
    simpa only [Nat.cast_ofNat] using
      (inferInstance : IsHausdorff (Ideal.span {((2 : ℕ) : PadicInt 2)}) (PadicInt 2))

end Masullo.Foundations.PrismaticSite
