module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreExtension
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreTensor
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Integral.Pi
import TauCeti.Topology.Algebra.Valued.NormedValued

/-!
# Why the system on an André overlap needs a finiteness hypothesis

The diagonal argument for Complete I.3.5.3.1 uses finitely many rows. For
the proposed extension to arbitrary rows, take the inclusion of pairs of
eventually equal sequences into all pairs. The two coordinate projections
can be made to fix any finite family in the base. The system below would
force a single pair in the base to distinguish the coordinates everywhere.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open Filter TauCeti TauCeti.Perfectoid
open scoped nonZeroDivisors

section Flatness

variable {A T : Type} [CommRing A] [CommRing T]

-- The maps back to the base only have to fix each scalar eventually.
private theorem flat_of_approximations (g : A →+* T) (s : ℕ → Fin 2 → T →+* A)
    (w : Fin 2 → T) (hs : ∀ a, ∀ᶠ n in atTop, ∀ j, s n j (g a) = a)
    (hw : ∀ n x, x = ∑ j, g (s n j x) * w j) :
    g.FaithfullyFlat := by
  let _ := g.toAlgebra
  apply (Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top A T).mpr
  constructor
  · apply Module.Flat.of_forall_isTrivialRelation
    intro l a x hx
    have hfix : ∀ᶠ n in atTop, ∀ i, ∀ j, s n j (g (a i)) = a i :=
      eventually_all.mpr fun i => hs (a i)
    obtain ⟨n, hn⟩ := hfix.exists
    refine ⟨2, fun i j => s n j (x i), w, fun i => hw n (x i), fun j => ?_⟩
    have h := congrArg (s n j) hx
    simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_sum, map_mul, hn,
      map_zero] using h
  · intro J hJ
    have hmem (x : T) (hx : x ∈ J • (⊤ : Submodule A T)) :
        ∀ᶠ n in atTop, s n 0 x ∈ J := by
      refine Submodule.smul_induction_on (p := fun y => ∀ᶠ n in atTop, s n 0 y ∈ J) hx ?_ ?_
      · intro a ha y _
        refine (hs a).mono fun n hn => ?_
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, hn]
        exact Ideal.mul_mem_right _ _ ha
      · intro x y hx hy
        exact (hx.and hy).mono fun n hn => by rw [map_add]; exact J.add_mem hn.1 hn.2
    obtain ⟨n, hn⟩ := (hmem 1 (by rw [hJ]; exact Submodule.mem_top)).exists
    rw [map_one] at hn
    exact (Ideal.eq_top_iff_one _).mpr hn

end Flatness

section Sequences

variable (R : Type) [CommRing R]

private def tailRing : Subring (ℕ → Fin 2 → R) where
  carrier := {x | ∀ᶠ k in atTop, ∀ i j, x k i = x k j}
  one_mem' := Eventually.of_forall fun _ _ _ => rfl
  zero_mem' := Eventually.of_forall fun _ _ _ => rfl
  add_mem' := fun hx hy => (hx.and hy).mono fun _ h i j => congrArg₂ (· + ·) (h.1 i j) (h.2 i j)
  mul_mem' := fun hx hy => (hx.and hy).mono fun _ h i j => congrArg₂ (· * ·) (h.1 i j) (h.2 i j)
  neg_mem' := fun hx => hx.mono fun _ h i j => congrArg Neg.neg (h i j)

-- Keep the initial segment, and copy column j to both columns on the tail.
private def copyTail (n : ℕ) (j : Fin 2) : (ℕ → Fin 2 → R) →+* tailRing R where
  toFun x := ⟨fun k i => x k (if k < n then i else j),
    (eventually_ge_atTop n).mono fun _ h _ _ => by simp only [ite_eq_right (not_lt.mpr h)]⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def column (j : Fin 2) : ℕ → Fin 2 → R :=
  fun _ i => if j = i then 1 else 0

private theorem copyTail_fixes (a : tailRing R) :
    ∀ᶠ n in atTop, ∀ j, copyTail R n j a.val = a := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 a.property
  refine (eventually_ge_atTop N).mono fun n hn j => Subtype.ext ?_
  funext k i
  change a.val k (if k < n then i else j) = a.val k i
  split
  · rfl
  · exact hN k (hn.trans (le_of_not_gt ‹_›)) j i

private theorem copyTail_decomposition (n : ℕ) (x : ℕ → Fin 2 → R) :
    x = ∑ j, (tailRing R).subtype (copyTail R n j x) * column R j := by
  funext k i
  simp only [Finset.sum_apply, Pi.mul_apply, column, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change x k i = x k (if k < n then i else i)
  rw [ite_self]

private theorem tailRing_flat (p : ℕ) :
    (ModP.map p (tailRing R).subtype).FaithfullyFlat := by
  let m := Ideal.Quotient.mk (Ideal.span {(p : ℕ → Fin 2 → R)})
  apply flat_of_approximations _ (fun n j => ModP.map p (copyTail R n j))
    (fun j => m (column R j))
  · intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine (copyTail_fixes R x).mono fun n hn j => ?_
    rw [ModP.map_mk, ModP.map_mk, Subring.subtype_apply, hn]
  · intro n y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    simpa only [ModP.map_mk, map_sum, map_mul, m] using
      congrArg m (copyTail_decomposition R n x)

variable {p : ℕ} [hp : Fact p.Prime]

private theorem tailRing_cover [IsIntegralPerfectoid p R] (hr : (p : R) ∈ R⁰) :
    Cover p (tailRing R).subtype := by
  refine ⟨inferInstance, mem_nonZeroDivisors_iff_left.mpr ?_, tailRing_flat R p⟩
  intro x hx
  funext k i
  apply mem_nonZeroDivisors_iff_left.mp hr
  exact congrFun (congrFun hx k) i

private def row (n : ℕ) : ℕ → Fin 2 → R :=
  fun k _ => if k = n then 1 else 0

private theorem row_mem (n : ℕ) (x : ℕ → Fin 2 → R) : row R n * x ∈ tailRing R := by
  refine (eventually_gt_atTop n).mono fun k hk i j => ?_
  simp only [Pi.mul_apply, row, ite_eq_right hk.ne', zero_mul]

-- Each row and each target has finite support, so both come from the base.
private theorem row_equation (p n : ℕ) :
    Overlap.left p (tailRing R).subtype (row R n) *
      Overlap.right p (tailRing R).subtype (column R 0) =
    Overlap.left p (tailRing R).subtype (row R n * column R 0) := by
  have hr : row R n ∈ tailRing R := by simpa only [mul_one] using row_mem R n 1
  have he := Overlap.agree p (tailRing R).subtype ⟨row R n, hr⟩
  have hb := Overlap.agree p (tailRing R).subtype ⟨_, row_mem R n (column R 0)⟩
  simp only [Subring.subtype_apply] at he hb
  rw [he, ← map_mul, hb]

private theorem no_solution {π : R} (hπ : ¬IsUnit π) (x : tailRing R)
    (hx : ∀ n, (fun (_ : ℕ) (_ : Fin 2) => π) ∣
      row R n * x.val - row R n * column R 0) : False := by
  obtain ⟨n, hn⟩ := x.property.exists
  obtain ⟨y, hy⟩ := hx n
  have h0 := congrFun (congrFun hy n) 0
  have h1 := congrFun (congrFun hy n) 1
  simp only [Pi.sub_apply, Pi.mul_apply, row, column, ite_true, one_mul,
    ite_eq_right (zero_ne_one : (0 : Fin 2) ≠ 1), sub_zero] at h0 h1
  apply hπ
  apply isUnit_of_dvd_one
  refine ⟨y n 1 - y n 0, ?_⟩
  rw [mul_sub, ← h0, ← h1, hn 0 1, sub_sub_cancel]

end Sequences

section Coefficients

open scoped NormedField Valued

private theorem coefficient_ring (p : ℕ) [hp : Fact p.Prime] (C : Type)
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p] C] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsIntegralPerfectoid p R) (π : R),
      (p : R) ∈ R⁰ ∧ π ^ p = p ∧ ¬IsUnit π := by
  have hnorm : ‖(p : C)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] C), norm_algebraMap', Padic.norm_p]
  have hpos : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let _ : IsAbsolutelyIntegrallyClosed 𝒪[C] := .of_isIntegrallyClosed_of_isAlgClosed C
  let _ : IsAdicComplete (Ideal.span {(p : 𝒪[C])}) 𝒪[C] :=
    (Valuation.integer.integers (NormedField.valuation (K := C))).isAdicComplete_span_singleton
      (by rw [map_natCast, hnorm]; exact inv_lt_one_of_one_lt₀ hpos)
  obtain ⟨π, hπ⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (p : 𝒪[C]) hp.out.pos
  refine ⟨𝒪[C], inferInstance, inferInstance, π, mem_nonZeroDivisors_of_ne_zero ?_, hπ, ?_⟩
  · intro hz
    have he := congrArg (algebraMap 𝒪[C] C) hz
    rw [map_natCast, map_zero] at he
    rw [he, norm_zero] at hnorm
    exact (inv_pos.mpr (zero_lt_one.trans hpos)).ne hnorm
  · intro hu
    exact IsIntegralPerfectoid.not_isUnit_natCast (p := p) (A := 𝒪[C]) (hπ ▸ hu.pow p)

end Coefficients

/-- A countable family with one unknown satisfies the overlap equations exactly
but has no simultaneous solution over the base even modulo the root of `p`.
This tests the arbitrary-row generalization of the finite diagonal argument. -/
theorem exists_countable_overlap_counterexample (p : ℕ) [Fact p.Prime] (M : ℕ) :
    ∃ (A T : Type) (_ : CommRing A) (_ : CommRing T) (f : A →+* T) (π : A)
      (V : ℕ → Unit → T) (b : ℕ → T) (t : Unit → T),
      Cover p f ∧ π ^ p = p ∧
      (∀ i, (p : Overlap p f) ^ M * Overlap.left p f (f π) ∣
        (∑ k, Overlap.left p f (V i k) * Overlap.right p f (t k)) - Overlap.left p f (b i)) ∧
      ¬∃ z : Unit → A, ∀ i, (p : T) ^ M * f π ∣ (∑ k, V i k * f (z k)) - b i := by
  obtain ⟨R, _, _, π, hr, hpow, hu⟩ := coefficient_ring p ℂ_[p]
  let a : tailRing R := ⟨fun _ _ => π, Eventually.of_forall fun _ _ _ => rfl⟩
  refine ⟨tailRing R, ℕ → Fin 2 → R, inferInstance, inferInstance, (tailRing R).subtype, a,
    fun n _ => row R n, fun n => row R n * column R 0, fun _ => column R 0,
    tailRing_cover R hr, ?_, ?_, ?_⟩
  · apply Subtype.ext
    funext k i
    exact hpow
  · intro i
    rw [Fintype.sum_unique, row_equation, sub_self]
    exact dvd_zero _
  · rintro ⟨z, hz⟩
    apply no_solution R hu (z ())
    intro n
    have h := dvd_of_mul_left_dvd (hz n)
    rw [Fintype.sum_unique] at h
    exact h

end Masullo.Foundations.PrismaticSite.AOmega.Andre
