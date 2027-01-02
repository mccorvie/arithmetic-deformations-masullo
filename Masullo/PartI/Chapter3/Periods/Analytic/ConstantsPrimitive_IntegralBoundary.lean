module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FixedComparison

/-!
# Boundary maps for the integral Artin–Schreier sequences

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Record the two exactness identities and the compatibility of the
connecting maps when the denominator is increased. These properties
can be transported across different cohomology models.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

universe u v u' v'

variable {X : ℤ → Type u} {Y : ℤ → Type v}
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]


/-- The portion of the long exact sequences used in prime comparison.
The parameter m in the transition indexes the increase of denominator. -/
@[expose] def integralBoundary (a : ∀ i, ℕ → X i → Y i)
    (b : ∀ i, ℕ → Y i → Y i) (t : ∀ i, ℕ → Y i → Y i) : Prop :=
  ∃ δ : ∀ i, ℕ → Y (i - 1) → X i,
    (∀ i n m z, δ i (n + m) (t (i - 1) m z) = δ i n z) ∧
    (∀ i n z, δ i n (b (i - 1) n z) = 0) ∧
    (∀ i n x, a i n x = 0 → ∃ z, δ i n z = x) ∧
    (∀ i n y, b i n y = 0 → ∃ x, a i n x = y)

theorem integralBoundary.of_equiv
    {X' : ℤ → Type u'} {Y' : ℤ → Type v'}
    [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (Y' i)]
    {a : ∀ i, ℕ → X i → Y i} {b t : ∀ i, ℕ → Y i → Y i}
    {a' : ∀ i, ℕ → X' i → Y' i} {b' t' : ∀ i, ℕ → Y' i → Y' i}
    (e : ∀ i, X i ≃+ X' i) (d : ∀ i, Y i ≃+ Y' i)
    (ha : ∀ i n x, d i (a i n x) = a' i n (e i x))
    (hb : ∀ i n y, d i (b i n y) = b' i n (d i y))
    (ht : ∀ i m z, d i (t i m z) = t' i m (d i z))
    (h : integralBoundary a b t) : integralBoundary a' b' t' := by
  obtain ⟨δ,hw,hz,he,hk⟩ := h
  refine ⟨fun i n z => e i (δ i n ((d (i - 1)).symm z)),?_,?_,?_,?_⟩
  · intro i n m z
    obtain ⟨u,rfl⟩ := (d (i - 1)).surjective z
    dsimp only
    rw [← ht, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, hw]
  · intro i n z
    obtain ⟨u,rfl⟩ := (d (i - 1)).surjective z
    dsimp only
    rw [← hb, AddEquiv.symm_apply_apply, hz, map_zero]
  · intro i n x hx
    obtain ⟨u,rfl⟩ := (e i).surjective x
    obtain ⟨z,hz⟩ := he i n u ((d i).injective (by rw [ha, hx, map_zero]))
    exact ⟨d (i - 1) z,by dsimp only; rw [AddEquiv.symm_apply_apply, hz]⟩
  · intro i n y hy
    obtain ⟨z,rfl⟩ := (d i).surjective y
    obtain ⟨x,hx⟩ := hk i n z ((d i).injective (by rw [hb, hy, map_zero]))
    exact ⟨e i x,by rw [← ha, hx]⟩

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
