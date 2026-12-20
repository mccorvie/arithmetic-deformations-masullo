module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Points

/-! A test for injectivity on the chart, after clearing the denominators of a pure
tensor and using the fact that the parameter acts by zero on the fibre. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
open CategoryTheory AlgebraicTopology ADII.Hab ADII.Hab.TangentNerve
open ADII.Hab.PowerDescent KaehlerDifferential
open scoped TensorProduct Simplicial ChangeOfRings

section
variable {A V : Type} [CommRing A] [CommRing V] [Algebra A V] {G : ADIV.AllOrders.Prism A}
  (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val)) (g : V →+* Coeff n M)
local notation "D" => Coeff n M

private theorem unit_value (X : ModuleCat.{0} V) (b : V) (z : X) :
    letI := g.toAlgebra
    (1 : D) ⊗ₜ[V] (b • z) = g b • ((1 : D) ⊗ₜ[V] z) := by
  let := g.toAlgebra
  exact map_smul ((ModuleCat.extendRestrictScalarsAdj g).unit.app X).hom b z

private theorem clear_fibre (hg : g.comp (algebraMap A V) = toCoeff n M)
    (X : ModuleCat.{0} V) (x : (ModuleCat.extendScalars g).obj X) :
    ∃ c : V, IsUnit (g c) ∧ ∃ z : X, g c • x = (1 : D) ⊗ₜ[V,g] z := by
  let := g.toAlgebra
  have he (a : A) : g (algebraMap A V a) = toCoeff n M a := RingHom.congr_fun hg a
  change D ⊗[V] X at x
  induction x using TensorProduct.inductionOn with
  | tmul d y =>
    obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj M d
    obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective s.val
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    have hu : g (algebraMap A V c) = algebraMap _ D s.val := by rw [he,toCoeff_apply,hc]
    refine ⟨algebraMap A V c,(by rw [hu]; exact IsLocalization.map_units _ s),algebraMap A V b • y,?_⟩
    erw [unit_value n M g X (algebraMap A V b) y, hu, he, toCoeff_apply]
    change algebraMap _ D s.val • (d ⊗ₜ[V] y) = toCoeff n M b • ((1 : D) ⊗ₜ[V] y)
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      mul_one, mul_comm, hs]
    rfl
  | add x y hx hy =>
    obtain ⟨c,hc,z,hz⟩ := hx
    obtain ⟨b,hb,w,hw⟩ := hy
    refine ⟨b*c, by rw [map_mul]; exact hb.mul hc, b • z + c • w, ?_⟩
    have h := map_add ((ModuleCat.extendRestrictScalarsAdj g).unit.app X).hom (b • z) (c • w)
    refine Eq.trans ?_ h.symm
    change g (b*c) • (x+y) = ((1 : D) ⊗ₜ[V] (b • z)) + ((1 : D) ⊗ₜ[V] (c • w))
    erw [unit_value n M g X b z, unit_value n M g X c w, ← hz, ← hw]
    rw [map_mul, smul_add, mul_smul, mul_comm, mul_smul]
    rfl

variable {K B : Type} [CommRing K] [CommRing B] [Algebra V K] [Algebra (Coeff n M) B]
  {t : V} {d : ℕ} {Z : PolynomialNerve V K d}
  {L : ChartLift B g t} {x : Fin d → L.U}
  (F : Displacements Z L x) (v : Fin d → Ω[B⁄Coeff n M]) (i : ℕ)

/-- If all evaluations detect divisibility by t up to further localization, then the
map to the polynomial functions on the quotient is injective. -/
theorem injective_of_detection (hg : g.comp (algebraMap A V) = toCoeff n M) (ht : g t = 0)
    (a : (ModuleCat.extendScalars g).obj (Z.modules.obj ⦋i⦌) →ₗ[D]
      SymmetricAlgebra B (Module.Dual B ((Fin (i+1) → Fin d → B) ⧸ diagonal (tangent B v) i)))
    (ha : ∀ (y : Fin (i+1) → Fin d → L.U) (z : Z.ring i),
      value ((diagonal (tangent B v) i).mkQ (fun j k => L.reduce (y j k)))
        (a ((1 : D) ⊗ₜ[V,g] z)) = L.reduce (F.eval i y z))
    (hd : ∀ z : Z.ring i, (∀ y, L.reduce (F.eval i y z) = 0) →
      ∃ s, IsUnit (g s) ∧ ∃ w : Z.ring i, s • z = t • w) : Function.Injective a := by
  let := g.toAlgebra
  let X := Z.modules.obj ⦋i⦌
  apply (injective_iff_map_eq_zero a).mpr
  intro u hu
  obtain ⟨c,hc,z,hz⟩ := clear_fibre n M g hg X u
  have he (y) : L.reduce (F.eval i y z) = 0 := by
    erw [← ha, ← hz, map_smul, hu, smul_zero, map_zero]
  obtain ⟨s,hs,w,hw⟩ := hd z he
  apply hc.smul_left_cancel.mp
  rw [smul_zero,hz]
  apply hs.smul_left_cancel.mp
  erw [smul_zero, ← unit_value n M g X s z]
  change (1 : D) ⊗ₜ[V] (s • (z : Z.ring i)) = 0
  erw [hw, unit_value n M g X t w, ht, zero_smul]

end
end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
