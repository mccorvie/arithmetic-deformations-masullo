module

public import Masullo.PartI.Chapter3.Relative.RelativeBridge

/-! # Identification of `SpecialComparison.GaussManin.ordinaryOperator` with `RelativeBridge.katzOdaOperator`

Complete Corollary I.3.5.5.2, p. 109.

Identifies the roof-defined ordinary Gauss–Manin operator `ordinaryOperator` on relative de Rham
cohomology with the Katz–Oda connecting homomorphism `katzOdaOperator`.
-/

public section
noncomputable section

namespace Masullo.ADII.Scholze.RelativeBridge

open CategoryTheory AlgebraicGeometry SpecialComparison.GaussManin

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. The roof operator `ordinaryOperator` agrees with
the Katz–Oda connecting homomorphism `katzOdaOperator` on `Hʲ_dR(X/R)` in every base direction. -/
theorem ordinaryOperator_eq_katzOdaOperator {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (j : ℤ) (i : Fin d) :
    SpecialComparison.GaussManin.ordinaryOperator F f j i = katzOdaOperator F f j i := by
  have := chart_forms_iso F f j
  rw [SpecialComparison.GaussManin.ordinaryOperator_def, katzOdaOperator_eq_roof]
  have h : SpecialComparison.GaussManin.chartConnecting F f i = connectingCocycle F f i := by
    ext n : 1
    apply NatTrans.ext
    funext V
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      SpecialComparison.GaussManin.chartConnecting_apply F f i n V x)
  rw [h]

end Masullo.ADII.Scholze.RelativeBridge

end
end
