module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_Totalization
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_Reduction

/-!
# The mixed diagonal on étale charts

Complete, Part II, Definition II.3.5.2.1, p. 187 (TeX 15536–15573), and the preceding example. Let
`X → Y → Spec A₀` be maps of schemes. Both `Y` and the fibre products `X_U` have the affine étale
charts of the uncompleted site. The construction is divided into the following modules.

* `EtaleMixedDiagonal_Charts`: pairs of a base chart `(U, V)` and a chart `(W, Q)` of `X_U`. For
  `c → c'` a chart of `X_{U'}` is a chart of `X_U` by composition, with the same list.
* `EtaleMixedDiagonal_Frames`: Adams algebras and the ideals `G_r` as functors of the variables and of
  the kernel, and the rings with two independent orders.
* `EtaleMixedDiagonal_Levels`: the rings `F^{a,b}/G_r` with the variables `T_{i,v}`, `Z_{j,w}`, their
  limits `D^{a,b}_{U,V;W,Q}`, and the structure maps from `D_c`, as functors of all the data.
* `EtaleMixedDiagonal_Squares`: the square for a change of base chart and a fibre restriction, the
  case of redundant variables, and the independence of the two orders.
* `EtaleMixedDiagonal_RestrictLimit`, `EtaleMixedDiagonal_Semilinear`: derived limits and Čech
  diagrams over a changing base ring.
* `EtaleMixedDiagonal_Totalization`: `C_{H_A,c}(X/Y) = Rlim_{(W,Q)} Tot_b D^{a,b}_{U,V;W,Q}` over
  `D_c`, its completion, the map for `c → c'`, and the version with a finite order on the base.
* `EtaleMixedDiagonal_Reduction`: the reduction modulo `I` for smooth `X → Y` and `Y → Spec A₀`.

This file shows on the prism `ℤ` that the hypotheses of the independence statement can be satisfied.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2
open scoped TensorProduct

universe u

section Point

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}

/-- An étale section `Spec A₀ → Z` of the structure map gives the chart `(Spec A₀, {1})` of `Z`. -/
@[expose] def sectionChart {Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (i : Spec (CommRingCat.of (A ⧸ G.I)) ⟶ Z) [Etale i] (h : i ≫ z = 𝟙 _) : Chart z where
  U := .mk i
  V := {(1 : A ⧸ G.I)}
  generates y := by
    have e : chartScalars z (.mk i) = RingHom.id (A ⧸ G.I) :=
      congrArg CommRingCat.Hom.hom ((congrArg Spec.preimage h).trans
        (Spec.preimage_id (R := CommRingCat.of (A ⧸ G.I))))
    exact ⟨MvPolynomial.C y, (MvPolynomial.eval₂Hom_C _ _ y).trans (RingHom.congr_fun e y)⟩

variable (G) in
/-- The chart `(Spec A₀, {1})` of `Spec A₀`. -/
@[expose] def pointChart : Chart (𝟙 (Spec (CommRingCat.of (A ⧸ G.I)))) :=
  sectionChart (𝟙 _) (𝟙 _) (Category.comp_id _)

variable (G) in
/-- The diagonal section of the fibre product over the chart `pointChart`. -/
@[expose] def pointSection : Spec (CommRingCat.of (A ⧸ G.I)) ⟶
    pullback (𝟙 (Spec (CommRingCat.of (A ⧸ G.I)))) (pointChart G).U.hom :=
  pullback.lift (𝟙 _) (𝟙 _) rfl

variable (G) in
/-- The section `pointSection` is étale. -/
theorem pointSection_etale : Etale (pointSection G) := by
  let p := pullback.fst (𝟙 (Spec (CommRingCat.of (A ⧸ G.I)))) (pointChart G).U.hom
  have h : pointSection G ≫ p = 𝟙 _ := pullback.lift_fst _ _ _
  have h₁ : IsIso (pointChart G).U.hom := inferInstanceAs (IsIso (𝟙 _))
  have h₂ : IsIso p := inferInstance
  have h₃ : IsIso (pointSection G ≫ p) := by
    rw [h]
    infer_instance
  have : IsIso (pointSection G) := IsIso.of_isIso_comp_right _ p
  infer_instance

variable (G) in
/-- The mixed chart of the identity of `Spec A₀` with the single generator `1` on both levels. -/
@[expose] def pointMixedChart :
    MixedChart (𝟙 (Spec (CommRingCat.of (A ⧸ G.I)))) (𝟙 (Spec (CommRingCat.of (A ⧸ G.I)))) where
  base := pointChart G
  fibre :=
    haveI := pointSection_etale G
    sectionChart _ (pointSection G) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
        ((Category.id_comp _).trans (Category.comp_id _))))

end Point

/-- Paper: Complete Example II.3.5.1.3, p. 187 and Definition II.3.5.2.1, p. 187. An example on the
normalized prism `ℤ`, for `X = Y = Spec ℤ`. There is a mixed chart such that for both Adams algebras,
all orders `q` on the base, in particular `q = 1`, and all orders `r` on the mixed diagonal the powers
`(Z_{1,w} - Z_{0,w})^n`, `n < r`, are nonzero in `F^{1,1}/(G_r + G_q(c) F^{1,1})`. -/
theorem independent_orders_int :
    ∃ (M : MixedChart (𝟙 (Spec (CommRingCat.of (ℤ ⧸ ADIV.AllOrders.intPrism.I))))
      (𝟙 (Spec (CommRingCat.of (ℤ ⧸ ADIV.AllOrders.intPrism.I))))) (w : M.fibre.V),
      ∀ (k : ADIV.AllOrders.Choice) (q r : ℕ+) (n : ℕ), n < r.val →
        (Ideal.Quotient.mk (twoOrderIdeal ADIV.AllOrders.intNormalized k
            ((baseToMixed _ _).app ((M, .mk 1), .mk 1)) q r)
          (framePolynomial ADIV.AllOrders.intNormalized k (M.frame 1 1)
            (vertexDifference M (.mk 1) (.mk 1) 0 1 w ^ n))) ≠ 0 := by
  let M := pointMixedChart ADIV.AllOrders.intPrism
  have h : Nontrivial (ℚ ⊗[ℤ] M.fibre.U.left.unop) := by
    let e : (ℤ ⧸ ADIV.AllOrders.intPrism.I) →+* ℚ :=
      (Int.castRingHom ℚ).comp (RingEquiv.quotientBot ℤ).toRingHom
    let φ : (ℚ ⊗[ℤ] (ℤ ⧸ ADIV.AllOrders.intPrism.I)) →ₐ[ℤ] ℚ :=
      Algebra.TensorProduct.lift (AlgHom.id ℤ ℚ) e.toIntAlgHom fun _ _ => .all _ _
    exact φ.toRingHom.domain_nontrivial
  exact ⟨M, ⟨(1 : ℤ ⧸ ADIV.AllOrders.intPrism.I), Finset.mem_singleton_self _⟩, fun k q r n hn =>
    vertexDifference_ne_zero ADIV.AllOrders.intNormalized k M (.mk 1) (.mk 1)
      (zero_ne_one (α := Fin 2)) _ q r hn⟩

end Masullo.PartII.Chapter3.EtaleMixed
