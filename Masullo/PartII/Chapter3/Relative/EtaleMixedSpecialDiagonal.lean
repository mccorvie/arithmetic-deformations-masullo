module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialDiagonal_Charts
public import Mathlib.RingTheory.DividedPowers.RatAlgebra

/-!
# The special mixed diagonal with two independent orders

Complete, Part II, Definition II.3.5.2.1 and Theorem II.3.5.2.2, proof, pp. 187–189
(TeX 15516–15715). The construction is divided into the following modules.

* `EtaleMixedSpecialDiagonal_Orders`: for a map `(D, J) → (L, H)` of divided power rings, the rings
  `D_n = D/(n! J^{[n]})` and `L_n = L/(n! J^{[n]} L)` with their divided powers, and the quotients
  by `n! J^{[n]} L + k! H^{[k]}` for independent `n` and `k`.
* `EtaleMixedSpecialDiagonal_Cofinal`: the cofinality of the diagonal `n = k`, and the iterated limit.
* `EtaleMixedSpecialDiagonal_Envelope`: `L_n` as the divided power envelope of `D_n[Z] → S` relative
  to `(D_n, J_n)`, by the actual map on generators.
* `EtaleMixedSpecialDiagonal_Charts`: the envelopes of the étale mixed charts, with all substitutions.

This file tests the order `n = 1` of the base with an arbitrary order `k` of the mixed envelope. Then
`D_1 = Γ(U)` with the zero ideal, and `L_1` is the ordinary divided power envelope of
`Γ(U)[Z_{j,w}] → Γ(W)` over `Γ(U)` (`chartFirstEnvelope`). The quotients `L/(J L + k! H^{[k]})` do not
become constant in `k`: the powers `(Z_{1,w} - Z_{0,w})^m`, `m < k`, are nonzero in them
(`chartVertexPower_ne_zero`). So `n = 1` may not be combined with `k = 1` only. The hypotheses hold
for a chart over `ℤ` (`special_independent_orders_int`).

These are statements on single charts. They do not contain the crystalline comparison
(II.3.5.2.4), the derived limits or the completion at `I`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline DividedPowers
open Masullo.PartII.Chapter2
open scoped TensorProduct

universe u

/-! ### A criterion for independence of the two orders -/

namespace SpecialDiagonal

section Criterion

variable {D L T : DividedPowerRing.{u}} {φ : DPMorphism D.dividedPowers L.dividedPowers}

/-- A map of divided power rings `L → T` which kills `J` and a target with `k! T^{[k]} = 0` detect
elements outside `n! J^{[n]} L + k! H^{[k]}`, for every `n`. -/
theorem notMem_mixedOrderIdeal (ψ : DPMorphism L.dividedPowers T.dividedPowers)
    (hJ : ∀ y ∈ D.ideal, ψ.toRingHom (φ.toRingHom y) = 0) {k : ℕ+} (hT : order T k = ⊥) (n : ℕ+)
    {x : L} (hx : ψ.toRingHom x ≠ 0) : x ∉ mixedOrderIdeal φ n k := by
  have h : mixedOrderIdeal φ n k ≤ RingHom.ker ψ.toRingHom :=
    sup_le (Ideal.map_le_iff_le_comap.mpr fun y hy => hJ y (order_le_ideal D n hy)) fun y hy =>
      (Ideal.mem_bot (R := T)).mp (hT.le (order_map_le ψ k (Ideal.mem_map_of_mem _ hy)))
  exact fun hm => hx (h hm)

end Criterion

section Jets

open Polynomial

variable (R : Type u) [CommRing R] [Algebra ℚ R] (k : ℕ+)

open scoped Classical in
/-- The jets `R[x]/(x^k)` over a `ℚ`-algebra `R`, with the divided powers `y^m/m!` on the ideal
`(x)`. -/
@[expose] def jetRing : DividedPowerRing.{u} :=
  .of (R[X] ⧸ Ideal.span {(X : R[X]) ^ (k : ℕ)})
    (Ideal.span {Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (k : ℕ)}) X})
    (RatAlgebra.dividedPowers _)

/-- The factorial ideal of order `k` of the jets of order `k` vanishes. -/
theorem jetRing_order : order (jetRing R k) k = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := mem_order.mp hx
  have h : (jetRing R k).dividedPowers.pdFiltration k = (jetRing R k).ideal ^ (k : ℕ) :=
    pdFiltration_eq_pow (R := R[X] ⧸ Ideal.span {(X : R[X]) ^ (k : ℕ)}) _ k
  have h₀ : (jetRing R k).ideal ^ (k : ℕ) = ⊥ := by
    refine (Ideal.span_singleton_pow _ _).trans (Ideal.span_singleton_eq_bot.mpr ?_)
    exact ((Ideal.Quotient.mk _).map_pow X k).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have hz₀ : z = 0 := (Ideal.mem_bot (R := jetRing R k)).mp (h₀.le (h.le hz))
  rw [hz₀, mul_zero]
  exact Ideal.zero_mem _

variable {R} in
/-- The powers `x^m`, `m < k`, are nonzero jets of order `k`. -/
theorem jet_pow_ne_zero [Nontrivial R] {m : ℕ} (hm : m < k) :
    Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (k : ℕ)}) (X ^ m) ≠ 0 := by
  intro h
  have h₁ := Polynomial.X_pow_dvd_iff.mp
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)) m hm
  rw [Polynomial.coeff_X_pow_self] at h₁
  exact one_ne_zero h₁

end Jets

section Vertex

open Polynomial

variable {B : Type u} [CommRing B] {σ τ : Type u}
  {c : botDPRing B →+* MvPolynomial σ B} {K : Ideal (MvPolynomial σ B)}
  (E : DividedPowerEnvelope (botDPRing B) c K (bot_map_le c K))
  {S : Type u} [CommRing S] (ev : MvPolynomial (σ ⊕ τ) B →+* S)
  {d : botDPRing B →+* MvPolynomial (σ ⊕ τ) B}
  (F : DividedPowerEnvelope (botDPRing B) d (RingHom.ker ev) (bot_map_le d _))
  {R : Type u} [CommRing R] (κ : S →+* R)

open scoped Classical in
/-- The deformation of the presentation of `S` which moves the single variable `Z_z` by `x`. -/
@[expose] def vertexDeformation (z : τ) : MvPolynomial (σ ⊕ τ) B →+* R[X] :=
  MvPolynomial.eval₂Hom ((Polynomial.C.comp (κ.comp ev)).comp MvPolynomial.C)
    (Sum.elim (fun t => Polynomial.C (κ (ev (MvPolynomial.X (Sum.inl t)))))
      fun y => Polynomial.C (κ (ev (MvPolynomial.X (Sum.inr y)))) + if y = z then X else 0)

/-- The deformation is trivial on the `T`-variables. -/
theorem vertexDeformation_rename (z : τ) (x : MvPolynomial σ B) :
    vertexDeformation ev κ z (MvPolynomial.rename Sum.inl x) =
      Polynomial.C (κ (ev (MvPolynomial.rename Sum.inl x))) := by
  refine RingHom.congr_fun (f := (vertexDeformation ev κ z).comp
      (MvPolynomial.rename (R := B) Sum.inl).toRingHom)
    (g := (Polynomial.C.comp (κ.comp ev)).comp (MvPolynomial.rename (R := B) Sum.inl).toRingHom)
    (MvPolynomial.ringHom_ext (fun b => ?_) fun t => ?_) x
  · have h := MvPolynomial.rename_C (Sum.inl : σ → σ ⊕ τ) b
    exact (congrArg (vertexDeformation ev κ z) h).trans ((MvPolynomial.eval₂Hom_C _ _ _).trans
      (congrArg (fun p => Polynomial.C (κ (ev p))) h).symm)
  · have h := MvPolynomial.rename_X (R := B) (Sum.inl : σ → σ ⊕ τ) t
    exact (congrArg (vertexDeformation ev κ z) h).trans ((MvPolynomial.eval₂Hom_X' _ _ _).trans
      (congrArg (fun p => Polynomial.C (κ (ev p))) h).symm)

/-- The deformation at `x = 0` is the presentation of `S`. -/
theorem vertexDeformation_coeff_zero (z : τ) (x : MvPolynomial (σ ⊕ τ) B) :
    (vertexDeformation ev κ z x).coeff 0 = κ (ev x) := by
  refine RingHom.congr_fun (f := Polynomial.constantCoeff.comp (vertexDeformation ev κ z))
    (g := κ.comp ev) (MvPolynomial.ringHom_ext (fun b => ?_) fun i => ?_) x
  · exact (congrArg Polynomial.constantCoeff (MvPolynomial.eval₂Hom_C _ _ b)).trans
      (Polynomial.coeff_C_zero)
  · refine (congrArg Polynomial.constantCoeff (MvPolynomial.eval₂Hom_X' _ _ i)).trans ?_
    rcases i with t | y
    · exact Polynomial.coeff_C_zero
    · simp only [Sum.elim_inr, Polynomial.constantCoeff_apply]
      split_ifs <;> simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero,
        add_zero, RingHom.comp_apply]

/-- The deformation of a difference of two variables with the same value is `x`. -/
theorem vertexDeformation_sub {z y : τ} (hzy : y ≠ z)
    (h : ev (MvPolynomial.X (Sum.inr z)) = ev (MvPolynomial.X (Sum.inr y))) :
    vertexDeformation ev κ z (MvPolynomial.X (Sum.inr z) - MvPolynomial.X (Sum.inr y)) = X := by
  have h₁ : vertexDeformation ev κ z (MvPolynomial.X (Sum.inr z)) =
      Polynomial.C (κ (ev (MvPolynomial.X (Sum.inr z)))) + X :=
    (MvPolynomial.eval₂Hom_X' _ _ _).trans (congrArg (Polynomial.C _ + ·) (ite_eq_left rfl))
  have h₂ : vertexDeformation ev κ z (MvPolynomial.X (Sum.inr y)) =
      Polynomial.C (κ (ev (MvPolynomial.X (Sum.inr y)))) + 0 :=
    (MvPolynomial.eval₂Hom_X' _ _ _).trans (congrArg (Polynomial.C _ + ·) (ite_eq_right hzy))
  rw [map_sub, h₁, h₂, h, add_zero, add_sub_cancel_left]

include κ in
/-- Let `S` have a map to a nonzero `ℚ`-algebra, and let `Z_z`, `Z_y` be two different variables with
the same value in `S`. Then for all orders `n` of the base and all `m < k` the power
`(Z_z - Z_y)^m` is nonzero modulo `n! J^{[n]} L + k! H^{[k]}`. -/
theorem vertexPower_notMem
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    [Algebra ℚ R] [Nontrivial R] {z y : τ} (hzy : y ≠ z)
    (h : ev (MvPolynomial.X (Sum.inr z)) = ev (MvPolynomial.X (Sum.inr y))) (n k : ℕ+) {m : ℕ}
    (hm : m < k) : F.algebraMap.toRingHom
      ((MvPolynomial.X (Sum.inr z) - MvPolynomial.X (Sum.inr y)) ^ m) ∉
        mixedOrderIdeal (inclusion E ev F hKS) n k := by
  let π : R[X] →+* jetRing R k := Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (k : ℕ)})
  let q : MvPolynomial (σ ⊕ τ) B →+* jetRing R k := π.comp (vertexDeformation ev κ z)
  have hq : RingHom.ker ev ≤ (jetRing R k).ideal.comap q := fun x hx => by
    have h₀ : (vertexDeformation ev κ z x).coeff 0 = 0 :=
      (vertexDeformation_coeff_zero ev κ z x).trans
        ((congrArg κ (RingHom.mem_ker.mp hx)).trans (map_zero κ))
    obtain ⟨p, hp⟩ := Polynomial.X_dvd_iff.mpr h₀
    exact Ideal.mem_span_singleton.mpr ⟨π p, (congrArg π hp).trans (π.map_mul X p)⟩
  let ψ := envelopeLift F q hq
  have hψ (x) : ψ.toRingHom (F.algebraMap.toRingHom x) = q x := envelopeLift_algebraMap F q hq x
  let r : DPMorphism (botDPRing S).dividedPowers (jetRing R k).dividedPowers :=
    .mk' (bot_isDPMorphism (π.comp (Polynomial.C.comp κ)))
  let e := residueHom E (baseEvaluation ev) (le_ker_baseEvaluation ev hKS)
  have he : ψ.comp (inclusion E ev F hKS) = r.comp e := envelope_hom_ext E fun x =>
    (congrArg ψ.toRingHom (inclusion_algebraMap E ev F hKS x)).trans ((hψ _).trans
      ((congrArg π (vertexDeformation_rename ev κ z x)).trans (congrArg r.toRingHom
        (residueHom_algebraMap E (baseEvaluation ev) (le_ker_baseEvaluation ev hKS) x)).symm))
  refine notMem_mixedOrderIdeal ψ (fun x hx => ?_) (jetRing_order R k) n ?_
  · have h₀ : e.toRingHom x = 0 :=
      ideal_le_ker_envelopeResidue E (baseEvaluation ev) (le_ker_baseEvaluation ev hKS) hx
    exact (RingHom.congr_fun (congrArg DPMorphism.toRingHom he) x).trans
      ((congrArg r.toRingHom h₀).trans (map_zero _))
  · rw [hψ]
    have h₁ : q ((MvPolynomial.X (Sum.inr z) - MvPolynomial.X (Sum.inr y)) ^ m) = π (X ^ m) :=
      congrArg π ((map_pow _ _ _).trans (congrArg (· ^ m) (vertexDeformation_sub ev κ hzy h)))
    rw [h₁]
    exact jet_pow_ne_zero k hm

end Vertex

end SpecialDiagonal

open SpecialDiagonal

/-! ### The order `n = 1` on the charts -/

section First

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]
variable (M : MixedChart g f) (a b : ℕ)

/-- The presentation of the mixed chart sends `Z_{j,w}` to `w`. -/
theorem mixedEvaluation_fibre (z : M.fibre.Variables b) :
    mixedEvaluation M a b (MvPolynomial.X (Sum.inr z)) = z.2.val :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- The reduction `D → D_1 = Γ(U)` of the base envelope, with the zero ideal on `Γ(U)`. -/
@[expose] def chartResidueReduction (C : Chart g) : BaseReduction (baseEnvelope C a) :=
  residueReduction (basePresentation C a).pdEnvelope (basePresentation C a).baseEval rfl
    (baseEval_surjective (basePresentation C a))

/-- The presentation `Γ(U)[Z_{j,w}] → Γ(W)`. -/
@[expose] def chartFirstEvaluation :
    MvPolynomial (M.fibre.Variables b) (baseChartRing M.base) →+* M.functions :=
  relativeEvaluation (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (baseKernel_le M a b) (chartResidueReduction a M.base)

/-- The presentation `Γ(U)[Z_{j,w}] → Γ(W)` is the pullback of functions on `Γ(U)`. -/
theorem chartFirstEvaluation_C (x : baseChartRing M.base) :
    chartFirstEvaluation M a b (MvPolynomial.C x) = M.baseFunctions.hom x := by
  obtain ⟨y, rfl⟩ := baseEval_surjective (basePresentation M.base a) x
  have h₁ := baseValue_algebraMap (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (baseKernel_le M a b) (chartResidueReduction a M.base) y
  have h₂ : (chartResidueReduction a M.base).proj.toRingHom
      ((basePresentation M.base a).pdEnvelope.algebraMap.toRingHom y) =
        (basePresentation M.base a).baseEval y :=
    residueHom_algebraMap (basePresentation M.base a).pdEnvelope (basePresentation M.base a).baseEval
      le_rfl y
  have h₃ := congrArg (baseValue (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (baseKernel_le M a b) (chartResidueReduction a M.base)) h₂
  exact (relativeEvaluation_C _ _ _ _ _).trans ((h₃.symm.trans h₁).trans (mixedEvaluation_rename M a b y))

/-- The presentation `Γ(U)[Z_{j,w}] → Γ(W)` sends `Z_{j,w}` to `w`. -/
theorem chartFirstEvaluation_X (z : M.fibre.Variables b) :
    chartFirstEvaluation M a b (MvPolynomial.X z) = z.2.val :=
  (relativeEvaluation_X _ _ _ _ _).trans (mixedEvaluation_fibre M a b z)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189, for `n = 1`. The ring `L_1 = L/(J L)` is the
ordinary divided power envelope of `Γ(U)[Z_{j,w}] → Γ(W)` over `Γ(U)` with the zero ideal. -/
@[expose] def chartFirstEnvelope :
    DividedPowerEnvelope (botDPRing (baseChartRing M.base))
      (MvPolynomial.C (σ := M.fibre.Variables b)) (RingHom.ker (chartFirstEvaluation M a b))
      (ideal_map_le_relativeKernel (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
        (baseKernel_le M a b) (chartResidueReduction a M.base)) :=
  residueEnvelope (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (mixedEnvelopeData M a b) (baseKernel_le M a b) (basePresentation M.base a).baseEval rfl
      (baseEval_surjective (basePresentation M.base a))

/-- The divided power ring of the envelope over `Γ(U)` is `L_1`. -/
theorem chartFirstEnvelope_object : (chartFirstEnvelope M a b).object =
    relativeQuotient (baseToMixedEnvelope M a b) 1 := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189, for `n = 1` and `k` arbitrary. The quotient of
the envelope `L_1` over `Γ(U)` by its factorial ideal `k! H_1^{[k]}` is `L/(J L + k! H^{[k]})`. -/
@[expose] def chartFirstQuotient (k : ℕ+) :
    ((chartFirstEnvelope M a b).object ⧸ order (chartFirstEnvelope M a b).object k) ≃+*
      mixedEnvelope M a b ⧸ mixedOrderIdeal (baseToMixedEnvelope M a b) 1 k :=
  doubleQuotient (baseToMixedEnvelope M a b) 1 k

/-- For `k = 1` only the ring `Γ(W)` remains, for every order `n` of the base. -/
@[expose] def chartFirstMixedOrder (n : ℕ+) :
    (mixedEnvelope M a b ⧸ mixedOrderIdeal (baseToMixedEnvelope M a b) n 1) ≃+* M.functions :=
  firstMixedOrderEquiv (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (mixedEnvelopeData M a b) (baseKernel_le M a b) (baseEval_surjective (M.presentation a b)) n

/-- The difference `Z_{j,w} - Z_{i,w}` of two copies of a fibre variable in the mixed envelope. -/
@[expose] def vertexClass (i j : Fin (b + 1)) (w : M.fibre.V) : mixedEnvelope M a b :=
  (M.presentation a b).pdEnvelope.algebraMap.toRingHom
    (MvPolynomial.X (M.inFibre a b (j, w)) - MvPolynomial.X (M.inFibre a b (i, w)))

/-- The differences `Z_{j,w} - Z_{i,w}` lie in the divided power ideal `H`. -/
theorem vertexClass_mem (i j : Fin (b + 1)) (w : M.fibre.V) :
    vertexClass M a b i j w ∈ (mixedEnvelope M a b).ideal := by
  refine (M.presentation a b).pdEnvelope.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ ?_)
  exact RingHom.mem_ker.mpr (((mixedEvaluation M a b).map_sub (MvPolynomial.X (Sum.inr (j, w)))
    (MvPolynomial.X (Sum.inr (i, w)))).trans (sub_eq_zero.mpr
      ((mixedEvaluation_fibre M a b (j, w)).trans (mixedEvaluation_fibre M a b (i, w)).symm)))

/-- A test of the two orders, not stated in the paper. The orders are independent on the special
fibre. If `Γ(W) ⊗ ℚ ≠ 0`, then for every order `n` of the base, in particular for `n = 1`, and every
`k` the powers `(Z_{j,w} - Z_{i,w})^m`, `m < k`, are nonzero in `L/(n! J^{[n]} L + k! H^{[k]})`. -/
theorem chartVertexPower_ne_zero [Nontrivial (ℚ ⊗[ℤ] M.fibre.U.left.unop)] {i j : Fin (b + 1)}
    (hij : i ≠ j) (w : M.fibre.V) (n k : ℕ+) {m : ℕ} (hm : m < k) :
    Ideal.Quotient.mk (mixedOrderIdeal (baseToMixedEnvelope M a b) n k)
      (vertexClass M a b i j w ^ m) ≠ 0 := by
  intro h
  refine vertexPower_notMem (basePresentation M.base a).pdEnvelope (mixedEvaluation M a b)
    (mixedEnvelopeData M a b)
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := M.fibre.U.left.unop)).toRingHom
    (baseKernel_le M a b)
    (z := (j, w)) (y := (i, w)) (fun e => hij (congrArg Prod.fst e))
    ((mixedEvaluation_fibre M a b (j, w)).trans (mixedEvaluation_fibre M a b (i, w)).symm) n k hm ?_
  exact (congrArg (· ∈ mixedOrderIdeal (baseToMixedEnvelope M a b) n k)
    ((mixedEnvelopeData M a b).algebraMap.toRingHom.map_pow _ m)).mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp h)

/-- A test of the two orders, not stated in the paper. For `n = 1` the ideals `J L + k! H^{[k]}` do not
become constant in `k`. So the order `k` may not be dropped when the base is taken at the first
order. -/
theorem chartFirstOrder_lt [Nontrivial (ℚ ⊗[ℤ] M.fibre.U.left.unop)] {i j : Fin (b + 1)}
    (hij : i ≠ j) (w : M.fibre.V) (k : ℕ+) :
    ∃ k' : ℕ+, mixedOrderIdeal (baseToMixedEnvelope M a b) 1 k' <
      mixedOrderIdeal (baseToMixedEnvelope M a b) 1 k := by
  let x := vertexClass M a b i j w
  have hx := vertexClass_mem M a b i j w
  refine ⟨k + 1, lt_of_le_of_ne (mixedOrderIdeal_mono _ le_rfl (PNat.lt_add_right k 1).le)
    fun h => ?_⟩
  have hk : x ^ (k : ℕ) ∈ mixedOrderIdeal (baseToMixedEnvelope M a b) 1 k := by
    refine Ideal.mem_sup_right ?_
    rw [← (mixedEnvelope M a b).dividedPowers.factorial_mul_dpow_eq_pow hx]
    exact mem_order.mpr ⟨_, (mixedEnvelope M a b).dividedPowers.dpow_mem_pdFiltration hx, rfl⟩
  exact chartVertexPower_ne_zero M a b hij w 1 (k + 1) (PNat.coe_lt_coe _ _ |>.mpr
    (PNat.lt_add_right k 1)) (Ideal.Quotient.eq_zero_iff_mem.mpr (h.ge hk))

end First

/-- A test of the two orders, not stated in the paper. An example over
`ℤ`, for `X = Y = Spec ℤ`. There is a mixed chart such that for all orders `n` of the base, in
particular `n = 1`, and all orders `k` of the mixed envelope the powers `(Z_{1,w} - Z_{0,w})^m`,
`m < k`, are nonzero in `L/(n! J^{[n]} L + k! H^{[k]})`. -/
theorem special_independent_orders_int :
    ∃ (M : MixedChart (𝟙 (Spec (CommRingCat.of (ℤ ⧸ ADIV.AllOrders.intPrism.I))))
      (𝟙 (Spec (CommRingCat.of (ℤ ⧸ ADIV.AllOrders.intPrism.I))))) (w : M.fibre.V),
      ∀ (n k : ℕ+) (m : ℕ), m < k →
        Ideal.Quotient.mk (mixedOrderIdeal (baseToMixedEnvelope M 1 1) n k)
          (vertexClass M 1 1 0 1 w ^ m) ≠ 0 := by
  let M := pointMixedChart ADIV.AllOrders.intPrism
  have h : Nontrivial (ℚ ⊗[ℤ] M.fibre.U.left.unop) := by
    let e : (ℤ ⧸ ADIV.AllOrders.intPrism.I) →+* ℚ :=
      (Int.castRingHom ℚ).comp (RingEquiv.quotientBot ℤ).toRingHom
    let φ : (ℚ ⊗[ℤ] (ℤ ⧸ ADIV.AllOrders.intPrism.I)) →ₐ[ℤ] ℚ :=
      Algebra.TensorProduct.lift (AlgHom.id ℤ ℚ) e.toIntAlgHom fun _ _ => .all _ _
    exact φ.toRingHom.domain_nontrivial
  exact ⟨M, ⟨(1 : ℤ ⧸ ADIV.AllOrders.intPrism.I), Finset.mem_singleton_self _⟩, fun n k m hm =>
    chartVertexPower_ne_zero M 1 1 (zero_ne_one (α := Fin 2)) _ n k hm⟩

end Masullo.PartII.Chapter3.EtaleMixed
