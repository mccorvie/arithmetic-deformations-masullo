module

public import Masullo.AppendixA.CoordinateChange.OrderedFamilies
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Complete, Appendix A. The common target for a fixed pullback. -/

public section
noncomputable section

namespace Masullo.ADI

open CategoryTheory MvPolynomial
open scoped Classical TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

namespace FrameFamily

/-- Paper: Complete Definition A.3.4.9, p. 489. The constant flag on an already
enumerated finite family, with its chosen auxiliary chart and parameter lifts. -/
@[expose] def orderedFlag {n : ℕ} (F : FrameFamily (Fin (n + 1))) : PresentationFlag n where
  rings := (Functor.const _).obj F.ring
  etale _ := F.id_etale
  nonzero _ := F.nonzero
  vertex i := (F.vertex i).toPolynomialPresentation
  regular i := (F.vertex i).regular
  dim := F.size
  aux := F.auxiliary
  lift := F.lift
  lift_spec := F.lifts

end FrameFamily

namespace FixedPullback

/-- Paper: Complete Proposition A.3.4.10, p. 489. The polynomial ring of
(A.3.4.20), with the variables of the two tensor factors followed by the selector variable. -/
@[expose] def ambientEquiv (p q : ℕ) :
    Polynomial (P[p] ⊗[S] P[q]) ≃ₐ[S] P[(p + q) + 1] :=
  (Polynomial.mapAlgEquiv ((MvPolynomial.tensorEquivSum S (Fin p) (Fin q) S).trans
    (renameEquiv S finSumFinEquiv))).trans
    (((uniqueAlgEquiv (R := P[p + q]) (Fin 1)).symm.restrictScalars S).trans
      ((sumAlgEquiv S (Fin 1) (Fin (p + q))).symm.trans
        (renameEquiv S ((Equiv.sumComm _ _).trans finSumFinEquiv))))

/-- The tensor product identification sends the source variables to the first block. -/
theorem ambientEquiv_left (p q : ℕ) (i : Fin p) :
    ambientEquiv p q (Polynomial.C (X i ⊗ₜ[S] (1 : P[q]))) =
      X (Fin.castAdd 1 (Fin.castAdd q i)) := by
  simp [ambientEquiv, uniqueAlgEquiv]

/-- The tensor product identification sends the target variables to the second block. -/
theorem ambientEquiv_right (p q : ℕ) (j : Fin q) :
    ambientEquiv p q (Polynomial.C ((1 : P[p]) ⊗ₜ[S] X j)) =
      X (Fin.castAdd 1 (Fin.natAdd p j)) := by
  simp [ambientEquiv, uniqueAlgEquiv]

/-- The tensor product identification sends the polynomial indeterminate to the last variable. -/
theorem ambientEquiv_selector (p q : ℕ) :
    ambientEquiv p q Polynomial.X = X (Fin.natAdd (p + q) (0 : Fin 1)) := by
  simp [ambientEquiv, uniqueAlgEquiv]

/-- Paper: Complete Proposition A.3.4.10, p. 489. The common augmented target
of (A.3.4.20)–(A.3.4.21), with its regular list and the lifted graph selector. -/
structure CommonTarget {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra S R₁] [Algebra S R₂]
    (P : PolynomialPresentation R₁) (Q : PolynomialPresentation R₂)
    (φ : R₁ →ₐ[S] R₂) {d : ℕ} (g₀ : Chart S R₁ d)
    (a : Fin d → P[P.vars]) (t : Fin d → Fin Q.vars) where
  data : Presentation P[(P.vars + Q.vars) + 1] R₂
  toric : ∀ k, data.lambda.IsLine (X k)
  regular : data.RegularEquations
  selector : P[P.vars] ⊗[S] P[Q.vars]
  selector_spec :
    let C := P[d]
    letI : Algebra C R₁ := g₀.map.toAlgebra
    letI : Algebra C R₂ := (φ.comp g₀.map).toAlgebra
    let H := R₁ ⊗[C] R₂
    ∃ (π : (P[P.vars] ⊗[S] P[Q.vars]) →+* H) (μ : H →+* R₂)
      (e : H) (loc : Localization.Away e ≃+* R₂),
      (∀ p q, π (p ⊗ₜ[S] q) = P.data.ε p ⊗ₜ[C] Q.data.ε q) ∧
      (∀ r u, μ (r ⊗ₜ[C] u) = φ r * u) ∧
      π selector = e ∧ IsIdempotentElem e ∧ μ e = 1 ∧
      ∀ z, loc (algebraMap H (Localization.Away e) z) = μ z
  left_augmentation :
    data.ε.comp (rename fun i : Fin P.vars ↦ Fin.castAdd 1 (Fin.castAdd Q.vars i)) =
      φ.comp P.data.ε
  right_augmentation :
    data.ε.comp (rename fun j : Fin Q.vars ↦ Fin.castAdd 1 (Fin.natAdd P.vars j)) = Q.data.ε
  selector_augmentation : data.ε (X (Fin.natAdd (P.vars + Q.vars) (0 : Fin 1))) = 1
  equations :
    let left := rename (R := S) fun i : Fin P.vars ↦ Fin.castAdd 1 (Fin.castAdd Q.vars i)
    let right := rename (R := S) fun j : Fin Q.vars ↦ Fin.castAdd 1 (Fin.natAdd P.vars j)
    let V := X (R := S) (Fin.natAdd (P.vars + Q.vars) (0 : Fin 1))
    List.ofFn data.equation =
      (List.ofFn P.data.equation).map left ++ (List.ofFn Q.data.equation).map right ++
        List.ofFn (fun k ↦ left (a k) - right (X (t k))) ++
        [V * ambientEquiv P.vars Q.vars (Polynomial.C selector) - 1]

/-- Paper: Complete Proposition A.3.4.10, p. 489. The same toric presentation
underlies all target framings of the common ambient. -/
@[expose] def CommonTarget.presentation {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    [Algebra S R₁] [Algebra S R₂] {P : PolynomialPresentation R₁} {Q : PolynomialPresentation R₂}
    {φ : R₁ →ₐ[S] R₂} {d : ℕ} {g₀ : Chart S R₁ d}
    {a : Fin d → P[P.vars]} {t : Fin d → Fin Q.vars} (A : CommonTarget P Q φ g₀ a t) :
    PolynomialPresentation R₂ :=
  ⟨(P.vars + Q.vars) + 1, A.data, A.toric⟩

/-- Paper: Complete Proposition A.3.4.10, p. 489. For every pair in the two
finite families, choose a lift to the same regular augmented target. At the
distinguished pair the lift is the original lift followed by the target factor
inclusion, and its derived pullback recovers the given pullback. -/
theorem simultaneous_presentations {m n : ℕ}
    (source : FrameFamily (Fin (m + 1))) (target : FrameFamily (Fin (n + 1)))
    (j₀ : Fin (n + 1)) (φ : source.ring →ₐ[S] target.ring)
    (Φ₀ : ParameterLift (source.vertex 0).toPolynomialPresentation
      (target.vertex j₀).toPolynomialPresentation φ)
    (sourceDim : source.size = source.dim 0)
    (sourceLift : ∀ k : Fin (source.dim 0),
      source.lift 0 (Fin.cast sourceDim.symm k) = X ((source.vertex 0).coord k))
    (sourceSelectors : source.orderedFlag.Selectors) (targetSelectors : target.orderedFlag.Selectors) :
    ∃ (E : Finset (Fin (m + 1))) (hE : E.Nonempty),
      E = (if m = 0 then {0} else Finset.univ.erase 0) ∧
      let F : Finset (Fin (n + 1)) := Finset.univ
      let P := source.orderedFlag.face sourceSelectors E hE
      let Q := target.orderedFlag.face targetSelectors F ⟨j₀, Finset.mem_univ j₀⟩
      let first : E := ⟨E.min' hE, E.min'_mem hE⟩
      let a := fun k : Fin (source.dim 0) ↦
        source.orderedFlag.block E first (source.lift first (Fin.cast sourceDim.symm k))
      let pSlot := fun (i : E) (k : Fin (source.vertex i).vars) ↦
        source.orderedFlag.faceIndex E (Sum.inl ⟨i, k⟩)
      let qSlot := fun (j : Fin (n + 1)) (k : Fin (target.vertex j).vars) ↦
        target.orderedFlag.faceIndex F (Sum.inl ⟨⟨j, Finset.mem_univ j⟩, k⟩)
      let qIn := fun (j : Fin (n + 1)) (k : Fin (target.vertex j).vars) ↦
        Fin.castAdd 1 (Fin.natAdd P.vars (qSlot j k))
      let t := fun k : Fin (source.dim 0) ↦ qSlot j₀ (Φ₀.vars ((source.vertex 0).coord k))
      ∃ (A : CommonTarget P Q φ (source.frame 0) a t)
        (W : ∀ j, FramedPresentation (target.frame j))
        (L : ∀ i j, ParameterLift (source.vertex i).toPolynomialPresentation
          (W j).toPolynomialPresentation φ),
        (∀ k, P.data.ε (a k) = (source.frame 0).map (X k)) ∧
        (∀ j, (W j).toPolynomialPresentation = A.presentation) ∧
        (∀ j k, ((W j).coord k).val = (qIn j ((target.vertex j).coord k)).val) ∧
        (∀ (i : E), i.val ≠ 0 → ∀ j k,
          ((L i j).vars k).val = (Fin.castAdd 1 (Fin.castAdd Q.vars (pSlot i k))).val) ∧
        (∀ j k, ((L 0 j).vars k).val = (qIn j₀ (Φ₀.vars k)).val) ∧
        (source.vertex 0).pullback (W j₀) (L 0 j₀) =
          (source.vertex 0).pullback (target.vertex j₀) Φ₀ ∧
        ∀ i i' j j',
          (source.vertex i).pullback (W j) (L i j) ≫ AffineChart.change (target.frame j) (target.frame j') =
            AffineChart.change (source.frame i) (source.frame i') ≫
              (source.vertex i').pullback (W j') (L i' j') := by sorry

/-- Paper: Complete Proposition A.3.4.10, p. 489. On the polynomial line, two
translated coordinates on each side and the map `x ↦ x + 1` give a test instance
with both polynomial blocks and a fresh selector variable. -/
theorem translated_line_witness :
    ∃ (source target : FrameFamily (Fin 2)) (e₁ : source.ring ≃ₐ[S] P[1])
      (e₂ : target.ring ≃ₐ[S] P[1]) (φ : source.ring →ₐ[S] target.ring)
      (Φ₀ : ParameterLift (source.vertex 0).toPolynomialPresentation
        (target.vertex 0).toPolynomialPresentation φ)
      (sourceDim : source.size = source.dim 0)
      (sourceSelectors : source.orderedFlag.Selectors)
      (targetSelectors : target.orderedFlag.Selectors),
      (∀ i, ∃ k, e₁ ((source.frame i).map (X k)) = X 0 + (i.val : P[1])) ∧
      (∀ j, ∃ k, e₂ ((target.frame j).map (X k)) = X 0 + (j.val : P[1]) + 1) ∧
      e₂ (φ (e₁.symm (X 0))) = X 0 + 1 ∧
      (∀ k : Fin (source.dim 0),
        source.lift 0 (Fin.cast sourceDim.symm k) = X ((source.vertex 0).coord k)) ∧
      let E : Finset (Fin 2) := {1}
      let F : Finset (Fin 2) := Finset.univ
      let P := source.orderedFlag.face sourceSelectors E (Finset.singleton_nonempty 1)
      let Q := target.orderedFlag.face targetSelectors F ⟨0, Finset.mem_univ 0⟩
      let a := fun k : Fin (source.dim 0) ↦
        source.orderedFlag.block E ⟨1, Finset.mem_singleton_self 1⟩
          (source.lift 1 (Fin.cast sourceDim.symm k))
      let t := fun k : Fin (source.dim 0) ↦
        target.orderedFlag.faceIndex F
          (Sum.inl ⟨⟨0, Finset.mem_univ 0⟩, Φ₀.vars ((source.vertex 0).coord k)⟩)
      ∃ (A : CommonTarget P Q φ (source.frame 0) a t)
        (W : ∀ j, FramedPresentation (target.frame j))
        (L : ∀ i j, ParameterLift (source.vertex i).toPolynomialPresentation
          (W j).toPolynomialPresentation φ)
        (p : Fin P.vars) (q : Fin Q.vars),
        (∀ j, (W j).toPolynomialPresentation = A.presentation) ∧
        ambientEquiv P.vars Q.vars (Polynomial.C (X p ⊗ₜ[S] (1 : P[Q.vars]))) ≠
          ambientEquiv P.vars Q.vars (Polynomial.C ((1 : P[P.vars]) ⊗ₜ[S] X q)) ∧
        A.data.ε (ambientEquiv P.vars Q.vars Polynomial.X) = 1 ∧
        (source.vertex 0).pullback (W 0) (L 0 0) = (source.vertex 0).pullback (target.vertex 0) Φ₀ :=
  by sorry

end FixedPullback

end Masullo.ADI
