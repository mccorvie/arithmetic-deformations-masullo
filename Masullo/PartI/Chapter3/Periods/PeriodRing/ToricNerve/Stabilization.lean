module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Labels

/-!
# Adding unused labels to obtain global regular equations

Paper: Complete, I.3.5.3.1, p. 102. A smooth algebra with one presentation
by global relatively regular equations admits such equations after any
given list of generators is supplemented by sufficiently many labels.
Their images may be prescribed, in particular all equal to one.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open MvPolynomial _root_.Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "P[" e "]" => MvPolynomial (Fin e) S

namespace Stabilization

variable {k e : ℕ}
local notation "ι" => (Fin.castAdd e : Fin k → Fin (k+e))
local notation "κ" => (Fin.natAdd k : Fin e → Fin (k+e))

/-- Change the last labels by polynomials in the first ones. -/
def shift (f : Fin e → P[k]) : P[k+e] →ₐ[S] P[k+e] :=
  aeval (Fin.append (fun i => X (ι i)) (fun j => X (κ j) + rename ι (f j)))

theorem shift_left (f : Fin e → P[k]) (i : Fin k) :
    shift f (X (ι i)) = X (ι i) := by
  rw [shift, aeval_X, Fin.append_left]

theorem shift_right (f : Fin e → P[k]) (i : Fin e) :
    shift f (X (κ i)) = X (κ i) + rename ι (f i) := by
  rw [shift, aeval_X, Fin.append_right]

theorem shift_fixed (f : Fin e → P[k]) (x : P[k]) :
    shift f (rename ι x) = rename ι x := by
  have he : (shift f).comp (rename ι) = rename ι := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, rename_X, shift_left]
  exact DFunLike.congr_fun he x

private theorem shift_inv (f g : Fin e → P[k]) (h : ∀ i, f i + g i = 0) :
    (shift f).comp (shift g) = AlgHom.id S P[k+e] := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [shift_left, shift_left]
  · intro j
    rw [shift_right, map_add, shift_right, shift_fixed, add_assoc, ← map_add, h,
      map_zero, add_zero]

def shear (f : Fin e → P[k]) : P[k+e] ≃ₐ[S] P[k+e] :=
  AlgEquiv.ofAlgHom (shift f) (shift (-f)) (shift_inv _ _ (fun i => add_neg_cancel (f i)))
    (shift_inv _ _ (fun i => neg_add_cancel (f i)))

theorem shear_apply (f : Fin e → P[k]) (x : P[k+e]) : shear f x = shift f x := by rfl

variable {R : Type} [CommRing R] [Algebra S R]

/-- A regular presentation with e variables suffices for every presentation
whose first k generators are already surjective and whose last e labels
are arbitrary. -/
theorem equations {U : ToricPresentation e R} (q : Equations U)
    (V : ToricPresentation (k+e) R) (hs : Function.Surjective (V.ε.comp (rename ι))) :
    Nonempty (Equations V) := by
  choose f hf using fun j : Fin e => hs (U.ε (X j) - V.ε (X (κ j)))
  let w₀ := (sumAlgEquiv S (Fin k) (Fin e)).symm.trans (renameEquiv S finSumFinEquiv)
  let w := w₀.trans (shear f)
  have hx (i : Fin k) : w (X i) = X (ι i) := by
    change shear f (w₀ (X i)) = _
    rw [AlgEquiv.trans_apply, ← sumAlgEquiv_X_inl S (Fin k) (Fin e) i,
      AlgEquiv.symm_apply_apply, renameEquiv_apply, rename_X]
    exact (shear_apply f _).trans (shift_left f i)
  have hy (j : Fin e) : V.ε (w (C (X j))) = U.ε (X j) := by
    change V.ε (shear f (w₀ (C (X j)))) = _
    rw [AlgEquiv.trans_apply, ← sumAlgEquiv_X_inr S (Fin k) (Fin e) j,
      AlgEquiv.symm_apply_apply, renameEquiv_apply, rename_X, shear_apply]
    change V.ε (shift f (X (κ j))) = _
    rw [shift_right, map_add, ← AlgHom.comp_apply, hf]
    abel
  have hc : (V.ε.comp w.toAlgHom).comp (IsScalarTower.toAlgHom S P[e]
      (MvPolynomial (Fin k) P[e])) = U.ε := by
    apply MvPolynomial.algHom_ext
    exact hy
  choose t ht using fun i : Fin k => U.onto (V.ε (X (ι i)))
  refine ⟨q.ofGraph w t ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro z
    rw [RingHom.comp_apply, RingHom.comp_apply, eval_C]
    exact DFunLike.congr_fun hc z
  · intro i
    change V.ε (w (X i)) = U.ε (eval t (X i))
    rw [hx, eval_X, ht]

/-- The extra labels can all be assigned the constant value one. -/
theorem pad [Algebra.Smooth S R] (T : ToricPresentation k R)
    {U : ToricPresentation e R} (q : Equations U) :
    ∃ V : ToricPresentation (k+e) R, Nonempty (Equations V) ∧
      (∀ i : Fin k, V.ε (X (ι i)) = T.ε (X i)) ∧
      (∀ j : Fin e, V.ε (X (κ j)) = 1) := by
  let u : P[k+e] →ₐ[S] R := aeval (Fin.append (fun i => T.ε (X i)) (fun _ => 1))
  have hu : u.comp (rename ι) = T.ε := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, rename_X, u, aeval_X, Fin.append_left]
  have hs : Function.Surjective (u.comp (rename ι)) := hu.symm ▸ T.onto
  obtain ⟨V, hV⟩ := ToricPresentation.exists_of_eval inferInstance u
    (fun y => by obtain ⟨x, hx⟩ := hs y; exact ⟨rename ι x, hx⟩)
  refine ⟨V, equations q V (by rw [hV]; exact hs), ?_, ?_⟩
  · intro i
    simp only [hV, u, aeval_X, Fin.append_left]
  · intro j
    simp only [hV, u, aeval_X, Fin.append_right]

end Stabilization
end Masullo.ADII.Scholze.ToricNerve
