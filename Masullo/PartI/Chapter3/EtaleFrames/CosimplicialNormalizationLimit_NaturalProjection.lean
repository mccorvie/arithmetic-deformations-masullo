module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_TotalFunctor

/-!
# Strict naturality of the higher projection maps

Paper: Complete I.1.6.3.1 and I.1.6.4.3, pp. 43 and 46.
Every component of the cone in the differential graded nerve
commutes with the maps of total complexes.
-/

public section
noncomputable section

open CategoryTheory Finset

namespace Masullo.Complete.EInfinity.Holim

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]

open TauCeti Splice

private theorem evaluate_closed {X Y : KInj R} (f : X.obj ⟶ Y.obj)
    {p : ℤ} (x : X.obj.X p) :
    ev R x 0 p (add_zero p) (dgClosedHom R (closedOf X Y f)) = (f.f p).hom x := by
  rw [dgClosedHom_closedOf, ev_apply]
  exact congrArg (fun z ↦ ModuleCat.Hom.hom z x)
    (CochainComplex.HomComplex.Cochain.ofHom_v _ _)

variable {F G : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

theorem Diagram.pr_natural (φ : F ⟶ G) {k : ℕ} (κ : ComposableArrows J k)
    (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d : ℤ) :
    mul (dgClosedHom R ((totalClosed R J).map φ))
        ((Diagram.ofFunctor G).pr κ j S d) d =
      mul ((Diagram.ofFunctor F).pr κ j S d)
        (dgClosedHom R ((replacementFunctor R).map (φ.app (κ.obj j)))) d := by
  apply ev_ext
  intro p q hq x
  erw [mul_eq _ _ (zero_add _), mul_eq _ _ (add_zero _), zero_mul, mul_zero,
    Int.negOnePow_zero, one_smul, one_smul,
    ev_comp R x _ _ (zero_add d) (add_zero p) hq, ev_comp R x _ _ (add_zero d) hq (add_zero q),
    zero_mul, mul_zero, Int.negOnePow_zero, one_smul, one_smul]
  erw [evaluate_closed, evaluate_closed, Diagram.ev_proj, Diagram.ev_proj]
  rfl

end Masullo.Complete.EInfinity.Holim
