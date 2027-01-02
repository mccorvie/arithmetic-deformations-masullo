module

public import Masullo.Foundations.ChartSite.NormalizedLimit
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-!
# Surjections of normalized terms

Paper: Complete I.3.5.3.1, pp. 102–103. Lifting a single normalized class only requires a surjection in that cosimplicial degree.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

open Masullo.Foundations.ChartSite Masullo.Foundations.ChartSite.NormalizedLimit
open AlgebraicTopology Opposite
open scoped Simplicial

open AlgebraicTopology.DoldKan

variable {X Y : CosimplicialObject (ModuleCat.{0} R)}

private theorem normalized_fixed (n : ℕ) (x : cosimplicialNormSubmodule X n) :
    ((PInfty (X := X.op)).f n).unop.hom x.val = x.val := by
  let a := ModuleCat.ofHom (cosimplicialNormSubmodule X n).subtype
  have h : DegeneraciesVanish (X := X.op) (n := n) a.op := by
    cases n with
    | zero => exact (degeneraciesVanish_zero_iff_true _).mpr trivial
    | succ n =>
      apply (degeneraciesVanish_succ_iff _).mpr
      intro i
      have hz : a ≫ X.σ i = 0 :=
        ModuleCat.hom_ext <| LinearMap.ext fun z =>
          (mem_cosimplicialNormSubmodule_succ X n z.val).mp z.property i
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) a.op).mp h
  have hp := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at hp
  have he : a ≫ ((PInfty (X := X.op)).f n).unop = a := congrArg Quiver.Hom.unop hp
  exact ConcreteCategory.congr_hom he x

private theorem projection_normalized (n : ℕ) (x : X.obj ⦋n⦌) :
    ((PInfty (X := X.op)).f n).unop.hom x ∈ cosimplicialNormSubmodule X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply (mem_cosimplicialNormSubmodule_succ X n _).mpr
    intro i
    have h : ((PInfty (X := X.op)).f (n+1)).unop ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom h x

/-- Lift an element, then project it to the joint kernel of the codegeneracies. -/
theorem normalized_lift (π : X ⟶ Y) (n : ℕ) (h : Function.Surjective (π.app ⦋n⦌).hom)
    (y : cosimplicialNormSubmodule Y n) :
    ∃ x : cosimplicialNormSubmodule X n, (π.app ⦋n⦌).hom x.val = y.val := by
  obtain ⟨z,hz⟩ := h y.val
  have he := PInfty_f_naturality n (X := Y.op) (Y := X.op) (NatTrans.op π)
  have e : ((PInfty (X := X.op)).f n).unop ≫ π.app ⦋n⦌ =
      π.app ⦋n⦌ ≫ ((PInfty (X := Y.op)).f n).unop :=
    congrArg Quiver.Hom.unop he
  refine ⟨⟨_,projection_normalized n z⟩,(ConcreteCategory.congr_hom e z).trans ?_⟩
  exact (congrArg ((PInfty (X := Y.op)).f n).unop.hom hz).trans (normalized_fixed n y)
end Masullo.Complete.EInfinity.BEDecalage.Residue
