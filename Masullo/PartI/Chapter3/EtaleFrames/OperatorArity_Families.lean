module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorArity_Reflection

/-!
# Family equivalence inside the category of algebra sections

Paper: Complete I.3.5.3.1, pp. 102–103. An equivalence of the underlying functors that lies over the identity on the entire parameter space induces an equivalence of the original families of inert-preserving sections.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Arity

open CategoryTheory SSet TauCeti
open scoped Simplicial CategoryTheory.Prod
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open SSet.HomotopyCategory

variable {K X : SSet.{1}}
local notation "B" => nerve (FinPointed : Type 1)
local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable (q : X ⟶ B)

variable [InnerFibration q]

theorem detect_vertical (f g : K ⟶ (inertSections q : SSet))
    (h : OperatorSingleton.Vertical q (run q f) (run q g)) :
    Equivalent (inertSections q : SSet) f g := by
  obtain ⟨e,he,hv⟩ := h
  let v := restrictedPath (𝟙 (B ⊗ K)) e
  have h₀ : ι₀ ≫ v = f ≫ includeSections q := by
    dsimp only [v]
    rw [restricted_zero, Category.id_comp, run_curry, includeSections]
  have h₁ : ι₁ ≫ v = g ≫ includeSections q := by
    dsimp only [v]
    rw [restricted_one, Category.id_comp, run_curry, includeSections]
  obtain ⟨H,hH⟩ := lift_inert q f g v h₀ h₁ (path_sections e hv)
  refine ⟨(ihomEdgeEquiv f g).symm H,
    (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr fun x => ?_⟩
  apply inert_detect
  let j := lift (𝟙 B) (SSet.const x) ≫ 𝟙 (B ⊗ K)
  refine (Edge.isEquivalence_iff_of_edge_eq (e' := e.map ((pre j).app X)) ?_).mpr
    (he.map _)
  rw [track_edge, hH]
  dsimp only [v]
  rw [restricted_vertex, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

end Masullo.Complete.EInfinity.OperatorDescent.Arity
