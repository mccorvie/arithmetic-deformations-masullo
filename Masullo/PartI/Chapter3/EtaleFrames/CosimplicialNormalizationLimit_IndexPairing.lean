module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_IndexStrict
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Strings
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Diagrams

/-!
# The indexed simplex of the evaluation pairing

Paper: Complete I.1.6.4.3, p. 46. Identify the two-variable diagram
and the apex as coherent functors on the full nerve of the parameter category.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve

namespace Masullo.Complete.EInfinity.Holim

open Splice

variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {n m : ℕ}


open Simplicial SSet Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace Indexed

open CAlgEndpoint

variable {J : Type 1} [Category.{0} J]

theorem strict_simplexMap (F : C ⥤ J ⥤ ForgetEnrichment (CochainComplex (ModuleCat.{0} R) ℤ) (KInj R))
    (κ : (nerve J) _⦋n⦌) :
    yonedaEquiv (strict F (show ComposableArrows J n from κ)).simplexMap =
      (families F (closedNerve R)).app _ κ := by
  have h : (strict F (show ComposableArrows J n from κ)).simplexMap =
      yonedaEquiv.symm κ ≫ families F (closedNerve R) := by
    rw [simplexMap, families, ← curry_natural_left]
    congr 1
    ext Δ s
    let α := (stdSimplex.objEquiv s.2).toOrderHom
    let σ : ComposableArrows C Δ.unop.len := s.1
    change ((strict F (show ComposableArrows J n from κ)).pullback α).diagonal σ = _
    rw [strict_pullback, strict_diagonal]
    rfl
  rw [h, yonedaEquiv_comp, yonedaEquiv.apply_symm_apply]

attribute [local instance] uliftCategory

variable (G : C ⥤ ForgetEnrichment (CochainComplex (ModuleCat.{0} R) ℤ) (KInj R))

/-- The coherently constant simplex of dimension zero on the family of vertices. -/
@[expose] def apexCell : Indexed R C 0 :=
  strict (G ⋙ Functor.const (ULift.{1} SimplexCategory)) (ComposableArrows.mk₀ (ULift.up.{1} (⦋0⦌ : SimplexCategory)))

theorem apexCell_map :
    yonedaEquiv (apexCell G).simplexMap =
      (ihomObj₀Equiv _ _).symm (nerveMap G ≫ closedNerve R) := by
  let j := ULift.up.{1} (⦋0⦌ : SimplexCategory)
  let F := G ⋙ Functor.const (ULift.{1} SimplexCategory)
  exact (strict_simplexMap F (nerveEquiv.symm j)).trans (families_vertex F _ j)

end Indexed
end Masullo.Complete.EInfinity.Holim
