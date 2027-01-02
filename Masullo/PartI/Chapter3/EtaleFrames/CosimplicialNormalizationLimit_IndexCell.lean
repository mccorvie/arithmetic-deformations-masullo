module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_IndexNaturality
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# A simplex in the category of coherent functors

Paper: Complete I.1.6.4.3, p. 46. The simplex retains the parameter
maps and recovers its original value at each parameter object.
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

variable (D : Indexed R C n)

/-- Apply an indexed simplex to a string of parameters and a simplex of the index. -/
@[expose] def evaluate : nerve C ⊗ Δ[n] ⟶ dgNerve R (KInj R) where
  app Δ := TypeCat.ofHom fun s ↦
    (D.pullback (stdSimplex.objEquiv s.2).toOrderHom).diagonal
      (show ComposableArrows C Δ.unop.len from s.1)
  naturality Δ Δ' f := by
    ext s
    let σ : ComposableArrows C Δ.unop.len := s.1
    let β := (stdSimplex.objEquiv s.2).toOrderHom
    let α := f.unop.toOrderHom
    change (D.pullback (β.comp α)).diagonal (restrictString σ α) =
      ((D.pullback β).diagonal σ).map α
    rw [diagonal_pull, pullback_comp]

/-- The corresponding simplex in the internal hom. -/
@[expose] def simplexMap : Δ[n] ⟶ (ihom (nerve C)).obj (dgNerve R (KInj R)) :=
  curry D.evaluate

theorem simplexMap_reindex (β : ⦋m⦌ ⟶ ⦋n⦌) :
    stdSimplex.map β ≫ D.simplexMap = (D.pullback β.toOrderHom).simplexMap := by
  rw [simplexMap, simplexMap, ← curry_natural_left]
  congr 1
  ext Δ x
  let α := (stdSimplex.objEquiv x.2).toOrderHom
  let σ : ComposableArrows C Δ.unop.len := x.1
  change (D.pullback (β.toOrderHom.comp α)).diagonal σ =
    ((D.pullback β.toOrderHom).pullback α).diagonal σ
  rw [pullback_comp]

theorem simplexMap_eval (a : C) :
    D.simplexMap ≫ evalAt (nerveEquiv.symm a) _ = cell (D.value a) := by
  erw [simplexMap, SSet.curry_evalAt (nerveEquiv.symm a) D.evaluate]
  apply yonedaEquiv.injective
  rw [yonedaEquiv_cell]
  change (D.pullback OrderHom.id).diagonal ((Functor.const _).obj a) = _
  rw [pullback_id, diagonal_const]

end Indexed
end Masullo.Complete.EInfinity.Holim
