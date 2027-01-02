module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalOperation_Vertical
public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Sections

/-!
# Section arrows before passage to a fibre

Paper: Complete I.3.5.5.1, pp. 107–108. Record the section map as an edge of the functor category and identify its factorization through the chosen coCartesian transport.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U


variable {Z : SSet.{1}}
local notation "H" U:max => hm (ℒ U)
open TauCeti CAlgEndpoint

variable (p : X ⟶ nerve FinPointed.{1})
local notation "A" => (inertSections p : SSet)
variable {m n : FinPointed.{1}} (u : m ⟶ n)
local notation "edgeMap" => SSet.yonedaEquiv.symm (Edge.edge (nerve.edgeMk u))
local notation "opLine" => (lift (snd A Δ[1] ≫ edgeMap) (fst A Δ[1]) ≫ evaluate p)

@[expose] def sectionLine :
    SSet.Homotopy (atArity p m ≫ (fiber p m.vertex).ι) (atArity p n ≫ (fiber p n.vertex).ι) :=
  SSet.Homotopy.mk' opLine
  (by
    have h : (edgeMap).app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = m.vertex := by
      erw [← SSet.yonedaEquiv_const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)),
        ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const,
        Edge.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
    rw [atArity_ι, ι₀, comp_lift_assoc, lift_snd_assoc, const_comp, h, lift_fst])
  (by
    have h : (edgeMap).app _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = n.vertex := by
      erw [← SSet.yonedaEquiv_const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)),
        ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const,
        Edge.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply]
    rw [atArity_ι, ι₁, comp_lift_assoc, lift_snd_assoc, const_comp, h, lift_fst])

@[expose] def sectionEdge :
    Edge (ℒ (atArity p m ≫ (fiber p m.vertex).ι)) (ℒ (atArity p n ≫ (fiber p n.vertex).ι)) :=
  (ihomEdgeEquiv _ _).symm (sectionLine p u)

theorem sectionEdge_eq :
    (sectionEdge p u).edge = SSet.yonedaEquiv (curry opLine) := by
  rw [sectionEdge, ihomEdgeEquiv_symm_apply_edge, sectionLine, SSet.Homotopy.mk'_h]

lemma curry_delta (l : K ⊗ Δ[2] ⟶ X) (i : Fin 3) :
    ((ihom K).obj X).δ i (SSet.yonedaEquiv (curry l)) =
      SSet.yonedaEquiv (curry (K ◁ stdSimplex.δ i ≫ l)) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, ← curry_natural_left]

theorem section_factor [InnerFibration p]
    (T : CoCartesianTransport p (nerve.edgeMk u)) :
    homMk (liftedEdge p T (atArity p m)) ≫
        postArrow (fiber p n.vertex).ι (homMk (operation p u T)) =
      homMk (sectionEdge p u) := by
  let i := (fiber p n.vertex).ι
  let a := operation p u T
  let b := (a.map ((ihom A).map i)).ofEq (post_vertex _ i) (post_vertex _ i)
  rw [postArrow_edge i a b rfl]
  obtain ⟨l,h₂,h₁,_,h₀⟩ := operation_triangle p u T
  apply homMk_comp_homMk
  exact Edge.CompStruct.mk (SSet.yonedaEquiv (curry l))
    (by rw [curry_delta, h₂]; exact (liftedEdge_eq p T (atArity p m)).symm)
    (by rw [curry_delta]; exact h₀.symm)
    (by rw [curry_delta, h₁, sectionEdge_eq])

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
