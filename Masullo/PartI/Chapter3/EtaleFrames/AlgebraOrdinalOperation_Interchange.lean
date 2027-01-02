module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTransport_Operator

/-!
# Interchange for coherent families

Paper: Complete I.3.5.5.1, pp. 107–108. The two sides of naturality are related by the very same simplicial square.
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


variable {Z : SSet.{1}} {x x' : X _⦋0⦌} {y y' : Y _⦋0⦌}
    {a b c d : Z _⦋0⦌}

def pairEdges (f : Edge x x') (g : Edge y y') :
    Edge (X := X ⊗ Y) (x,y) (x',y') :=
  Edge.mk (X := X ⊗ Y) (f.edge, g.edge) (Prod.ext f.src_eq g.src_eq)
    (Prod.ext f.tgt_eq g.tgt_eq)

theorem square_of_edges (w : X ⊗ Y ⟶ Z)
    (f : Edge x x') (g : Edge y y')
    (i : Edge a b) (j : Edge c d) (m : Edge a c) (n : Edge b d)
    (hi : i.edge = w.app _ (f.edge, (Edge.id y).edge))
    (hj : j.edge = w.app _ (f.edge, (Edge.id y').edge))
    (hm₀ : m.edge = w.app _ ((Edge.id x).edge, g.edge))
    (hn : n.edge = w.app _ ((Edge.id x').edge, g.edge)) :
    homMk i ≫ homMk n = homMk m ≫ homMk j := by
  have l : Edge.CompStruct (pairEdges f (Edge.id y)) (pairEdges (Edge.id x') g)
      (pairEdges f g) := by
    let P := Edge.CompStruct.compId f
    let Q := Edge.CompStruct.idComp g
    exact Edge.CompStruct.mk (X := X ⊗ Y) (P.simplex, Q.simplex) (Prod.ext P.d₂ Q.d₂)
      (Prod.ext P.d₀ Q.d₀) (Prod.ext P.d₁ Q.d₁)
  have r : Edge.CompStruct (pairEdges (Edge.id x) g) (pairEdges f (Edge.id y'))
      (pairEdges f g) := by
    let P := Edge.CompStruct.idComp f
    let Q := Edge.CompStruct.compId g
    exact Edge.CompStruct.mk (X := X ⊗ Y) (P.simplex, Q.simplex) (Prod.ext P.d₂ Q.d₂)
      (Prod.ext P.d₀ Q.d₀) (Prod.ext P.d₁ Q.d₁)
  have ha : w.app _ (x,y) = a := by
    rw [← i.src_eq, hi, ← δ_naturality_apply]
    exact congrArg (w.app _) (pairEdges f (Edge.id y)).src_eq.symm
  have hd : w.app _ (x',y') = d := by
    rw [← n.tgt_eq, hn, ← δ_naturality_apply]
    exact congrArg (w.app _) (pairEdges (Edge.id x') g).tgt_eq.symm
  let e : Edge a d := ((pairEdges f g).map w).ofEq ha hd
  have L : Edge.CompStruct i n e := Edge.CompStruct.mk (l.map w).simplex
    ((l.map w).d₂.trans hi.symm) ((l.map w).d₀.trans hn.symm) (l.map w).d₁
  have R : Edge.CompStruct m j e := Edge.CompStruct.mk (r.map w).simplex
    ((r.map w).d₂.trans hm₀.symm) ((r.map w).d₀.trans hj.symm) (r.map w).d₁
  exact (homMk_comp_homMk L).trans (homMk_comp_homMk R).symm

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
