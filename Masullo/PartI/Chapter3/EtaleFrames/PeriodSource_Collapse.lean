module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUncollapsed_Boundary
import Masullo.PartI.Chapter3.EtaleFrames.OperatorEmpty_Terminal

/-!
# Collapse of empty intersections as a map of algebras

Paper: Complete I.3.5.3.1, pp. 102–103. Use the terminal chain algebra
on an empty completed intersection. Its underlying map is the prescribed
zero map of complexes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
open Masullo.Foundations.ChartSite Masullo.Complete.EInfinity Principal
open scoped NormedField Valued Classical Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "Qb" => QBase.period c
local notation "RW" => CommRingCat.of (Ainf c)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of (Ainf c))

variable {I : Type 1} [SmallCategory I] (P : Frames I)
open FramedDiagram
local notation "Bdy" => Marked.Boundary.source c
local notation "node₀(" x ")" => node c (Frames.rings P) (Frames.frame P) x

@[expose] def boundary : I ⥤ ChainAlgebra RW :=
  collapse c P.rings P.frame P.images ⋙ Bdy

@[expose] def terminal (j : I) (h : ¬Nontrivial ((qTarget Qb).obj (P.rings.obj j))) :
    IsTerminal ((boundary c P).obj j) := by
  change IsTerminal ((Bdy).obj node₀(j))
  rw [node_empty c P.rings P.frame j h]
  exact OperatorEmpty.terminal_universal RW

/-- Component before inverting any quasi-isomorphisms. -/
@[expose] def atNode (j : I) : (P.algebra c).obj j ⟶ (boundary c P).obj j :=
  if h : Nontrivial ((qTarget Qb).obj (P.rings.obj j)) then
    (Bdy).map (eqToHom (node_of c P.rings P.frame j h).symm)
  else (terminal c P j h).from _

theorem atNode_live (j : I) (h : Nontrivial ((qTarget Qb).obj (P.rings.obj j))) :
    atNode c P j = (Bdy).map (eqToHom (node_of c P.rings P.frame j h).symm) :=
  dite_eq_left h

theorem atNode_underlying (j : I) : (Ev).map (atNode c P j) = P.atNode c j := by
  by_cases h : Nontrivial ((qTarget Qb).obj (P.rings.obj j))
  · rw [atNode_live c P j h, P.atNode_live c j h]
    rfl
  · exact (P.vanishing c j h).eq_of_tgt _ _

theorem atNode_natural {i j : I} (f : i ⟶ j) :
    (P.algebra c).map f ≫ atNode c P j = atNode c P i ≫ (boundary c P).map f := by
  by_cases h : Nontrivial ((qTarget Qb).obj (P.rings.obj j))
  · have g := SmallCharts.pull c P.rings f h
    change _ = atNode c P i ≫ (Bdy).map (collapseMap c P.rings P.frame P.images f)
    erw [atNode_live c P j h, atNode_live c P i g,
      collapseMap_of c P.rings P.frame P.images f g h, ← CategoryTheory.Functor.map_comp,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_comp]
    rfl
  · exact (terminal c P j h).hom_ext _ _

@[expose] def collapseAlgebra : P.algebra c ⟶ boundary c P where
  app := atNode c P
  naturality _ _ f := atNode_natural c P f

theorem collapse_quasi (j : I) : QuasiIso ((Ev).map ((collapseAlgebra c P).app j)) := by
  rw [show (collapseAlgebra c P).app j = atNode c P j from rfl, atNode_underlying]
  exact P.atNode_quasiIso c j

open Principal.Tuple

/-- Products on all uncollapsed intersections, functorially in the atlas. -/
@[expose] def rows : Atlas × SimplexCategory ⥤ ChainAlgebra RW :=
  terms (Factor.allFrames.algebra c)

/-- Map to the exact left endpoint of the integral comparison roof. -/
@[expose] def toRows : rows c ⟶ envelopes c :=
  transform (collapseAlgebra c Factor.allFrames)

theorem toRows_quasi (d : Atlas × SimplexCategory) :
    QuasiIso ((Ev).map ((toRows c).app d)) :=
  transform_quasiIso _ (collapse_quasi c Factor.allFrames) d

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
