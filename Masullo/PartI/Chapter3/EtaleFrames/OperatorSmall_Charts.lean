module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmall_Identification
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmall_Arrows

/-!
# Recognition on any family of very small rings

Paper: Complete I.3.5.3.1, pp. 102–103. A single arrow over the category with an added empty chart
induces the desired coherent arrow over every very small diagram.
The endpoint identifications are the pullbacks followed by the
respective geometric identifications.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "Qb" => QBase.period c


open Masullo.Complete.EInfinity

namespace SmallCharts

variable {J : Type 1} [SmallCategory J] (V : J ⥤ smoothZ.FullSubcategory)
  (H : ∀ j, VerySmallFrame (V.obj j).obj)
local notation "Um" => WithTerminal (Unmarked c)
local notation "inc" => WithTerminal.incl

open Marked.Boundary

local notation "qs" => qSections Qb
local notation "fs" => IntegralLift.formalFunctor c
local notation "col" => collapse c V H

open SSet SSet.HomotopyCategory OperatorDescent CategoryTheory.MonoidalClosed
open scoped Simplicial
local notation "RW" => CommRingCat.of (Ainf c)
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "U" => Marked.readModules c

/-- The underlying complex of a diagram of derived algebras. -/
@[expose] def underlyingDiagram (X : nerve J ⟶ (D₀).obj) :=
  OperatorSingleton.read X ⋙ (U)

variable {X Y : nerve J ⟶ (TotalLoc.derivedAlgebras (CommRingCat.of (Ainf c))).obj}

/-- The natural transformation of the underlying complexes. -/
@[expose] def underlying (w : Edge pt(X) pt(Y)) :
    underlyingDiagram c X ⟶ underlyingDiagram c Y :=
  Functor.whiskerRight (Strings.readMap w) (U)

variable {A B : nerve (WithTerminal (Unmarked c)) ⟶ (TotalLoc.derivedAlgebras (CommRingCat.of (Ainf c))).obj}

/-- Both identifications on the family restrict from the same two markings. -/
@[expose] def OnDiagram (z : Edge pt(A) pt(B)) (l : qFamily c ≅ modules c A)
    (m : modules c B ≅ formalFamily c) : Prop :=
  ∃ (X Y : nerve J ⟶ (D₀).obj) (w : Edge pt(X) pt(Y)),
      w.IsEquivalence ∧ Strings.arrows w = nerveMap (col) ≫ Strings.arrows z ∧
      ∃ (a : Arrow.mk (underlying c w) =
            Arrow.mk (Functor.whiskerLeft (col) (Marked.Boundary.comparison c z)))
        (d : V ⋙ (qs) ≅ underlyingDiagram c X)
        (e : underlyingDiagram c Y ≅ V ⋙ (fs)),
        d.hom ≫ underlying c w ≫ e.hom = IntegralLift.family c V H ∧
        d.hom = (qIso c V H).hom ≫ Functor.whiskerLeft (col) l.hom ≫ (eqToIso a).inv.left ∧
        e.hom = (eqToIso a).hom.right ≫ Functor.whiskerLeft (col) m.hom ≫ (formalIso c V H).inv

theorem restrict_to_diagram (z : Edge pt(A) pt(B)) (hz : z.IsEquivalence)
    (l : qFamily c ≅ modules c A) (m : modules c B ≅ formalFamily c)
    (h : l.hom ≫ Marked.Boundary.comparison c z ≫ m.hom = sectionMap c) :
    OnDiagram c V H z l m := by
  have := (D₀).property
  obtain ⟨X, Y, w, hw, ha, hb⟩ := Strings.restrict_equivalence (col) z hz
  have k : Arrow.mk (underlying c w) = Arrow.mk (Functor.whiskerLeft (col) (Marked.Boundary.comparison c z)) :=
    OperatorEmpty.Boundary.under_restriction (col) (U) (Strings.readMap w) (Strings.readMap z) hb
  exact ⟨X, Y, w, hw, ha, k, OperatorEmpty.Boundary.restrict_square (col) (underlying c w)
    (Marked.Boundary.comparison c z) (sectionMap c) (IntegralLift.family c V H) l m (qIso c V H)
    (formalIso c V H).symm h (geometric_comparison c V H) k⟩

end SmallCharts

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
