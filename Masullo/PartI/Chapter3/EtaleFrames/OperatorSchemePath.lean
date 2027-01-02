module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeKummer

/-!
# The integral comparison path before change of module universe

Paper: Complete I.3.5.3.1, pp. 102–103. On a live chart the two
maps into the divided Witt bar recover the Kummer comparison.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory DerivedCategory Masullo.Complete.EInfinity Masullo.ADII.Higher
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "B" => QBase.period c

namespace Tuple
open OperatorEmpty.Boundary AlgebraRoof.Family BEDecalage.Residue
open Masullo.ADI.Scholze Masullo.ADII.Scholze Masullo.Foundations
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of (Ainf c))
local notation "μ" => BEPeriods.parameter c
local notation "src" => Marked.Boundary.source c ⋙ Ev
local notation "tgt" => padded (Marked.edgePairs c)

section

variable (X : WithTerminal (Marked c))
local notation "a" => Functor.obj (Marked.Boundary.inputs c) X
local notation "f" => NatTrans.app (universal μ) a

/-- The fraction of small complexes in the diagram, including the added zero point. -/
@[expose] def vertexPath : Q.obj ((src).obj X) ⟶ Q.obj ((tgt).obj X) :=
  have := (isIso_Q_map_iff_quasiIso _ _).mpr (Marked.allPairs_quasi c X)
  roof ((Ev).map (Levels.forget μ f (positive μ a)))
      ((Ev).map (Levels.lift μ f (positive μ a) (ready μ a)))
      (AlgebraRoof.Family.weak μ a) ≫
    Q.map ((Marked.allToBar c).app X) ≫ inv (Q.map ((pad (Marked.pairsToBar c)).app X))

end

section

private theorem pathPaste {C : Type*} [Category* C] {a b d e f g z : C}
    (x : a ⟶ b) (y : b ⟶ d) (t : d ⟶ e) (u : a ⟶ e) (l : d ⟶ f)
    (r : f ⟶ g) (w : e ⟶ g) (v : z ⟶ g) [IsIso v] (k : a ⟶ z)
    (hx : x ≫ y ≫ t = u) (hl : t ≫ w = l ≫ r) (hk : u ≫ w = k ≫ v) :
    (x ≫ y) ≫ l ≫ r ≫ inv v = k := by
  rw [← Category.assoc l, ← hl, ← Category.assoc, ← Category.assoc, Category.assoc x, hx, hk, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end

variable (X : Marked c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "ε" => OperatorSingleton.forgetIso (CommRingCat.of (Ainf c))
local notation "Z" => smallNerve B (Marked.base X) (framePolynomial B (Marked.frame X))

attribute [local instance] Marked.good modelNonunit

/-- At a nonempty completion the comparison is the actual integral Kummer map. -/
theorem vertexPath_live :
    ((Levels.sourceMark c X.frame).hom ≫ (ε).hom.app ((Rel).obj Z)) ≫
      vertexPath c (.of X) =
        Q.map (IntegralLift.kummer c X.frame X.units) := by
  have h : IsIso (Q.map ((etaComplex («R» := Ainf c) μ).map (powerPath c X.frame X.units))) := (isIso_Q_map_iff_quasiIso _ _).mpr (powerPath_eta_quasiIso c X.frame X.units)
  have g := @pathPaste _ _ _ _ _ _ _ _ _ (Levels.sourceMark c X.frame).hom ((ε).hom.app ((Rel).obj Z))
    (Q.map (Levels.smallPath c X.frame)) (Q.map (envelopePath c X.frame))
    (Levels.levelRoof c X.frame X.units) (Q.map (Levels.dividedPath c X.frame X.units))
    (periodRoof c X.frame X.units)
    (Q.map ((etaComplex («R» := Ainf c) μ).map (powerPath c X.frame X.units))) h
    (Q.map (IntegralLift.kummer c X.frame X.units)) (Levels.sourceMark_bar c X.frame)
    (Levels.levelRoof_square c X.frame X.units) (periodRoof_kummer c X.frame X.units)
  exact g

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
