module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemePathLift
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeDivided

/-!
# Evaluating the Kummer fraction

Paper: Complete I.3.5.3.1, pp. 102–103. The vertex of the global
fraction is computed in the original complex of continuous cochains.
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
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "U" => (ModuleCat.uliftFunctor (Ainf c) : M ⥤ N)
local notation "T" => Functor.mapHomologicalComplex U (ComplexShape.up ℤ)
local notation "D" => Functor.mapDerivedCategory U

namespace Tuple
open OperatorEmpty.Boundary AlgebraRoof.Family BEDecalage.Residue
open Masullo.ADI.Scholze Masullo.ADII.Scholze
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of (Ainf c))
local notation "src" => Marked.Boundary.source c ⋙ Ev
local notation "tgt" => padded (Marked.edgePairs c)
local notation "φ" => Functor.mapDerivedCategoryFactors U

variable (X : Factor)
local notation "m" => Functor.obj (Factor.charts c) X

/-- Reading the four legs commutes with raising coefficients. -/
theorem pointDivided_read :
    (φ).hom.app ((src).obj m) ≫ (pointDivided c).hom.app X =
      (D).map (vertexPath c m) ≫ (φ).hom.app ((tgt).obj m) := by
  let l := liftedPointIso c (integralLeft c) (integralLeft_quasi c)
  let k := liftedPointIso c (pad (Marked.pairsToBar c)) (Marked.allPairs_quasi c)
  have il := (isIso_Q_map_iff_quasiIso _ _).mpr (integralLeft_quasi c X)
  have ik := (isIso_Q_map_iff_quasiIso _ _).mpr (Marked.allPairs_quasi c m)
  exact @liftFraction _ _ _ _ _ _ Q (D) ((T) ⋙ Q) (φ) _ _ _ _ _
    ((integralLeft c).app X) ((integralRight c).app X) ((Marked.allToBar c).app m)
    ((pad (Marked.pairsToBar c)).app m) il ik (l.inv.app X) (k.inv.app m)
    (l.hom_inv_id_app X) (k.hom_inv_id_app m)

section
variable (Y : Marked c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "ε" => OperatorSingleton.forgetIso (CommRingCat.of (Ainf c))
local notation "Z" => smallNerve B (Marked.base Y) (framePolynomial B (Marked.frame Y))
attribute [local instance] Marked.good modelNonunit

/-- Mark before evaluating at the actual nonempty vertex. -/
theorem vertexPath_transport {z : WithTerminal (Marked c)} (h : z = .of Y) :
    ((Levels.sourceMark c Y.frame).hom ≫ (ε).hom.app ((Rel).obj Z)) ≫
        Q.map ((src).map (eqToHom h.symm)) ≫ vertexPath c z ≫ Q.map ((tgt).map (eqToHom h)) =
      Q.map (IntegralLift.kummer c Y.frame Y.units) := by
  subst z
  erw [eqToHom_refl, (src).map_id, (tgt).map_id, Q.map_id, Q.map_id, Category.comp_id,
    Category.id_comp]
  exact vertexPath_live c Y

end

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
