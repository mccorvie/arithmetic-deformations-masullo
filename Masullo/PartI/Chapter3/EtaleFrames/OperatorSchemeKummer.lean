module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeSmall
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeCochain
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreRows_Kummer
import Masullo.PartI.Chapter3.EtaleFrames.OperatorInitialCover

/-!
# From the q-site to divided Kummer cochains on all ordered intersections

Paper: Complete I.3.5.3.1–2, pp. 102–103. Use the integral inverse image
of the divided Witt subcomplex on each labelled intersection. Both arrows
are inverted on a single model of the category of factors, including
those with empty completion. Restriction uses this same roof throughout.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory DerivedCategory
open Masullo.Complete.EInfinity Masullo.ADII.Higher AlgebraRoof.Family
open OperatorEmpty.Boundary AtlasOpens
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard Factor.essentiallySmall

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "RW" => CommRingCat.of (Ainf c)
local notation "μ" => BEPeriods.parameter c
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of (Ainf c))
local notation "U" => Factor.evaluations c
local notation "v" => Functor.whiskerLeft (Factor.evaluations c) (universal μ)
local notation "hp" => fun X => positive μ (Functor.obj (Factor.evaluations c) X)
local notation "hq" => fun X => ready μ (Functor.obj (Factor.evaluations c) X)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "src" => Factor.charts c ⋙ Marked.Boundary.source c ⋙ Ev
local notation "tgt" => Factor.charts c ⋙ Marked.allDivided c
local notation "pairs" => Factor.charts c ⋙ padded (Marked.edgePairs c)
local notation "QF" => Factor.rings ⋙ qLowerComplex (QBase.period c)
local notation "KF" => kummerOnFactors c
local notation "L" T:max => Q.obj (collectQ.obj T)

section

/-- The two strict arrows, read before taking any Čech products. -/
@[expose] def integralLeft :
    AlgebraRoof.Family.preimage μ (v) (hp) ⋙ Ev ⟶ src :=
  Functor.whiskerRight (AlgebraRoof.Family.left μ (v) (hp)) (Ev)

/-- Evaluation on the inverse image lands in the divided Witt complex. -/
@[expose] def integralRight :
    AlgebraRoof.Family.preimage μ (v) (hp) ⋙ Ev ⟶ tgt :=
  Functor.whiskerRight (AlgebraRoof.Family.right μ (v) (hp) (hq)) (Ev)

theorem integralLeft_quasi (X : Factor) : QuasiIso ((integralLeft c).app X) :=
  AlgebraRoof.Family.weak μ ((U).obj X)

theorem integralRight_quasi (X : Factor) : QuasiIso ((integralRight c).app X) := by
  have h := (OperatorEmpty.edge_iff RW μ (Marked.Boundary.inputs c)).mp
    ((Marked.Boundary.integral_iff c).mpr
      (Marked.integral_of_covers c (Marked.coverCriterion c)))
  exact h ((Factor.charts c).obj X)

end

variable {I J : Type} [SmallCategory I] [SmallCategory J]

section

variable (s : I ⥤ Factor)

/-- Apply the integral roof and then the two quasi-isomorphisms through the
divided bar resolution to the whole family at once. -/
@[expose] def dividedIso : (Frames.realize c).obj (s ⋙ src) ≅
    (Frames.realize c).obj (s ⋙ pairs) :=
  (@asIso _ _ _ _ _ (Frames.realize_inverts c (Functor.whiskerLeft s (integralLeft c))
    (fun i => integralLeft_quasi c (s.obj i)))).symm ≪≫
  @asIso _ _ _ _ _ (Frames.realize_inverts c (Functor.whiskerLeft s (integralRight c))
    (fun i => integralRight_quasi c (s.obj i))) ≪≫
  @asIso _ _ _ _ _ (Frames.realize_inverts c
    (Functor.whiskerLeft (s ⋙ Factor.charts c) (Marked.allToBar c))
    (fun i => Marked.allToBar_quasi c ((Factor.charts c).obj (s.obj i)))) ≪≫
  (@asIso _ _ _ _ _ (Frames.realize_inverts c
    (Functor.whiskerLeft (s ⋙ Factor.charts c) (pad (Marked.pairsToBar c)))
    (fun i => Marked.allPairs_quasi c ((Factor.charts c).obj (s.obj i))))).symm

/-- Paper: Complete I.3.5.3.1, p. 102. The q-site identification and
divided Witt evaluation in the derived category of diagrams. -/
@[expose] def qDividedIso : L (s ⋙ QF) ≅ L (s ⋙ KF) :=
  (Frames.selected s).coherentPoint c ≪≫
    @asIso _ _ _ _ _ (Frames.realize_inverts c (Frames.toSelected c s)
      (fun i => Factor.toFactors_quasiIso c (s.obj i))) ≪≫ dividedIso c s

end

local notation "E" => equivSmallModel Factor

/-- The fraction representing exactly the preceding composite on the small model. -/
@[expose] def factorFraction :
    DiagramRoof ((E).inverse ⋙ QF) ((E).inverse ⋙ KF) :=
  (DiagramRoof.represents (qDividedIso c (E).inverse)).choose

theorem factorFraction_iso :
    (factorFraction c).iso = qDividedIso c (E).inverse :=
  (DiagramRoof.represents (qDividedIso c (E).inverse)).choose_spec

/-- One fraction on all factors. -/
@[expose] def qKummerRoof : DiagramRoof (QF) (KF) :=
  DiagramRoof.extend (E) (factorFraction c)

/-- The comparison restricted to a diagram of ordered intersections. -/
@[expose] def qKummer (s : I ⥤ Factor) : L (s ⋙ QF) ≅ L (s ⋙ KF) :=
  ((qKummerRoof c).restrict s).iso

/-- The square in the derived category of the entire receiving diagram. -/
theorem qKummer_change {s : I ⥤ Factor} {t : J ⥤ Factor}
    (k : J ⥤ I) (u : k ⋙ s ⟶ t) :
    DiagramRoof.change k u (QF) ≫ (qKummer c t).hom =
      ((Functor.whiskeringLeft J I N).obj k).mapDerivedCategory.map (qKummer c s).hom ≫
        DiagramRoof.change k u (KF) :=
  DiagramRoof.natural k u (qKummerRoof c)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
