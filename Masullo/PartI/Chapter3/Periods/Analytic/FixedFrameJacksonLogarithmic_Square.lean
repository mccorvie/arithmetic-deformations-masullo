module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Vertex
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Witt
public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Cech

/-!
# Comparison with the named homogeneous q-envelope map

Paper: Complete I.3.5.3.1, p. 102. Compare at every vertex of every
simplex and at every homogeneous tuple. The lower arrow comes from the
tower map for the frame slots, even if there are extra generating units.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.JacksonLog

open CategoryTheory TauCeti TauCeti.Perfectoid Masullo.ADII Masullo.ADI.Primewise
open KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open scoped NormedField Valued TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => WittVector.teichmuller q (Cyclo.ε c) - 1

variable {R : smoothZ.FullSubcategory} (F : VerySmallFrame R.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
local notation "B" => QBase.period c
local notation "P" => framePolynomial (QBase.period c) F
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => periodUnits c F s
local notation "T" => Completed c b V
local notation "Y" => WittVector q (PreTilt T q)
local notation "θ" => WittVector.fontaineTheta T q
local notation "G" => KummerTorus.gamma q (Finset.card (Subtype.val s)) O

theorem label_slot (i : Fin F.d) :
    integralSlot B F s (label F i) = frameSlots c F s i := by
  apply s.val.equivFin.symm.injective
  apply Subtype.ext
  apply Units.ext
  rw [integralSlot_val, label_coord, ← periodUnits_val c F s, periodUnits_frame,
    frameUnits_val, formalEquiv_functions]

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
local notation "Z" => normalizedPoint c F s

local instance enlargedPerfectoid : IsIntegralPerfectoid q T :=
  bs_17_2_enlargedKummer_perfectoid_proved c F s

local instance enlargedComplete : IsAdicComplete (RingHom.ker θ) Y :=
  kernel_complete c (modelScalars c F s)

variable {m : SimplexCategory} (D : SmallEnvelope (.period c) R (framePolynomial (.period c) F) m)
  (g : Fin (m.len+1) → KummerTorus.gamma p.val s.val.card 𝒪[c.C])
  (k : Fin (m.len+1))

/-- The extension of the actual homogeneous evaluation to the q-PD
ideal completion. It is evaluated on an integral vertex below. -/
def envelopePoint : AdicCompletion D.test.obj.J D.test.obj.U.right.obj.carrier →+* Y :=
  extendPoint D.test.obj.J (RingHom.ker θ) (smallWitt c F s D g).hom.map.right.hom.toRingHom
    (smallWitt c F s D g).hom.ideal_le

theorem envelopePoint_of (x : D.test.obj.U.right.obj.carrier) :
    envelopePoint c F s D g (algebraMap D.test.obj.U.right.obj.carrier _ x) =
      (smallWitt c F s D g).hom.map.right.hom.toRingHom x :=
  extendPoint_of D.test.obj.J (RingHom.ker θ) _ (smallWitt c F s D g).hom.ideal_le x

theorem envelopePoint_vertex (i : Fin F.d) :
    envelopePoint c F s D g (vertex B F D k (F.x (MvPolynomial.X i))) =
      wittAction c b V (g k) (towerTeich c b V (frameSlots c F s i)) := by
  rw [vertex_X, envelopePoint_of]
  refine (smallWitt_X c F s D g k (label F i)).trans ?_
  rw [label_slot, towerTeich_ofRoots]
  rfl

theorem envelopePoint_residue (a : R.obj) :
    θ (envelopePoint c F s D g (vertex B F D k a)) =
      modelToTower c F s (integralInput B R a) := by
  let f := smallWitt c F s D g
  apply (normalizedPoint_reduce c F s _ _).mp
  refine (extendPoint_reduce D.test.obj.J (RingHom.ker θ) f.hom.map.right.hom.toRingHom
    f.hom.ideal_le (vertex B F D k a)).trans ?_
  rw [vertex_reduce]
  exact congrArg (fun y => qPointHom B (R := R) (E := (Z).obj) y (integralInput B R a)) f.map_val

section Cech
open Masullo.Foundations.ChartSite
variable [d : SmallEnvelopes (.period c) R (framePolynomial (.period c) F)]

/-- This really extends the component used to form the canonical map on sections. -/
theorem envelopePoint_cech (x : (d.env m).test.obj.U.right.obj.carrier) :
    envelopePoint c F s (d.env m) g
        (algebraMap (d.env m).test.obj.U.right.obj.carrier _ x) =
      (((cechComparison c F s).app m) x).val g :=
  envelopePoint_of c F s (d.env m) g x

end Cech

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
local notation "j" => frameSlots c F s
local notation "π" => reindex c b U V j (periodUnits_frame c F s)
local notation "W" => WittVector q (PreTilt (Completed c b U) q)

/-- The map of Witt rings from the fixed tower to the enlarged tower. -/
@[expose] def reindexWitt : W →+* Y := periodMap q (π).completed

theorem reindexWitt_teich (i : Fin F.d) :
    reindexWitt c F s (towerTeich c b U i) = towerTeich c b V (j i) :=
  reindex_teich c b U V j (periodUnits_frame c F s) i

theorem reindexWitt_residue (a : R.obj) :
    θ (reindexWitt c F s (fixedPoint c F a)) =
      modelToTower c F s (integralInput B R a) := by
  rw [reindexWitt, periodMap_theta, fixedPoint_theta, levelZero, modelToTower,
    ← formalEquiv_functions c F a]
  simp only [RingHom.comp_apply, TowerMap.completed_stage, TowerMap.over,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]

theorem reindexWitt_action (v : G) (x : W) :
    reindexWitt c F s (wittAction c b U (project c j v) x) =
      wittAction c b V v (reindexWitt c F s x) := by
  let f := (π).completed
  have he : f.comp (completedAction c b U (project c j v)).toAlgHom.toRingHom =
      (completedAction c b V v).toAlgHom.toRingHom.comp f :=
    RingHom.ext fun y => (completedAction_reindex c b U V j (periodUnits_frame c F s) v y).symm
  have e := congrArg (periodMap q) he
  rw [periodMap_comp, periodMap_comp, ← wittAction_period, ← wittAction_period] at e
  exact DFunLike.congr_fun e x

/-- The two paths from the integral algebra to the enlarged Witt ring agree.
Coordinate values use the actual q-envelope map. Étaleness extends the
comparison from these coordinates to every function. -/
theorem vertex_square (a : R.obj) :
    envelopePoint c F s D g (vertex B F D k a) =
      reindexWitt c F s (wittAction c b U (project c j (g k)) (fixedPoint c F a)) := by
  rw [reindexWitt_action]
  let u := (envelopePoint c F s D g).comp (vertex B F D k)
  let v := (wittAction c b V (g k)).comp ((reindexWitt c F s).comp (fixedPoint c F))
  have h := integralLift F θ IsIntegralPerfectoid.surjective_fontaineTheta
    ((modelToTower c F s).comp (integralInput B R))
    (fun i => u (F.x (MvPolynomial.X i))) (fun i => envelopePoint_residue c F s D g k _)
  suffices u = v from DFunLike.congr_fun this a
  apply h.unique ⟨fun _ => rfl, envelopePoint_residue c F s D g k⟩
  constructor
  · intro i
    change wittAction c b V (g k) (reindexWitt c F s (fixedPoint c F _)) =
      envelopePoint c F s D g (vertex B F D k _)
    rw [fixedPoint_X, reindexWitt_teich, envelopePoint_vertex]
  · intro x
    simp only [v, RingHom.comp_apply, wittAction_period, periodMap_theta, reindexWitt_residue]
    exact modelToTower_fixed c F s (g k) _

end Masullo.Foundations.PrismaticSite.AOmega.JacksonLog
