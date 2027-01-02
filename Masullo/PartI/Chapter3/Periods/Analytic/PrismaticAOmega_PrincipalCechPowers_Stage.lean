module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Split
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Nerve

/-!
# Integral models of the finite levels of the powers of the frame

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5, Lemma 5.5. The finite level `n` of the power of
the frame with `k + 1` factors is the generic fibre of the finite product of copies of the integral
model of level `n`, indexed by the tuples of `k` elements of the finite Kummer group. The projection
to the factor `t` is given by the action of the product of the first `t` elements.

* `pairLeg`, `pairBase`: the maps of integral models.
* `edgeSplit`: the splitting of the tensor powers in edge coordinates.
* `powerModel`, `powerStageIso`, `powerStageIso_leg`: the chart and its projections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite Ideal PiTensorProduct
open TauCeti TauCeti.AdicSpace TauCeti.Huber affineGeneric AnalyticSite ProEtale
open KummerTorus EtaleKummerTower EnlargedKummer LocalizedTower FixedCech AOmega.GlobalComparison
open scoped TensorProduct nonZeroDivisors NormedField Valued

section Single

variable {R D G : Type} [CommRing R] [CommRing D] [Algebra R D] [Group G] [MulSemiringAction G D]
  {k : ℕ}

private theorem splitSingle (u : (⨂[R] _ : Fin (k+1), D) → (Fin k → G) → D)
    (hu : ∀ a g, u (tprod R a) g = a 0 * ∏ i, g i • a i.succ)
    (g : Fin k → G) (i : Fin (k+1)) (x : D) :
    u (singleAlgHom i x) (relativeVertices k g) = Fin.partialProd g i • x := by
  rw [singleAlgHom_apply, hu, MonoidHom.mulSingle_apply]
  cases i using Fin.cases with
  | zero => simp [Pi.mulSingle_eq_of_ne, Fin.succ_ne_zero]
  | succ i =>
    rw [Finset.prod_eq_single i]
    · simp [Fin.succ_ne_zero, relativeVertices_apply]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne (Fin.succ_injective _ |>.ne hj), smul_one]
    · simp

end Single

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj) (k n : ℕ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "S" n:max => Aux(q, c, b, U, n)
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "μ" n:max => (Fin (VerySmallFrame.d F) → rootsOfUnity (q ^ n) O)
local notation "J" k:max n:max => (Fin k → (Fin (VerySmallFrame.d F) → rootsOfUnity (q ^ n) O))
local notation "R₀" => GenericRing q Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)

local instance stagePower (n : ℕ) : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
local instance stageAlgebra (n : ℕ) : Algebra R₀ (K n) :=
  awayAlgebra q R₀ (K n) (base c b U n)
local instance stageAction (n : ℕ) : MulSemiringAction (μ n) (K n) :=
  awayAction q (K n) (finiteTwist c b U n)

section Integral

/-- The finite set of tuples of elements of the Kummer group of level `n`. -/
theorem tuples_finite : Finite (J k n) := inferInstance

/-- The projection to the factor `t` on integral models. -/
@[expose] def pairLeg (t : Fin (k+1)) : S n →+* (J k n → S n) :=
  RingHom.pi fun h => (finiteTwist c b U n (Fin.partialProd h t)).toAlgHom.toRingHom

theorem pairLeg_apply (t : Fin (k+1)) (x : S n) (h : J k n) :
    pairLeg c F k n t x h = finiteTwist c b U n (Fin.partialProd h t) x := rfl

/-- The structure map of the integral model of the power. -/
@[expose] def pairBase : Model →+* (J k n → S n) := (Pi.constRingHom (J k n) (S n)).comp (levelMap c F n)

theorem pairBase_apply (x : Model) (h : J k n) : pairBase c F k n x h = levelMap c F n x := rfl

end Integral

section Generic

/-- The splitting of the tensor power of the finite étale algebra, in edge coordinates. -/
def edgeSplit : (⨂[R₀] _ : Fin (k+1), K n) ≃+* (J k n → K n) :=
  (finiteCech c b U n k).toRingEquiv.trans
    (RingEquiv.piCongrLeft' (fun _ => K n) (relativeVertices k).symm)

theorem edgeSplit_apply (x : ⨂[R₀] _ : Fin (k+1), K n) (h : J k n) :
    edgeSplit c F k n x h = finiteCech c b U n k x (relativeVertices k h) := by rfl

/-- On the factor `t` the splitting is the action of the product of the first `t` elements. -/
theorem edgeSplit_single (t : Fin (k+1)) (x : K n) (h : J k n) :
    edgeSplit c F k n (singleAlgHom t x) h = twistK c F n (Fin.partialProd h t) x := by
  refine (splitSingle («R» := R₀) (finiteCech c b U n k) (finiteCech_apply c b U n) h t x).trans ?_
  refine DFunLike.congr_fun (f := MulSemiringAction.toRingHom (μ n) (K n) (Fin.partialProd h t))
    (g := twistK c F n (Fin.partialProd h t)) (generic_ext q fun y => ?_) x
  rw [twistK_apply]
  exact awayAction_apply q (K n) (finiteTwist c b U n) (Fin.partialProd h t) y

/-- On the scalars the splitting is constant. -/
theorem edgeSplit_base (x : (affineChart c E).R) (h : J k n) :
    edgeSplit c F k n (tensorBase («K» := K n) (FixedCech.frameScalars c E F) k x) h = frameMap c F n x := by
  have e := DFunLike.congr_fun ((frameTensorChart c E F k n).over 0) x
  refine (congrArg (fun y => edgeSplit c F k n y h) e.symm).trans ?_
  refine (edgeSplit_single c F k n 0 (frameMap c F n x) h).trans ?_
  rw [Fin.partialProd_zero, twistK_one, RingHom.id_apply]

/-- The coordinates of the generic fibre of the integral model of the power. -/
def powerCoord : GenericRing q (J k n → S n) ≃+* ⨂[R₀] _ : Fin (k+1), K n :=
  (genericPi q (J k n)).trans (edgeSplit c F k n).symm

theorem powerCoord_split (x : GenericRing q (J k n → S n)) (h : J k n) :
    edgeSplit c F k n (powerCoord c F k n x) h = genericPi q (J k n) x h :=
  congrFun ((edgeSplit c F k n).apply_symm_apply _) h

theorem powerCoord_base (x : (affineChart c E).R) :
    powerCoord c F k n ((genericHom q (pairBase c F k n)).toRingHom x) =
      tensorBase («K» := K n) (FixedCech.frameScalars c E F) k x := by
  apply (edgeSplit c F k n).injective
  funext h
  rw [powerCoord_split, edgeSplit_base]
  refine DFunLike.congr_fun (f := ((Pi.evalRingHom (fun _ => K n) h).comp
    (genericPi q (J k n)).toRingHom).comp (genericHom q (pairBase c F k n)).toRingHom)
      (g := frameMap c F n) (generic_ext q fun y => ?_) x
  rw [← genericHom_levelMap, genericHom_apply]
  change genericPi q (J k n) ((genericHom q (pairBase c F k n)).toRingHom (algebraMap _ _ y)) h = _
  rw [genericHom_apply, genericPi_of, pairBase_apply]

end Generic

section PowerModel

theorem auxPower_complete : IsAdicComplete (span {(q : J k n → S n)}) (J k n → S n) :=
  pi_complete q (J k n)

theorem auxPower_regular : (q : J k n → S n) ∈ (J k n → S n)⁰ :=
  pi_regular q (J k n) (frameAux_regular c F n)

theorem pairBase_finite : (pairBase c F k n).Finite := by
  let := (levelMap c F n).toAlgebra
  have : Module.Finite Model (S n) := levelMap_finite c F n
  exact inferInstanceAs (Module.Finite Model (J k n → S n))

theorem pairBase_finiteEtale : (genericHom q (pairBase c F k n)).IsFiniteEtale := by
  have := affineModel_complete c E
  have := auxPower_complete c F k n
  refine genericHom_finiteEtale q (affineModel_regular c E) (auxPower_regular c F k n)
    (pairBase c F k n) (pairBase_finite c F k n) ?_
  let := (frameMap c F n).toAlgebra
  have h := frameMap_finiteEtale c F n
  have : Module.Finite (affineChart c E).R (K n) := h.1
  have : Algebra.Etale (affineChart c E).R (K n) := h.2
  let r := algebraMap (affineChart c E).R (J k n → K n)
  have e : (genericHom q (pairBase c F k n)).toRingHom =
      (genericPi q (J k n)).symm.toRingHom.comp r := RingHom.ext fun x => by
    apply (genericPi q (J k n)).injective
    funext h
    refine (powerCoord_split c F k n _ h).symm.trans ?_
    refine (congrArg (fun y => edgeSplit c F k n y h) (powerCoord_base c F k n x)).trans ?_
    refine (edgeSplit_base c F k n x h).trans ?_
    exact (congrFun ((genericPi q (J k n)).apply_symm_apply (r x)) h).symm
  rw [e]
  have hf : r.Finite := inferInstanceAs (Module.Finite (affineChart c E).R (J k n → K n))
  have he : r.Etale := inferInstanceAs (Algebra.Etale (affineChart c E).R (J k n → K n))
  exact ⟨(genericPi q (J k n)).symm.finite.comp hf, RingHom.Etale.stableUnderComposition _ _ he
    (RingHom.Etale.of_bijective (genericPi q (J k n)).symm.bijective)⟩

theorem auxPower_noetherian : IsStronglyNoetherian (GenericRing q (J k n → S n)) := by
  have := auxPower_complete c F k n
  have := generic_hausdorff q (auxPower_regular c F k n)
  have := generic_complete q (auxPower_regular c F k n)
  exact (pairBase_finiteEtale c F k n).isFinite.isTopologicallyFiniteType
    |>.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian

/-- The complete Tate chart of the integral model of the power. -/
@[expose] def powerChart : TateChart.{0} :=
  letI := auxPower_complete c F k n
  integralChart q (J k n → S n) (auxPower_regular c F k n) (auxPower_noetherian c F k n)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5, Lemma 5.5. The generic fibre of the integral
model is a realization of the tensor power of the finite étale algebra of level `n`. -/
@[expose] def powerModel :
    FiniteModel (affineChart c E) (tensorBase («K» := K n) (FixedCech.frameScalars c E F) k) where
  chart := powerChart c F k n
  map := genericHom q (pairBase c F k n)
  finite := pairBase_finiteEtale c F k n
  coord := powerCoord c F k n
  «over» := powerCoord_base c F k n

theorem powerLeg_over (t : Fin (k+1)) :
    (singleAlgHom («R» := R₀) (A := fun _ : Fin (k+1) => K n) t).toRingHom.comp (frameMap c F n) =
      tensorBase («K» := K n) (FixedCech.frameScalars c E F) k := (frameTensorChart c E F k n).over t

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5. The generic fibre of the integral model is the
finite level of the power of the frame. -/
@[expose] def powerStageIso : (powerModel c F k n).obj ≅ (frameFibrePowers c F k).W.F.obj (op n) :=
  (powerModel c F k n).compareIso (frameTensorChart c E F k n).model ≪≫ (frameTensorChart c E F k n).iso

/-- The projections of the finite level are given by the maps on the tensor factors. -/
theorem powerStageIso_leg (t : Fin (k+1)) :
    (powerStageIso c F k n).hom ≫ ((frameFibrePowers c F k).leg t).app (op n) =
      (frameModel c F n).arrow (powerModel c F k n) (singleAlgHom
        («R» := R₀) (A := fun _ : Fin (k+1) => K n) t).toRingHom (powerLeg_over c F k n t) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((frameTensorChart c E F k n).leg t)).trans ?_)
  exact ((frameModel c F n).arrow_comp_eq (frameTensorChart c E F k n).model (powerModel c F k n)
    (singleAlgHom («R» := R₀) (A := fun _ : Fin (k+1) => K n) t).toRingHom (RingHom.id _) _
      (powerLeg_over c F k n t) (RingHom.id_comp _) (powerLeg_over c F k n t)
        (RingHom.id_comp _).symm).symm

/-- On integral models the projection to the factor `t` is `pairLeg`. -/
theorem powerModel_leg (t : Fin (k+1)) :
    (integralLevelModel c F n).pairMap (powerModel c F k n) (singleAlgHom
      («R» := R₀) (A := fun _ : Fin (k+1) => K n) t).toRingHom (powerLeg_over c F k n t) =
        genericHom q (pairLeg c F k n t) := by
  apply genericPair_ext q
  intro x
  apply (powerCoord c F k n).injective
  refine ((integralLevelModel c F n).pairMap_apply (powerModel c F k n) _
    (powerLeg_over c F k n t) _).trans ?_
  apply (edgeSplit c F k n).injective
  funext h
  refine (edgeSplit_single c F k n t _ h).trans ?_
  refine (twistK_apply c F n (Fin.partialProd h t) x).trans (Eq.symm ?_)
  refine (powerCoord_split c F k n _ h).trans ?_
  refine (congrArg (fun y => genericPi q (J k n) y h) (genericHom_apply q _ x)).trans ?_
  exact genericPi_of q (J k n) _ h

end PowerModel

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
