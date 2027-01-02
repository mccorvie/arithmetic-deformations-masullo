module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_CechComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap

/-!
# The comparison at the whole open and at the empty open

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5 and Proposition 9.14, pp. 77–78. The map
`cechAinfToSheaf` from the sections of the presheaf `𝔸_inf` on the Čech powers to the sections of the
Witt sheaf is compared with the map `frameEvaluation` of the fixed frame.

* `frameSections`: the continuous cochains of the fixed frame as sections of the presheaf `𝔸_inf` on the
  powers of the frame.
* `wittToSheaf_frame`: on these powers the map to the Witt sheaf is `frameEvaluation`.
* `cechAinfToSheaf_frame`: on every principal open the restriction of a cochain of the frame is mapped to
  the restriction of its `frameEvaluation`.
* `cechFrame_isIso`, `wholeSections`, `cechAinfToSheaf_whole`: on the whole open all sections are of this
  form, and the map is `frameEvaluation`.
* `cechAinfModules_empty`, `cechSheafModules_empty`: on the empty open both sides are zero.

Scope: the statements on the frame assume that `p` is not a unit in the completed ring of the frame, as
in `frameEvaluation`. The statements on the empty open have no such condition.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite Simplicial TauCeti TauCeti.AdicSpace Huber
open TopologicalSpace Masullo.ADI.Scholze
open Analytification AnalyticSite AnalyticEtale ProEtale EnlargedKummer KummerTorus EtaleKummerTower
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower PrincipalOpens affineGeneric DerivedCech
open FixedCech
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "JX" => ProEtale.analyticTopology (affineGeneric c E) hX
local notation "Dₓ" => ProEtale.analyticData (affineGeneric c E) hX
local notation "Γₓ" => analyticPlus (affineGeneric c E)
local notation "Ĉ" => completedColimit (ProEtale.analyticData (affineGeneric c E) hX) Γₓ (p : ℕ)
local notation "𝔸" => Ĉ ⋙ specialTilt q ⋙ fullWitt q
local notation "WSh" => wittSheaf q (tiltedSheaf Dₓ Γₓ q)

/-- Finite limits in the étale site of the affine generic fibre. -/
local instance wholeLimits : HasFiniteLimits (AnalyticEtale (affineGeneric c E)) :=
  AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)

section Whole

variable {f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj}

/-- If `D(f)` is the whole formal scheme, then the open `|f| = 1` is the whole affine generic fibre. -/
theorem openToBase_isIso (h : principalOpen ψ f = ⊤) : IsIso (openToBase c f) := by
  have hr : Set.range (openObject c f).π.hom.base =
      Set.range (AnalyticEtale.base hX).π.hom.base := by
    rw [openObject_range, h]
    exact (Set.range_eq_univ.mpr fun x => ⟨x, rfl⟩).symm
  have hb : PreAdicSpace.IsOpenImmersion (AnalyticEtale.base hX).π.hom :=
    inferInstanceAs (PreAdicSpace.IsOpenImmersion (𝟙 (affineGeneric c E) : affineGeneric c E ⟶ affineGeneric c E).hom)
  let e : openObject c f ≅ AnalyticEtale.base hX := immersionIso (openInclusion_open c f) hb hr
  have : IsIso ((AnalyticEtale.baseIsTerminal hX).from (openObject c f)) := by
    rw [(AnalyticEtale.baseIsTerminal hX).hom_ext ((AnalyticEtale.baseIsTerminal hX).from _) e.hom]
    infer_instance
  exact Functor.map_isIso _ _

/-- If `D(f)` is the whole formal scheme, then the Čech powers at `f` are the powers of the frame. -/
theorem cechFrame_isIso (h : principalOpen ψ f = ⊤) (k : ℕ) : IsIso (cechFrame c F f k) := by
  have := openToBase_isIso c h
  exact (cechSquare c F f k).isIso_snd_of_isIso

end Whole

section Frame

variable [hnp : Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

local notation "W" => WittVector q (PreTilt (Completed c (coeff c F) (frameUnits c F)) q)
local notation "H" k:max => (Fin k → gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c])

attribute [local instance] frameNerve_nonunit

local notation "Cₖ" k:max => Functor.obj (completedColimit
  (ProEtale.analyticData (affineGeneric c E) hX) Γₓ q) (op (PowerPresentation.Z (frameFibrePowers c F k)))

local instance frameWeak : TopologicalSpace W := weakTopology c (coeff c F) (frameUnits c F)
local instance frameWeakRing : IsTopologicalRing W := topologicalWitt c (coeff c F) (frameUnits c F)

variable (k : ℕ)

/-- Paper: BMS Proposition 9.14, pp. 77–78. The continuous cochains of the fixed frame are the sections of
the presheaf `𝔸_inf` on the powers of the frame, before sheafification. -/
def frameSections : C(H k, W) ≃+* (𝔸).obj (op (framePower c F k)) :=
  (frameNerveWitt c E F k).symm.trans
    (WittVector.mapEquiv (tiltEquiv q (Cₖ k : CommRingCat)).symm)

/-- Paper: BMS Definition 5.4(vi), p. 46, and Proposition 9.14, pp. 77–78. On the powers of the frame the
map from the presheaf to the Witt sheaf is `frameEvaluation`. -/
theorem wittToSheaf_frame (x : C(H k, W)) :
    ((wittToSheaf Dₓ Γₓ q).app (op (framePower c F k))).hom (ULift.up (frameSections c F k x)) =
      frameEvaluation c E F k x := by
  have he : frameSections c F k x = WittVector.map (tiltEquiv q (Cₖ k : CommRingCat)).symm.toRingHom
      ((frameNerveWitt c E F k).symm x) :=
    WittVector.ext fun i => (WittVector.coeff_mapEquiv _ _ i).trans (WittVector.map_coeff
      (tiltEquiv q (Cₖ k : CommRingCat)).symm.toRingHom ((frameNerveWitt c E F k).symm x) i).symm
  refine (congrArg (fun z => ((wittToSheaf Dₓ Γₓ q).app (op (framePower c F k))).hom (ULift.up z)) he).trans ?_
  exact (@wittToSheaf_evaluation _ _ _ Dₓ Γₓ p hp (op (PowerPresentation.Z (frameFibrePowers c F k)))
    (frameNerve_nonunit c E F k) ((frameNerveWitt c E F k).symm x)).trans
    (frameEvaluation_eq c E F k x).symm

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. On every principal open the map
`cechAinfToSheaf` takes the restriction of a cochain of the frame to the restriction of its
`frameEvaluation`. -/
theorem cechAinfToSheaf_frame (b : BasisOpens 𝓑) (x : C(H k, W)) :
    (((cechAinfToSheaf c F).app ⦋k⦌).app (op b)).hom
        (ULift.up (((𝔸).map (cechFrame c F (equation c b) k).op).hom (frameSections c F k x))) =
      ((WSh).obj.map (cechFrame c F (equation c b) k).op).hom (frameEvaluation c E F k x) := by
  refine (cechAinfToSheaf_apply c F ⦋k⦌ (op b) _).trans ?_
  refine (ConcreteCategory.congr_hom ((wittToSheaf Dₓ Γₓ q).naturality
    (cechFrame c F (equation c b) k).op) (ULift.up (frameSections c F k x))).trans ?_
  exact congrArg ((WSh).obj.map (cechFrame c F (equation c b) k).op).hom (wittToSheaf_frame c F k x)

/-- The sections of the presheaf `𝔸_inf` on the Čech powers over the whole open are the continuous
cochains of the fixed frame. -/
def wholeSections {b : BasisOpens 𝓑} (h : b.open = ⊤) :
    C(H k, W) ≃+* (cechAinf c F ⦋k⦌).obj (op b) :=
  have := cechFrame_isIso c F ((equation_open c b).trans h) k
  (frameSections c F k).trans ((𝔸).mapIso (asIso (cechFrame c F (equation c b) k)).op).commRingCatIsoToRingEquiv

/-- The restriction isomorphism for the Witt sheaf over the whole open. -/
def wholeWitt {b : BasisOpens 𝓑} (h : b.open = ⊤) : (WSh).obj.obj (op (framePower c F k)) ≃+*
    (WSh).obj.obj (op (cechObject c F (equation c b) k)) :=
  have := cechFrame_isIso c F ((equation_open c b).trans h) k
  ((WSh).obj.mapIso (asIso (cechFrame c F (equation c b) k)).op).commRingCatIsoToRingEquiv

theorem wholeWitt_apply {b : BasisOpens 𝓑} (h : b.open = ⊤)
    (y : (WSh).obj.obj (op (framePower c F k))) :
    wholeWitt c F k h y = ((WSh).obj.map (cechFrame c F (equation c b) k).op).hom y := by rfl

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14, pp. 77–78. Over the whole open
the map from the sections of the presheaf `𝔸_inf` on the Čech powers to the sections of the Witt sheaf is
the map `frameEvaluation` of the fixed frame. -/
theorem cechAinfToSheaf_whole {b : BasisOpens 𝓑} (h : b.open = ⊤) (x : C(H k, W)) :
    (((cechAinfToSheaf c F).app ⦋k⦌).app (op b)).hom (ULift.up (wholeSections c F k h x)) =
      wholeWitt c F k h (frameEvaluation c E F k x) :=
  cechAinfToSheaf_frame c F k b x

end Frame

section Empty

/-- On the empty open the sections of the presheaf `𝔸_inf` on all Čech powers are zero. -/
theorem cechAinfModules_empty {b : BasisOpens 𝓑} (h : b.open = ⊥) (n : SimplexCategory) :
    IsZero (((cechAinfModules c F (periodCoefficients c)).obj n).obj (op b)) := by
  have := cechAinf_empty c F n h
  have : Subsingleton (((cechAinfModules c F (periodCoefficients c)).obj n).obj (op b)) :=
    inferInstanceAs (Subsingleton (ULift.{1} ((cechAinf c F n).obj (op b))))
  exact ModuleCat.isZero_of_subsingleton _

/-- On the empty open the sections of the Witt sheaf on all Čech powers are zero. This uses that the empty
family is a covering. -/
theorem cechSheafModules_empty {b : BasisOpens 𝓑} (h : b.open = ⊥) (n : SimplexCategory) :
    IsZero (((cechSheafModules c F).obj n).obj (op b)) := by
  let U := ((cechPower c F).obj (op n)).obj b
  have hU : (⊥ : Sieve U) ∈ JX U := by
    have := GrothendieckTopology.pullback_stable _ ((powerAugmentation c F (op n)).app b)
      (emptyOpen_covering c b h)
    rwa [Sieve.pullback_bot] at this
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  exact (wittModule c E).property.hom_ext ⟨⊥, hU⟩ _ _ fun a => False.elim a.hf

end Empty

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
