module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Object
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Chart
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Union

/-!
# Integral functions on the localized levels

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Lemma 5.5 and Proposition 9.14. For a very small
frame `F` and an arbitrary `f` in `𝒪_C ⊗ E` the integral functions on the localized level `n` over
the open `|f| = 1` form the ring `LocalStage`. That this ring is all of the plus ring is proved in
`localStage_closed`.

* `levelFunctions`: the identification, with the transition maps in `levelFunctions_step`, the
  Kummer action in `levelFunctions_twist` and general maps of integral models in
  `levelFunctions_arrow`.
* `localStageMaps`: the levels exhibit `LocalLimit` as the completed colimit of the integral
  functions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory CategoryTheory.Limits Opposite Ideal KummerTorus EtaleKummerTower EnlargedKummer
open TauCeti TauCeti.AdicSpace TauCeti.Huber affineGeneric AnalyticSite ProEtale
open AOmega AOmega.GlobalComparison
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj) (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "s₀" => modelTensor c E f
local notation "Γₓ" => analyticPlus (affineGeneric c E)
local notation "L(" f "," n ")" => LocalStage c (VerySmallFrame.d F) (VerySmallFrame.torus F) f n
local notation "L" n:max => LocalStage c (VerySmallFrame.d F) (VerySmallFrame.torus F) f n
local notation "Lim" => LocalLimit c (VerySmallFrame.d F) (VerySmallFrame.torus F) f
local notation "hV" => openFibre_noetherian c f
local notation "Dᵥ" => ProEtale.analyticData (openFibre c f) hV
local notation "Γᵥ" => analyticPlus (openFibre c f)
local notation "μ" n:max => (Fin (VerySmallFrame.d F) → rootsOfUnity (q ^ n) O)

section Levels

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Lemma 5.5 and Proposition 9.14. The integral
functions on the localized level `n` over the generic fibre of `D(f)` are the elements of
`LocalStage`. -/
@[expose] def levelFunctions (n : ℕ) : (Γᵥ).obj (op ((localTower c F f).obj (op n))) ≃+* L n :=
  integralFunctions q (stage_regular c F f n) (stage_noetherian c F f n)
    (localStage_closed c F.d F.torus f F.torus_etale n)

/-- After inverting `p` the identification is the identification of functions with the chart ring.
-/
theorem levelFunctions_val (n : ℕ) (x : (Γᵥ).obj (op ((localTower c F f).obj (op n)))) :
    algebraMap (L n) (GenericRing q (L n)) (levelFunctions c F f n x) =
      (chartPlus (localChart c F f n) x).val :=
  integralFunctions_val q (stage_regular c F f n) (stage_noetherian c F f n)
    (localStage_closed c F.d F.torus f F.torus_etale n) x

/-- Pullback of integral functions depends only on the morphism. -/
theorem pull_congr {X Y : AdicSpace.{0}} {a b : X ⟶ Y} (h : a = b) (x : adicPlus.obj (op Y)) :
    adicPlus.map a.op x = adicPlus.map b.op x := by rw [h]

/-- Pullback of integral functions along a morphism of localized levels. -/
theorem levelFunctions_arrow {n m : ℕ} (u : L n →+* L m)
    (h : ∀ x, u (localBase c F f n x) = localBase c F f m x)
    (x : (Γᵥ).obj (op ((localTower c F f).obj (op n)))) :
    levelFunctions c F f m ((Γᵥ).map (localArrow c F f u h).op x) = u (levelFunctions c F f n x) :=
by
  have e := integralFunctions_natural q (stage_regular c F f n) (stage_noetherian c F f n)
    (localStage_closed c F.d F.torus f F.torus_etale n) (stage_regular c F f m)
    (stage_noetherian c F f m) (localStage_closed c F.d F.torus f F.torus_etale m) u x
  have e' := pull_congr (localArrow_map c F f u h) x
  exact (congrArg (levelFunctions c F f m) e').trans e

/-- The transition maps are the transition maps of the rings `LocalStage`. -/
theorem levelFunctions_step {m n : ℕ} (a : m ⟶ n) (x : (Γᵥ).obj (op ((localTower c F f).obj (op m)))) :
    levelFunctions c F f n ((Γᵥ).map ((localTower c F f).map a.op).op x) =
      localStep c F.d F.torus f (leOfHom a) (levelFunctions c F f m x) :=
  levelFunctions_arrow c F f _ _ x

/-- The Kummer action on functions is the action on the rings `LocalStage`. -/
theorem levelFunctions_twist (n : ℕ) (t : μ n) (x : (Γᵥ).obj (op ((localTower c F f).obj (op n)))) :
    levelFunctions c F f n ((Γᵥ).map (localTwist c F f n t).op x) =
      localStageAction c F.d F.torus f n t (levelFunctions c F f n x) :=
  levelFunctions_arrow c F f _ _ x

/-- The localized levels are subrings of the localized limit. -/
theorem localInto_injective (n : ℕ) : Function.Injective (localInto c F.d F.torus f n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  refine IsHausdorff.haus (I := span {(q : L n)}) inferInstance x fun k => ?_
  rw [SModEq.zero, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton]
  exact local_into_dvd c F.d F.torus f F.torus_etale n k x (hx ▸ dvd_zero _)

/-- The integral functions on the localized levels exhibit `LocalLimit` as their completed colimit.
-/
@[expose] def localStageMaps : StageMaps (Y := localObject c F f) (sequenceStages (localTower c F f)) Γᵥ q Lim where
  map n := (localInto c F.d F.torus f n).comp (levelFunctions c F f n).toRingHom
  step a x := (congrArg (localInto c F.d F.torus f _) (levelFunctions_step c F f a x)).trans
    (DFunLike.congr_fun (localInto_step c F.d F.torus f (leOfHom a)) _)
  injective n := (localInto_injective c F f n).comp (levelFunctions c F f n).injective
  dvd n k x h := by
    have h' := map_dvd (levelFunctions c F f n).symm
      (local_into_dvd c F.d F.torus f F.torus_etale n k _ h)
    rw [map_pow, map_natCast] at h'
    exact h'.trans (dvd_of_eq ((levelFunctions c F f n).symm_apply_apply x))
  dense w := by
    obtain ⟨n, y, h⟩ := localApprox c F.d F.torus f 1 w
    refine ⟨n, (levelFunctions c F f n).symm y, ?_⟩
    rw [pow_one] at h
    exact h.trans (dvd_of_eq (congrArg (w - localInto c F.d F.torus f n ·)
      ((levelFunctions c F f n).apply_symm_apply y).symm))

/-- The Kummer action on the levels and on `LocalLimit`. -/
theorem localStageMaps_twist (t : gamma q F.d O) (n : ℕ)
    (x : (Γᵥ).obj (op ((localTower c F f).obj (op n)))) :
    (localStageMaps c F f).map n ((Γᵥ).map (localTwist c F f n (t.val n)).op x) =
      localLimitAction c F.d F.torus f t ((localStageMaps c F f).map n x) :=
  (congrArg (localInto c F.d F.torus f n) (levelFunctions_twist c F f n (t.val n) x)).trans
    (localLimitAction_into c F.d F.torus f t n (levelFunctions c F f n x)).symm

variable {f} {g : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj}

/-- Pullback of integral functions along a morphism of localized levels over the affine generic
fibre. -/
theorem levelFunctions_over {m n : ℕ} (u : L(f, m) →+* L(g, n))
    (e : ∀ x, u (modelBase c F f m x) = modelBase c F g n x)
    (x : (Γₓ).obj (op (localOver c F f m))) :
    levelFunctions c F g n ((Γₓ).map (overArrow c F u e).op x) = u (levelFunctions c F f m x) := by
  have h := integralFunctions_natural q (stage_regular c F f m) (stage_noetherian c F f m)
    (localStage_closed c F.d F.torus f F.torus_etale m) (stage_regular c F g n)
    (stage_noetherian c F g n) (localStage_closed c F.d F.torus g F.torus_etale n) u x
  have h' := pull_congr (overArrow_map c F u e) x
  exact (congrArg (levelFunctions c F g n) h').trans h

end Levels

end Masullo.Foundations.PrismaticSite.LocalizedTower
