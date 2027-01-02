module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Geometric
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_TensorCharts
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Boundary

/-!
# Integral functions on the geometric Čech nerve

Paper: Complete I.3.5.3.1, p. 102. The compatible embeddings are given by
the analytic tensor charts followed by evaluation in edge coordinates.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "V" => periodTower c F s
local notation "M" n:max => (periodModel c F s n)
local notation "D" n:max => FiniteModel.chart (M n)
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "Y" => op (periodObject c F s)

local instance evaluationLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)

local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "LC" k:max => LocallyConstant (H k) ↥P
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Z" k:max => periodFibrePowers c F s k
local notation "W" k:max => PowerPresentation.W (Z k)
local notation "J" k:max => Functor.rightOp (Stages.F (W k)) ⋙ Γ

local instance baseStrong : IsStronglyNoetherian (affineChart c E).R :=
  inferInstanceAs (IsStronglyNoetherian (GenericRing q Model))

private def powerChart (k n : ℕ) :=
  tensorChart c b U (periodScalars c F) (M n) (fun t => ((Z k).leg t).app (op n))
    (periodMap_finiteEtale c F s n) (periodScalars_over c F s n)
    (periodInclusion_mem c F s n) ((Z k).finitePower (op n)) (periodPower_finite c F s k n)

/-- Integral functions on each geometric stage, in edge coordinates. -/
def finiteSections (k n : ℕ) :
    (J k).obj n ≃+* (tableMap c b U k n).range :=
  chartTables c b U (periodScalars c F) (M n) (fun t => ((Z k).leg t).app (op n))
    (powerChart c F s k n)

/-- The compatible finite-level inclusion into locally constant functions. -/
def finiteFunctions (k n : ℕ) : (J k).obj n →+* LC k :=
  (tableMap c b U k n).range.subtype.comp (finiteSections c F s k n).toRingHom

theorem finiteFunctions_injective (k n : ℕ) : Function.Injective (finiteFunctions c F s k n) :=
  fun _ _ h => (finiteSections c F s k n).injective (Subtype.ext h)

theorem finiteFunctions_exhaust (k : ℕ) (x : LC k) :
    ∃ n y, finiteFunctions c F s k n y = x := by
  obtain ⟨n,h⟩ := exists_table c b U k x
  obtain ⟨y,hy⟩ := (finiteSections c F s k n).surjective ⟨x,h⟩
  exact ⟨n,y,congrArg Subtype.val hy⟩

variable {k l m n : ℕ}

theorem finiteFunctions_nat (k : ℕ) (r : m ⟶ n) (x : (J k).obj m) :
    finiteFunctions c F s k n ((J k).map r x) = finiteFunctions c F s k m x := by
  apply LocallyConstant.ext
  intro g
  have h := chartTables_nat c b U (periodScalars c F) (M n) (M m)
    (fun t => ((Z k).leg t).app (op n)) (fun t => ((Z k).leg t).app (op m))
    (powerChart c F s k m) (powerChart c F s k n) (leOfHom r) id ((W k).F.map r.op)
    (periodMap_transition c F s _) (fun t => ((Z k).leg t).naturality r.op)
    ((Z k).finitePower (op m)) x g g 1 (fun i => (one_mul _).symm)
  rw [map_one] at h
  exact h

/-- Paper: Complete I.3.5.3.1, p. 102, BMS §9. The integral presheaf on
the actual self-fibre powers of the analytic period cover. -/
def periodNerveIntegral (k : ℕ) : (I).obj (op (Z k).Z) ≃+* LC k :=
  unionSections («S» := S) («Y» := (Z k).Z) (W k) Γ (finiteFunctions c F s k)
    (fun {_ _} => finiteFunctions_nat c F s k)
    (finiteFunctions_injective c F s k) (finiteFunctions_exhaust c F s k)

theorem periodNerveIntegral_leg (k n : ℕ) (x : (J k).obj n) :
    periodNerveIntegral c F s k (sectionLeg («S» := S) («Y» := (Z k).Z) (W k) Γ n x) =
      finiteFunctions c F s k n x :=
  unionSections_leg («S» := S) («Y» := (Z k).Z) (W k) Γ (finiteFunctions c F s k)
    (fun {_ _} => finiteFunctions_nat c F s k)
    (finiteFunctions_injective c F s k) (finiteFunctions_exhaust c F s k) n x

/-- The product coordinates for the period tower at the specified stage. -/
def periodTensorChart (k n : ℕ) := powerChart c F s k n

/-- A period tensor is evaluated on all relative vertices of the given edge tuple. -/
theorem period_tensor_eval (k n : ℕ) (x : (J k).obj n) (g : H k) :
    (periodNerveIntegral c F s k
      (sectionLeg («S» := S) («Y» := (Z k).Z) (W k) Γ n x) g).val =
      tensorPoint c b U n g ((periodTensorChart c F s k n).sections x).val := by
  rw [periodNerveIntegral_leg]
  exact chartTables_apply c b U (periodScalars c F) (M n) (fun t => ((Z k).leg t).app (op n))
    (powerChart c F s k n) x g

/-- Read a base function in degree zero on the zeroth finite stage. -/
theorem periodNerveIntegral_base (y : (X).obj.plusSubring ⊤) (g : H 0) :
    (periodNerveIntegral c F s 0
      (sectionLeg («S» := S) («Y» := (Z 0).Z) (W 0) Γ 0
        (adicPlus.map ((W 0).F.obj (op 0)).π.op y)) g).val =
      intoK c b U 0 (periodMap c F s 0 ((chartFunctions (affineChart c E)).hom y.val)) := by
  erw [periodNerveIntegral_leg c F s 0 0]
  exact chartTables_base c b U (periodScalars c F) (M 0)
    (fun t => ((Z 0).leg t).app (op 0)) (powerChart c F s 0 0) y g

/-- Pullback on the actual pro-étale integral presheaf, written in
the locally constant coordinates given by the tensor charts. -/
def periodSelect (σ : Fin (k+1) → Fin (l+1)) : LC k →+* LC l :=
  (periodNerveIntegral c F s l).toRingHom.comp
    (((I).map ((Z k).select (Z l) σ).op).hom.comp (periodNerveIntegral c F s k).symm.toRingHom)

theorem periodSelect_apply (σ : Fin (k+1) → Fin (l+1)) (y : (I).obj (op (Z k).Z)) :
    periodSelect c F s σ (periodNerveIntegral c F s k y) =
      periodNerveIntegral c F s l ((I).map ((Z k).select (Z l) σ).op y) := by
  exact congrArg (periodNerveIntegral c F s l) (congrArg ((I).map ((Z k).select (Z l) σ).op).hom
    ((periodNerveIntegral c F s k).symm_apply_apply y))

private theorem periodSelect_finite (σ : Fin (k+1) → Fin (l+1)) (x : (J k).obj n) :
    periodSelect c F s σ (finiteFunctions c F s k n x) =
      finiteFunctions c F s l n ((Γ).map ((Z k).pick (Z l) σ (op n)).op x) := by
  rw [← periodNerveIntegral_leg, ← periodNerveIntegral_leg]
  have h := ConcreteCategory.congr_hom (sectionLeg_nat (W k) (W l) Γ
    ((Z k).select (Z l) σ) _ ((Z k).represents_select (Z l) σ) n) x
  rw [periodSelect_apply]
  exact congrArg (periodNerveIntegral c F s l) h

private theorem periodSelect_point (σ : Fin (k+1) → Fin (l+1)) (x : LC k)
    (g : H k) (y : H l) (a : G) (ha : ∀ t, Fin.partialProd y (σ t) = a * Fin.partialProd g t) :
    periodSelect c F s σ x y = plusAction c b U a (x g) := by
  obtain ⟨n,z,rfl⟩ := finiteFunctions_exhaust c F s k x
  rw [periodSelect_finite]
  refine chartTables_nat c b U (periodScalars c F) (M n) (M n)
    (fun t => ((Z l).leg t).app (op n)) (fun t => ((Z k).leg t).app (op n))
    (powerChart c F s k n) (powerChart c F s l n) le_rfl σ ((Z k).pick (Z l) σ (op n))
    (periodMap_transition c F s _) ?_ ((Z k).finitePower (op n)) z g y a ha
  intro t
  refine ((Z k).pick_leg (Z l) σ (op n) t).trans ?_
  refine (Category.comp_id _).symm.trans ?_
  exact congrArg (fun u => ((Z l).leg (σ t)).app (op n) ≫ u) ((V).map_id (op n)).symm

/-- Pullback along a vertex selection, computed at a tuple in the
fibre powers of the enlarged tower. -/
theorem periodNerveIntegral_select (σ : Fin (k+1) → Fin (l+1))
    (x : (I).obj (op (Z k).Z)) (g : H k) (y : H l) (a : G)
    (ha : ∀ t, Fin.partialProd y (σ t) = a * Fin.partialProd g t) :
    periodNerveIntegral c F s l ((I).map ((Z k).select (Z l) σ).op x) y =
      plusAction c b U a (periodNerveIntegral c F s k x g) := by
  rw [← periodSelect_apply]
  exact periodSelect_point c F s σ _ g y a ha

theorem periodSelect_first (k : ℕ) :
    periodSelect c F s (Fin.succ : Fin (k+1) → Fin (k+2)) =
      integralReparam c b U (k := k) (l := k+1)
        ⟨fun g => g 0, continuous_apply _⟩ ⟨Fin.tail, by fun_prop⟩ := by
  apply RingHom.ext
  intro x
  apply LocallyConstant.ext
  intro g
  rw [integralReparam_apply]
  exact periodSelect_point c F s Fin.succ x (Fin.tail g) g (g 0) (Fin.partialProd_succ' g)

theorem periodSelect_later (j : Fin (k+1)) :
    periodSelect c F s j.succ.succAbove =
      integralReparam c b U (k := k) (l := k+1) (ContinuousMap.const _ 1)
        (contractEdges j) := by
  apply RingHom.ext
  intro x
  apply LocallyConstant.ext
  intro g
  rw [integralReparam_apply, ContinuousMap.const_apply, contractEdges_apply]
  exact periodSelect_point c F s _ x _ g 1 (fun i => by
    rw [one_mul, Fin.partialProd_contractNth]
    rfl)

end Masullo.Foundations.PrismaticSite.AOmega
