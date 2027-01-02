module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricCharts
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricCochains

/-!
# Evaluating the geometric action on the positive PD tower

Complete II.3.8.2.1, pp. 208–209. Evaluate the restricted big resolution on
all charts and precisions together. The inverse of the identification of
functions with PD quotients fixes the direction of the augmentation.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite DerivedCategory
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Marked Evaluation
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

universe u

attribute [local instance] crystallineBaseFactPrime HasDerivedCategory.standard
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat instHasSheafifyBigAddCommGrpCat

section Family

variable {S : Type u} [CommRing S] {p : Nat.Primes}
  [Algebra (DividedPowers.IntegersAtPrime p.val) S]
  {γ : DividedPowers (Ideal.span {(p.val : S)})}
  {Y : Scheme.{u}} {special : Y ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))}
  {C : Type u} [SmallCategory C]
  {T : ℕᵒᵖ × C ⥤ (CrystallineThickening (site p γ special))ᵒᵖ} {σ : S →+* S}
  (L : LiftFamily T σ) {D : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S} (e : D ≅ functionTower T)
  (φ : D ⟶ D ⋙ (Functor.whiskeringRight C _ _).obj (ModuleCat.restrictScalars σ))


local notation "F" => towerLift C S
local notation "V" => twist C σ
local notation "W" => twist C σ
local notation "W₁" => Functor.obj (Functor.whiskeringRight C (ModuleCat S) (ModuleCat S)) (ModuleCat.restrictScalars σ)

local notation "Z" => site p γ special
local notation "E" => Evaluation.evaluate T
local notation "a" => unitMap («T» := T) e.inv

private theorem chart_map_twist {D₁ D₂ : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S} (q : S →+* S)
    (k : D₁ ⟶ D₂) :
    (F).map ((twist C q).map k) = (twist C q).map ((F).map k) := by
  exact NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

private theorem family_unit_eq (L₁ : LiftFamily T σ) :
    unitMap («T» := T) (functionMap L₁) = (F).map (functionMap L₁) :=
  Category.id_comp ((F).map (functionMap L₁))

private theorem family_compatibility
    (h : (a) ≫ (F).map φ =
      unitMap («T» := T) (functionMap L) ≫ (F).map ((W).map e.inv)) :
    (a) ≫ (F).map φ = (F).map (functionMap L) ≫ (V).map (a) := by
  have he : (a) = (F).map e.inv := Category.id_comp ((F).map e.inv)
  exact h.trans (congrArg₂ (· ≫ ·) (family_unit_eq L)
    ((chart_map_twist σ e.inv).trans (congrArg (V).map he.symm)))

/-- The lifted unit carries the indicated action and its identification
with the given diagram intertwines the two endomorphisms. -/
@[expose] def LiftFamily.Compatible
    (b : (E).obj (Stacks.SheafOfModules.uliftUnit.{u+1} (SmallSite.structureSheaf (Z))) ⟶
      (F).obj (functionTower T ⋙ W₁)) : Prop :=
  (F).map (functionMap L) = b ∧
    (a) ≫ (F).map φ = (F).map (functionMap L) ≫ (V).map (a)

private theorem unit_compatible
    (v : functionTower T ⟶ functionTower T ⋙ W₁)
    (b : (E).obj (Stacks.SheafOfModules.uliftUnit.{u+1} (SmallSite.structureSheaf (Z))) ⟶
      (F).obj (functionTower T ⋙ W₁))
    (hv : functionMap L = v) (hb : unitMap (T := T) v = b)
    (h : (a) ≫ (F).map φ = b ≫ (F).map ((W).map e.inv)) :
    L.Compatible e φ b := by
  have hvb : unitMap (T := T) (functionMap L) = b :=
    (congrArg (fun k => unitMap (T := T) k) hv).trans hb
  exact ⟨(family_unit_eq L).symm.trans hvb, family_compatibility L e φ
    (h.trans (congrArg (· ≫ (F).map ((W).map e.inv)) hvb.symm))⟩
end Family
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "P" => Ideal.span {(p.val : S)}
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "special" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "σ" => basePhi p N
local notation "Index" => DiagonalChart f × SimplexCategory
local notation "T" => ChartEvaluation.thickenings (chartEvaluation p N f)
/-- Paper: Complete II.3.8.2.1, p. 208. The compatible lifts on the joint
diagram, with naturality read on the ambient schemes of the big arrows. -/
@[expose] def chartLiftFamily :
    letI := crystallineBaseAlgebra p N
    LiftFamily (T) (σ) :=
  letI := crystallineBaseAlgebra p N
  { dp := basePhi_dp p N
    modPrime := (basePhi_lift p N).dvd_sub_pow
    lift := chartGeometricLift p N f
    natural := fun t => congrArg (fun k => k.targetHom)
      ((chartBigLift p N f).naturality t.op).symm }

local notation "L" => chartLiftFamily p N f

/-- The action of the family on functions is the chart pullback. -/
theorem chartLiftFamily_functions :
    letI := crystallineBaseAlgebra p N
    functionMap (L) = chartFunctionsPhi p N f := by
  let := crystallineBaseAlgebra p N
  refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun i =>
    ModuleCat.hom_ext (LinearMap.ext fun z => ?_)))
  exact (chartFunctionsPhi_apply p N f n i z).symm

local notation "e" => ChartEvaluation.functionsIso (chartEvaluation p N f)

/-- Paper: Complete II.3.8.2.1, p. 208. On the lifted unit geometric
pullback is the chart action and intertwines the positive PD action. -/
theorem chartLiftFamily_compatible :
    letI := crystallineBaseAlgebra p N
    (L).Compatible (e) (pdPositivePhi p N f) (chartUnitPhi p N f) := by
  let := crystallineBaseAlgebra p N
  exact unit_compatible (L) (e) (pdPositivePhi p N f) (chartFunctionsPhi p N f)
    (chartUnitPhi p N f) (chartLiftFamily_functions p N f) rfl (chartUnitPhi_square p N f)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
