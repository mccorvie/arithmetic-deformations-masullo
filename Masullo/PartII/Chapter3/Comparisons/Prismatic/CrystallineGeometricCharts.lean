module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineDiagonalFrobenius_Derived
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricCharts_Lifts

/-!
# Geometric Frobenius on the ordinary diagonal charts

Complete II.3.8.2.1, pp. 208–209. The finite Frobenius lifts give arrows
from the Frobenius changes of base to the original big thickenings.
Their pullbacks on functions recover the semilinear PD action on the
whole positive tower.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open ChartThickening
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

universe u

attribute [local instance] crystallineBaseFactPrime HasDerivedCategory.standard
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat instHasSheafifyBigAddCommGrpCat

section Pullback

variable {D : Type u} [CommRing D] {p : Nat.Primes}
  [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  {γ : DividedPowers (Ideal.span {(p.val : D)})}
  {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)}))}
  {σ : D →+* D} {K : Type u} [SmallCategory K]

local notation "M" => Evaluation.functions p γ g
local notation "O" => GlobalCrystallineSituation.structureSheaf (site p γ g)
local notation "ι" => CrystallineThickening.ι (site p γ g)
local notation "T" => geometricSituation p γ g σ

private def pullbackFunctions (V : K ⥤ (CrystallineThickening (site p γ g))ᵒᵖ)
    (hσ : γ.IsDPMorphism γ σ) (h : ∀ x, ∃ y, σ x - x ^ p.val = p.val * y)
    (L : ∀ x, GeometricLift (T hσ h) (V.obj x).unop)
    (nat : ∀ {x y : K} (t : x ⟶ y), (L y).hom ≫ (ι).map (V.map t).unop =
      (T hσ h).frobeniusChangeBase.map ((ι).map (V.map t).unop) ≫ (L x).hom) :
    V ⋙ M ⟶ (V ⋙ M) ⋙ ModuleCat.restrictScalars σ :=
  let k := fun x => (O).map (L x).hom.op
  { app := fun x => ModuleCat.ofHom (X := (M).obj (V.obj x))
      (Y := (ModuleCat.restrictScalars σ).obj ((M).obj (V.obj x)))
      { toFun := k x
        map_add' := map_add (k x).hom
        map_smul' := fun d z =>
          (map_mul (k x).hom (sectionScalars p γ g (V.obj x) d) z).trans
            (congrArg (· * k x z) (GeometricLift.sectionScalars_map hσ h (L x) d)) }
    naturality := fun x y t => by
      let a := (ι).map (V.map t).unop
      have eq := congrArg (fun b => (O).map (Quiver.Hom.op b)) (nat t)
      have he := ((O).map_comp a.op (L y).hom.op).symm.trans
        (eq.trans ((O).map_comp (L x).hom.op ((T hσ h).frobeniusChangeBase.map a).op))
      exact ModuleCat.hom_ext (LinearMap.ext fun z => ConcreteCategory.congr_hom he z) }

end Pullback

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "P" => Ideal.span {(p.val : S)}
local notation "pdBase" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "special" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "φS" => basePhi p N
local notation "Index" => DiagonalChart f × SimplexCategory

variable [Smooth f]

local notation "Sit" => chartSituation p N f
local notation "U" => ModuleCat.restrictScalars (φS)
local notation "E" => chartEvaluation p N f
local notation "V" => ChartEvaluation.thickenings (E)
local notation "O" => GlobalCrystallineSituation.structureSheaf (FCrystalSituation.global (Sit))
local notation "F" =>
  @Evaluation.functionTower S _ p (crystallineBaseAlgebra p N) pdBase _ special (Index) _ (V)
local notation "W" => Functor.obj (Functor.whiskeringRight (Index) (ModuleCat S) (ModuleCat S)) (U)

/-- Paper: Complete II.3.8.2.1, p. 208. Pullback of functions by the geometric
lifts as one semilinear map of towers of chart diagrams. -/
def chartFunctionsPhi : F ⟶ (F) ⋙ W :=
  letI := crystallineBaseAlgebra p N
  Functor.curry.map (pullbackFunctions (p := p) (γ := pdBase) (g := special) (σ := φS)
    (V) (basePhi_dp p N) (basePhi_lift p N).dvd_sub_pow (chartGeometricLift p N f)
    (fun t => chartGeometricLift_natural p N f t))

private theorem pullback_apply (n : ℕᵒᵖ) (i : Index) (z : ((F).obj n).obj i) :
    ((chartFunctionsPhi p N f).app n).app i z =
      (O).map (chartGeometricLift p N f (n, i)).hom.op z := rfl

/-- At each index the map is pullback along the big crystalline arrow. -/
theorem chartFunctionsPhi_apply (n : ℕᵒᵖ) (i : Index) (z : ((F).obj n).obj i) :
    ((chartFunctionsPhi p N f).app n).app i z =
      (O).map (chartGeometricLift p N f (n, i)).hom.op z :=
  pullback_apply p N f n i z

local notation "D" => Coherent.PrecisionData.positiveTower (pdPrecision p N f)
local notation "e" => ChartEvaluation.functionsIso (E)

section Identification

private theorem functionsIso_value (n : ℕᵒᵖ) (i : Index) (z : ((D).obj n).obj i) :
    letI := crystallineBaseAlgebra p N
    ((e).hom.app n).app i z = (family p N f).structureIso.hom.app (n, i) z := by
  let := crystallineBaseAlgebra p N
  refine (functionTowerIso_apply p N f n i z).trans ?_
  exact congrArg ((family p N f).structureIso.hom.app (n, i)) (levelTowerIso_apply p N f n i z)

private theorem functionsIso_phi_apply (n : ℕᵒᵖ) (i : Index) (z : ((D).obj n).obj i) :
    ((chartFunctionsPhi p N f).app n).app i (((e).hom.app n).app i z) =
      ((e).hom.app n).app i (finitePhi p N i.1 i.2.len (n.unop+1) z) := by
  let := crystallineBaseAlgebra p N
  refine (chartFunctionsPhi_apply p N f n i _).trans ?_
  refine (congrArg ((O).map (chartGeometricLift p N f (n, i)).hom.op)
    (functionsIso_value p N f n i z)).trans ?_
  refine Eq.trans ?_ (functionsIso_value p N f n i _).symm
  exact levelGeometricLift_sections p N i.1 i.2.len n.unop (σ := φS) (basePhi_dp p N)
    (basePhi_lift p N).dvd_sub_pow (finitePhi p N i.1 i.2.len (n.unop+1))
    (finitePhi_dp p N i.1 i.2.len n.unop) (finitePhi_closed p N i.1 i.2.len n.unop)
    (finitePhi_baseMap p N i.1 i.2.len n.unop) z

end Identification

/-- Paper: Complete II.3.8.2.1, p. 208. The chart identification intertwines
geometric pullback and the positive PD Frobenius in the category of towers. -/
theorem functionsIso_phi :
    (e).hom ≫ chartFunctionsPhi p N f =
      pdPositivePhi p N f ≫ Functor.whiskerRight (e).hom (W) :=
  NatTrans.ext (funext fun n => NatTrans.ext (funext fun i =>
    ModuleCat.hom_ext (LinearMap.ext (functionsIso_phi_apply p N f n i))))

/-- The inverse chart identification, in the direction used to evaluate
the structure sheaf on the PD tower. -/
theorem functionsIso_inv_phi :
    (e).inv ≫ pdPositivePhi p N f =
      chartFunctionsPhi p N f ≫ Functor.whiskerRight (e).inv (W) := by
  apply (Iso.inv_comp_eq (e)).mpr
  rw [← Category.assoc, functionsIso_phi, Category.assoc]
  exact ((congrArg (pdPositivePhi p N f ≫ ·)
    (Iso.hom_inv_id (Functor.isoWhiskerRight (e) (W)))).trans (Category.comp_id _)).symm

local notation "L" => Evaluation.towerLift (Index) S

/-- Geometric pullback on the raised values of the unit sheaf. -/
@[expose] def chartUnitPhi :
    letI := crystallineBaseAlgebra p N
    (Evaluation.evaluate (V)).obj
      (Stacks.SheafOfModules.uliftUnit.{u+1} (SmallSite.structureSheaf (Sit).global)) ⟶
        (L).obj ((F) ⋙ W) :=
  letI := crystallineBaseAlgebra p N
  Evaluation.unitMap (T := V) (chartFunctionsPhi p N f)

/-- On raised sections the map is the action of the big unit sheaf on the
geometric arrow, including the universe lift. -/
theorem chartUnitPhi_apply (n : ℕᵒᵖ) (i : Index) (z : ((F).obj n).obj i) :
    ((chartUnitPhi p N f).app n).app i (ULift.up z) =
      ULift.up ((O).map (chartGeometricLift p N f (n, i)).hom.op z) :=
  congrArg ULift.up (chartFunctionsPhi_apply p N f n i z)

section

private theorem mapSquare {C H : Type*} [Category* C] [Category* H] (G : C ⥤ H)
    {X Y Z W₁ : C} {R : H} (u : R ⟶ G.obj X)
    (a : X ⟶ Y) (b : Y ⟶ W₁) (c : X ⟶ Z) (d : Z ⟶ W₁) (h : a ≫ b = c ≫ d) :
    (u ≫ G.map a) ≫ G.map b = (u ≫ G.map c) ≫ G.map d := by
  rw [Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp, h]

end

/-- Paper: Complete II.3.8.2.1, p. 208. Evaluation of the lifted unit
intertwines geometric pullback with the raised positive PD Frobenius. -/
theorem chartUnitPhi_square :
    letI := crystallineBaseAlgebra p N
    Evaluation.unitMap (T := V) (e).inv ≫ (L).map (pdPositivePhi p N f) =
      chartUnitPhi p N f ≫ (L).map (Functor.whiskerRight (e).inv (W)) := by
  let := crystallineBaseAlgebra p N
  exact mapSquare (L) (Evaluation.evaluateUnit (V)).hom
    (e).inv (pdPositivePhi p N f) (chartFunctionsPhi p N f)
    (Functor.whiskerRight (e).inv (W)) (functionsIso_inv_phi p N f)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
