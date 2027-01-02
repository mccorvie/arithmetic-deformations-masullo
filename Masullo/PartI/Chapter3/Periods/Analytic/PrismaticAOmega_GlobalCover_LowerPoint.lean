module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_LargePoint
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeScalarPoint

/-!
# The top component after restriction of scalars

Paper: Complete I.3.5.3.2, pp. 103–104. Pass from enlarged coefficients to the original
ring. The scalar comparison at a terminal open gives the prescribed map to formal sections.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.ADII Masullo.Complete.BettiLattices Masullo.Complete.EInfinity
open IntegralQPeriod IntegralQPeriod.Principal Tuple Ambient
open AnalyticSite ProEtale Analytification PointwiseEta
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic pushModuleGrothendieck
attribute [local instance 10000] directSheafify

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {X Y : SmSch} {I J : Type} [SmallCategory I] [SmallCategory J]
  {s : I ⥤ Factor} {t : J ⥤ Factor}
  (A : Charts Y (s ⋙ Factor.rings)) (D : QIntegralModel c Y)
  (B : Charts X (t ⋙ Factor.rings)) (E : QIntegralModel c X)

local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "V" => (ModuleCat R₀ : Type 2)
local notation "μ" => periodMu c
local notation "x" => Charts.opens A D
local notation "N" => ν_formal (QIntegralModel.atlas D)

open CoverRows DerivedCech FixedCech AtlasOpens
local notation "t" => (x ⋙ Functor.op N)
attribute [local instance] uliftCategory
local notation "a" => bases A D
local notation "J₀" => ProEtale.analyticTopology (ModelCover.rigid (QIntegralModel.atlas D))
  (rigid_analytic (QIntegralModel.atlas D))

variable (i : I)

local notation "T₀" => (s ⋙ raisedFactors c)
local notation "ev" => Functor.obj (CategoryTheory.evaluation I V) i
local notation "E₀" => Functor.mapDerivedCategory ev

open Masullo.ADI.Scholze
local notation "Z" => formalZariski (QIntegralModel.a D)
local notation "P" => formalPeriodComplex c (QIntegralModel.atlas D)
local notation "O" => AΩ_formal c (QIntegralModel.atlas D)
local notation "C₀" => (T₀ ⋙ etaComplex μ)
local notation "ν" => moduleLEta μ

open BEDecalage CechLimit.Restriction GlobalComparison
local notation "ψ" => RingEquiv.symm (ULift.ringEquiv (R := Ainf c))
local notation "N₀" => (ModuleCat (Ainf c) : Type 2)
local notation "j₀" => Functor.obj (CategoryTheory.evaluation I N₀) i
local notation "Lower" => (ModuleCat.restrictScalars (largeUp (Ainf c)) : (ModuleCat (LargeRing (Ainf c)) : Type 2) ⥤ N₀)
local notation "low" => Functor.mapDerivedCategory Lower
local notation "φ" => Functor.mapDerivedCategoryFactors Lower
local notation "K" => (s ⋙ kummerOnFactors c)
local notation "τ" => largeModuleLEtaIso (Ainf c) μ

theorem topTransfer_eq {z : FormalOpens (formalSpace D.a)} (hs : IsTerminal z) :
    (τ).hom.app ((RΓ J₀ R₀).obj P) ≫ (low).map (topTransfer D hs) =
      GlobalComparison.proEtaleToFormalSections c D.atlas := by
  have hz : z = ⟨⊤⟩ := ULift.ext (le_antisymm le_top (leOfHom (hs.from ⟨⊤⟩)))
  subst z
  erw [GlobalComparison.proEtaleToFormalSections_eq c D.atlas hs, formal_inv_push c D.atlas]
  let u := Functor.isoWhiskerRight (scalarCancellation (Ainf c)) ((ν) ⋙ low)
  let B := (RΓ J₀ R₀).obj P
  have heq : (τ).hom.app B = u.hom.app B := by
    symm
    rw [← Category.comp_id ((τ).hom.app B)]
    refine ((τ).app B).inv_comp_eq.mp ?_
    change (τ).inv.app B ≫ u.hom.app B = 𝟙 _
    erw [largeModuleLEtaIso_inv_app]
    exact u.inv_hom_id_app B
  erw [heq]
  rfl

theorem lower_point (hs : IsTerminal ((x).obj i).unop) (ht : IsTerminal ((t).obj i).unop) :
    (collectQEval K i).inv ≫ (j₀).mapDerivedCategory.map (factorComparison A D).hom ≫
      (scalarAt ψ i).hom.app (atRows A D) ≫ (low).map ((atTop Z R₀ x i hs).hom.app O) =
    Q.map ((pairComparison c).hom.app (s.obj i)) ≫ (φ).inv.app ((C₀).obj i) ≫
      (low).map ((moduleLEtaFactors μ).inv.app ((T₀).obj i) ≫
        (ν).map (integralPoint A D i ht) ≫ topTransfer D hs) := by
  erw [← large_point A D i hs ht, ← Category.assoc (collectQEval C₀ i).inv,
    (low).map_comp ((collectQEval C₀ i).inv ≫ (E₀).map (largeComparison A D).hom)
      ((atTop Z R₀ x i hs).hom.app O),
    ← Category.assoc ((φ).inv.app ((C₀).obj i)), ← Category.assoc (Q.map _),
    ← Category.assoc ((j₀).mapDerivedCategory.map _), ← Category.assoc (collectQEval K i).inv]
  exact congrArg (fun u => u ≫ (low).map ((atTop Z R₀ x i hs).hom.app O))
    (scalarAt_column ψ i C₀ K (Functor.whiskerLeft s (pairComparison c).hom)
      (largeComparison A D).hom)

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
