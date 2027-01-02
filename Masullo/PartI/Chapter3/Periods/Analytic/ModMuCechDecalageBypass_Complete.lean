module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Stages
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Model

/-!
# Derived completeness on the pro-étale site

The actual derived sections before décalage are the derived inverse
limit of the truncated Witt stages. This uses the period-sheaf
identification, without the comparison with étale constants.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow ConstantsAssembly
open Analytification AnalyticSite AnalyticEtale TauCeti
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] enoughSheaves enoughTowers enoughModuleTowers sheafGrothendieck

section

variable {B : Type 1} [Category.{0} B] {J : GrothendieckTopology B}
    (p : ℕ) [Fact p.Prime] (F : Sheaf J CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V) {A : Type 1} [CommRing A]
    (b : (Functor.const Bᵒᵖ).obj (CommRingCat.of A) ⟶ (wittSheaf p F).obj)

/-- Multiplication by p to the power k vanishes on Witt vectors of length k,
including the length-zero stage. -/
theorem periodTrunc_killed (k : ℕ) : p ^ k • 𝟙 (periodTrunc p F a b k) = 0 := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  let G := (sheafSections J (ModuleCat.{1} A)).obj V
  change G.map (p ^ k • 𝟙 (periodTrunc p F a b k)) = G.map 0
  rw [Functor.map_nsmul, G.map_id, G.map_zero]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_nsmul]
  apply LinearMap.ext
  intro y
  have hc : ((p ^ k : ℕ) : TruncatedWittVector p k (F.obj.obj V)) = 0 := by
    rw [← map_natCast (TruncatedWittVector.map k (a V)), CharP.cast_eq_zero, map_zero]
  change p ^ k • (show TruncatedWittVector p k (F.obj.obj V) from y) = 0
  rw [nsmul_eq_mul, hc, zero_mul]

end

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "S" => ProEtale.analyticData D.rigid (rigid_analytic D)
local notation "T" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "A" => (ULift (Ainf c) : Type 1)
local notation "F" => analyticTilted (rigid_analytic D) l.val
local notation "a" => tiltedConstants c (Specialization.scalars D) (rigid_analytic D)
local notation "W" => ConstantsArrow.periodTower S l.val F a (modelWittBase c D)

/-- The inverse limit of the actual Witt sections is cohomologically p-complete. -/
theorem wittLimit_complete : completeCohomology (l.val : A) (wittLimit c D) := by
  let := finiteLimits (rigid_analytic D)
  exact complete_sections_limit (directImage S A ⋙ global S A) W l.val
    (fun k => ⟨k, periodTrunc_killed l.val F a (modelWittBase c D) k⟩)

/-- Paper: BMS Definition 5.4(vi), p. 46. Global sections of the completed
period complex are derived p-complete on every model. -/
theorem formalPeriodSections_complete :
    completeCohomology (l.val : A) ((RΓ T A).obj (formalPeriodComplex c D)) := by
  intro i
  exact (wittLimit_complete c D i).of_linearEquiv
    ((DerivedCategory.homologyFunctor _ i).mapIso (targetIso c D)).toLinearEquiv

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
