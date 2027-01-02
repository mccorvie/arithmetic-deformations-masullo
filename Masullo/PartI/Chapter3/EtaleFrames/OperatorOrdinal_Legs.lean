module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Bar
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodCoherent_Recognition

/-!
# The two presentations of the coherent period edge

Paper: Complete I.3.5.3.1, pp. 102–103. The source is the weighted totalization on the actual small q-PD nerve. Its normalization is the natural one on all cosimplicial algebras. The target is marked by the divided continuous cochains.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open Masullo.ADII.Scholze Masullo.Foundations
open PrismaticSite PrismaticSite.AOmega PrismaticSite.EnlargedKummer
open IntegralQPeriod PeriodChart Masullo.Foundations.ChartSite
open TauCeti TauCeti.Perfectoid BEPeriods
open scoped NormedField Valued nonZeroDivisors Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [pp : PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "Qb" => QBase.period c
local notation "W" => Ainf c
local notation "RW" => CommRingCat.of (Ainf c)
local notation "P" => framePolynomial (QBase.period c) F
local notation "N" => smallNerve (QBase.period c) E (framePolynomial (QBase.period c) F)
local notation "M" => levelModules N
local notation "b" => EnlargedKummer.coeff c F
local notation "U" => periodUnits c F s
local notation "PC" => @IntegralQPeriod.coefficients p _ c pp E (tests c F s)
local notation "PM" => levelModules (@IntegralQPeriod.coefficients p _ c pp E (tests c F s))
local notation "CC" => continuousCochains c b U
local notation "μ" => BEPeriods.parameter c

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]

open Masullo.Foundations.ChartSite.NormalizedLimit

local notation "W₀" => WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] (p : ℕ))
local notation "μ₀" => (WittVector.teichmuller (p : ℕ) (Cyclo.ε c) - 1)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)
local notation "cmp" => IntegralQPeriod.comparison c F s

open BEDecalage.Residue Masullo.ADII.Higher

local notation "Rel" => RelativeAlgebra.functor (Ainf c)

open Masullo.ADI.Scholze DerivedCategory
attribute [local instance] HasDerivedCategory.standard
local notation "pt" => FintypeCat.of (Fin 1)
open SSet SSet.HomotopyCategory
open OperatorSingleton

local notation "e" => ComplexShape.embeddingUpNat
local notation "Xₙ" => HomologicalComplex.extend (NormalizedLimit.normComplex M) e
local notation "Yₙ" => HomologicalComplex.extend (CC) e
local notation "L₀" => AlgebraRoof.forget (RW)
local notation "ε₀" => OperatorSingleton.forgetIso (RW)
local notation "d₀" => codomain c F s
local notation "v₀" => Functor.obj (AlgebraRoof.forget (RW)) (HomotopyCategory.mk (dividedVertex c F s))
local notation "z₀" => Functor.obj (AlgebraRoof.forget (RW)) (HomotopyCategory.mk (envelopeVertex c F))

/-- The original joint kernels mark the source of the period arrow. -/
@[expose] def sourceMark :
    Q.obj (((normalizedNerve (Ainf c)).obj (N)).extend e) ≅
      ((OperatorOrdinal.algebras (Ainf c)) ⋙ (L₀)).obj (N) :=
  (OperatorOrdinal.cochainMark (Ainf c)).app (N)

theorem sourceMark_bar :
    (sourceMark c F).hom ≫ (ε₀).hom.app ((Rel).obj (N)) ≫ Q.map (smallPath c F) =
      Q.map (envelopePath c F) :=
  OperatorOrdinal.cochainMark_bar (N)

/-- The actual divided power-nerve path identifies the target. -/
@[expose] def targetMark : v₀ ≅ Q.obj (etaObj (R := W₀) μ₀ (Yₙ)) := by
  have hd := (isIso_Q_map_iff_quasiIso _ _).mpr (dividedPath_quasiIso c F s)
  have := (isIso_Q_map_iff_quasiIso _ _).mpr (powerPath_eta_quasiIso c F s)
  exact ((ε₀).app (d₀)) ≪≫ @asIso _ _ _ _ (Q.map (dividedPath c F s)) hd ≪≫
    (asIso (Q.map ((etaComplex (R := W₀) μ₀).map (powerPath c F s)))).symm

end Masullo.Complete.EInfinity.Levels
