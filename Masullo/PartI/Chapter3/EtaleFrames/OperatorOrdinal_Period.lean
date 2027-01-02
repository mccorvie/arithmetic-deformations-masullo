module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Legs

/-!
# Identifying the normalized map

Paper: Complete I.3.5.3.1, pp. 102–103. With the normalized identification on the source, the coherent algebra edge on the Kummer chart has the specified integral comparison as underlying arrow.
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

private theorem read_square {C : Type*} [Category* C] {X H J B K L M T : C}
    (a : X ⟶ H) (b : H ≅ J) (l : J ⟶ B) [IsIso l] (g : X ⟶ B)
    (h : a ≫ b.hom ≫ l = g)
    (v : H ⟶ K) (w : K ≅ L) (d : L ⟶ M) (e : T ⟶ M) [IsIso e] :
    a ≫ v ≫ w.hom ≫ d ≫ inv e =
      g ≫ (inv l ≫ (b.inv ≫ v ≫ w.hom) ≫ d) ≫ inv e := by
  rw [← h]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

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

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The specified Kummer comparison on
normalized cochains is the underlying map of the commutative algebra edge. -/
theorem periodEdge_kummer :
    (sourceMark c F).hom ≫ (L₀).map (homMk (periodEdge c F s)) ≫ (targetMark c F s).hom =
      Q.map (IntegralLift.kummer c F s) := by
  have hL := (isIso_Q_map_iff_quasiIso _ _).mpr (smallPath_quasiIso c F)
  have hP := (isIso_Q_map_iff_quasiIso _ _).mpr (powerPath_eta_quasiIso c F s)
  refine Eq.trans ?_ (periodRead_kummer c F s)
  exact @read_square _ _ _ _ _ _ _ _ _ _ (sourceMark c F).hom ((ε₀).app ((Rel).obj (N)))
    (Q.map (smallPath c F)) hL (Q.map (envelopePath c F)) (sourceMark_bar c F)
    ((L₀).map (homMk (periodEdge c F s))) ((ε₀).app (d₀))
    (Q.map (dividedPath c F s)) (Q.map ((etaComplex (R := W₀) μ₀).map (powerPath c F s))) hP

end Masullo.Complete.EInfinity.Levels
