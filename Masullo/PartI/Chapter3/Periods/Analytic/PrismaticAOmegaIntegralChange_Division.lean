module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChange_Normalized

/-!
# Division commutes with change of generators

Paper: Complete I.3.5.3.1–2, pp. 102–104. Naturality follows integrally from uniqueness of division in each degree. No inverse of the period is used.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Qb" => QBase.period c
local notation "R" => qTarget Qb
local notation "A₀" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "B₀" => Stage(q, c, VerySmallFrame.d G, VerySmallFrame.torus G, 0)
local notation "b" => EnlargedKummer.coeff c F
local notation "b'" => EnlargedKummer.coeff c G
local notation "U" => periodUnits c F s
local notation "V" => periodUnits c G t


local notation "pull" => NatTrans.mapElements (CategoryTheory.Functor.map (qPoints Qb) (Quiver.Hom.op f))
local notation "Mod₀" => CommAlgCat.carrier (CategoryTheory.Functor.obj R E)
local notation "Mod₁" => CommAlgCat.carrier (CategoryTheory.Functor.obj R E')
local notation "Cₛ" => Completed c b U
local notation "Cₜ" => Completed c b' V
local notation "Wₛ" => WittVector q (PreTilt Cₛ q)
local notation "Wₜ" => WittVector q (PreTilt Cₜ q)
local notation "Gₛ" => gamma q (Finset.card (Subtype.val s)) O
local notation "Gₜ" => gamma q (Finset.card (Subtype.val t)) O
local notation "P₀" => framePolynomial Qb F
local notation "Dₛ" => normalizedPoint c F s
local notation "Dₜ" => normalizedPoint c G t
local notation "vₜ" => RingHom.comp (modelToTower c G t)
  (AlgHom.toRingHom (CommAlgCat.Hom.hom (CategoryTheory.Functor.map R f)))


local notation "P₁" => framePolynomial Qb G
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
open scoped Simplicial
variable {m n : SimplexCategory}

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
  [d' : SmallEnvelopes (.period c) E' (framePolynomial (.period c) G)]

local notation "N" => smallNerve Qb E P₀
local notation "N'" => smallNerve Qb E' P₁
local notation "T" => SmallEnvelopes.tests Qb E P₀
local notation "T'" => SmallEnvelopes.tests Qb E' P₁

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t))]
attribute [local instance] periodNerve_nonunit
local notation "Chg" h:max => chartChange c f F G s t h
local notation "Proj" h:max => project c (Change.index (Chg h))
local notation "src" => (d.env m)
local notation "tgt" => (d'.env m)

open AlgebraicTopology NormalizedLimit Masullo.ADI.Scholze
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)
local notation "M₀" => levelModules (N)
local notation "M₁" => levelModules (N')
local notation "e" => ComplexShape.embeddingUpNat
local notation "entry" i:max => nerveModulesMap (envelopeMap c f F G i)
local notation "CCmap" h:max => chartCochains c f F G s t h

local notation "nmap" i:max => HomologicalComplex.extendMap (normMap (entry i)) e
local notation "cmap" h:max => HomologicalComplex.extendMap (CCmap h) e

theorem underlying_square (i : PreservesGenerators c f F G) (h : Carries c f F G s t) :
    nmap i ≫ underlying c G t = underlying c F s ≫ cmap h := by
  unfold underlying
  erw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    normalized_square c f F G s t i h]

theorem kummer_square (i : PreservesGenerators c f F G) (h : Carries c f F G s t) :
    nmap i ≫ kummer c G t = kummer c F s ≫ (etaComplex μ).map (cmap h) :=
  square (underlying_data c F s) (underlying_data c G t) _ _
    (underlying_square c f F G s t i h)

theorem source_square (i : PreservesGenerators c f F G) :
    (qSections Qb).map f ≫ toNormalized c G =
      toNormalized c F ≫ liftNormalizedMap (envelopeMap c f F G i) := by
  unfold toNormalized
  erw [← Category.assoc, smallRes_map c f F G i, Category.assoc, Category.assoc]
  congr 1
  apply (cancel_epi (normalizationLimit (N)).hom).mp
  erw [← Category.assoc, ← normalizationLimit_natural, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Iso.hom_inv_id_assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
