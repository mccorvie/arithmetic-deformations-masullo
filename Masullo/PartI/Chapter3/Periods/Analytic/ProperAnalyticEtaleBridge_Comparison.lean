module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_BaseChange
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Composition
public import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_IntegralEtale

/-!
# Comparison with the analytic étale site

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Inverse image along the
analytification functor gives the comparison of cohomology with constant
coefficients. No comparison isomorphism is used to construct the map.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Stacks.EtaleCohomology
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open IntegralEtale

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X Y : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)} {t : Y ⟶ Spec (CommRingCat.of K)}
  (D : SchemeCover s) (E : SchemeCover t)

local notation "J(" Z ")" => Scheme.smallEtaleTopology Z
local notation "A(" D ")" => AnalyticEtale.topology (SchemeCover.space D)
local notation "T(" D ")" => AnalyticEtale.baseIsTerminal (locallyNoetherian D)

private def terminalEtale (X : Scheme.{0}) : IsTerminal (Scheme.Etale.mk (𝟙 X)) :=
  have : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{0}) :=
    ⟨fun _ => inferInstance⟩
  MorphismProperty.Over.mkIdTerminal _ _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The map is natural in the coefficient group. -/
def algToAn [d : Geometry D] (n : ℕ) : etaleFunctor X n ⟶ siteH A(D) n :=
  siteMap J(X) A(D) (anEtale D) (terminalEtale X) T(D) n

/-- Analytic pullback on abelian cohomology, using the site change of base. -/
def analyticPullback (f : X ⟶ Y) (hf : f ≫ t = s) (n : ℕ) :
    siteH A(E) n ⟶ siteH A(D) n :=
  have := AnalyticEtale.finiteLimits (locallyNoetherian E)
  have := AnalyticEtale.baseChange_continuous (D.map E f hf)
    (locallyNoetherian E) (locallyNoetherian D)
  have := AnalyticEtale.baseChange_preservesFiniteLimits (D.map E f hf)
    (locallyNoetherian E) (locallyNoetherian D)
  siteMap A(E) A(D) (AnalyticEtale.baseChange (D.map E f hf) (locallyNoetherian D)) T(E) T(D) n

private theorem algebraic_eq (f : X ⟶ Y) (n : ℕ) :
    finiteEtaleMap f n =
      siteMap J(Y) J(X) (smallEtaleBaseChange f) (terminalEtale Y) (terminalEtale X) n := by
  refine NatTrans.ext (funext fun M => AddCommGrpCat.ext fun x => ?_)
  erw [finiteEtaleMap_apply, siteMap_apply]
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Analytification commutes with pullback
along any morphism over the ground field. -/
theorem algToAn_natural [d : Geometry D] [e : Geometry E]
    (f : X ⟶ Y) (hf : f ≫ t = s) (n : ℕ) :
    finiteEtaleMap f n ≫ algToAn D n = algToAn E n ≫ analyticPullback D E f hf n := by
  have := AnalyticEtale.finiteLimits (locallyNoetherian E)
  have := AnalyticEtale.baseChange_continuous (D.map E f hf)
    (locallyNoetherian E) (locallyNoetherian D)
  have := AnalyticEtale.baseChange_preservesFiniteLimits (D.map E f hf)
    (locallyNoetherian E) (locallyNoetherian D)
  let G := AnalyticEtale.baseChange (D.map E f hf) (locallyNoetherian D)
  have := Functor.isContinuous_comp (anEtale E) G J(Y) A(E) A(D)
  rw [algebraic_eq]
  exact (siteMap_comp J(Y) J(X) A(D) (anEtale_baseChange D E f hf)
    (terminalEtale Y) (terminalEtale X) T(D) n).symm.trans
    (siteMap_comp J(Y) A(E) A(D) (F := anEtale E) (G := G)
      (Iso.refl _) (terminalEtale Y) T(E) T(D) n)

/-- Definitional expansion of `analyticPullback` in terms of `siteMap` along
`AnalyticEtale.baseChange`. -/
theorem analyticPullback_def (f : X ⟶ Y) (hf : f ≫ t = s) (n : ℕ) :
    analyticPullback D E f hf n =
      (have := AnalyticEtale.finiteLimits (locallyNoetherian E)
       have := AnalyticEtale.baseChange_continuous (D.map E f hf)
         (locallyNoetherian E) (locallyNoetherian D)
       have := AnalyticEtale.baseChange_preservesFiniteLimits (D.map E f hf)
         (locallyNoetherian E) (locallyNoetherian D)
       siteMap A(E) A(D) (AnalyticEtale.baseChange (D.map E f hf)
         (locallyNoetherian D)) T(E) T(D) n) := by
  rfl

/-- The formula defining the comparison map. -/
theorem algToAn_def [d : Geometry D] (n : ℕ) (h : IsTerminal (Scheme.Etale.mk (𝟙 X))) :
    algToAn D n = siteMap J(X) A(D) (anEtale D) h T(D) n := by
  rw [Subsingleton.elim h (terminalEtale X)]
  rfl

end Masullo.Complete.BettiLattices.ProperBeta
