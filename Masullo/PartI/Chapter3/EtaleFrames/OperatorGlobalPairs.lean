module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalEta
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalScalars

/-!
# Descent of the Kummer target with the named pullbacks

Paper: Complete I.3.5.3.1, pp. 102–103. Lower the pair
complexes to the original coefficient ring, then apply support descent to
the isomorphism on all tuples.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.Complete.EInfinity Masullo.ADI.Scholze OperatorEmpty.Boundary
open Principal.Tuple hiding pull pull_comp pull_id
open PointwiseEta CoverRows BEDecalage FixedCech FormalLeg
open CechLimit.Restriction
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "Idx" A:max => (Functor.Elements (TupleSupport.labels (Cover.ι (Atlas.cover A))))ᵒᵖ
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "ρ" k:max => Functor.obj (Functor.whiskeringLeft _ _ V) k
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "S" => RingEquiv.symm (ULift.ringEquiv (R := Ainf c))
local notation "E" i:max => Equivalence.functor (coverScalars (I := i) R₀ S)
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "low" => H (ModuleCat.restrictScalars (RingEquiv.toRingHom S) : V ⥤ N)
local notation "μ" => periodMu c
local notation "η" i:max => derived μ i
local notation "T" A:max => (factors A ⋙ raisedFactors c)
local notation "C" A:max => (T A ⋙ etaComplex μ)

local notation "Small" => (ModuleCat (Ainf c) : Type 1)
local notation "up" => H (ModuleCat.uliftFunctor (Ainf c) : Small ⥤ N)
local notation "L" => Factor.charts c ⋙ padded (Marked.edgePlain c)
local notation "ν" => BEPeriods.parameter c
local notation "U" => raisedFactors c ⋙ etaComplex μ ⋙ low

/-- Commute padding with pairs and identify the change of coefficient universe. -/
@[expose] def pairComparison : kummerOnFactors c ≅ U :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (Factor.charts c)
    (padPairs ν (Marked.edgePlain c))) (up) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (L) (enlargeEtaIso ν)) (low)

section

private theorem pasteLower {A B Y Z : Type*} [Category* A] [Category* B] [Category* Y] [Category* Z]
    (F : A ⥤ B) (G : Y ⥤ Z) (L₀ : A ⥤ Y) (R : B ⥤ Z) (t : L₀ ⋙ G ⟶ F ⋙ R)
    {a b : A} {d e : B} {u : F.obj a ⟶ d} {v : F.obj b ⟶ e}
    (i : a ≅ b) (j : d ≅ e) (p₀ : u ≫ j.hom = F.map i.hom ≫ v)
    {l : Y} {n : Z} {x : G.obj l ⟶ n}
    (s : l ≅ L₀.obj a) (r : n ≅ R.obj d)
    (h : x ≫ r.hom = G.map s.hom ≫ t.app a ≫ R.map u) :
    x ≫ (r ≪≫ R.mapIso j).hom = G.map (s ≪≫ L₀.mapIso i).hom ≫ t.app b ≫ R.map v := by
  have ht : G.map (L₀.map i.hom) ≫ t.app b = t.app a ≫ R.map (F.map i.hom) :=
    t.naturality i.hom
  change x ≫ r.hom ≫ R.map j.hom = G.map (s.hom ≫ L₀.map i.hom) ≫ t.app b ≫ R.map v
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← R.map_comp, p₀, R.map_comp,
    G.map_comp, Category.assoc, ← Category.assoc (G.map (L₀.map i.hom)), ht, Category.assoc]

end

/-- Restrict the large-ring comparison to the original coefficient ring. -/
@[expose] def lowerComparison (h : ∀ W, Marked.CoverCriterion c W) (A : Atlas) :
    factorValue c U A ≅ formalRows c A :=
  ((φ (E (Idx A))).app (collectQ.obj (C A))).symm ≪≫
    (D (E (Idx A))).mapIso (pairsToEta c h A)

theorem lowerComparison_change (h : ∀ W, Marked.CoverCriterion c W) {A B : Atlas} (f : A ⟶ B) :
    factorArrow c U f ≫ (lowerComparison c h B).hom =
      (onRefinement c f).map (lowerComparison c h A).hom ≫ formalChange c f :=
  pasteLower (D (ρ (pull f))) (onRefinement c f) (D (E (Idx A))) (D (E (Idx B)))
    (scalarExchange S (pull f)).hom (pairsToEta c h A) (pairsToEta c h B)
    (pairsToEta_change c h f) ((φ (E (Idx A))).app (collectQ.obj (C A))).symm
    ((φ (E (Idx B))).app (collectQ.obj (C B))).symm
    (strictArrow_lower (pull f) S (pairArrow c f))

/-- The requested comparison on each atlas of principal opens. -/
@[expose] def factorComparison (h : ∀ W, Marked.CoverCriterion c W) (A : Atlas) :
    factorValue c (kummerOnFactors c) A ≅ formalRows c A :=
  Q.mapIso (collectQ.mapIso (Functor.isoWhiskerLeft (factors A) (pairComparison c))) ≪≫
    lowerComparison c h A

private theorem pairComparison_change {A B : Atlas} (f : A ⟶ B) :
    factorArrow c (kummerOnFactors c) f ≫
        Q.map (collectQ.map (Functor.whiskerLeft (factors B) (pairComparison c).hom)) =
      (onRefinement c f).map (Q.map (collectQ.map
        (Functor.whiskerLeft (factors A) (pairComparison c).hom))) ≫ factorArrow c U f :=
  square_after_restriction (pull f) (Functor.whiskerLeft (factors A) (pairComparison c).hom)
    (Functor.whiskerLeft (factors B) (pairComparison c).hom)
    (Functor.whiskerRight (factorChange f) (kummerOnFactors c))
    (Functor.whiskerRight (factorChange f) (U))
    (NatTrans.ext (funext fun i => (pairComparison c).hom.naturality ((factorChange f).app i)))

section

private theorem pasteFactors {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    {a b d : A} {i j l : B} {u : F.obj a ⟶ i} {v : F.obj b ⟶ j} {w : F.obj d ⟶ l}
    {x : a ⟶ b} {y : i ⟶ j} {g : b ⟶ d} {t : j ⟶ l}
    (h : u ≫ y = F.map x ≫ v) (e : v ≫ t = F.map g ≫ w) :
    u ≫ y ≫ t = F.map (x ≫ g) ≫ w := by
  rw [← Category.assoc, h, Category.assoc, e, F.map_comp, Category.assoc]

end

/-- The square of the two named refinement maps, with equality in the
derived category of the entire receiving tuple diagram. -/
theorem factorComparison_change (h : ∀ W, Marked.CoverCriterion c W)
    {A B : Atlas} (f : A ⟶ B) :
    factorArrow c (kummerOnFactors c) f ≫ (factorComparison c h B).hom =
      (onRefinement c f).map (factorComparison c h A).hom ≫ formalChange c f :=
  pasteFactors (onRefinement c f) (pairComparison_change c f) (lowerComparison_change c h f)

/-- Paper: Complete I.3.5.3.1, p. 102. The global target is the formal
period functor with its prescribed pullbacks on smooth affines. -/
@[expose] def targetMarking (h : ∀ W, Marked.CoverCriterion c W) :
    targetTotal c ≅ Atlas.underlying ⋙ IntegralLift.formalFunctor c :=
  targetByFactors c (formalRows c) (formalChange c) (factorComparison c h)
    (formalReading c) (factorComparison_change c h) (formalReading_change c)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
