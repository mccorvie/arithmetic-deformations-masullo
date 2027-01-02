module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalRefinement
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitFormal
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreRows_Kummer
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsFamilies_Transport

/-!
# The formal comparison on all the ordered tuples of an atlas

Paper: Complete I.3.5.3.1, pp. 102–103. The formal object of a tuple is the
open attached to its support. Descent over supports therefore computes the
derived limit of the tuple diagram, including the empty intersections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens

open CategoryTheory Limits Opposite Stacks.DerivedFunctor
open Masullo.Complete.EInfinity CechLimit.Restriction
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
open PointwiseEta CoverRows Analytification GlobalComparison
open scoped TensorProduct NormedField Valued
attribute [local instance] HasDerivedCategory.standard pushModuleGrothendieck
attribute [local instance 10000] directSheafify
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "Idx" A:max => (Functor.Elements (TupleSupport.labels (Cover.ι (Atlas.cover A))))ᵒᵖ
local notation "supAt" A:max => TupleSupport.support (Cover.ι (Atlas.cover A))
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "V" => (ModuleCat R₀ : Type 2)
local notation "S" => RingEquiv.symm (ULift.ringEquiv (R := Ainf c))
local notation "E" i:max => Equivalence.functor (coverScalars (I := i) R₀ S)
local notation "T" i:max => coverDerivedLimit i (Ainf c)
local notation "M" A:max => smoothModel c (Atlas.base A)
local notation "baseOf" A:max => Analytification.sp (algebraMap 𝒪[c.C]
  (𝒪[c.C] ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj (Atlas.base A))))
local notation "J" A:max => formalZariski (baseOf A)
local notation "P" A:max => Functor.obj (RνFormal R₀ (M A)) (formalPeriodComplex c (M A))
local notation "η" A:max => sheafifiedEta (J A) R₀ (periodMu c)
local notation "global" => Atlas.underlying ⋙ IntegralLift.formalFunctor c

section Support

/-- The open at a tuple is the open of its support. -/
@[expose] def supports (A : Atlas) : supAt A ⋙ A.formalSupports c ≅ tA c A :=
  NatIso.ofComponents (fun i => eqToIso (Atlas.formalSupports_support c A i))
    (fun _ => Subsingleton.elim _ _)

/-- Choose the contraction supplied by finite enumeration of supports. -/
@[expose] def retractSupport (A : Atlas) : Retraction (supAt A) :=
  Classical.choice (by
    obtain ⟨s,e,m,a,b,ha,hb⟩ := TupleSupport.retraction A.cover.ι
    exact ⟨⟨s,e,m,a,b,ha,hb⟩⟩)

private theorem pull_support {A B : Atlas} (f : A ⟶ B) :
    supAt B ⋙ (Atlas.affineRefinement f).reindex = pull f ⋙ supAt A := by
  refine CategoryTheory.Functor.ext (fun i => Atlas.reindex_support f i) ?_
  intro _ _ _
  apply Subsingleton.elim

end Support

/-- The derived formal sections indexed by all tuples, with scalars returned to A_inf. -/
@[expose] def formalRows (A : Atlas) : DerivedCategory (Idx A ⥤ N) :=
  (D (E (Idx A))).obj (etaRows c A.base (tA c A))

/-- The actual restriction on the receiving derived diagram, before lowering scalars. -/
@[expose] def etaChange {A B : Atlas} (f : A ⟶ B) :
    (D ((Functor.whiskeringLeft _ _ V).obj (pull f))).obj (etaRows c A.base (tA c A)) ⟶
      etaRows c B.base (tA c B) :=
  etaTransport c f.ring (pull f) (tA c A) (pull f ⋙ tA c A) (tA c B) (𝟙 _) (tChange c f)

/-- Reindex the tuple diagram and pull its coefficients to the receiving opens. -/
@[expose] def formalChange {A B : Atlas} (f : A ⟶ B) :
    (onRefinement c f).obj (formalRows c A) ⟶ formalRows c B :=
  (scalarExchange S (pull f)).hom.app _ ≫ (D (E (Idx B))).map (etaChange c f)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The prescribed global object
is the derived limit of the formal comparison diagram. -/
@[expose] def formalReading (A : Atlas) :
    (global).obj A ≅ (T (Idx A)).obj (formalRows c A) :=
  (D (ModuleCat.restrictScalars.{1} (S).toRingHom)).mapIso (etaPresentation c (M A)) ≪≫
    readRefinement S (J A) (A.formalSupports c) (supAt A) (tA c A) (supports c A).hom
      (A.formalSupports_exactLan c) (fun F => A.formalSupports_limit c F)
      (retractSupport A) ((η A).obj (P A))

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Naturality of descent for the
actual formal pullback, including the specified specialization. -/
theorem formalReading_change {A B : Atlas} (f : A ⟶ B) :
    (global).map f ≫ (formalReading c B).hom =
      (formalReading c A).hom ≫ (coverDerivedLimitPull (Ainf c) (pull f)).app (formalRows c A) ≫
        (T (Idx B)).map (formalChange c f) := by
  have h := readRefinement_change S (J A) (J B)
    (formalOpenMap (smoothModelMap c f.ring) (smoothModelMap_over c f.ring))
    (A.formalSupports c) (B.formalSupports c) (Atlas.affineRefinement f).reindex
    (Atlas.formalRefinement c f) (supAt A) (supAt B) (pull f)
    (tA c A) (tA c B) (supports c A).hom (supports c B).hom (tChange c f)
    (A.formalSupports_exactLan c) (fun F => A.formalSupports_limit c F)
    (B.formalSupports_exactLan c) (fun F => B.formalSupports_limit c F)
    (retractSupport A) (retractSupport B) (pull_support f)
    ((η A).map (beforeEtaPush c (M B) (M A) (smoothModelMap c f.ring)
      (smoothModelMap_over c f.ring)) ≫
      (sheafifiedEtaPush (J A) (J B) R₀ (periodMu c)
        (formalOpenMap (smoothModelMap c f.ring) (smoothModelMap_over c f.ring))).app (P B))
  have g := formalSections_pullback_transfer c (M B) (M A)
    (smoothModelMap c f.ring) (smoothModelMap_over c f.ring)
  unfold formalReading
  erw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, g, Category.assoc, h]
  erw [← Category.assoc
    ((D (ModuleCat.restrictScalars.{1} (S).toRingHom)).map (etaPresentation c (M A)).hom)]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
