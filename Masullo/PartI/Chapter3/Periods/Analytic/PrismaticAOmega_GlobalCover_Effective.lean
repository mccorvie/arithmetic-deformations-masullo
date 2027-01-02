module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Post
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Descent
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeSheaf
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeQDescent
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalFormal

/-!
# The mapping properties of the two augmentations

Paper: Complete I.3.5.3.2, pp. 103–104. Ordinary formal descent on
the support poset identifies the limit on each fibre. This proves
the derived universal property of the named augmentation for any
coefficient complex on the ambient formal site.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite TopologicalSpace
open Masullo.ADII Masullo.Complete.BettiLattices FiniteAffines Masullo.Complete.EInfinity
open IntegralQPeriod IntegralQPeriod.Principal Tuple PointwiseEta
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
open Analytification GlobalComparison
open scoped NormedField Valued TensorProduct
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic pushModuleGrothendieck
attribute [local instance 10000] directSheafify

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {Y : SmSch} {U : FiniteAffines Y.obj}
  (A : CoverDiagram (rings Y U)) (D : QIntegralModel c Y)
  (i : U.intersections)
local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "M" => (ModuleCat R₀ : Type 2)
local notation "ψ" => RingEquiv.symm (ULift.ringEquiv (R := Ainf c))
local notation "s" => CoverDiagram.atlas A
local notation "X" => Functor.obj s i
local notation "u" => Chart.intersection Y U i
local notation "post" => Chart.post u D
local notation "v" => Atlas.formalSupports c X
local notation "J" => formalZariski (QIntegralModel.a D)
local notation "x" => formalCoverFun c Y U D
local notation "y" => Charts.opens (tupleCharts A) D
local notation "w" => TupleSupport.support (Cover.ι (Atlas.cover X))
local notation "baseOf" => Analytification.sp (algebraMap 𝒪[c.C]
  (𝒪[c.C] ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj (Atlas.base X))))

@[expose] def topInitial {L : Type 1} [Category.{0} L] (z : L)
    (f : ∀ l, l ⟶ z) (h : ∀ l (a b : l ⟶ z), a = b) : IsInitial (op z) :=
  IsInitial.ofUniqueHom (fun l => (f l.unop).op)
    (fun _ _ => Quiver.Hom.unop_inj (h _ _ _))

/-- The chart supports give ordinary descent also in the ambient site. -/
@[expose] def formalSupportData :
    SupportData ψ J ((x).obj i) (v ⋙ (post).op) := by
  have ht := topInitial (L := FormalOpens (formalSpace baseOf)) ⟨⊤⟩
    (fun l => homOfLE (show l.down ≤ ⊤ from le_top)) (fun _ a b => Subsingleton.elim a b)
  have h : (x).obj i = (post).op.obj (op ⟨⊤⟩) :=
    congrArg op (((Chart.intersection_support D U i).symm).trans ((u).post_top D).symm)
  rw [h]
  have hC := (u).postContinuous D
  refine @postSupport _ _ _ _ _ _ _ _ _ _ ψ J (formalZariski baseOf) post v hC _ ht
    (fun P => (X).formalSupports_limit c P) ?_
  have := (u).post_unit D
  exact coverLan_exact (v ⋙ (post).op) R₀
    (fun z j k f g => post_directed post v ((u).postAdj D) (fun f => (u).post_counit D f)
      ((X).formalSupports_directed c) z j k f g)

/-- Retraction of each tuple family to the supports in the ambient model. -/
@[expose] def toSupports :
    AtlasOpens.fibre s i ⋙ y ≅ w ⋙ (v ⋙ (post).op) :=
  (eqToIso (fibre_opens A D i)).symm ≪≫
    Functor.isoWhiskerRight (AtlasOpens.supports c X).symm (post).op ≪≫
      Functor.associator _ _ _

/-- Descent to the specified outer diagram, for every complex of sheaves. -/
theorem subopens_effective (L : DerivedCategory (Sheaf J M)) :
    Effective ((Functor.whiskeringLeft _ _ N).obj (outer s)).mapDerivedCategory
      (onSubopens ψ J (outer s) x y (tupleAugment A D) L) := by
  apply effective_subopens
  intro K hK
  apply effective_of_fibres s (Ainf c) (Y :=
    ((coverSiteSections J R₀ y ψ).mapHomologicalComplex (.up ℤ)).obj K)
  intro j
  exact support_test ψ J s j x _ K y (tupleAugment A D) _
    (AtlasOpens.retractSupport (A.atlas.obj j)) (toSupports A D j) (formalSupportData A D j)

/-- Paper: Complete I.3.5.3.2, p. 104. The formal augmentation is a
derived right Kan extension along the outer projection. -/
theorem formal_effective :
    Effective ((Functor.whiskeringLeft _ _ N).obj (outer s)).mapDerivedCategory (formalToRows A D) :=
  subopens_effective A D (AΩ_formal c D.atlas)

/-- The two mapping properties used in descent. -/
theorem descent (c : Cyclo p) : DescentData c :=
  ⟨fun B => qRows_effective c B.atlas, fun B E => formal_effective B E⟩

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
