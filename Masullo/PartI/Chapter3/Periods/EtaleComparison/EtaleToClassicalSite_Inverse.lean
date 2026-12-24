module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Functor
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_FiniteType
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.CohomologyPullbackMap
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Inverse_Imports

/-!
# The comparison morphism on abelian sheaves

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Restrict the left exact inverse
image on local homeomorphisms to the basis of opens. Its right adjoint first
extends a sheaf on opens across this dense inclusion, then evaluates it on
the classical realization of each étale object.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open Masullo.ADI.Scholze Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "J(" X ")" => Opens.grothendieckTopology X
local notation "C(" s ")" => complexPointSpace s
local notation "R(" T ")" =>
  Functor.sheafPushforwardContinuous (openBasis T) Ab₁ J(T) (localTopology T)

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

variable {X : Scheme.{0}} (s : X ⟶ pt)

section FiniteType

variable [IsLocallyNoetherian X]

/-- The finite-type restriction of complex realization. -/
@[expose] public def realizeFinite :
    (finiteType X).FullSubcategory ⥤ localHomeo.Over ⊤ C(s) :=
  (finiteType X).ι ⋙ realize s

public instance realizeFinitePreserves : PreservesFiniteLimits (realizeFinite s) :=
  comp_preservesFiniteLimits (finiteType X).ι (realize s)

public instance realizeFiniteContinuous :
    (realizeFinite s).IsContinuous (finiteTopology X) (localTopology C(s)) :=
  Functor.isContinuous_comp _ _ _ X.smallEtaleTopology _

public theorem realizeFinite_covers :
    CoverPreserving (finiteTopology X) (localTopology C(s)) (realizeFinite s) :=
  CoverPreserving.of_isContinuous _ _ _

end FiniteType

section Inverse

/-- Sheafification with values in the same universe as the étale coefficients. -/
public instance classicalSheafify (T : TopCat.{0}) : HasSheafify J(T) Ab₁ :=
  Stacks.Sites.FibredCategory.hasSheafify_addCommGrpCat.{0,0,1} _

private theorem lanExact : PreservesFiniteLimits ((realize s).op.lan :
    (X.Etaleᵒᵖ ⥤ Ab₁) ⥤ _) := by
  refine Stacks.Topology.lan_preservesFiniteLimits_of_flat _ fun U ↦ ?_
  have : IsFiltered (CostructuredArrow (realize s).op U) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence (realize s) (unop U))
  have : PreservesFilteredColimitsOfSize.{0,1} (forget Ab₁) :=
    preservesFilteredColimitsOfSize_of_univLE.{1,1,0,1} _
  infer_instance

local notation "ε₀(" s ")" => Functor.sheafPullbackConstruction.sheafPullback
  (realize s) Ab₁ (Scheme.smallEtaleTopology _) (localTopology C(s))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The inverse image from étale
abelian sheaves to classical abelian sheaves, in the étale coefficient universe. -/
@[expose] public def inverseImage :
    Sheaf X.smallEtaleTopology Ab₁ ⥤ Sheaf J(C(s)) Ab₁ :=
  ε₀(s) ⋙ R(C(s))

/-- The direct image of a classical sheaf, evaluated on the étale site. -/
@[expose] public def directImage :
    Sheaf J(C(s)) Ab₁ ⥤ Sheaf X.smallEtaleTopology Ab₁ :=
  R(C(s)).asEquivalence.inverse ⋙
    (realize s).sheafPushforwardContinuous Ab₁ X.smallEtaleTopology (localTopology C(s))

/-- The inverse image is left adjoint to the direct image. -/
public def adjunction : inverseImage s ⊣ directImage s :=
  (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (realize s)
    Ab₁ X.smallEtaleTopology (localTopology C(s))).comp R(C(s)).asEquivalence.toAdjunction

public instance inverseLeft : (inverseImage s).IsLeftAdjoint := (adjunction s).isLeftAdjoint

public instance inverseLimits : PreservesFiniteLimits (inverseImage s) := by
  have := lanExact s
  have : PreservesFiniteLimits ε₀(s) := by infer_instance
  exact comp_preservesFiniteLimits ε₀(s) R(C(s))

public instance inverseColimits : PreservesFiniteColimits (inverseImage s) := by infer_instance

public instance inverseAdditive : (inverseImage s).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (inverseImage s)
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Exactness of the comparison inverse image. -/
public theorem shortExact {D : ShortComplex (Sheaf X.smallEtaleTopology Ab₁)}
    (h : D.ShortExact) : (D.map (inverseImage s)).ShortExact :=
  h.map_of_exact _

end Inverse

section Constants

private def topTerminal (T : TopCat.{0}) : IsTerminal ((openBasis T).obj ⊤) :=
  (MorphismProperty.Over.mkIdTerminal localHomeo T).ofIso
    (MorphismProperty.Over.isoMk (Opens.inclusionTopIso T) (by
      exact Category.comp_id _)).symm

/-- Sections over the final étale object of a direct image are the original
global sections. The comparison uses the unique map between terminal objects. -/
public def sectionsIso :
    directImage s ⋙ (sheafSections X.smallEtaleTopology Ab₁).obj
        (op (Scheme.Etale.mk (𝟙 X))) ≅
      (sheafSections J(C(s)) Ab₁).obj (op ⊤) :=
  let e := (topTerminal C(s)).uniqueUpToIso
    ((etaleTerminal X).isTerminalObj (realize s) _)
  Functor.isoWhiskerLeft R(C(s)).asEquivalence.inverse
    ((sheafSections (localTopology C(s)) Ab₁).mapIso e.op) ≪≫
  Functor.isoWhiskerRight R(C(s)).asEquivalence.counitIso
    ((sheafSections J(C(s)) Ab₁).obj (op ⊤))

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The canonical constant-sheaf
identification, natural in every abelian coefficient group. -/
public def constantIso :
    constantSheaf X.smallEtaleTopology Ab₁ ⋙ inverseImage s ≅
      constantSheaf J(C(s)) Ab₁ :=
  Adjunction.leftAdjointCompIso (smallEtaleConstantAdj X) (adjunction s)
    (constantSheafAdj _ _ isTerminalTop) (sectionsIso s)

end Constants

end Masullo.Complete.EtaleToClassicalSite
