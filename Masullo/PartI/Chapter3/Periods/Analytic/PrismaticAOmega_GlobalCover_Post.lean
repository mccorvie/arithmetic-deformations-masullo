module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Opens
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFormalPost

/-!
# Extension of formal opens of an affine chart to the ambient model

Paper: Complete I.3.5.3.2, pp. 103–104. The image of the chart is the
specified open of the ambient special fibre. Images of the principal
opens recover the restriction of the whole tuple family to one fibre.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite TopologicalSpace
open Masullo.ADII Masullo.Complete.BettiLattices FiniteAffines Masullo.Complete.EInfinity
open Analytification GlobalComparison IntegralQPeriod.Principal Tuple
open scoped NormedField Valued TensorProduct
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {Y : SmSch} {R : smoothZ.FullSubcategory}

namespace Chart

variable (A : Chart Y R) (D : QIntegralModel c Y)

local notation "Raw" => 𝒪[Cyclo.C c] ⊗[ℤ] CommRingCat.carrier
  (ObjectProperty.FullSubcategory.obj R)
local notation "a" => Analytification.sp (algebraMap 𝒪[Cyclo.C c] Raw)
local notation "FS" => FormalOpens (formalSpace a)
local notation "T" => FormalOpens (formalSpace (QIntegralModel.a D))
local notation "pt" => specialMapOf (model A D) (model_over A D)
local notation "pre" => formalOpenMap (model A D) (model_over A D)

theorem embedding : Topology.IsOpenEmbedding (TopCat.ofHom pt) := A.support_embedding D

/-- Image of an open of the special fibre under the chart inclusion. -/
@[expose] def post : FS ⥤ T :=
  (formalEquiv _).inverse ⋙ (A.embedding D).functor ⋙ (formalEquiv _).functor

theorem post_obj (W : FS) : (↑((A.post D).obj W).down : Set _) = pt '' (W.down : Set _) := rfl

theorem post_top : (A.post D).obj ⟨⊤⟩ = A.support D :=
  ULift.ext (Opens.ext (Set.image_univ.trans (A.support_range D)))

/-- Extension is left adjoint to restriction of formal opens. -/
@[expose] def postAdj : A.post D ⊣ pre :=
  (formalEquiv _).symm.toAdjunction.comp
    ((A.embedding D).isOpenMap.adjunction.comp (formalEquiv _).toAdjunction)

theorem post_unit : IsIso (A.postAdj D).unit := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun W => ?_
  have h : (pre).obj ((A.post D).obj W) = W :=
    ULift.ext (Opens.ext (Set.preimage_image_eq _ (A.support_embedding D).injective))
  rw [show (A.postAdj D).unit.app W = eqToHom h.symm from Subsingleton.elim _ _]
  infer_instance

instance postFull : (A.post D).Full := by
  have := A.post_unit D
  exact (A.postAdj D).fullyFaithfulLOfIsIsoUnit.full

instance postFaithful : (A.post D).Faithful := by
  have := A.post_unit D
  exact (A.postAdj D).fullyFaithfulLOfIsIsoUnit.faithful

instance postContinuous :
    (A.post D).IsContinuous (formalZariski a) (formalZariski D.a) := by
  have := (A.embedding D).functor_isContinuous
  have := Functor.isContinuous_comp (A.embedding D).functor (formalEquiv _).functor
    (Opens.grothendieckTopology _) (Opens.grothendieckTopology _) (liftedTopology _)
  exact Functor.isContinuous_comp _ _ (liftedTopology _) (Opens.grothendieckTopology _)
    (liftedTopology _)

instance postCocontinuous :
    (A.post D).IsCocontinuous (formalZariski a) (formalZariski D.a) :=
  ((A.postAdj D).isCocontinuous_iff_coverPreserving _ _).mpr
    (Functor.isContinuous_iff_coverPreserving.mp inferInstance)

theorem post_counit {W : FS} {V : T} (f : V ⟶ (A.post D).obj W) :
    IsIso ((A.postAdj D).counit.app V) := by
  apply (A.postAdj D).isIso_counit_app_iff_mem_essImage.mpr
  refine ⟨(pre).obj V, ⟨eqToIso (ULift.ext (Opens.ext ?_))⟩⟩
  change pt '' (pt ⁻¹' (V.down : Set _)) = (V.down : Set _)
  rw [Set.image_preimage_eq_inter_range, Set.inter_eq_self_of_subset_left]
  intro z hz
  exact Set.image_subset_range pt W.down (leOfHom ((formalEquiv _).inverse.map f) hz)

/-- Extension of the principal open agrees with the support of the
composite chart, including when the principal open is empty. -/
theorem post_principal (Z : Piece R) :
    (A.post D).op.obj (Z.formalObj c) = op ((A.principal Z).support D) := by
  have h : smoothModelMap c Z.base ≫ A.model D = (A.principal Z).model D :=
    (A.model_map D (A.principal Z) D Z.base (𝟙 _) (𝟙 D.Z) (Category.id_comp _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      (Category.comp_id _).symm).trans (Category.comp_id _)
  refine congrArg op (ULift.ext (Opens.ext ?_))
  change pt '' (Z.formalOpen c : Set _) = _
  rw [← (A.principal Z).support_range D, ← Z.formalRange c, ← Set.range_comp]
  apply congrArg Set.range
  funext z
  exact Subtype.ext (congrArg (fun g => g z.val) h)

end Chart

variable {U : FiniteAffines Y.obj} (A : CoverDiagram (rings Y U)) (D : QIntegralModel c Y)
  (i : U.intersections)

/-- On a fixed outer intersection the original ordered tuple opens are
exactly the opens of the global incidence diagram. -/
theorem fibre_opens :
    AtlasOpens.tA c (A.atlas.obj i) ⋙ ((Chart.intersection Y U i).post D).op =
      AtlasOpens.fibre A.atlas i ⋙ (tupleCharts A).opens D := by
  refine CategoryTheory.Functor.ext
    (fun x => (Chart.intersection Y U i).post_principal D (AtlasOpens.X (A.atlas.obj i) x)) ?_
  intro _ _ _
  exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
