module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFormalPieces
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAnalyticPieces
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAnalyticPost

/-!
# Direct image of formal opens of a principal piece

Paper: Complete I.3.5.3.1, pp. 102–103, BMS §§5, 9 and Sch1 §§3–4.
The embedding on special fibres sends the whole chart to its principal
open. On the rigid fibre, specialization of every smaller open lies over
the same chart. This makes the comparison of the two direct images
invertible without choosing a frame on the ambient affine.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Piece

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TauCeti
open Analytification AnalyticSite AnalyticEtale ProEtale AOmega.GlobalComparison
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R : smoothZ.FullSubcategory} (X : Piece R)

local notation "Raw" A:max => 𝒪[c.C] ⊗[ℤ] CommRingCat.carrier
  (ObjectProperty.FullSubcategory.obj (A : smoothZ.FullSubcategory))
local notation "modelBase" A:max => Analytification.sp (algebraMap 𝒪[c.C] (Raw A))
local notation "FS" A:max => FormalOpens (formalSpace (modelBase A))
local notation "pointMap" => specialMapOf (smoothModelMap c X.base) (smoothModelMap_over c X.base)
local notation "pullOpen" => formalOpenMap (smoothModelMap c X.base) (smoothModelMap_over c X.base)

section Opens

/-- The map on special fibres of the localization is an open embedding. -/
theorem formalOpenEmbedding : Topology.IsOpenEmbedding (TopCat.ofHom pointMap) := by
  refine ⟨X.formalEmbedding c, ?_⟩
  change IsOpen (Set.range pointMap)
  rw [X.formalRange c]
  exact (X.formalOpen c).isOpen

/-- Extend an open of the localized special fibre by taking its image. -/
@[expose] def formalPost : FS X.ring ⥤ FS R :=
  (formalEquiv _).inverse ⋙ (X.formalOpenEmbedding c).functor ⋙ (formalEquiv _).functor

/-- The underlying open is the set-theoretic image on special fibres. -/
theorem formalPost_obj (W : FS X.ring) :
    (↑((X.formalPost c).obj W).down : Set _) = pointMap '' (W.down : Set _) := rfl

/-- Restricting the extended open recovers the original open. -/
theorem pull_formalPost_obj (W : FS X.ring) : (pullOpen).obj ((X.formalPost c).obj W) = W :=
  ULift.ext (Opens.ext (Set.preimage_image_eq _ (X.formalEmbedding c).injective))

/-- In the other order, extension after restriction intersects with the principal open. -/
theorem formalPost_pull_obj (V : FS R) :
    ((X.formalPost c).obj ((pullOpen).obj V)).down = V.down ⊓ X.formalOpen c := by
  apply Opens.ext
  rw [formalPost_obj, Opens.coe_inf, ← X.formalRange c]
  exact Set.image_preimage_eq_inter_range

/-- Direct image along the open embedding is left adjoint to inverse image. -/
def formalPostAdj : X.formalPost c ⊣ pullOpen :=
  (formalEquiv _).symm.toAdjunction.comp
    ((X.formalOpenEmbedding c).isOpenMap.adjunction.comp (formalEquiv _).toAdjunction)

/-- The unit is the inclusion of an open into the preimage of its image. -/
theorem formalPostAdj_unit_apply (W : FS X.ring) :
    (X.formalPostAdj c).unit.app W =
      eqToHom (X.pull_formalPost_obj c W).symm := Subsingleton.elim _ _

/-- The counit includes the part of the ambient open lying in the chart. -/
theorem formalPostAdj_counit_apply (V : FS R) :
    (X.formalPostAdj c).counit.app V =
      homOfLE (show ((X.formalPost c).obj ((pullOpen).obj V)).down ≤ V.down from
        Set.image_preimage_subset pointMap V.down) := Subsingleton.elim _ _

/-- Restriction after direct image is naturally isomorphic to the identity. -/
theorem formalPostAdj_unit_iso : IsIso (X.formalPostAdj c).unit := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun W => ?_
  rw [formalPostAdj_unit_apply]
  infer_instance

instance formalPostFull : (X.formalPost c).Full := by
  have := X.formalPostAdj_unit_iso c
  exact (X.formalPostAdj c).fullyFaithfulLOfIsIsoUnit.full

instance formalPostFaithful : (X.formalPost c).Faithful := by
  have := X.formalPostAdj_unit_iso c
  exact (X.formalPostAdj c).fullyFaithfulLOfIsIsoUnit.faithful

/-- Every ambient open mapping into an extended open lies entirely in the chart. -/
theorem formalPost_counit_iso {W : FS X.ring} {V : FS R}
    (f : V ⟶ (X.formalPost c).obj W) :
    IsIso ((X.formalPostAdj c).counit.app V) := by
  apply (X.formalPostAdj c).isIso_counit_app_iff_mem_essImage.mpr
  refine ⟨(pullOpen).obj V, ⟨eqToIso (ULift.ext ?_)⟩⟩
  rw [formalPost_pull_obj, inf_eq_left]
  refine (leOfHom ((formalEquiv _).inverse.map f)).trans ?_
  intro y hy
  rw [← SetLike.mem_coe, ← X.formalRange c]
  exact Set.image_subset_range pointMap W.down hy

instance formalPostContinuous :
    (X.formalPost c).IsContinuous (formalZariski (modelBase X.ring))
      (formalZariski (modelBase R)) := by
  have := (X.formalOpenEmbedding c).functor_isContinuous
  have := Functor.isContinuous_comp (X.formalOpenEmbedding c).functor (formalEquiv _).functor
    (Opens.grothendieckTopology _) (Opens.grothendieckTopology _) (liftedTopology _)
  exact Functor.isContinuous_comp _ _ (liftedTopology _) (Opens.grothendieckTopology _)
    (liftedTopology _)

instance formalPostCocontinuous :
    (X.formalPost c).IsCocontinuous (formalZariski (modelBase X.ring))
      (formalZariski (modelBase R)) :=
  ((X.formalPostAdj c).isCocontinuous_iff_coverPreserving _ _).mpr
    (Functor.isContinuous_iff_coverPreserving.mp inferInstance)

/-- The direct image of the whole chart is the principal formal open. -/
theorem formalPost_top : (X.formalPost c).obj ⟨⊤⟩ = X.principalFormalOpen c :=
  ULift.ext (Opens.ext (Set.image_univ.trans (X.formalRange c)))

/-- The whole chart maps to the open used for evaluating formal presheaves. -/
theorem formalPost_top_unop : (X.formalPost c).obj ⟨⊤⟩ = (X.formalObj c).unop :=
  X.formalPost_top c

/-- The same identity at the evaluation object for formal presheaves. -/
theorem formalPost_op_top : (X.formalPost c).op.obj (op ⟨⊤⟩) = X.formalObj c :=
  congrArg op (X.formalPost_top_unop c)

end Opens

section Mates

open Functor NatTrans

variable {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
  {L : C ⥤ D} {U : D ⥤ C} {P : E ⥤ B} {Q : B ⥤ E}
  {G : C ⥤ E} {H : D ⥤ B} (d : L ⊣ U) (e : P ⊣ Q) (s : H ⋙ Q ≅ U ⋙ G)

/-- Compute the left mate using the formal unit and the analytic counit. -/
private theorem leftMate_app (W : C) :
    ((mateEquiv d e).symm s.inv).app W =
      P.map (G.map (d.unit.app W) ≫ s.inv.app (L.obj W)) ≫
        e.counit.app (H.obj (L.obj W)) := by
  simp only [mateEquiv_symm_apply, comp_app, leftUnitor_inv_app, whiskerRight_app, id_obj,
    comp_obj, associator_inv_app, associator_hom_app, whiskerLeft_app, Functor.comp_map, map_comp,
    CategoryTheory.Functor.map_id, rightUnitor_hom_app, Category.comp_id, Category.id_comp,
    Category.assoc]

private theorem leftMate_iso [IsIso d.unit]
    (h : ∀ W, IsIso (e.counit.app (H.obj (L.obj W)))) :
    IsIso ((mateEquiv d e).symm s.inv) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun W => ?_
  rw [leftMate_app]
  have := h W
  infer_instance

private theorem leftMate_hom_app [IsIso d.unit] (i : L ⋙ H ≅ G ⋙ P)
    (hi : i.inv = (mateEquiv d e).symm s.inv) (W : C) :
    e.counit.app (H.obj (L.obj W)) ≫ i.hom.app W =
      P.map (s.hom.app (L.obj W) ≫ G.map (inv (d.unit.app W))) := by
  apply (cancel_mono (i.inv.app W)).mp
  erw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id, hi, leftMate_app,
    ← Category.assoc, ← Functor.map_comp, Category.assoc, ← Functor.map_comp_assoc,
    IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

end Mates

section Rigid

local notation "hA" A:max => affineGeneric_isLocallyNoetherianAnalytic c A
local notation "hD" A:max => rigid_analytic (smoothModel c A)
local notation "rig" A:max => Iso.hom (smoothModelRigidIso c A)
local notation "j" => smoothFormalMap c X.base
local notation "νD" A:max => ν_formal (smoothModel c A)

instance formalPostOpenImmersion : PreAdicSpace.IsOpenImmersion (j).hom :=
  smoothFormalMap_toAway_open c (E := R) X.a

/-- The rigid chart is the base change of its affine generic fibre along
the comparison of the two ambient generic fibres. -/
private theorem rigidChartSquare :
    IsPullback (AnalyticEtale.mk j (.of_isOpenImmersion j (hD R).isAnalytic)).π
      (rig X.ring) (rig R) (X.analyticObject c).π :=
  show IsPullback j (rig X.ring) (rig R) (affineGenericMap c X.base) from
    IsPullback.of_vert_isIso ⟨smoothModelRigidIso_natural c X.base⟩

local notation "postPro" => analyticProPost j (hD R) (hD X.ring)
local notation "postAdj" => analyticProPostAdj j (hD R) (hD X.ring)

/-- The specialization of the principal formal open is the extension of
the terminal object on the rigid chart. -/
private def rigidChartIso :
    (νD R).obj (X.principalFormalOpen c) ≅
      (postPro).obj ((ν_X _ (hD X.ring)).obj (AnalyticEtale.base (hD X.ring))) :=
  (X.analyticFormalIso c).symm ≪≫
    (νChange (rig R) (hA R) (hD R)).app (X.analyticObject c) ≪≫
    (ν_X _ (hD R)).mapIso (changeIso (rig R) (hD R) (X.rigidChartSquare c)) ≪≫
    (analyticProPostTerminal j (hD R) (hD X.ring)
      ((baseIsTerminal (hD X.ring)).isTerminalObj (ν_X _ (hD X.ring)) _)).symm

/-- Specialization of every extended open is supported on the rigid chart. -/
theorem formalPost_ν_counit_iso (W : FS X.ring) :
    IsIso ((postAdj).counit.app ((νD R).obj ((X.formalPost c).obj W))) := by
  let i : W ⟶ (⟨⊤⟩ : FS X.ring) := homOfLE (show W.down ≤ ⊤ from le_top)
  exact analyticProPost_counit_iso j (hD R) (hD X.ring)
    ((νD R).map ((X.formalPost c).map i ≫ eqToHom (X.formalPost_top c)) ≫
      (X.rigidChartIso c).hom)

local notation "changePro" => formalMap_νChange (smoothModel c X.ring) (smoothModel c R)
  (smoothModelMap c X.base) (smoothModelMap_over c X.base)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Specialization commutes with
extension along a principal piece on the rigid generic fibres. -/
def formalPostνIso :
    X.formalPost c ⋙ νD R ≅ νD X.ring ⋙ postPro := by
  have := leftMate_iso (X.formalPostAdj c) postAdj changePro (X.formalPost_ν_counit_iso c)
  exact (asIso ((mateEquiv (X.formalPostAdj c) postAdj).symm (changePro).inv)).symm

/-- The inverse comparison is the mate of the inverse-image square. -/
theorem formalPostνIso_inv_apply (W : FS X.ring) :
    (X.formalPostνIso c).inv.app W =
      (postPro).map ((νD X.ring).map ((X.formalPostAdj c).unit.app W) ≫
        (changePro).inv.app ((X.formalPost c).obj W)) ≫
      (postAdj).counit.app ((νD R).obj ((X.formalPost c).obj W)) :=
  leftMate_app (X.formalPostAdj c) postAdj changePro W

/-- After the chart counit, the forward comparison is base change followed
by restriction along the inverse formal unit. -/
theorem formalPostνIso_hom_apply (W : FS X.ring) :
    (postAdj).counit.app ((νD R).obj ((X.formalPost c).obj W)) ≫
      (X.formalPostνIso c).hom.app W =
    (postPro).map ((changePro).hom.app ((X.formalPost c).obj W) ≫
      (νD X.ring).map (inv ((X.formalPostAdj c).unit.app W))) :=
  leftMate_hom_app (X.formalPostAdj c) postAdj changePro (X.formalPostνIso c) rfl W

end Rigid

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Piece
