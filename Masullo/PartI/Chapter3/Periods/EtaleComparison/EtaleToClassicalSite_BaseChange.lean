module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Inverse
import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_BaseChange_Imports

/-!
# Base change on the two sites

The inverse image of a local homeomorphism is its pullback. On the dense
basis this is the ordinary inverse image of open sets. On complex realizations
it is the realization of étale base change.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite
open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
open Masullo.ADI.Scholze Stacks.EtaleCohomology

local notation "Loc(" T ")" => localHomeo.Over ⊤ T
local notation "pt" => Spec (CommRingCat.of ℂ)

section Topological

variable {T W : TopCat.{0}} (f : T ⟶ W)

/-- Base change of local homeomorphisms. -/
@[expose] public def localBaseChange : Loc(W) ⥤ Loc(T) :=
  MorphismProperty.Over.pullback localHomeo ⊤ f

public instance baseLimits : PreservesFiniteLimits (localBaseChange f) :=
  inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback localHomeo ⊤ f))

private theorem cartesian {U V : Loc(W)} (i : U ⟶ V) :
    IsPullback (pullback.fst U.hom f) ((localBaseChange f).map i).left
      i.left (pullback.fst V.hom f) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback V.hom f)
  erw [pullback.lift_snd, MorphismProperty.Over.w]
  exact IsPullback.of_hasPullback _ _

public theorem baseCovers :
    CoverPreserving (localTopology W) (localTopology T) (localBaseChange f) where
  cover_preserve {V S} h x := by
    obtain ⟨U, i, hi, u, hu⟩ := h (pullback.fst V.hom f x)
    obtain ⟨z, _, hz⟩ :=
      Types.exists_of_isPullback ((cartesian f i).map (forget TopCat)) u x hu
    exact ⟨_, _, Presieve.image_mem_functorPushforward _ _ hi, z, hz⟩

public instance baseContinuous :
    (localBaseChange f).IsContinuous (localTopology W) (localTopology T) := by
  have : RepresentablyFlat (localBaseChange f) := flat_of_preservesFiniteLimits _
  exact (Functor.isContinuous_iff_coverPreserving (F := localBaseChange f)).mpr (baseCovers f)

private def baseIso {D : Type*} [Category* D] (G : D ⥤ Loc(T)) (H : D ⥤ Loc(W))
    (p : ∀ U, (G.obj U).left ⟶ (H.obj U).left)
    (sq : ∀ U, IsPullback (p U) (G.obj U).hom (H.obj U).hom f)
    (nat : ∀ {U V} (i : U ⟶ V), (G.map i).left ≫ p V = p U ≫ (H.map i).left) :
    G ≅ H ⋙ localBaseChange f := by
  let e (U : D) : G.obj U ≅ (H ⋙ localBaseChange f).obj U :=
    MorphismProperty.Over.isoMk (sq U).isoPullback (sq U).isoPullback_hom_snd
  refine NatIso.ofComponents e fun {U V} i ↦ ?_
  apply MorphismProperty.Over.Hom.ext
  change (G.map i).left ≫ (sq V).isoPullback.hom =
    (sq U).isoPullback.hom ≫ pullback.lift
      (pullback.fst (H.obj U).hom f ≫ (H.map i).left)
      (pullback.snd (H.obj U).hom f)
      (by rw [Category.assoc, MorphismProperty.Over.w, pullback.condition])
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst,
      ← Category.assoc, IsPullback.isoPullback_hom_fst, nat]
  · rw [Category.assoc, Category.assoc, pullback.lift_snd, IsPullback.isoPullback_hom_snd,
      IsPullback.isoPullback_hom_snd, MorphismProperty.Over.w]

private def openMap (U : Opens W) :
    (Opens.toTopCat T).obj ((Opens.map f).obj U) ⟶ (Opens.toTopCat W).obj U :=
  TopCat.ofHom ⟨fun x ↦ ⟨f x.val, x.property⟩,
    (f.hom.continuous.comp continuous_subtypeVal).subtype_mk _⟩

private theorem openCartesian (U : Opens W) :
    IsPullback (openMap f U) ((Opens.map f).obj U).inclusion' U.inclusion' f := by
  refine IsPullback.of_isLimit' ⟨rfl⟩ (PullbackCone.isLimitAux' _ fun c ↦ ?_)
  have e (x : c.pt) : (c.fst x).val = f (c.snd x) :=
    ConcreteCategory.congr_hom c.condition x
  have h (x : c.pt) : c.snd x ∈ (Opens.map f).obj U := by
    change f (c.snd x) ∈ U
    rw [← e]
    exact (c.fst x).property
  let m : c.pt ⟶ (Opens.toTopCat T).obj ((Opens.map f).obj U) :=
    TopCat.ofHom ⟨fun x ↦ ⟨c.snd x, h x⟩, c.snd.hom.continuous.subtype_mk h⟩
  exact ⟨m, TopCat.ext fun x ↦ Subtype.ext (e x).symm, rfl,
    fun {_} _ v ↦ TopCat.ext fun x ↦ Subtype.ext (ConcreteCategory.congr_hom v x)⟩

/-- Base change restricts to the usual map on the open-set basis. -/
public def openBaseChangeIso :
    Opens.map f ⋙ openBasis T ≅ openBasis W ⋙ localBaseChange f :=
  baseIso f _ _ (openMap f) (openCartesian f) (fun _ ↦ rfl)

end Topological

section Schemes

variable {X Y : Scheme.{0}} {s : X ⟶ pt} {t : Y ⟶ pt}

private def etaleProjection (g : X ⟶ Y) (hg : g ≫ t = s) (U : Y.Etale) :
    ((realize s).obj ((smallEtaleBaseChange g).obj U)).left ⟶ ((realize t).obj U).left :=
  pointMap (pullback.fst U.hom g) (t := U.hom ≫ t) (s := pullback.snd U.hom g ≫ s)
    (by rw [← Category.assoc, pullback.condition, Category.assoc, hg])

private theorem etaleCartesian (g : X ⟶ Y) (hg : g ≫ t = s) (U : Y.Etale) :
    IsPullback (etaleProjection g hg U) ((realize s).obj ((smallEtaleBaseChange g).obj U)).hom
      ((realize t).obj U).hom (pointMap g hg) := by
  let a : Over.mk (U.hom ≫ t) ⟶ Over.mk t := Over.homMk U.hom rfl
  let b : Over.mk s ⟶ Over.mk t := Over.homMk g hg
  let p : Over.mk (pullback.snd U.hom g ≫ s) ⟶ Over.mk (U.hom ≫ t) :=
    Over.homMk (pullback.fst U.hom g)
      (by simp only [Over.mk_hom]; rw [← Category.assoc, pullback.condition, Category.assoc, hg])
  let q : Over.mk (pullback.snd U.hom g ≫ s) ⟶ Over.mk s :=
    Over.homMk (pullback.snd U.hom g) rfl
  have h : IsPullback p q a b := by
    apply IsPullback.of_map_of_faithful (Over.forget pt)
    exact IsPullback.of_hasPullback U.hom g
  exact h.map points

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Geometric naturality of the
site functor, with the same base change as the finite étale pullback. -/
public def realizeBaseChangeIso (g : X ⟶ Y) (hg : g ≫ t = s) :
    smallEtaleBaseChange g ⋙ realize s ≅ realize t ⋙ localBaseChange (pointMap g hg) := by
  refine baseIso _ _ _ (etaleProjection g hg) (etaleCartesian g hg) ?_
  intro U V i
  apply TopCat.ext
  intro x
  apply Subtype.ext
  change (etaleProjection g hg V (((realize s).map ((smallEtaleBaseChange g).map i)).left x)).val =
    (((realize t).map i).left (etaleProjection g hg U x)).val
  erw [realize_map, realize_map, etaleProjection, etaleProjection, pointMap_apply,
    pointMap_apply, pointMap_apply, pointMap_apply, Category.assoc, Category.assoc,
    ← (isPullback_smallEtaleBaseChange_map_left g i).w]
  rfl

end Schemes

end Masullo.Complete.EtaleToClassicalSite
