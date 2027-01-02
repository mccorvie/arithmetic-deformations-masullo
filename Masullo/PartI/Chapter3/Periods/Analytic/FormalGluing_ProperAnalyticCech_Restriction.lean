module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Slice
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_ProSections_Free
import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.BigSiteSheafCohomology

/-!
# Analytic open subspaces and slices
Paper: Complete I.3.5.3.2, pp. 103–104. Postcomposition with an open immersion
identifies the small site of the open with the localized site of the ambient space.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ProperAnalytic
open CategoryTheory Limits Opposite TauCeti AdicSpace
open Masullo.Foundations.PrismaticSite.AnalyticSite AnalyticEtale
open ProperBeta KummerCircle
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "J(" X ")" => AnalyticEtale.topology X

variable {X Y Z : AdicSpace.{0}}

/-- The étale object determined by the given open immersion. -/
@[expose] def obj
    (hX : X.IsLocallyNoetherianAnalytic) (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] : AnalyticEtale X :=
  AnalyticEtale.mk q (.of_isOpenImmersion q hX.isAnalytic)

private def postObj
    (hX : X.IsLocallyNoetherianAnalytic) (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] (V : AnalyticEtale Y) : AnalyticEtale X :=
  AnalyticEtale.mk (V.π ≫ q) (V.etale.comp_isOpenImmersion q hX.isAnalytic)

private def postMap
    (hX : X.IsLocallyNoetherianAnalytic) (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] {V W : AnalyticEtale Y} (f : V ⟶ W) : postObj hX q V ⟶ postObj hX q W :=
  homMk ((toAdic Y).map f) ((Category.assoc _ W.π q).symm.trans
    (congrArg (· ≫ q) (AnalyticEtale.w f)))

private def slice
    (hX : X.IsLocallyNoetherianAnalytic) (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] : AnalyticEtale Y ⥤ Over (obj hX q) where
  obj V := Over.mk (homMk (U := postObj hX q V) V.π rfl)
  map f := Over.homMk (postMap hX q f) ((toAdic X).map_injective (by
    rw [Functor.map_comp]; exact AnalyticEtale.w f))
  map_id V := Over.OverMorphism.ext ((toAdic X).map_injective rfl)
  map_comp f g := Over.OverMorphism.ext ((toAdic X).map_injective rfl)

private def ff
    (hX : X.IsLocallyNoetherianAnalytic) (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] : (slice hX q).FullyFaithful where
  preimage {V W} a := homMk ((toAdic X).map a.left) (by
    exact ((toAdic X).map_comp _ _).symm.trans (congrArg (toAdic X).map (Over.w a)))
  map_preimage _ := Over.OverMorphism.ext ((toAdic X).map_injective rfl)
  preimage_map _ := (toAdic Y).map_injective rfl

private def back
    (hX : X.IsLocallyNoetherianAnalytic) (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] (U : Over (obj hX q)) : AnalyticEtale Y :=
  AnalyticEtale.mk ((toAdic X).map U.hom) (etale_map hX U.hom)

private def backIso
    (hX : X.IsLocallyNoetherianAnalytic) (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] (U : Over (obj hX q)) : (slice hX q).obj (back hX q U) ≅ U :=
  Over.isoMk
    { hom := homMk (𝟙 _) ((Category.id_comp _).trans (AnalyticEtale.w U.hom).symm)
      inv := homMk (𝟙 _) ((Category.id_comp _).trans (AnalyticEtale.w U.hom))
      hom_inv_id := (toAdic X).map_injective (Category.id_comp _)
      inv_hom_id := (toAdic X).map_injective (Category.id_comp _) }
    ((toAdic X).map_injective (Category.id_comp _))

private instance sliceEquivalence
    (hX : X.IsLocallyNoetherianAnalytic) (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] : (slice hX q).IsEquivalence where
  full := (ff hX q).full
  faithful := (ff hX q).faithful
  essSurj := ⟨fun U => ⟨back hX q U, ⟨backIso hX q U⟩⟩⟩


private instance sliceContinuous
    (hX : X.IsLocallyNoetherianAnalytic) (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] : (slice hX q).IsContinuous J(Y) ((J(X)).over (obj hX q)) := by
  have hY := hX.of_isOpenImmersion q
  have := finiteLimits hY
  have := flat_of_preservesFiniteLimits (slice hX q)
  refine Functor.isContinuous_iff_coverPreserving.mpr ⟨fun {U S} hS => ?_⟩
  refine (GrothendieckTopology.mem_over_iff _ _).mpr ((mem_topology hX).mpr fun x => ?_)
  obtain ⟨V,f,hf,y,hy⟩ := (mem_topology hY).mp hS x
  exact ⟨_, ((slice hX q).map f).left,
    ⟨_, (slice hX q).map f, 𝟙 _, ⟨V,f,𝟙 _,hf,(Category.id_comp _).symm⟩, (Category.id_comp _).symm⟩,
    y,hy⟩

private instance sliceCocontinuous
    (hX : X.IsLocallyNoetherianAnalytic) (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] : (slice hX q).IsCocontinuous J(Y) ((J(X)).over (obj hX q)) := by
  have hY := hX.of_isOpenImmersion q
  refine ⟨fun {U} S hS => (mem_topology hY).mpr fun x => ?_⟩
  obtain ⟨V,f,hf,y,hy⟩ := (mem_topology hX).mp
    ((GrothendieckTopology.mem_over_iff _ _).mp hS) x
  let T := Over.mk (f ≫ ((slice hX q).obj U).hom)
  let a : T ⟶ (slice hX q).obj U := Over.homMk f rfl
  let b := (backIso hX q T).hom ≫ a
  let g := (ff hX q).preimage b
  refine ⟨_,g,?_,y,?_⟩
  · change S ((slice hX q).map ((ff hX q).preimage b))
    rw [Functor.FullyFaithful.map_preimage]
    exact S.downward_closed ((Sieve.overEquiv_iff _ _).mp hf) _
  · exact hy

private theorem sliceBijective
    (hX : X.IsLocallyNoetherianAnalytic) (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] (n : ℕ) (A : Ab) :
    Function.Bijective (restrictH.{2} J(Y) ((J(X)).over (obj hX q)) (slice hX q) n A) := by
  have hY := hX.of_isOpenImmersion q
  have := finiteLimits hY
  have hi : (siteRestrict J(Y) ((J(X)).over (obj hX q)) (slice hX q)).PreservesInjectiveObjects :=
    @Stacks.Cohomology.BiggerSite.preservesInjectiveObjects_sheafPushforwardContinuous.{1}
      _ _ _ _ J(Y) ((J(X)).over (obj hX q)) (slice hX q) inferInstance
      (inferInstanceAs (HasSheafify J(Y) Ab)) (inferInstanceAs (HasSheafify ((J(X)).over (obj hX q)) Ab))
      inferInstance inferInstance inferInstance inferInstance
      (fun P => inferInstanceAs ((slice hX q).op.HasPointwiseLeftKanExtension P))
  exact restrictH_bijective.{2} J(Y) ((J(X)).over (obj hX q)) (slice hX q) (baseIsTerminal hY)
    ((baseIsTerminal hY).isTerminalObj (slice hX q) _) hi n A

section Identity
open CategoryTheory.Abelian
attribute [local instance] inverseLimits inverseColimits inverseAdditive
private theorem id_ext {B : Type 2} [Category.{1} B] [Abelian B] [HasExt.{2} B]
    {F : B ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (l : F ≅ 𝟭 B) {X Y : B} {n : ℕ} (x : Ext.{2} X Y n) (a : X ⟶ F.obj X)
    (h : a ≫ l.hom.app X = 𝟙 X) :
    (Ext.mk₀ a).comp ((Ext.mapExactFunctor.{2,2} F x).comp
      (Ext.mk₀ (l.hom.app Y)) (add_zero n)) (zero_add n) = x := by
  rw [Ext.mapExactFunctor_comp_mk₀_natTransApp x l.hom, Ext.id_mapExactFunctor,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, h, Ext.mk₀_id_comp]

section
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C]
  (J : GrothendieckTopology C) {T : C} (t : IsTerminal T)

private theorem id_map (n : ℕ) : siteMap J J (𝟭 C) t t n = 𝟙 _ := by
  let p := (𝟭 C).sheafAdjunctionContinuous Ab J J
  let i := Functor.sheafPushforwardContinuousId Ab J
  let a := constantSheafAdj J Ab t
  have h : sectionsIso J J (𝟭 C) t t =
      Functor.isoWhiskerRight i ((sheafSections J Ab).obj (op T)) ≪≫ Functor.leftUnitor _ := by
    refine Iso.ext (NatTrans.ext (funext fun M => ?_))
    change M.obj.map ((t.isTerminalObj (𝟭 C) _).from T).op = 𝟙 _ ≫ 𝟙 _
    erw [show (t.isTerminalObj (𝟭 C) _).from T = 𝟙 T from t.hom_ext _ _,
      op_id, M.obj.map_id, Category.id_comp]
  have e := Adjunction.leftAdjointCompIso_comp_id a p _ i h
  let l := Adjunction.leftAdjointIdIso p i
  have he (A : Ab) : (constantIso J J (𝟭 C) t t).hom.app A =
      l.hom.app ((constantSheaf J Ab).obj A) := by
    exact (congrArg (fun r => r.hom.app A) e).trans (Category.comp_id _)
  refine NatTrans.ext (funext fun A => AddCommGrpCat.ext fun x => ?_)
  erw [siteMap_apply, he A]
  exact id_ext l x _ ((congrArg (fun b => (constantIso J J (𝟭 C) t t).inv.app
    (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ b) (he _).symm).trans (Iso.inv_hom_id_app _ _))
end
end Identity

private def post (hX : X.IsLocallyNoetherianAnalytic)
    (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] : AnalyticEtale Y ⥤ AnalyticEtale X :=
  slice hX q ⋙ Over.forget (obj hX q)

private instance postContinuous (hX : X.IsLocallyNoetherianAnalytic)
    (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] : (post hX q).IsContinuous J(Y) J(X) :=
  Functor.isContinuous_comp _ _ _ ((J(X)).over (obj hX q)) _

private instance postCocontinuous (hX : X.IsLocallyNoetherianAnalytic)
    (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] : (post hX q).IsCocontinuous J(Y) J(X) :=
  isCocontinuous_comp _ _ _ ((J(X)).over (obj hX q))

private def projection (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] :
    baseChange q hY ⋙ post hX q ⟶ 𝟭 (AnalyticEtale X) where
  app U := homMk (proj q hY U) (changeSquare q hY U).w.symm
  naturality _ _ f := (toAdic X).map_injective (baseChange_proj q hY f)

private theorem post_restrict (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom]
    (n : ℕ) (A : Ab) (x : Sheaf.H.{2} ((constantSheaf J(X) Ab).obj A) n) :
    restrictH.{2} J(Y) J(X) (post hX q) n A x = (analyticRestriction hX hY q n).app A x := by
  have := finiteLimits hX
  have := baseChange_continuous q hX hY
  have := baseChange_preservesFiniteLimits q hX hY
  let θ : SectionMap J(X) J(Y) J(X) (baseChange q hY) (post hX q) (𝟭 _) :=
    { app M := ⟨{ app U := M.obj.map ((projection hX hY q).app (unop U)).op
                  naturality U V g := by
                    refine (M.obj.map_comp _ _).symm.trans (Eq.trans ?_ (M.obj.map_comp _ _))
                    exact congrArg (fun k ↦ M.obj.map k.op)
                      ((projection hX hY q).naturality g.unop).symm }⟩
      naturality M N g := by
        apply ObjectProperty.hom_ext
        ext1
        ext1 U
        exact (g.hom.naturality ((projection hX hY q).app (unop U)).op).symm }
  let t := baseIsTerminal hX
  have e := restrictH_siteMap t (baseIsTerminal hY) t θ t
    (fun M => congrArg (fun k : (post hX q).obj ((baseChange q hY).obj (base hX)) ⟶ base hX =>
      M.obj.map k.op) (t.hom_ext ((projection hX hY q).app (base hX)) _)) n A x
  rw [id_map] at e
  rw [analyticRestriction_def]
  exact e

private def triangle (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (q : Y ⟶ X) (r : Z ⟶ X) (f : Z ⟶ Y)
    [PreAdicSpace.IsOpenImmersion q.hom] [PreAdicSpace.IsOpenImmersion r.hom]
    [PreAdicSpace.IsOpenImmersion f.hom] (e : f ≫ q = r) :
    post hY f ⋙ slice hX q ⟶ slice hX r ⋙ Over.map
      (homMk (U := obj hX r) (V := obj hX q) f e) where
  app U := Over.homMk (homMk (𝟙 _) (by
    change 𝟙 _ ≫ U.π ≫ r = (U.π ≫ f) ≫ q
    rw [Category.id_comp, Category.assoc, e]))
    ((toAdic X).map_injective (Category.id_comp _))
  naturality U V a := Over.OverMorphism.ext ((toAdic X).map_injective
    ((Category.comp_id ((toAdic Z).map a)).trans (Category.id_comp _).symm))

/-- Cohomology of the localized site identified with that of the open itself. -/
def openEquiv (hX : X.IsLocallyNoetherianAnalytic)
    (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] (n : ℕ) (A : Ab) :
    Sheaf.H.{2} ((constantSheaf ((J(X)).over (obj hX q)) Ab).obj A) n ≃+
      Sheaf.H.{2} ((constantSheaf J(Y) Ab).obj A) n :=
  AddEquiv.ofBijective _ (sliceBijective hX q n A)

/-- Paper: Complete I.3.5.3.2, p. 104. The map on the two slices is precisely
the analytic pullback along the inclusion, for every coefficient and degree. -/
theorem openEquiv_map (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (q : Y ⟶ X) (r : Z ⟶ X) (f : Z ⟶ Y)
    [PreAdicSpace.IsOpenImmersion q.hom] [PreAdicSpace.IsOpenImmersion r.hom]
    [PreAdicSpace.IsOpenImmersion f.hom] (e : f ≫ q = r) (n : ℕ) (A : Ab)
    (x : Sheaf.H.{2} ((constantSheaf ((J(X)).over (obj hX q)) Ab).obj A) n) :
    openEquiv hX r n A (restrictOver.{2} J(X)
      (homMk (U := obj hX r) (V := obj hX q) f e) n A x) =
      (analyticRestriction hY hZ f n).app A (openEquiv hX q n A x) := by
  rw [← post_restrict]
  exact (restrictH_square J(Z) J(Y) ((J(X)).over (obj hX r)) ((J(X)).over (obj hX q))
    (post hY f) (slice hX q) (slice hX r) _ (triangle hX hY q r f e) n A x).symm


/-- Restrict a global class to the open via the slice. -/
theorem openEquiv_restrict (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom]
    (n : ℕ) (A : Ab) (x : Sheaf.H.{2} ((constantSheaf J(X) Ab).obj A) n) :
    openEquiv hX q n A (restrictH.{2} ((J(X)).over (obj hX q)) J(X)
      (Over.forget (obj hX q)) n A x) = (analyticRestriction hX hY q n).app A x := by
  have hc : (slice hX q ⋙ Over.forget (obj hX q)).IsContinuous J(Y) J(X) := postContinuous hX q
  have hd : (slice hX q ⋙ Over.forget (obj hX q)).IsCocontinuous J(Y) J(X) := postCocontinuous hX q
  exact (restrictH_comp.{2} J(Y) ((J(X)).over (obj hX q)) J(X) (slice hX q)
    (Over.forget (obj hX q)) n A x).trans (post_restrict hX hY q n A x)

end Masullo.Complete.BettiLattices.FormalGluing.ProperAnalytic
