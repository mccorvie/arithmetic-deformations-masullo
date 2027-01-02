module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedEvaluation_Strings
public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.LimCobar
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Restricting the cobar resolution to a small diagram

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. Compare resolutions before
taking limits. The ambient products retain their large carriers under
restriction of scalars. On the small diagram we lift each product once.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRestriction

open CategoryTheory Limits HomologicalComplex AlgebraicTopology Masullo.Roos
open Masullo.ADIV.Interpolation.HodgeTateSpectral SiteSquare
open scoped Simplicial
universe u
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  (F : C ⥤ E) (H : D ⥤ E) [F.Additive] [H.Additive]
  {X : CosimplicialObject C} {Y : CosimplicialObject D}

private theorem alternating_comm (a : X ⋙ F ⟶ Y ⋙ H) (n : ℕ) :
    a.app ⦋n⦌ ≫ H.map ((AlternatingCofaceMapComplex.obj Y).d n (n+1)) =
      F.map ((AlternatingCofaceMapComplex.obj X).d n (n+1)) ≫ a.app ⦋n+1⦌ := by
  symm
  simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d, AlternatingCofaceMapComplex.objD,
    Functor.map_sum, Functor.map_zsmul, Preadditive.comp_sum, Preadditive.sum_comp,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg ((-1 : ℤ) ^ i.val • ·) (a.naturality (SimplexCategory.δ i))

end

section
universe v
variable {B : Type v} [CommRing B] {J : Type v} [SmallCategory J]
  {E : Type*} [Category* E] [Abelian E]
  (M : J ⥤ ModuleCat.{v} B) (H : (J ⥤ ModuleCat.{v} B) ⥤ E) [H.Additive]

/-- The cobar augmentation after applying an additive functor, with the
source written as a single complex in the target category. -/
@[expose] def mappedAug :
    (CochainComplex.single₀ E).obj (H.obj M) ⟶ (mc H).obj (cobar M) :=
  (singleMapHomologicalComplex H (.up ℕ) 0).inv.app M ≫ (mc H).map (cobarι M)

theorem mappedAug_zero : (mappedAug M H).f 0 = H.map (cbAug M) := by
  rw [mappedAug, comp_f, singleMapHomologicalComplex_inv_app_self]
  change (𝟙 _ ≫ H.map (𝟙 M)) ≫ H.map ((cobarι M).f 0) = _
  rw [H.map_id, Category.id_comp, Category.id_comp]
  rfl

theorem mappedAug_quasiIso [H.PreservesHomology] : QuasiIso (mappedAug M H) := by
  have := quasiIso_map_of_preservesHomology (cobarι M) H
  unfold mappedAug
  infer_instance

end

variable {P : Type u} [SmallCategory P] {E : Type (u+1)} [SmallCategory E]
  {R : Type u} [CommRing R] {D : P ⥤ ModuleCat.{u} R}
  (G : E ⥤ ModuleCat.{u} R) (b : P ⥤ E) (c : b ⋙ G ≅ D)

local notation "M" => G ⋙ FibreEval.raiseModules R
local notation "pull" => Functor.obj (Functor.whiskeringLeft _ _ _) b ⋙
  Functor.obj (Functor.whiskeringRight P _ _) (low R)

/-- Restrict all strings and incoming arrows and apply the coefficient
identification at the final vertex. -/
@[expose] def comparisonCosimp :
    cbCosimp (M) ⋙ (pull) ⟶ cbCosimp D ⋙
      ((Functor.whiskeringRight P _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R)) where
  app a :=
    { app k := ModuleCat.ofHom
        (X := (low R).obj ((cbObj (M) a.len).obj (b.obj k)))
        (Y := (ModuleCat.uliftFunctor.{u+1,u} R).obj ((cbObj D a.len).obj k))
        { toFun := fun x => ULift.up fun s h =>
            (c.hom.app (s.obj (Fin.last a.len))).hom (cbEv (M) (s ⋙ b) (b.map h) x).down
          map_add' := fun _ _ => congrArg ULift.up
            (funext fun _ => funext fun _ => map_add _ _ _)
          map_smul' := fun _ _ => congrArg ULift.up
            (funext fun _ => funext fun _ => map_smul _ _ _) }
      naturality k l f := by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => congrArg ULift.up
          (funext fun s => funext fun h => ?_))
        change (c.hom.app _).hom (cbEv (M) (s ⋙ b) (b.map f ≫ b.map h) x).down =
          (c.hom.app _).hom (cbEv (M) (s ⋙ b) (b.map (f ≫ h)) x).down
        rw [b.map_comp] }
  naturality a d θ := by
    refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
      congrArg ULift.up (funext fun s => funext fun h => ?_)))
    let t := s.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
    let v := s.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len))))
    let w := (θ.toOrderHom.monotone.functor ⋙ s) ⋙ b
    change (c.hom.app _).hom ((G.map (b.map v)).hom
      (cbEv (M) w (b.map h ≫ b.map t) x).down) =
      (D.map v).hom ((c.hom.app _).hom (cbEv (M) w (b.map (h ≫ t)) x).down)
    rw [b.map_comp]
    exact ConcreteCategory.congr_hom (c.hom.naturality v) _

/-- The map from the restricted ambient resolution to the lifted small resolution. -/
@[expose] def comparison : (mc (pull)).obj (cobar (M)) ⟶
    (mc ((Functor.whiskeringRight P _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R))).obj (cobar D) where
  f n := (comparisonCosimp G b c).app ⦋n⦌
  comm' := by
    rintro n _ rfl
    exact alternating_comm _ _ (comparisonCosimp G b c) n

theorem comparison_apply (n : ℕ) (k : P) (x : (cbObj (M) n).obj (b.obj k))
    (s : Fin (n+1) ⥤ P) (h : k ⟶ s.obj 0) :
    ((((comparison G b c).f n).app k).hom x).down s h =
      (c.hom.app (s.obj (Fin.last n))).hom (cbEv (M) (s ⋙ b) (b.map h) x).down := rfl

/-- Undo the coefficient identification before augmenting in degree zero. -/
@[expose] def coefficientsIso : D ⋙ ModuleCat.uliftFunctor.{u+1,u} R ≅ (pull).obj (M) :=
  NatIso.ofComponents (fun k =>
    { hom := ModuleCat.ofHom
        (X := (ModuleCat.uliftFunctor.{u+1,u} R).obj (D.obj k)) (Y := (low R).obj ((M).obj (b.obj k)))
        { toFun := fun x => ULift.up ((c.inv.app k).hom x.down)
          map_add' := fun _ _ => congrArg ULift.up (map_add _ _ _)
          map_smul' := fun _ _ => congrArg ULift.up (map_smul _ _ _) }
      inv := ModuleCat.ofHom
        (Y := (ModuleCat.uliftFunctor.{u+1,u} R).obj (D.obj k)) (X := (low R).obj ((M).obj (b.obj k)))
        { toFun := fun x => ULift.up ((c.hom.app k).hom x.down)
          map_add' := fun _ _ => congrArg ULift.up (map_add _ _ _)
          map_smul' := fun _ _ => congrArg ULift.up (map_smul _ _ _) }
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x =>
        congrArg ULift.up (ConcreteCategory.congr_hom (c.inv_hom_id_app k) x.down))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun x =>
        congrArg ULift.up (ConcreteCategory.congr_hom (c.hom_inv_id_app k) x.down)) })
    fun f => ModuleCat.hom_ext (LinearMap.ext fun x =>
      congrArg ULift.up (ConcreteCategory.congr_hom (c.inv.naturality f) x.down))

/-- Augmentation of the ambient resolution from the lifted coefficients on pairs. -/
@[expose] def augmentation :
    (CochainComplex.single₀ _).obj (D ⋙ ModuleCat.uliftFunctor.{u+1,u} R) ⟶
      (mc (pull)).obj (cobar (M)) :=
  (CochainComplex.single₀ _).map (coefficientsIso G b c).hom ≫ mappedAug (M) (pull)

theorem augmentation_zero :
    (augmentation G b c).f 0 = (coefficientsIso G b c).hom ≫ (pull).map (cbAug (M)) := by
  rw [augmentation, comp_f, mappedAug_zero]
  rfl

theorem augmentation_comparison :
    augmentation G b c ≫ comparison G b c =
      mappedAug D ((Functor.whiskeringRight P _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R)) := by
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  change (augmentation G b c ≫ comparison G b c).f 0 =
    (mappedAug D ((Functor.whiskeringRight P _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R))).f 0
  rw [comp_f, augmentation_zero, mappedAug_zero]
  refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg ULift.up (funext fun s => funext fun h => ?_)))
  exact ConcreteCategory.congr_hom
    ((Category.assoc _ _ _).trans ((congrArg ((c.inv.app k) ≫ ·)
      (c.hom.naturality h)).trans (c.inv_hom_id_app_assoc k (D.map h)))) x.down

section
private theorem whisker_exact {C A T : Type*} [Category* C] [Category* A] [Category* T]
    [Abelian A] [Abelian T] (H : A ⥤ T) [H.Additive] [PreservesFiniteLimits H]
    [PreservesFiniteColimits H] :
    ((Functor.whiskeringRight C _ _).obj H).PreservesHomology := by
  have : PreservesFiniteLimits ((Functor.whiskeringRight C _ _).obj H) :=
    ⟨fun _ _ _ => whiskeringRight_preservesLimitsOfShape H⟩
  have : PreservesFiniteColimits ((Functor.whiskeringRight C _ _).obj H) :=
    ⟨fun _ _ _ => whiskeringRight_preservesColimitsOfShape H⟩
  infer_instance
end

theorem augmentation_quasiIso : QuasiIso (augmentation G b c) := by
  let σ := (ULift.ringEquiv : ULift.{u+1} R ≃+* R).symm.toRingHom
  have : (low R).IsRightAdjoint := (ModuleCat.extendRestrictScalarsAdj.{u+1} σ).isRightAdjoint
  have : (low R).IsLeftAdjoint := (ModuleCat.restrictCoextendScalarsAdj.{u+1} σ).isLeftAdjoint
  have := whisker_exact (C := P) (low R)
  have := mappedAug_quasiIso (M) (pull)
  unfold augmentation
  infer_instance

theorem comparison_quasiIso : QuasiIso (comparison G b c) := by
  have := augmentation_quasiIso G b c
  refine quasiIso_of_comp_left (augmentation G b c) _ (hφφ' := ?_)
  rw [augmentation_comparison]
  have := whisker_exact (C := P) (ModuleCat.uliftFunctor.{u+1,u} R)
  exact mappedAug_quasiIso _ _

section
universe v
variable {B : Type v} [CommRing B] {J : Type v} [SmallCategory J]
  (V : J ⥤ ModuleCat.{v} B)

local instance constAdditive {C : Type*} [Category* C] [Preadditive C]
    {I : Type*} [Category* I] : (Functor.const I (C := C)).Additive := ⟨by intros; rfl⟩

/-- The strict cone on the resolution obtained from the inverse Roos identification. -/
@[expose] def evaluationCone :
    (mc (Functor.const J)).obj (complexFunctor.obj V) ⟶ cobar V where
  f n := (Functor.const J).map ((limCobarIso V).inv.f n) ≫ (limit.cone ((cobar V).X n)).π
  comm' n m _ := by
    refine NatTrans.ext (funext fun k => ?_)
    change ((limCobarIso V).inv.f n ≫ limit.π _ k) ≫ ((cobar V).d n m).app k =
      (complexFunctor.obj V).d n m ≫ (limCobarIso V).inv.f m ≫ limit.π _ k
    rw [← Category.assoc ((complexFunctor.obj V).d n m), ← (limCobarIso V).inv.comm,
      Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (limMap_π ((cobar V).d n m) k).symm

/-- In the limit cone every incoming arrow gives the same value. -/
theorem evaluationCone_apply (n : ℕ) (k : J) (x : Cochains V n)
    (s : Fin (n+1) ⥤ J) (h : k ⟶ s.obj 0) :
    cbEv V s h ((((evaluationCone V).f n).app k).hom x) = x s := by
  refine (cbEv_limit_π V n (((limCobarIso V).inv.f n).hom x) s h).trans ?_
  exact congrFun (ConcreteCategory.congr_hom (limCobarXIso V n).inv_hom_id x) s

/-- Equality of cones of complexes before extension or localization. -/
theorem evaluation_comparison :
    (mc (pull)).map (evaluationCone (M)) ≫ comparison G b c =
      (mc (Functor.const P)).map (restrictStrings G b c.hom) ≫
        (mc ((Functor.whiskeringRight P _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R))).map
          (evaluationCone D) := by
  apply HomologicalComplex.hom_ext
  intro n
  refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg ULift.up (funext fun s => funext fun h => ?_)))
  change (c.hom.app _).hom (cbEv (M) (s ⋙ b) (b.map h)
    ((((evaluationCone (M)).f n).app (b.obj k)).hom x)).down =
    cbEv D s h ((((evaluationCone D).f n).app k).hom (((restrictStrings G b c.hom).f n).hom x).down)
  erw [evaluationCone_apply (M) n (b.obj k) x (s ⋙ b) (b.map h),
    evaluationCone_apply D n k _ s h, restrictStrings_apply]

end

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRestriction
