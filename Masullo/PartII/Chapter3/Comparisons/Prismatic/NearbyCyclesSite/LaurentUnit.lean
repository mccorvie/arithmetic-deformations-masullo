module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Unit
public import Mathlib.Algebra.Category.Grp.Ulift

/-! # The constant section of the prismatic structure sheaf -/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits Opposite TauCeti CochainComplex
attribute [local instance] HasDerivedCategory.standard

universe u

section Sections

variable {B C D : Type u} [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {R : Type u} [CommRing R] {M : B ⥤ ModuleCat.{u} R}
    (s : (Functor.const B).obj (ModuleCat.of R R) ⟶ M)

/-- Restrict a compatible scalar to a family of pointed prisms. -/
@[expose] def scalarAt (a : C ⥤ B) : ModuleCat.of R R ⟶ limit (a ⋙ M) :=
  limit.lift _ ⟨_, Functor.whiskerLeft a s⟩

theorem scalarAt_natural {a : C ⥤ B} {b : D ⥤ B} (f : C ⥤ D) (hf : f ⋙ b = a) :
    scalarAt s b ≫ familyMap M f hf = scalarAt s a := by
  subst a
  simp only [familyMap, eqToHom_refl, Category.comp_id, scalarAt]
  apply limit.hom_ext
  intro i
  erw [Category.assoc, limit.pre_π, limit.lift_π, limit.lift_π]
  rfl

theorem scalarAt_fixed (σ : R →+* R) (φ : M ⟶ M ⋙ ModuleCat.restrictScalars σ)
    (h : ∀ i, φ.app i (s.app i (1 : R)) = s.app i (1 : R)) (a : C ⥤ B) :
    (preservesLimitIso (ModuleCat.restrictScalars σ) (a ⋙ M)).inv
      (lim.map (Functor.whiskerLeft a φ) (scalarAt s a 1)) = scalarAt s a 1 := by
  let T := ModuleCat.restrictScalars.{u} σ
  apply Concrete.limit_ext (a ⋙ M)
  intro i
  have e : lim.map (Functor.whiskerLeft a φ) ≫ (preservesLimitIso T (a ⋙ M)).inv ≫
      T.map (limit.π (a ⋙ M) i) = limit.π (a ⋙ M) i ≫ φ.app (a.obj i) := by
    erw [preservesLimitIso_inv_π, lim_map, limMap_π]
    rfl
  have hπ : limit.π (a ⋙ M) i (scalarAt s a 1) = s.app (a.obj i) (1 : R) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (limit.lift_π
      (F := a ⋙ M) (⟨_, Functor.whiskerLeft a s⟩) i)) (1 : R)
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (scalarAt s a 1)).trans
    (by change φ.app (a.obj i) (limit.π (a ⋙ M) i (scalarAt s a 1)) = _
        rw [hπ]; exact h _)

/-- The additive hom sending 1 to a specified element. -/
@[expose] def sendOne {G : AddCommGrpCat.{u}} (x : G) :
    AddCommGrpCat.of (ULift.{u} ℤ) ⟶ G :=
  AddCommGrpCat.ofHom {
    toFun := fun n => n.down • x
    map_zero' := zero_zsmul _
    map_add' := fun a b => add_zsmul x a.down b.down }

theorem sendOne_comp {G H : AddCommGrpCat.{u}} (x : G) (f : G ⟶ H) :
    sendOne x ≫ f = sendOne (f x) :=
  AddCommGrpCat.ext fun a => map_zsmul f.hom a.down x


theorem sendOne_natural (S : Submonoid R) {L N : ModuleCat.{u} R}
    (a : ModuleCat.of R R ⟶ L) (b : ModuleCat.of R R ⟶ N) (f : L ⟶ N) (hf : a ≫ f = b) :
    𝟙 _ ≫ sendOne (G := (additiveLocalization S).obj N) (LocalizedModule.mk (b 1) 1) =
      sendOne (G := (additiveLocalization S).obj L) (LocalizedModule.mk (a 1) 1) ≫
        (additiveLocalization S).map f := by
  erw [Category.id_comp, sendOne_comp, additiveLocalization_mk, ← hf]
  rfl

theorem sendOne_fixed (S : Submonoid R) (σ : R →+* R) (h : ∀ x ∈ S, σ x ∈ S)
    (N L : ModuleCat.{u} R) (b : N ⟶ L) (c : L ⟶ (ModuleCat.restrictScalars σ).obj N)
    (x : N) (hx : c (b x) = x) :
    sendOne (G := (additiveLocalization S).obj N) (LocalizedModule.mk x 1) ≫
      (additiveLocalization S).map b ≫ (additiveLocalization S).map c ≫
      untwistFraction S σ h N =
    sendOne (G := (additiveLocalization S).obj N) (LocalizedModule.mk x 1) := by
  erw [← Category.assoc, ← Category.assoc, sendOne_comp, sendOne_comp, sendOne_comp,
    additiveLocalization_mk, additiveLocalization_mk]
  let t : S := ⟨σ 1, h 1 (one_mem _)⟩
  have ht : t = 1 := Subtype.ext (map_one σ)
  change sendOne (G := (additiveLocalization S).obj N) (LocalizedModule.mk (M := N) (c (b x)) t) =
    sendOne (G := (additiveLocalization S).obj N) (LocalizedModule.mk x 1)
  erw [hx, ht]

end Sections

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p) (X : PadicFormalTarget P)

local notation "A" => P.obj.carrier
local notation "J" => flatTopology P X

/-- The actual structural scalar on the prism ring of each test. -/
@[expose] def scalarPre : (Functor.const (Site P X)ᵒᵖ).obj
    (ModuleCat.of (ULift.{u+1} A) (ULift.{u+1} A)) ⟶ deltaPre P X where
  app U := ModuleCat.ofHom (X := ULift.{u+1} A) (Y := (deltaPre P X).obj U)
    (LinearMap.toSpanSingleton _ _ (ULift.up (1 : ((toUnder P X).obj U).right.obj.carrier)))
  naturality U V f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ULift.{u+1} A at x
    let b : (deltaPre P X).obj U := ULift.up (1 : ((toUnder P X).obj U).right.obj.carrier)
    let c : (deltaPre P X).obj V := ULift.up (1 : ((toUnder P X).obj V).right.obj.carrier)
    change x • c = (deltaPre P X).map f (x • b)
    rw [map_smul]
    apply congrArg (fun t : (deltaPre P X).obj V => x • t)
    exact congrArg ULift.up (map_one ((toUnder P X).map f).right.hom.toRingHom).symm

/-- Sheafification of the unit. -/
@[expose] def scalarO : (Functor.const (Site P X)ᵒᵖ).obj
    (ModuleCat.of (ULift.{u+1} A) (ULift.{u+1} A)) ⟶ (deltaO P X).obj :=
  scalarPre P X ≫ toSheafify J (deltaPre P X)

theorem scalarO_fixed (i : (Site P X)ᵒᵖ) :
    (deltaOFrob P X).hom.app i ((scalarO P X).app i (1 : ULift.{u+1} A)) = (scalarO P X).app i (1 : ULift.{u+1} A) := by
  have h : toSheafify J (deltaPre P X) ≫ (deltaOFrob P X).hom =
      deltaPreFrob P X ≫ Functor.whiskerRight (toSheafify J (deltaPre P X))
        (ModuleCat.restrictScalars.{u+1} (DeltaRing.frobenius p A).ulift.{u+1,u+1}) :=
    toSheafify_sheafifyLift _ _ _
  have hi : (deltaPreFrob P X).app i ((scalarPre P X).app i (1 : ULift.{u+1} A)) = (scalarPre P X).app i (1 : ULift.{u+1} A) := by
    let b := ULift.up.{u+1} (1 : ((toUnder P X).obj i).right.obj.carrier)
    have hb : (scalarPre P X).app i (1 : ULift.{u+1} A) = b :=
      one_smul (ULift.{u+1} A) (show (deltaPre P X).obj i from b)
    erw [hb]
    exact congrArg ULift.up (map_one (DeltaRing.frobenius p ((toUnder P X).obj i).right.obj.carrier))
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app h i))
    ((scalarPre P X).app i (1 : ULift.{u+1} A))).trans (congrArg ((toSheafify J (deltaPre P X)).app i) hi)

/-- Constant presheaves on formal models, with the coefficient universe lifted. -/
@[expose] def modelConstant :
    AddCommGrpCat.{0} ⥤ (AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1} :=
  AddCommGrpCat.uliftFunctor.{u+1,0} ⋙ Functor.const _

instance instModelConstantAdd : (modelConstant P X).Additive := by
  unfold modelConstant
  infer_instance
instance instModelConstantLim : PreservesFiniteLimits (modelConstant P X) := by
  unfold modelConstant
  infer_instance
instance instModelConstantColim : PreservesFiniteColimits (modelConstant P X) := by
  unfold modelConstant
  infer_instance

/-- The integral section 1 in the simultaneous Laurent localization. -/
@[expose] def scalarLaurent :
    (modelConstant P X).obj (AddCommGrpCat.of ℤ) ⟶
      (laurentFamilies X _ (denominators P)).obj (deltaO P X) where
  app V := sendOne (G := (additiveLocalization (denominators P)).obj
      ((modelFamilies X _ (deltaO P X)).obj V))
    (LocalizedModule.mk (scalarAt (scalarO P X) (siteMap (ULift.down V.unop).hom).op 1) 1)
  naturality _ _ f :=
    sendOne_natural (denominators P) _ _ _
      (scalarAt_natural (scalarO P X) _ (modelTriangle X f.unop))

/-- The scalar 1 is fixed by the semilinear map induced by δ. -/
theorem scalarLaurent_fixed :
    scalarLaurent P X ≫ (laurentFamilies X _ (denominators P)).map (deltaOFrob P X) ≫
      (untwistFamilies X _ (denominators P) (DeltaRing.frobenius p A).ulift
        (frob_denominators P)).app (deltaO P X) = scalarLaurent P X := by
  apply NatTrans.ext
  funext V
  let τ := (DeltaRing.frobenius p A).ulift.{u+1,u+1}
  let a := (siteMap (ULift.down V.unop).hom).op
  let S := denominators P
  let N := limit (a ⋙ (deltaO P X).obj)
  let x : N := scalarAt (scalarO P X) a 1
  let b := lim.map (Functor.whiskerLeft a (deltaOFrob P X).hom)
  let c := (preservesLimitIso (ModuleCat.restrictScalars τ) (a ⋙ (deltaO P X).obj)).inv
  exact sendOne_fixed S τ (frob_denominators P) N _ b c x
    (scalarAt_fixed (scalarO P X) τ (deltaOFrob P X).hom (scalarO_fixed P X) a)

attribute [local instance] instTwistNearbyAdd instTwistNearbyLim instTwistNearbyColim

/-- The comparison of constants with the fixed points on formal models,
before imposing descent. It is induced by 1 on each actual prism ring. -/
@[expose] def fixedUnit (r : ℕ+) :
    (DerivedCategory.singleFunctor _ 0).obj ((modelConstant P X).obj
        (AddCommGrpCat.of (ZMod (p ^ r.val)))) ⟶
      DerivedCategory.Q.obj (fixedPresheaf P X r) :=
  let τ := (DeltaRing.frobenius p A).ulift.{u+1,u+1}
  let T := sheafCompose J (ModuleCat.restrictScalars.{u+1} τ)
  let I := InjectiveResolution.of (deltaO P X)
  let I' := InjectiveResolution.of (T.obj (deltaO P X))
  let h := untwistFamilies X _ (denominators P) τ (frob_denominators P)
  let F := laurentFamilies X _ (denominators P)
  let a := integralPair T I F (deltaOFrob P X) (scalarLaurent P X)
  have ha := integralPair_comp T I I' F h (deltaOFrob P X) (scalarLaurent P X)
    (scalarLaurent_fixed P X)
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  (constantConeIso (modelConstant P X) (p ^ r.val)).inv ≫
    DerivedCategory.Q.map (finiteSection (p ^ r.val) a _ ha)

end Masullo.Foundations.PrismaticSite
