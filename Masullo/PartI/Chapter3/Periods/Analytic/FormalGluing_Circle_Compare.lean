module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Bridge
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Restrict
public import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.MapAlongCorepresentation
import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.BigSiteSheafCohomology

/-!
# Comparison of cohomology through a site containing both sites

Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction of a constant sheaf along a functor which
is continuous and cocontinuous is again constant. This gives restriction maps on cohomology,
natural in the coefficients. The restriction to the second site inside a `Bridge` is bijective if
the second site has a terminal object which stays terminal. The comparison map from the cohomology
of the second site to that of the first is the resulting composite.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.Cohomology.BiggerSite Stacks.ConstantSheaf Stacks.Cohomology.ExtComparison
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
universe w u v₁ v₂ u₁ u₂

section Abstract
variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w} B]
  (R : A ⥤ B) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- Apply an exact functor to an extension class and compose with maps on both sides. -/
@[expose] public def along {X M : A} {Y N : B} (s : Y ⟶ R.obj X) (i : R.obj M ⟶ N) (n : ℕ) :
    Ext.{w} X M n →+ Ext.{w} Y N n :=
  ((Ext.mk₀ i).postcomp Y (add_zero n)).comp (extMapAlong.{w, w} R s M n)

public theorem along_mk₀ {X M : A} {Y N : B} (s : Y ⟶ R.obj X) (i : R.obj M ⟶ N) (f : X ⟶ M) :
    along R s i 0 (Ext.mk₀ f) = Ext.mk₀ ((s ≫ R.map f) ≫ i) := by
  change (extMapAlong.{w, w} R s M 0 (Ext.mk₀ f)).comp (Ext.mk₀ i) (add_zero 0) = _
  rw [extMapAlong_mk₀, Ext.mk₀_comp_mk₀]

public theorem along_comp {X M M' : A} {Y N N' : B} (s : Y ⟶ R.obj X) (i : R.obj M ⟶ N)
    (i' : R.obj M' ⟶ N') (f : M ⟶ M') (g : N ⟶ N') (h : R.map f ≫ i' = i ≫ g) (n : ℕ)
    (x : Ext.{w} X M n) :
    along R s i' n (x.comp (Ext.mk₀ f) (add_zero n)) =
      (along R s i n x).comp (Ext.mk₀ g) (add_zero n) := by
  change (extMapAlong.{w, w} R s M' n _).comp (Ext.mk₀ i') (add_zero n) =
    ((extMapAlong.{w, w} R s M n x).comp (Ext.mk₀ i) (add_zero n)).comp _ _
  rw [extMapAlong_comp_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, h]

public theorem along_bijective [EnoughInjectives A] (hR : R.PreservesInjectiveObjects)
    {X M : A} {Y N : B} (s : Y ⟶ R.obj X) (i : R.obj M ⟶ N) [IsIso i]
    (hs : ∀ M : A, Function.Bijective fun f : X ⟶ M ↦ s ≫ R.map f) (n : ℕ) :
    Function.Bijective (along.{w} R s i n) := by
  refine Function.Bijective.comp (g := fun x ↦ x.comp (Ext.mk₀ i) (add_zero n)) ?_
    (extMapAlong_bijective R s hs M n)
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ x.comp (Ext.mk₀ (inv i)) (add_zero n), fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id,
      Ext.comp_mk₀_id]
  · simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id,
      Ext.comp_mk₀_id]

end Abstract

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

section Restriction
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) (G : C ⥤ D) [G.IsContinuous J K] [G.IsCocontinuous J K]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction of abelian sheaves along a functor of
sites. -/
@[expose] public def siteRestrict : Sheaf K AddCommGrpCat.{1} ⥤ Sheaf J AddCommGrpCat.{1} :=
  G.sheafPushforwardContinuous _ J K

public instance siteRestrict_additive : (siteRestrict J K G).Additive := ⟨by intros; rfl⟩

public instance siteRestrict_colimits : PreservesFiniteColimits (siteRestrict J K G) :=
  preservesFiniteColimits_sheafPushforwardContinuous J K G _

public instance siteRestrict_limits : PreservesFiniteLimits (siteRestrict J K G) := by
  unfold siteRestrict; infer_instance

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The constant sheaf restricts to the constant
sheaf. -/
public def constantRestrict : constantSheaf J AddCommGrpCat.{1} ≅
    constantSheaf K AddCommGrpCat.{1} ⋙ siteRestrict J K G :=
  NatIso.ofComponents (fun A ↦ (G.pushforwardContinuousSheafificationCompatibility _ J K).app
    ((Functor.const _).obj A)) fun f ↦
      (G.pushforwardContinuousSheafificationCompatibility _ J K).hom.naturality
        ((Functor.const _).map f)

/-- The identification of constant sheaves carries the canonical section to the canonical
section. -/
public theorem constantRestrict_section (A : Ab₁) (U : C) :
    constantSheafSection J _ A U ≫ ((constantRestrict J K G).hom.app A).hom.app (op U) =
      constantSheafSection K _ A (G.obj U) :=
  NatTrans.congr_app (G.toSheafify_pullbackSheafificationCompatibility _ J K
    ((Functor.const _).obj A)) (op U)

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{1})] [HasExt.{w} (Sheaf K AddCommGrpCat.{1})]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction on the cohomology of constant
sheaves. -/
@[expose] public def restrictH (n : ℕ) (A : Ab₁) :
    Sheaf.H.{w} ((constantSheaf K AddCommGrpCat.{1}).obj A) n →+
      Sheaf.H.{w} ((constantSheaf J AddCommGrpCat.{1}).obj A) n :=
  along.{w} (siteRestrict J K G) ((constantRestrict J K G).hom.app ℤ₁)
    ((constantRestrict J K G).inv.app A) n

/-- Restriction is natural in the coefficients. -/
public theorem restrictH_naturality (n : ℕ) {A B : Ab₁} (f : A ⟶ B)
    (x : Sheaf.H.{w} ((constantSheaf K AddCommGrpCat.{1}).obj A) n) :
    restrictH.{w} J K G n B (Sheaf.H.map.{w} ((constantSheaf K _).map f) n x) =
      Sheaf.H.map.{w} ((constantSheaf J _).map f) n (restrictH.{w} J K G n A x) :=
  along_comp (siteRestrict J K G) _ _ _ _ _ ((constantRestrict J K G).inv.naturality f) n x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The class in degree zero of an element of the
coefficient group. -/
@[expose] public def constantClass (A : Ab₁) (x : A) :
    Sheaf.H.{w} ((constantSheaf J AddCommGrpCat.{1}).obj A) 0 :=
  Ext.mk₀ ((constantSheaf J _).map ((AddCommGrpCat.uliftZMultiplesAddEquiv A).symm x))

/-- Restriction fixes the classes of the coefficient group. -/
public theorem restrictH_constantClass (A : Ab₁) (x : A) :
    restrictH.{w} J K G 0 A (constantClass.{w} K A x) = constantClass.{w} J A x := by
  refine (along_mk₀ (siteRestrict J K G) _ _ _).trans (congrArg Ext.mk₀ ?_)
  refine (congrArg (· ≫ _) ((constantRestrict J K G).hom.naturality _).symm).trans
    ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) (Iso.hom_inv_id_app _ _)).trans (Category.comp_id _)

private theorem corepresents {t : C} (ht : IsTerminal t) (hG : IsTerminal (G.obj t))
    (M : Sheaf K AddCommGrpCat.{1}) : Function.Bijective
      fun f ↦ (constantRestrict J K G).hom.app ℤ₁ ≫ (siteRestrict J K G).map (Y := M) f := by
  let e := (constantSheafAdj K AddCommGrpCat.{1} hG).homEquiv ℤ₁ M
  let e' := (constantSheafAdj J AddCommGrpCat.{1} ht).homEquiv ℤ₁ ((siteRestrict J K G).obj M)
  have h (f : (constantSheaf K _).obj ℤ₁ ⟶ M) :
      e' ((constantRestrict J K G).hom.app ℤ₁ ≫ (siteRestrict J K G).map f) = e f := by
    refine (constantSheafAdj_homEquiv_apply_eq J _ ht _ _ _).trans ?_
    refine Eq.trans ?_ (constantSheafAdj_homEquiv_apply_eq K _ hG _ _ _).symm
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ _) (constantRestrict_section J K G ℤ₁ t)
  have he : (fun f ↦ (constantRestrict J K G).hom.app ℤ₁ ≫ (siteRestrict J K G).map f) =
      e'.symm ∘ e := funext fun f ↦ (e'.symm_apply_eq.mpr (h f).symm).symm
  rw [he]
  exact e'.symm.bijective.comp e.bijective

private theorem enoughSheaves : EnoughInjectives (Sheaf K AddCommGrpCat.{1}) := by
  have : IsGrothendieckAbelian.{1} (Sheaf K AddCommGrpCat.{1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} K AddCommGrpCat.{1}
  infer_instance

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction is bijective if it preserves injective
sheaves and the functor preserves a terminal object. -/
public theorem restrictH_bijective {t : C} (ht : IsTerminal t) (hG : IsTerminal (G.obj t))
    (hi : (siteRestrict J K G).PreservesInjectiveObjects) (n : ℕ) (A : Ab₁) :
    Function.Bijective (restrictH.{w} J K G n A) := by
  have := enoughSheaves K
  exact along_bijective (siteRestrict J K G) hi _ _ (corepresents J K G ht hG) n

end Restriction

section Joined
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] {S : Type u} [Category.{0} S]
  {a : C ⥤ S} {b : D ⥤ S} {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasFiniteLimits D] [PreservesFiniteLimits b] {t : D}
attribute [local instance] Bridge.inFirst_cocontinuous Bridge.inSecond_cocontinuous
  Bridge.inFirst_continuous Bridge.inSecond_continuous HasExt.standard

private theorem second_injective (h : Bridge.LiftsLocally J K a b) :
    (siteRestrict K (Bridge.topology h) (Bridge.inSecond a b)).PreservesInjectiveObjects := by
  have := Bridge.inSecond_finite (a := a) (b := b)
  exact @preservesInjectiveObjects_sheafPushforwardContinuous.{1} _ _ _ _ K
    (Bridge.topology h) (Bridge.inSecond a b) inferInstance
    (inferInstanceAs (HasSheafify K AddCommGrpCat.{1}))
    (inferInstanceAs (HasSheafify (Bridge.topology h) AddCommGrpCat.{1}))
    inferInstance inferInstance inferInstance inferInstance
    (fun P => inferInstanceAs ((Bridge.inSecond a b).op.HasPointwiseLeftKanExtension P))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The cohomology of the second site is that of the
joined site. -/
public theorem second_bijective (h : Bridge.LiftsLocally J K a b) (ht : IsTerminal t)
    (hb : IsTerminal (b.obj t)) (n : ℕ) (A : Ab₁) :
    Function.Bijective (restrictH.{2} K (Bridge.topology h) (Bridge.inSecond a b) n A) :=
  restrictH_bijective _ _ _ ht (Bridge.secondTerminal ht hb) (second_injective h) n A

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison map from the cohomology of the
second site to that of the first: a class extends uniquely to the joined site and is then
restricted. -/
public def bridgeMap (h : Bridge.LiftsLocally J K a b) (ht : IsTerminal t)
    (hb : IsTerminal (b.obj t)) (n : ℕ) (A : Ab₁) :
    Sheaf.H.{2} ((constantSheaf K AddCommGrpCat.{1}).obj A) n →+
      Sheaf.H.{2} ((constantSheaf J AddCommGrpCat.{1}).obj A) n :=
  (restrictH.{2} J (Bridge.topology h) (Bridge.inFirst a b) n A).comp
    (AddEquiv.ofBijective _ (second_bijective h ht hb n A)).symm.toAddMonoidHom

/-- The comparison map takes the restriction of a class of the joined site to the second site to
its restriction to the first. -/
public theorem bridgeMap_restrict (h : Bridge.LiftsLocally J K a b) (ht : IsTerminal t)
    (hb : IsTerminal (b.obj t)) (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf (Bridge.topology h) AddCommGrpCat.{1}).obj A) n) :
    bridgeMap h ht hb n A
        (restrictH.{2} K (Bridge.topology h) (Bridge.inSecond a b) n A x) =
      restrictH.{2} J (Bridge.topology h) (Bridge.inFirst a b) n A x :=
  congrArg (restrictH.{2} J (Bridge.topology h) (Bridge.inFirst a b) n A)
    ((AddEquiv.ofBijective _ (second_bijective h ht hb n A)).symm_apply_apply x)

/-- The comparison map is natural in the coefficients. -/
public theorem bridgeMap_naturality (h : Bridge.LiftsLocally J K a b) (ht : IsTerminal t)
    (hb : IsTerminal (b.obj t)) (n : ℕ) {A B : Ab₁} (f : A ⟶ B)
    (x : Sheaf.H.{2} ((constantSheaf K AddCommGrpCat.{1}).obj A) n) :
    bridgeMap h ht hb n B (Sheaf.H.map.{2} ((constantSheaf K _).map f) n x) =
      Sheaf.H.map.{2} ((constantSheaf J _).map f) n (bridgeMap h ht hb n A x) := by
  obtain ⟨y, rfl⟩ := (second_bijective h ht hb n A).2 x
  rw [← restrictH_naturality, bridgeMap_restrict, bridgeMap_restrict, restrictH_naturality]

/-- The comparison map fixes the classes of the coefficient group. -/
public theorem bridgeMap_constantClass (h : Bridge.LiftsLocally J K a b) (ht : IsTerminal t)
    (hb : IsTerminal (b.obj t)) (A : Ab₁) (x : A) :
    bridgeMap h ht hb 0 A (constantClass.{2} K A x) = constantClass.{2} J A x := by
  rw [← restrictH_constantClass K (Bridge.topology h) (Bridge.inSecond a b), bridgeMap_restrict,
    restrictH_constantClass]

end Joined
end Masullo.Complete.BettiLattices.FormalGluing
