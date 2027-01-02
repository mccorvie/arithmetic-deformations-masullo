module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Compare
import StacksFrontier.CategoryTheory.Abelian.ExtMapFunctorial

/-!
# Composition of restriction maps on the cohomology of constant sheaves

Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction along a functor of sites is compatible
with composition and depends only on the functor up to natural transformations. Both statements
follow from the corresponding statements for the action of exact functors on extension classes.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.ConstantSheaf Stacks.Cohomology.ExtComparison
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
universe w v₁ v₂ v₃ u₁ u₂ u₃

section Abstract
variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w} B]
  {E : Type u₃} [Category.{v₃} E] [Abelian E] [HasExt.{w} E]
  (R : A ⥤ B) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- Applying two exact functors in succession is applying their composite. -/
public theorem along_along (R' : B ⥤ E) [R'.Additive] [PreservesFiniteLimits R']
    [PreservesFiniteColimits R'] {X M : A} {Y N : B} {Z P : E} (s : Y ⟶ R.obj X)
    (i : R.obj M ⟶ N) (s' : Z ⟶ R'.obj Y) (i' : R'.obj N ⟶ P) (n : ℕ) (x : Ext.{w} X M n) :
    along.{w} R' s' i' n (along.{w} R s i n x) =
      along.{w} (R ⋙ R') (s' ≫ R'.map s) (R'.map i ≫ i') n x := by
  change ((Ext.mk₀ s').comp (Ext.mapExactFunctor R' (((Ext.mk₀ s).comp
    (x.mapExactFunctor R) (zero_add n)).comp (Ext.mk₀ i) (add_zero n))) (zero_add n)).comp
      (Ext.mk₀ i') (add_zero n) = ((Ext.mk₀ (s' ≫ R'.map s)).comp
        (x.mapExactFunctor (R ⋙ R')) (zero_add n)).comp (Ext.mk₀ (R'.map i ≫ i')) (add_zero n)
  rw [← Stacks.ExtFunctorial.mapExactFunctor_comp_functor R R' X n x]
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  rw [Ext.mk₀_comp_mk₀_assoc]

variable {R}

/-- The action on extension classes is compatible with natural transformations. -/
public theorem along_natTrans {R' : A ⥤ B} [R'.Additive] [PreservesFiniteLimits R']
    [PreservesFiniteColimits R'] (τ : R ⟶ R') {X M : A} {Y N : B} (s : Y ⟶ R.obj X)
    (i : R'.obj M ⟶ N) (n : ℕ) (x : Ext.{w} X M n) :
    along.{w} R' (s ≫ τ.app X) i n x = along.{w} R s (τ.app M ≫ i) n x := by
  change ((Ext.mk₀ (s ≫ τ.app X)).comp (x.mapExactFunctor R') (zero_add n)).comp
      (Ext.mk₀ i) (add_zero n) = ((Ext.mk₀ s).comp (x.mapExactFunctor R) (zero_add n)).comp
        (Ext.mk₀ (τ.app M ≫ i)) (add_zero n)
  rw [← Ext.mk₀_comp_mk₀_assoc, Stacks.ExtFunctorial.mk₀_comp_mapExactFunctor τ X n x]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

/-- Two actions agree if a natural transformation matches the data at both ends. -/
public theorem along_congr {R' : A ⥤ B} [R'.Additive] [PreservesFiniteLimits R']
    [PreservesFiniteColimits R'] (τ : R ⟶ R') {X M : A} {Y N : B} {s : Y ⟶ R.obj X}
    {s' : Y ⟶ R'.obj X} {i : R.obj M ⟶ N} {i' : R'.obj M ⟶ N} (hs : s ≫ τ.app X = s')
    (hi : τ.app M ≫ i' = i) (n : ℕ) (x : Ext.{w} X M n) :
    along.{w} R s i n x = along.{w} R' s' i' n x := by
  subst hs hi
  exact (along_natTrans τ s i' n x).symm

/-- The identity functor acts as the identity. -/
public theorem along_id {X M : A} (n : ℕ) (x : Ext.{w} X M n) :
    along.{w} (𝟭 A) (𝟙 X) (𝟙 M) n x = x := by
  change ((Ext.mk₀ (𝟙 X)).comp (x.mapExactFunctor (𝟭 A)) (zero_add n)).comp
    (Ext.mk₀ (𝟙 M)) (add_zero n) = x
  rw [Stacks.ExtFunctorial.mapExactFunctor_id X n x, Ext.mk₀_id_comp]
  exact Ext.comp_mk₀_id x

private theorem inverse_comp {X Y Z : B} (a : X ≅ Y) (b : Y ≅ Z) (c : X ≅ Z)
    (h : a.hom ≫ b.hom = c.hom) : b.inv ≫ a.inv = c.inv := by
  have e : a ≪≫ b = c := Iso.ext h
  exact congrArg Iso.inv e

end Abstract

local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Sites
variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (L : GrothendieckTopology E)

/-- The category of abelian sheaves on a site of the size of the étale sites has enough
injective objects. -/
public theorem sheaves_enoughInjectives : EnoughInjectives (Sheaf K AddCommGrpCat.{1}) := by
  have : IsGrothendieckAbelian.{1} (Sheaf K AddCommGrpCat.{1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} K AddCommGrpCat.{1}
  infer_instance

/-- A map from a constant sheaf is determined by its values on the canonical sections. -/
public theorem constantSheaf_hom_ext {A : Ab₁} {M : Sheaf J AddCommGrpCat.{1}}
    (f g : (constantSheaf J AddCommGrpCat.{1}).obj A ⟶ M)
    (h : ∀ U : C, constantSheafSection J _ A U ≫ f.hom.app (op U) =
      constantSheafSection J _ A U ≫ g.hom.app (op U)) : f = g := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext J _ _ M.property
  exact NatTrans.ext (funext fun U ↦ h U.unop)

/-- A map from a constant sheaf is determined by its value on the canonical section over a
terminal object. -/
public theorem constantSheaf_hom_ext_terminal {A : Ab₁} {M : Sheaf J AddCommGrpCat.{1}}
    {t : C} (ht : IsTerminal t) (f g : (constantSheaf J AddCommGrpCat.{1}).obj A ⟶ M)
    (h : constantSheafSection J _ A t ≫ f.hom.app (op t) =
      constantSheafSection J _ A t ≫ g.hom.app (op t)) : f = g := by
  refine constantSheaf_hom_ext J f g fun U ↦ ?_
  rw [constantSheafSection_comp J _ A f (ht.from U), constantSheafSection_comp J _ A g (ht.from U),
    h]

section Transformation
variable {G G' : C ⥤ D} [G.IsContinuous J K] [G.IsCocontinuous J K] [G'.IsContinuous J K]
  [G'.IsCocontinuous J K]

/-- A natural transformation of site functors restricts sheaves. -/
@[expose] public def siteRestrictMap (e : G ⟶ G') : siteRestrict J K G' ⟶ siteRestrict J K G :=
  Functor.sheafPushforwardContinuousNatTrans e _ J K

/-- The identification of constant sheaves is compatible with natural transformations. -/
public theorem constantRestrict_natTrans (e : G ⟶ G') (A : Ab₁) :
    (constantRestrict J K G').hom.app A ≫
        (siteRestrictMap J K e).app ((constantSheaf K AddCommGrpCat.{1}).obj A) =
      (constantRestrict J K G).hom.app A := by
  refine constantSheaf_hom_ext J _ _ fun U ↦ ?_
  refine Eq.trans ?_ (constantRestrict_section J K G A U).symm
  change _ ≫ ((constantRestrict J K G').hom.app A).hom.app (op U) ≫
    ((constantSheaf K AddCommGrpCat.{1}).obj A).obj.map (e.app U).op = _
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) (constantRestrict_section J K G' A U)).trans
    (constantSheafSection_restrict K _ A (e.app U))

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{1})] [HasExt.{w} (Sheaf K AddCommGrpCat.{1})]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction maps along two functors connected by a
natural transformation are equal. In particular isomorphic functors have the same restriction. -/
public theorem restrictH_natTrans (e : G ⟶ G') (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{w} ((constantSheaf K AddCommGrpCat.{1}).obj A) n) :
    restrictH.{w} J K G n A x = restrictH.{w} J K G' n A x := by
  have := sheaves_enoughInjectives K
  refine (along_congr (siteRestrictMap J K e) (constantRestrict_natTrans J K e _) ?_ n x).symm
  refine ((Iso.eq_inv_comp ((constantRestrict J K G').app A)).mpr ?_).trans (Category.comp_id _)
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) (constantRestrict_natTrans J K e A)).trans (Iso.hom_inv_id_app _ _)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction along isomorphic functors. -/
public theorem restrictH_iso (e : G ≅ G') (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{w} ((constantSheaf K AddCommGrpCat.{1}).obj A) n) :
    restrictH.{w} J K G n A x = restrictH.{w} J K G' n A x :=
  restrictH_natTrans J K e.hom n A x

end Transformation

section Composition
variable (G : C ⥤ D) (G' : D ⥤ E) [G.IsContinuous J K] [G.IsCocontinuous J K]
  [G'.IsContinuous K L] [G'.IsCocontinuous K L] [(G ⋙ G').IsContinuous J L]
  [(G ⋙ G').IsCocontinuous J L]

/-- Restriction of sheaves along a composite. -/
@[expose] public def siteRestrictComp :
    siteRestrict K L G' ⋙ siteRestrict J K G ⟶ siteRestrict J L (G ⋙ G') where
  app _ := 𝟙 _
  naturality _ _ _ := rfl

/-- The identification of constant sheaves is compatible with composition. -/
public theorem constantRestrict_comp (A : Ab₁) :
    (constantRestrict J K G).hom.app A ≫
        (siteRestrict J K G).map ((constantRestrict K L G').hom.app A) =
      (constantRestrict J L (G ⋙ G')).hom.app A := by
  refine constantSheaf_hom_ext J _ _ fun U ↦ ?_
  refine Eq.trans ?_ (constantRestrict_section J L (G ⋙ G') A U).symm
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) (constantRestrict_section J K G A U)).trans
    (constantRestrict_section K L G' A (G.obj U))

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{1})] [HasExt.{w} (Sheaf K AddCommGrpCat.{1})]
  [HasExt.{w} (Sheaf L AddCommGrpCat.{1})]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction along a composite functor is the
composite of the two restrictions. -/
public theorem restrictH_comp (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{w} ((constantSheaf L AddCommGrpCat.{1}).obj A) n) :
    restrictH.{w} J K G n A (restrictH.{w} K L G' n A x) = restrictH.{w} J L (G ⋙ G') n A x := by
  have := sheaves_enoughInjectives L
  refine (along_along (siteRestrict K L G') (siteRestrict J K G) _ _ _ _ n x).trans ?_
  refine along_congr (siteRestrictComp J K L G G') ?_ ?_ n x
  · exact (Category.comp_id _).trans (constantRestrict_comp J K L G G' _)
  · exact (Category.id_comp _).trans (inverse_comp ((constantRestrict J K G).app A)
      ((siteRestrict J K G).mapIso ((constantRestrict K L G').app A))
      ((constantRestrict J L (G ⋙ G')).app A) (constantRestrict_comp J K L G G' A)).symm

end Composition
section Identity
variable [(𝟭 C).IsContinuous J J] [(𝟭 C).IsCocontinuous J J]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{1})]

private def restrictIdentity : 𝟭 (Sheaf J AddCommGrpCat.{1}) ⟶ siteRestrict J J (𝟭 C) where
  app _ := 𝟙 _
  naturality _ _ _ := rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction along the identity functor is the
identity. -/
public theorem restrictH_id (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{w} ((constantSheaf J AddCommGrpCat.{1}).obj A) n) :
    restrictH.{w} J J (𝟭 C) n A x = x := by
  have := sheaves_enoughInjectives J
  have h (B : Ab₁) : 𝟙 _ ≫ (restrictIdentity J).app ((constantSheaf J AddCommGrpCat.{1}).obj B) =
      (constantRestrict J J (𝟭 C)).hom.app B := by
    refine constantSheaf_hom_ext J _ _ fun U ↦ ?_
    exact (Category.comp_id _).trans (constantRestrict_section J J (𝟭 C) B U).symm
  refine (along_congr (restrictIdentity J) (h _) ?_ n x).symm.trans (along_id n x)
  exact (congrArg (· ≫ _) ((Category.id_comp _).symm.trans (h A))).trans (Iso.hom_inv_id_app _ _)

end Identity

section Slices
variable {U V W : C}
  [∀ U : C, HasExt.{w} (Sheaf (J.over U) AddCommGrpCat.{1})]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction of the cohomology of a constant sheaf
along a morphism of the site, on the slices of its two ends. -/
@[expose] public def restrictOver (f : U ⟶ V) (n : ℕ) (A : Ab₁) :
    Sheaf.H.{w} ((constantSheaf (J.over V) AddCommGrpCat.{1}).obj A) n →+
      Sheaf.H.{w} ((constantSheaf (J.over U) AddCommGrpCat.{1}).obj A) n :=
  restrictH.{w} (J.over U) (J.over V) (Over.map f) n A

/-- Restriction to slices is compatible with composition. -/
public theorem restrictOver_comp (f : U ⟶ V) (g : V ⟶ W) (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{w} ((constantSheaf (J.over W) AddCommGrpCat.{1}).obj A) n) :
    restrictOver.{w} J f n A (restrictOver.{w} J g n A x) = restrictOver.{w} J (f ≫ g) n A x := by
  have : (Over.map f ⋙ Over.map g).IsContinuous (J.over U) (J.over W) :=
    Functor.isContinuous_comp _ _ _ (J.over V) _
  have : (Over.map f ⋙ Over.map g).IsCocontinuous (J.over U) (J.over W) :=
    isCocontinuous_comp _ _ _ (J.over V)
  exact (restrictH_comp _ _ _ (Over.map f) (Over.map g) n A x).trans
    (restrictH_iso _ _ (Over.mapComp f g).symm n A x)

/-- Restriction to slices along the identity. -/
public theorem restrictOver_id (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{w} ((constantSheaf (J.over U) AddCommGrpCat.{1}).obj A) n) :
    restrictOver.{w} J (𝟙 U) n A x = x := by
  have : (𝟭 (Over U)).IsContinuous (J.over U) (J.over U) := Functor.isContinuous_id _
  have : (𝟭 (Over U)).IsCocontinuous (J.over U) (J.over U) := isCocontinuous_id _
  exact (restrictH_iso _ _ (Over.mapId U) n A x).trans (restrictH_id _ n A x)

end Slices
end Sites
end Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
