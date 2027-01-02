module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Restrict
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Sites
public import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.CohomologyOfALocalizedSite

/-!
# Cohomology of an object of a site and of its slice

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. Sections of abelian sheaves
over an object are corepresented by a sheaf which is free on one section. Extension classes out of
this sheaf agree with the cohomology of the slice in all degrees. We compare them with the pullback
along a functor of sites followed by restriction along a morphism to the image of the object.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.ConstantSheaf Stacks.Cohomology.ExtComparison
open Masullo.Complete.BettiLattices.ProperBeta
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] inverseLimits inverseColimits inverseAdditive
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

section Abstract
universe v₁ v₂ u₁ u₂
variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{2} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{2} B]
  (R : A ⥤ B) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- Composition with a map on the source can be moved to the target category. -/
theorem along_precomp {X X' M : A} {Y N : B} (s : Y ⟶ R.obj X') (g : X' ⟶ X) (i : R.obj M ⟶ N)
    (n : ℕ) (x : Ext.{2} X M n) :
    along.{2} R s i n ((Ext.mk₀ g).comp x (zero_add n)) = along.{2} R (s ≫ R.map g) i n x := by
  change ((Ext.mk₀ s).comp (Ext.mapExactFunctor R ((Ext.mk₀ g).comp x (zero_add n)))
    (zero_add n)).comp (Ext.mk₀ i) (add_zero n) = _
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc]
  rfl

theorem inverse_square {X Y Z : B} (a : X ≅ Y) (b : Y ≅ Z) (c : X ≅ Z)
    (h : a.hom ≫ b.hom = c.hom) : b.inv ≫ a.inv = c.inv := by
  have e : a ≪≫ b = c := Iso.ext h
  exact congrArg Iso.inv e

end Abstract

section Free
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (V : C)

/-- Restriction of abelian sheaves to the slice over an object. -/
@[expose] def toSlice : Sheaf J Ab₁ ⥤ Sheaf (J.over V) Ab₁ :=
  siteRestrict (J.over V) J (Over.forget V)

instance toSlice_additive : (toSlice J V).Additive := siteRestrict_additive _ _ _

instance toSlice_limits : PreservesFiniteLimits (toSlice J V) := siteRestrict_limits _ _ _

instance toSlice_colimits : PreservesFiniteColimits (toSlice J V) := siteRestrict_colimits _ _ _

/-- Restriction to a slice preserves injective abelian sheaves. -/
theorem toSlice_injective : (toSlice J V).PreservesInjectiveObjects :=
  Stacks.Cohomology.LocalizedSite.preservesInjectiveObjects_overPullback.{0, 1, 1} J V

/-- The abelian sheaf free on one section over an object. -/
def freeOn : Sheaf J Ab₁ :=
  ((Over.forget V).sheafPullback Ab₁ (J.over V) J).obj ((constantSheaf (J.over V) Ab₁).obj ℤ₁)

/-- The map from the constant sheaf on the slice to the restriction of the free sheaf. -/
def freeUnit : (constantSheaf (J.over V) Ab₁).obj ℤ₁ ⟶ (toSlice J V).obj (freeOn J V) :=
  ((Over.forget V).sheafAdjunctionContinuous Ab₁ (J.over V) J).unit.app _

/-- The free sheaf corepresents maps out of the constant sheaf on the slice. -/
theorem freeUnit_bijective (M : Sheaf J Ab₁) :
    Function.Bijective fun f : freeOn J V ⟶ M ↦ freeUnit J V ≫ (toSlice J V).map f := by
  let e := ((Over.forget V).sheafAdjunctionContinuous Ab₁ (J.over V) J).homEquiv
    ((constantSheaf (J.over V) Ab₁).obj ℤ₁) M
  have h : (fun f : freeOn J V ⟶ M ↦ freeUnit J V ≫ (toSlice J V).map f) = e :=
    funext fun f ↦ (Adjunction.homEquiv_unit _ _ _ _).symm
  rw [h]
  exact e.bijective

/-- The canonical section of a free sheaf. -/
@[expose] def freeSection : ℤ₁ ⟶ (freeOn J V).obj.obj (op V) :=
  constantSheafSection (J.over V) Ab₁ ℤ₁ (Over.mk (𝟙 V)) ≫
    (freeUnit J V).hom.app (op (Over.mk (𝟙 V)))

/-- Maps out of the free sheaf are sections over the object. -/
theorem freeSection_bijective (M : Sheaf J Ab₁) :
    Function.Bijective fun f : freeOn J V ⟶ M ↦ freeSection J V ≫ f.hom.app (op V) := by
  let e := (constantSheafAdj (J.over V) Ab₁ (Over.mkIdTerminal (X := V))).homEquiv ℤ₁
    ((toSlice J V).obj M)
  have h : (fun f : freeOn J V ⟶ M ↦ freeSection J V ≫ f.hom.app (op V)) =
      e ∘ fun f ↦ freeUnit J V ≫ (toSlice J V).map f := by
    funext f
    exact (Category.assoc _ _ _).trans (constantSheafAdj_homEquiv_apply_eq (J.over V) Ab₁
      (Over.mkIdTerminal (X := V)) ℤ₁ _ (freeUnit J V ≫ (toSlice J V).map f)).symm
  rw [h]
  exact e.bijective.comp (freeUnit_bijective J V M)

/-- The map out of the free sheaf defined by a section. -/
def ofSection {M : Sheaf J Ab₁} (s : ℤ₁ ⟶ M.obj.obj (op V)) : freeOn J V ⟶ M :=
  ((freeSection_bijective J V M).2 s).choose

theorem freeSection_ofSection {M : Sheaf J Ab₁} (s : ℤ₁ ⟶ M.obj.obj (op V)) :
    freeSection J V ≫ (ofSection J V s).hom.app (op V) = s :=
  ((freeSection_bijective J V M).2 s).choose_spec

theorem free_hom_ext {M : Sheaf J Ab₁} {f g : freeOn J V ⟶ M}
    (h : freeSection J V ≫ f.hom.app (op V) = freeSection J V ≫ g.hom.app (op V)) : f = g :=
  (freeSection_bijective J V M).1 h

/-- Extension classes out of the free sheaf, viewed on the slice. -/
@[expose] def onSlice {M : Sheaf J Ab₁} {N : Sheaf (J.over V) Ab₁} (i : (toSlice J V).obj M ⟶ N)
    (n : ℕ) : Ext.{2} (freeOn J V) M n →+ Ext.{2} ((constantSheaf (J.over V) Ab₁).obj ℤ₁) N n :=
  along.{2} (toSlice J V) (freeUnit J V) i n

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Extension classes out of the free sheaf on an object
are the cohomology of the slice, in all degrees. -/
theorem onSlice_bijective {M : Sheaf J Ab₁} {N : Sheaf (J.over V) Ab₁}
    (i : (toSlice J V).obj M ⟶ N) [IsIso i] (n : ℕ) : Function.Bijective (onSlice J V i n) := by
  have := sheaves_enoughInjectives J
  exact along_bijective (toSlice J V) (toSlice_injective J V) _ _ (freeUnit_bijective J V) n

variable {V} {V' : C}

/-- The map of free sheaves attached to a morphism of objects. -/
def freeMap (f : V' ⟶ V) : freeOn J V' ⟶ freeOn J V :=
  ofSection J V' (freeSection J V ≫ (freeOn J V).obj.map f.op)

theorem freeSection_freeMap (f : V' ⟶ V) :
    freeSection J V' ≫ (freeMap J f).hom.app (op V') =
      freeSection J V ≫ (freeOn J V).obj.map f.op :=
  freeSection_ofSection J V' _

/-- The canonical section composed with a map, restricted along a morphism. -/
theorem freeSection_freeMap_comp (f : V' ⟶ V) {M : Sheaf J Ab₁} (g : freeOn J V ⟶ M) :
    freeSection J V' ≫ (freeMap J f ≫ g).hom.app (op V') =
      (freeSection J V ≫ g.hom.app (op V)) ≫ M.obj.map f.op := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (freeSection_freeMap J f)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (g.hom.naturality f.op)

/-- Restriction to a smaller slice. -/
@[expose] def sliceMap (f : V' ⟶ V) :
    toSlice J V ⋙ siteRestrict (J.over V') (J.over V) (Over.map f) ⟶ toSlice J V' where
  app M := ⟨{ app := fun _ ↦ 𝟙 _ }⟩
  naturality _ _ _ := by apply Sheaf.hom_ext; ext; rfl

/-- Restriction of classes on slices is composition with the map of free sheaves. -/
theorem restrictOver_onSlice (f : V' ⟶ V) (A : Ab₁) (n : ℕ)
    (x : Ext.{2} (freeOn J V) ((constantSheaf J Ab₁).obj A) n) :
    restrictOver.{2} J f n A
        (onSlice J V ((constantRestrict (J.over V) J (Over.forget V)).inv.app A) n x) =
      onSlice J V' ((constantRestrict (J.over V') J (Over.forget V')).inv.app A) n
        ((Ext.mk₀ (freeMap J f)).comp x (zero_add n)) := by
  have := sheaves_enoughInjectives J
  let q := siteRestrict (J.over V') (J.over V) (Over.map f)
  let a (B : Ab₁) := (constantRestrict (J.over V') (J.over V) (Over.map f)).app B
  let b (B : Ab₁) := (constantRestrict (J.over V) J (Over.forget V)).app B
  let c (B : Ab₁) := (constantRestrict (J.over V') J (Over.forget V')).app B
  have hc (B : Ab₁) : (a B).hom ≫ q.map (b B).hom = (c B).hom := by
    refine constantSheaf_hom_ext _ _ _ fun U ↦ ?_
    refine Eq.trans ?_ (constantRestrict_section (J.over V') J (Over.forget V') B U).symm
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _)
      (constantRestrict_section (J.over V') (J.over V) (Over.map f) B U)).trans
      (constantRestrict_section (J.over V) J (Over.forget V) B ((Over.map f).obj U))
  refine (along_along (toSlice J V) q _ _ _ _ n x).trans (Eq.trans ?_
    (along_precomp (toSlice J V') (freeUnit J V') (freeMap J f) (c A).inv n x).symm)
  refine along_congr (sliceMap J f) ?_ ?_ n x
  · refine (Category.comp_id _).trans ?_
    refine constantSheaf_hom_ext_terminal _ (Over.mkIdTerminal (X := V')) _ _ ?_
    refine Eq.trans ?_ ((freeSection_freeMap J f).symm.trans (Category.assoc _ _ _))
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (constantRestrict_section (J.over V') (J.over V) (Over.map f) ℤ₁
      (Over.mk (𝟙 V')))).trans ?_
    let W : Over V := (Over.map f).obj (Over.mk (𝟙 V'))
    refine (constantSheafSection_comp (J.over V) Ab₁ ℤ₁ (freeUnit J V)
      (Over.mkIdTerminal.from W)).trans ?_
    have h : (Over.mkIdTerminal.from W).left = f :=
      (Category.comp_id _).symm.trans ((Over.w (Over.mkIdTerminal.from W)).trans
        (Category.id_comp f))
    exact congrArg (fun k : V' ⟶ V ↦ freeSection J V ≫ (freeOn J V).obj.map k.op) h
  · exact (Category.id_comp _).trans (inverse_square (a A) (q.mapIso (b A)) (c A) (hc A)).symm

end Free
end Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
