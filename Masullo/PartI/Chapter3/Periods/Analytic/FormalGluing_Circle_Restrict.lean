module
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.FieldTransfer
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Restriction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ConstantSheafInverseImage
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.BigSiteSheafCohomology

/-!
# Restriction from the big étale site to all small étale sites

Paper: Complete Theorem I.3.5.3.2, p. 103. An abelian sheaf on the big étale site restricts to
the small étale site of every scheme. The restriction functors are exact, preserve injective
objects, and are related by the base change maps `f⁻¹ (F|_Y) ⟶ F|_X` for every morphism
`f : X ⟶ Y`. The base change map is compatible with sections and with constant sheaves.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
open Stacks.Cohomology.BiggerSite Stacks.ConstantSheaf
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

local notation "Ab₁" => (AddCommGrpCat : Type 2)

local notation "BigSheaf" => Sheaf
  (Scheme.etaleTopology : GrothendieckTopology (Scheme : Type 1)) (AddCommGrpCat : Type 2)

section Functor
variable (X : Scheme.{0})
local notation "i" => Scheme.Etale.forget X
local notation "J" => X.smallEtaleTopology
local notation "G" => (Scheme.Etale.forget X ⋙ Over.forget X)

private theorem dense : (i).LocallyCoverDense (Scheme.etaleTopology.over X) := by
  have h : MorphismProperty.IsMultiplicative (@Etale.{0}) := inferInstance
  have : MorphismProperty.IsStableUnderComposition (@Etale.{0}) := h.toIsStableUnderComposition
  exact Scheme.locallyCoverDense_of_le (P := @Etale.{0}) (Q := @Etale.{0}) X le_rfl

/-- The inclusion of the small étale site in the big one is continuous. -/
public theorem forget_continuous : (G).IsContinuous J Scheme.etaleTopology.{0} := by
  have := dense X
  have := flat_of_preservesFiniteLimits (i)
  have : (i).IsContinuous J (Scheme.etaleTopology.over X) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
      ((i).coverPreserving_restrictedTopology (Scheme.etaleTopology.over X))
  exact Functor.isContinuous_comp _ _ _ (Scheme.etaleTopology.over X) _

private theorem cocontinuous : (G).IsCocontinuous J Scheme.etaleTopology.{0} := by
  have := dense X
  have : (i).IsCocontinuous J (Scheme.etaleTopology.over X) := by
    change (i).IsCocontinuous ((i).restrictedTopology (Scheme.etaleTopology.over X)) _
    infer_instance
  exact isCocontinuous_comp _ _ _ (Scheme.etaleTopology.over X)

attribute [local instance] forget_continuous cocontinuous

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction of a sheaf from the big étale site to
the small étale site of `X`. -/
@[expose] public def restrictSmall : BigSheaf ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{1} :=
  (G).sheafPushforwardContinuous _ J Scheme.etaleTopology.{0}

public instance restrictSmall_additive : (restrictSmall X).Additive := ⟨by intros; rfl⟩

public instance restrictSmall_colimits : PreservesFiniteColimits (restrictSmall X) :=
  preservesFiniteColimits_sheafPushforwardContinuous J Scheme.etaleTopology.{0} (G) _

public instance restrictSmall_limits : PreservesFiniteLimits (restrictSmall X) := by
  unfold restrictSmall; infer_instance

/-- Restriction preserves injective sheaves. -/
public theorem restrictSmall_injective : (restrictSmall X).PreservesInjectiveObjects := by
  have : HasSheafify Scheme.etaleTopology.{0} AddCommGrpCat.{1} := inferInstance
  exact @preservesInjectiveObjects_sheafPushforwardContinuous.{1} _ _ _ _ J
    Scheme.etaleTopology.{0} (G) (forget_continuous X)
    (inferInstanceAs (HasSheafify J AddCommGrpCat.{1}))
    this inferInstance inferInstance inferInstance inferInstance
    (fun P => inferInstanceAs ((G).op.HasPointwiseLeftKanExtension P))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The map from a constant sheaf on the small site of
`X` given by a map to the sections of a big sheaf over `X`. -/
public def fromConstant (F : BigSheaf) (A : Ab₁) (a : A ⟶ F.obj.obj (op X)) :
    (constantSheaf J _).obj A ⟶ (restrictSmall X).obj F :=
  ((constantSheafAdj J _ (etaleSiteTerminalIsTerminal X)).homEquiv A _).symm
    (a ≫ F.obj.map (etaleSiteTerminal X).hom.op)

variable {X}

/-- The value over each étale `U ⟶ X` is the restriction of the given section. -/
public theorem fromConstant_section (F : BigSheaf) (A : Ab₁) (a : A ⟶ F.obj.obj (op X))
    (U : X.Etale) :
    constantSheafSection J _ A U ≫ (fromConstant X F A a).hom.app (op U) =
      a ≫ F.obj.map U.hom.op := by
  let T := etaleSiteTerminal X
  let h : U ⟶ T := (etaleSiteTerminalIsTerminal X).from U
  have e : constantSheafSection J _ A T ≫ (fromConstant X F A a).hom.app (op T) =
      a ≫ F.obj.map T.hom.op := by
    rw [← constantSheafAdj_homEquiv_apply_eq J _ (etaleSiteTerminalIsTerminal X)]
    exact Equiv.apply_symm_apply _ _
  refine (constantSheafSection_comp J _ A _ h).trans ((congrArg (· ≫ _) e).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (a ≫ ·) ((F.obj.map_comp _ _).symm.trans ?_))
  exact congrArg (fun g : U.left ⟶ X ↦ F.obj.map g.op) (MorphismProperty.Over.w h)

/-- A map from a constant sheaf is determined by its value on the canonical section over the
terminal object. -/
public theorem constant_ext {A : Ab₁} {S : Sheaf J AddCommGrpCat.{1}}
    {a b : (constantSheaf J _).obj A ⟶ S}
    (h : constantSheafSection J _ A (etaleSiteTerminal X) ≫ a.hom.app (op (etaleSiteTerminal X)) =
      constantSheafSection J _ A (etaleSiteTerminal X) ≫ b.hom.app (op (etaleSiteTerminal X))) :
    a = b := by
  apply ((constantSheafAdj J _ (etaleSiteTerminalIsTerminal X)).homEquiv A S).injective
  rwa [constantSheafAdj_homEquiv_apply_eq, constantSheafAdj_homEquiv_apply_eq]

/-- Every map from the constant sheaf comes from a map to the sections over `X`. -/
public theorem fromConstant_surjective (F : BigSheaf) (A : Ab₁) :
    Function.Surjective (fromConstant X F A) := by
  intro b
  have : IsIso (etaleSiteTerminal X).hom := inferInstanceAs (IsIso (𝟙 X))
  refine ⟨constantSheafSection J _ A (etaleSiteTerminal X) ≫
    b.hom.app (op (etaleSiteTerminal X)) ≫ F.obj.map (inv (etaleSiteTerminal X).hom).op, ?_⟩
  apply constant_ext
  refine (fromConstant_section _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  refine congrArg (constantSheafSection J _ A _ ≫ ·) ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (b.hom.app (op (etaleSiteTerminal X)) ≫ ·) ?_).trans (Category.comp_id _)
  refine (F.obj.map_comp _ _).symm.trans ?_
  exact (congrArg (fun g ↦ F.obj.map (Quiver.Hom.op g))
    (IsIso.hom_inv_id (etaleSiteTerminal X).hom)).trans (F.obj.map_id _)

/-- The map from a constant sheaf determines the map to sections. -/
public theorem fromConstant_injective (F : BigSheaf) (A : Ab₁) :
    Function.Injective (fromConstant X F A) := by
  intro a b h
  have : IsIso (etaleSiteTerminal X).hom := inferInstanceAs (IsIso (𝟙 X))
  have e := fromConstant_section F A a (etaleSiteTerminal X)
  rw [h, fromConstant_section] at e
  exact ((cancel_mono _).mp e).symm

/-- Naturality in the sheaf. -/
public theorem fromConstant_comp {F F' : BigSheaf} (A : Ab₁) (a : A ⟶ F.obj.obj (op X))
    (g : F ⟶ F') :
    fromConstant X F A a ≫ (restrictSmall X).map g =
      fromConstant X F' A (a ≫ g.hom.app (op X)) := by
  apply constant_ext
  refine Eq.trans ?_ (fromConstant_section F' A (a ≫ g.hom.app (op X))
    (etaleSiteTerminal X)).symm
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (fromConstant_section F A a (etaleSiteTerminal X))).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (a ≫ ·) (g.hom.naturality (etaleSiteTerminal X).hom.op)

/-- Additivity in the map to sections. -/
public theorem fromConstant_add (F : BigSheaf) (A : Ab₁) (a b : A ⟶ F.obj.obj (op X)) :
    fromConstant X F A (a + b) = fromConstant X F A a + fromConstant X F A b := by
  apply constant_ext
  refine (fromConstant_section _ _ _ _).trans ?_
  refine Eq.trans ?_ (Preadditive.comp_add _ _ _ _ _ _).symm
  exact (Preadditive.add_comp _ _ _ _ _ _).trans
    (congrArg₂ (· + ·) (fromConstant_section F A a _).symm (fromConstant_section F A b _).symm)

private def constants (A : Ab₁) : (constantSheaf J _).obj A ≅
    (restrictSmall X).obj ((constantSheaf Scheme.etaleTopology.{0} AddCommGrpCat.{1}).obj A) :=
  ((G).pushforwardContinuousSheafificationCompatibility _ J Scheme.etaleTopology.{0}).app
    ((Functor.const _).obj A)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The constant sheaf on the big site restricts to
the constant sheaf on the small site of `X`, by the map given by the canonical section. -/
public theorem fromConstant_constant (A : Ab₁) : IsIso (fromConstant X
    ((constantSheaf Scheme.etaleTopology.{0} AddCommGrpCat.{1}).obj A) A
      (constantSheafSection Scheme.etaleTopology.{0} AddCommGrpCat.{1} A X)) := by
  have e : fromConstant X ((constantSheaf Scheme.etaleTopology.{0} AddCommGrpCat.{1}).obj A) A
      (constantSheafSection Scheme.etaleTopology.{0} AddCommGrpCat.{1} A X) =
        (constants A).hom := by
    apply constant_ext
    refine (fromConstant_section _ _ _ _).trans ?_
    refine (constantSheafSection_restrict Scheme.etaleTopology.{0} AddCommGrpCat.{1} A
      (etaleSiteTerminal X).hom).trans ?_
    exact (NatTrans.congr_app ((G).toSheafify_pullbackSheafificationCompatibility _ J
      Scheme.etaleTopology.{0} ((Functor.const _).obj A)) (op (etaleSiteTerminal X))).symm
  rw [e]
  infer_instance

end Functor

section BaseChange
variable {X Y : Scheme.{0}} (f : X ⟶ Y)

/-- The restriction of a big sheaf along the projections `V ×_Y X ⟶ V`. -/
private def toDirect : restrictSmall Y ⟶ restrictSmall X ⋙ etaleAbelianDirectImage.{0,0} f where
  app F := ⟨{ app := fun V ↦ F.obj.map (pullback.fst V.unop.hom f).op
              naturality := fun V W g ↦ by
                refine (F.obj.map_comp _ _).symm.trans (Eq.trans ?_ (F.obj.map_comp _ _))
                exact congrArg (fun h ↦ F.obj.map (Quiver.Hom.op h))
                  (pullback.lift_fst _ _ _).symm }⟩
  naturality F F' g := by
    apply Sheaf.hom_ext
    ext V : 2
    exact (g.hom.naturality (pullback.fst V.unop.hom f).op).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The base change map from the inverse image of the
restriction to `Y` to the restriction to `X`. -/
public def restrictChange :
    restrictSmall Y ⋙ etaleAbelianInverseImage.{0,0} f ⟶ restrictSmall X where
  app F := ((etaleAbelianInverseImageDirectImageAdj.{0,0} f).homEquiv _ _).symm
    ((toDirect f).app F)
  naturality F F' g := by
    apply ((etaleAbelianInverseImageDirectImageAdj.{0,0} f).homEquiv _ _).injective
    refine ((etaleAbelianInverseImageDirectImageAdj.{0,0} f).homEquiv_naturality_left _ _).trans ?_
    refine Eq.trans ?_
      ((etaleAbelianInverseImageDirectImageAdj.{0,0} f).homEquiv_naturality_right _ _).symm
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (toDirect f).naturality g

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The base change map takes the map given by a
section over `Y` to the map given by the pullback of the section to `X`. -/
public theorem restrictChange_fromConstant (F : BigSheaf) (A : Ab₁) (a : A ⟶ F.obj.obj (op Y)) :
    (etaleAbelianInverseImage.{0,0} f).map (fromConstant Y F A a) ≫ (restrictChange f).app F =
      (etaleAbelianInverseImageConstantIso.{0,0} f).hom.app A ≫
        fromConstant X F A (a ≫ F.obj.map f.op) := by
  let D := etaleAbelianInverseImageDirectImageAdj.{0,0} f
  let T := etaleSiteTerminal Y
  apply (D.homEquiv _ _).injective
  refine (D.homEquiv_naturality_left _ _).trans (Eq.trans ?_ (D.homEquiv_naturality_right _ _).symm)
  apply constant_ext
  have hl : (D.homEquiv _ _) ((restrictChange f).app F) = (toDirect f).app F :=
    Equiv.apply_symm_apply _ _
  refine (congrArg (fun k ↦ constantSheafSection _ _ A T ≫
    (fromConstant Y F A a ≫ k).hom.app (op T)) hl).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (fromConstant_section F A a T)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _)
    (constantSheafSection_comp_homEquiv_constantIso.{0,0} f A T)).symm
  refine Eq.trans ?_ (fromConstant_section F A _ ((smallEtaleBaseChange f).obj T)).symm
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (a ≫ ·) ((F.obj.map_comp _ _).symm.trans (Eq.trans ?_ (F.obj.map_comp _ _)))
  exact congrArg (fun h ↦ F.obj.map (Quiver.Hom.op h)) pullback.condition

end BaseChange
end Masullo.Complete.BettiLattices.FormalGluing
