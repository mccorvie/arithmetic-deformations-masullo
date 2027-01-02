module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSlice
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_BaseChange

/-!
# Families of local homeomorphisms

A map from a chart to a parameter space gives a family of objects of
the original site, indexed by charts over the parameter space.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite EtaleToClassicalSite
open Stacks.Cohomology.FreeYonedaUnivLE

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Loc(" X ")" => localHomeo.Over ⊤ X
attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

variable {T S : TopCat.{0}} (U : Loc(T)) (p : U.left ⟶ S)
local notation "K" => localTopology T
local notation "J" => localTopology S

/-- Form the family on the original classical site. -/
@[expose] def family : Loc(S) ⥤ Loc(T) :=
  localBaseChange p ⋙ MorphismProperty.Over.map ⊤ U.prop

instance familyContinuous : (family U p).IsContinuous (J) (K) := by
  have := post_continuous U
  exact Functor.isContinuous_comp (localBaseChange p) (MorphismProperty.Over.map ⊤ U.prop)
    (J) (localTopology U.left) (K)

instance familyInjectives :
    ((family U p).sheafPushforwardContinuous Ab₁ (J) (K)).PreservesInjectiveObjects := by
  have := post_continuous U
  have := post_injectives U
  have := push_injectives (J) (localTopology U.left) (localBaseChange p)
  exact Functor.preservesInjectiveObjects_comp
    ((MorphismProperty.Over.map ⊤ U.prop).sheafPushforwardContinuous Ab₁ (localTopology U.left) (K))
    ((localBaseChange p).sheafPushforwardContinuous Ab₁ (J) (localTopology U.left))

/-- Projection back to the original chart. -/
@[expose] def project : family U p ⟶ (Functor.const _).obj U where
  app V := MorphismProperty.Over.homMk (pullback.snd V.hom p) rfl trivial
  naturality V W i := by
    erw [Functor.const_obj_map, Category.comp_id]
    exact MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ _)

variable {U} {W : Loc(T)} (i : W ⟶ U) {p} {q : W.left ⟶ S}

/-- A morphism of total spaces over the parameter space induces a
natural transformation of families. -/
@[expose] def familyMap (e : i.left ≫ p = q) : family W q ⟶ family U p where
  app V := MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst V.hom q) (pullback.snd V.hom q ≫ i.left)
      (by erw [Category.assoc, e, pullback.condition]; rfl))
    (by erw [← Category.assoc, pullback.lift_snd, Category.assoc, MorphismProperty.Over.w]; rfl)
    trivial
  naturality V Z j := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, pullback.lift_fst,
        Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rfl
    · erw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.assoc, pullback.lift_snd, pullback.lift_snd]

theorem familyMap_project (e : i.left ≫ p = q) (V : Loc(S)) :
    (familyMap i e).app V ≫ (project U p).app V = (project W q).app V ≫ i :=
  MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ _)

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
