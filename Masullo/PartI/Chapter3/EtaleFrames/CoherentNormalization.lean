module

public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Marking

/-!
# A prescribed normalization of cosimplicial totalization

Paper: Complete I.1.6.4.3, p. 46 and II.3.8.2.1, p. 208.
Use the ordinal resolution marking of the universal algebra. Its value on
the **whole constant diagram** is specified by the augmentation, followed
by inclusion into alternating cochains. Project to normalized cochains
only after making this identification.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open Masullo.ADIV.PrimeComparison RelativeTower

variable (R : Type) [CommRing R]
local notation "T" => RelativeTower.universal R
local notation "U" => TotalLoc.underlying R
local notation "C" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "AC" => affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1)
local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "c" => TotalFamily.cone (T) ≫ CategoryTheory.Functor.map (ihom (nerve (C))) (U)

theorem projection_equivalence :
    (mapTransformation (toSingleton R) (alternatingProjection (R := R))).IsEquivalence := by
  have := TotalLoc.quasicategory_singleton R
  refine mapTransformation_equivalence _ _ fun Z => ?_
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr ((isEquivalence_map_iff _).mp
    ((toSingleton_localizes R (TotalLoc.endpoint R).2).isEquivalence_map (ComposableArrows.mk₁ (alternatingProjection.app Z))
      ⟨_, _, _, (HomologicalComplex.mem_quasiIso_iff _).mpr
        (alternatingProjection_quasiIso Z), rfl⟩))
  rfl

/-- The marked arrow to the normalized model, on the underlying cone
of the actual algebra family. -/
@[expose] def markedNormalization :
    H(apexFunctor (c)) ≅ H(nerveMap (inputs R ⋙ totalization R) ≫ toSingleton R) :=
  eqToIso (congrArg (fun p => HomotopyCategory.mk pt(p)) (apexFunctor_map (T).cone (U))) ≪≫
    pinned R ≪≫ edgeIsoOf _ (projection_equivalence R)

theorem point_exists :
    ∃ e : Edge pt(apexFunctor (c)) pt(nerveMap (inputs R ⋙ totalization R) ≫ toSingleton R),
      e.IsEquivalence ∧ homMk e = (markedNormalization R).hom := by
  have := TotalLoc.quasicategory_singleton R
  obtain ⟨e, he⟩ := homMk_surjective (markedNormalization R).hom
  exact ⟨e, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).mpr
    (by rw [he]; infer_instance), he⟩

/-- Paper: Complete I.1.6.4.3, p. 46. Keep the algebra cone, including
all its maps, and the prescribed point in the category of diagrams. -/
@[expose] def family : NormalizationFamily (R := CommRingCat.of R) (inputs R) where
  cone := (c)
  «over» := over_map (T).over _
  isLimit Z := by
    erw [Category.assoc, CAlgEndpoint.evalAt_natural, ← Category.assoc]
    exact (T).underlying_at Z
  point := (point_exists R).choose
  point_equiv := (point_exists R).choose_spec.1

theorem family_point : homMk (family R).point = (markedNormalization R).hom :=
  (point_exists R).choose_spec.2

end Masullo.Complete.EInfinity.CoherentNormalization
