module
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.AdditiveSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CechComparison.AdditiveSheafAssociatedStructure
import StacksFrontier.CategoryTheory.Sites.UniverseLiftDerived
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.RightDerivedSectionsEssentiallySmall
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.ModuleSheafAcyclicity
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedExactFunctor
import StacksFrontier.Homology.CompositeCollapse
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE
public section
noncomputable section
namespace Masullo.ADIII.DeformationAffineVanishing
open CategoryTheory Limits Opposite AlgebraicGeometry
open Stacks.Sheaves.UniverseLift

section
variable (Y : Scheme.{0})
local notation "K" => Y.smallEtaleTopology
local notation "T" => (Scheme.Etale.mk (𝟙 Y))

private theorem additive_vanishing [IsAffine Y] (n : ℕ) (hn : 0 < n) :
    IsZero ((((sheafSections K AddCommGrpCat.{1}).obj (op T)).rightDerived n).obj
      (Stacks.ArtinSchreier.additiveSheaf.{0,1} Y)) := by
  have : IsGrothendieckAbelian.{0} (Sheaf K AddCommGrpCat.{0}) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology Y _
  have : HasExt.{0} (Sheaf K AddCommGrpCat.{0}) := IsGrothendieckAbelian.hasExt _
  have : IsGrothendieckAbelian.{1} (Sheaf K AddCommGrpCat.{1}) :=
    Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse Y
  let G₀ := (sheafSections K AddCommGrpCat.{0}).obj (op T)
  let G := (sheafSections K AddCommGrpCat.{1}).obj (op T)
  let L := uliftSheafFunctor.{1,0} K
  let U := AddCommGrpCat.uliftFunctor.{1,0}
  have hT : IsTerminal (C := Y.Etale) T := by
    let hom (W : Y.Etale) : W ⟶ T := MorphismProperty.Over.homMk W.hom (Category.comp_id _)
    refine IsTerminal.ofUniqueHom hom ?_
    intro W f
    apply (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective
    exact (Category.comp_id f.left).symm.trans f.w
  have h := subsingleton_sheafH_additiveSheafBase_of_isAffine Y n hn
  have hz : IsZero (AddCommGrpCat.of (Sheaf.H.{0,0} (additiveSheafBase Y) n)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr h
  have hz₀ : IsZero ((G₀.rightDerived n).obj (additiveSheafBase Y)) :=
    hz.of_iso ((Stacks.Cohomology.FreeYonedaUnivLE.sheafCohomologyIsoRightDerivedSections K
      (additiveSheafBase Y) n T).symm ≪≫
      Stacks.Cohomology.TerminalCohomology.h'IsoH K (additiveSheafBase Y) n _ hT)
  let e := Functor.rightDerivedIsoOfSquare L G₀ G U (Iso.refl _) n
  exact ((U.map_isZero hz₀).of_iso (e.app (additiveSheafBase Y)).symm).of_iso
    ((G.rightDerived n).mapIso (additiveSheafBaseUliftIso Y).symm)

variable (R : Type 1) [CommRing R]

variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{1} R)]
  [Y.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1})]
  [EnoughInjectives (Sheaf Y.smallEtaleTopology (ModuleCat.{1} R))]
  [((sheafSections Y.smallEtaleTopology (ModuleCat.{1} R)).obj (op (Scheme.Etale.mk (𝟙 Y)))).Additive]

/-- Paper: Complete III.4.2.4.1, p. 322. Over an affine chart, a module sheaf whose
underlying abelian sheaf is the additive structure sheaf has vanishing higher sections
at the identity étale object, with coefficients in universe one. -/
theorem module_vanishing [IsAffine Y] (P : Sheaf K (ModuleCat.{1} R))
    (iso : (sheafCompose K (forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1})).obj P ≅ Stacks.ArtinSchreier.additiveSheaf.{0,1} Y)
    (n : ℕ) (hn : 0 < n) :
    IsZero ((((sheafSections K (ModuleCat.{1} R)).obj (op T)).rightDerived n).obj P) := by
  let F := sheafCompose K (forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1})
  let G := (sheafSections K AddCommGrpCat.{1}).obj (op T)
  let Γ := (sheafSections K (ModuleCat.{1} R)).obj (op T)
  have : IsGrothendieckAbelian.{1} (Sheaf K AddCommGrpCat.{1}) :=
    Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse Y
  have : HasExt.{1} (Sheaf K AddCommGrpCat.{1}) := IsGrothendieckAbelian.hasExt _
  have : F.Additive := ⟨by intros; rfl⟩
  have : PreservesFiniteLimits F :=
    Stacks.Cohomology.ModuleSheaf.preservesFiniteLimits_sheafCompose_forget₂.{0,1} K R
  have : PreservesFiniteColimits F :=
    Stacks.Cohomology.ModuleSheaf.preservesFiniteColimits_sheafCompose_forget₂.{0,1} K R
  have hA (m : ℕ) (hm : 0 < m) : IsZero ((F.rightDerived m).obj P) :=
    F.isZero_rightDerived_of_exact P m hm
  have hGT (I : Sheaf K (ModuleCat.{1} R)) (hI : Injective I) : Stacks.RightDerivedComp.acyclic G (F.obj I) := by
    intro m hm
    have := hI
    exact Stacks.Cohomology.ModuleSheaf.isZero_rightDerived_sheafSections_of_injective.{0,1,0,1}
      R I T m hm
  have h := (additive_vanishing Y n hn).of_iso ((G.rightDerived n).mapIso iso)
  have : PreservesFiniteLimits G := inferInstanceAs (PreservesFiniteLimits
    (sheafToPresheaf K AddCommGrpCat.{1} ⋙ (evaluation _ _).obj (op T)))
  have h₁ := h.of_iso (Stacks.RightDerivedComp.objIsoOfAcyclicImage F G hA hGT n)
  have : (forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1}).PreservesHomology := Functor.preservesHomologyOfExact _
  have h₂ : IsZero ((forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1}).obj ((Γ.rightDerived n).obj P)) :=
    h₁.of_iso ((Γ.rightDerivedCompIso (forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1}) n).symm.app P)
  exact ModuleCat.isZero_iff_subsingleton.mpr ((AddCommGrpCat.isZero_iff_subsingleton).1 h₂)
end

end Masullo.ADIII.DeformationAffineVanishing
