module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSiteClass
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.RestrictionComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.RestrictionLongExactSequence

/-!
# Composition of the normalized restriction
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "C(" s ")" => complexPointSpace s
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal


section
variable {X Y Z : Scheme.{0}} (a : Y ⟶ X) {A B : Ab₁}
local notation "J" => Scheme.smallEtaleTopology X
local notation "K" => Scheme.smallEtaleTopology Y
local notation "H" => Functor.obj (constantSheaf J Ab₁) A

private theorem restrict_map {F G : Sheaf X.smallEtaleTopology Ab₁} (φ : F ⟶ G)
    (x : Sheaf.H.{2} F 1) :
    etaleCohomologyRestrictionMap.{0,0,2} a G 1 (Sheaf.H.map.{2} φ 1 x) =
      Sheaf.H.map.{2} ((etaleAbelianInverseImage.{0,0} a).map φ) 1
        (etaleCohomologyRestrictionMap.{0,0,2} a F 1 x) :=
  etaleCohomologyRestrictionMap_comp_mk₀.{0,0,2} a φ 1 x

/-- Composing restrictions, allowing an arbitrary presentation of the composite. -/
theorem restrict_first_comp (b : Z ⟶ Y) (ba : Z ⟶ X) (e : ba = b ≫ a)
    (x : Sheaf.H.{2} (H) 1) :
    restrict_first b (restrict_first a x) = restrict_first ba x := by
  rw [restrict_first, restrict_first, restrict_first, restrict_map,
    ← Sheaf.H.map_comp_apply, etaleAbelianInverseImageConstantIso_comp a b ba e,
    Sheaf.H.map_comp_apply]
  exact congrArg (Sheaf.H.map.{2} ((etaleAbelianInverseImageConstantIso.{0,0} ba).hom.app A) 1)
    (etaleCohomologyRestrictionMap_comp.{0,0,2} a b ba e (H) 1 x)

/-- Restriction commutes with passage along a coefficient homomorphism. -/
theorem restrict_first_character (χ : A ⟶ B) (x : Sheaf.H.{2} (H) 1) :
    restrict_first a (Sheaf.H.map.{2} ((constantSheaf J Ab₁).map χ) 1 x) =
      Sheaf.H.map.{2} ((constantSheaf K Ab₁).map χ) 1 (restrict_first a x) := by
  rw [restrict_first, restrict_first, restrict_map, ← Sheaf.H.map_comp_apply,
    ← Sheaf.H.map_comp_apply]
  exact congrArg (fun f => Sheaf.H.map.{2} f 1 (etaleCohomologyRestrictionMap.{0,0,2} a (H) 1 x))
    ((etaleAbelianInverseImageConstantIso.{0,0} a).hom.naturality χ)

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
