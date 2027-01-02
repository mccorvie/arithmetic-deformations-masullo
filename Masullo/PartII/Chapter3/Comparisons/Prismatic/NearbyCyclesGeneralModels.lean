module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralArrows
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Formal
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Models

/-!
# The augmented diagram of the residue models of perfect tests
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal


namespace Marked

open Simplicial AlgebraicTopology HomologicalComplex CochainComplex
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.Interpolation.NearbyCycles Descent Generic
open NearbyLaurent NearbyCech NearbyRoof

attribute [local instance] HasDerivedCategory.standard

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)
variable (x : target P R ⟶ X) {U Y : (Reflection.tests p R).FullSubcategory} (f : U ⟶ Y)


theorem residue_mark :
    ∀ r : R, (perfectResidue p R).map f (U.obj.point.mark r) = Y.obj.point.mark r := by
  intro r
  exact (congrArg (fun k => CommRingCat.Hom.hom k r) ((perfectMarking p R).naturality f)).symm

/-- The residue map of a perfect refinement as a base algebra map. -/
@[expose] def residueArrow : residueAlg U ⟶ residueAlg Y :=
  @CommAlgCat.ofHom (A ⧸ J) _ (residueAlg U) (residueAlg Y) _ _ _ _
    ({ ((perfectResidue p R).map f).hom with
       commutes' := fun z => residue_mark f (algebraMap (A ⧸ J) R z) } :
        residueAlg U →ₐ[A ⧸ J] residueAlg Y)

/-- The residue algebras with their prescribed markings. -/
@[expose] def residues : 𝒫 ⥤ CommAlgCat.{u} (A ⧸ J) where
  obj := residueAlg
  map := residueArrow
  map_id U := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun z => ?_)
    exact congrArg (fun k => CommRingCat.Hom.hom k z) ((perfectResidue p R).map_id U)
  map_comp f g := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun z => ?_)
    exact congrArg (fun k => CommRingCat.Hom.hom k z) ((perfectResidue p R).map_comp f g)

theorem marking_comp : marking U ≫ residueArrow f = marking Y :=
  CommAlgCat.hom_ext (AlgHom.ext (residue_mark f))

theorem pull_comp : (models P).map (residueArrow f).op ≫ pull x U = pull x Y := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) ?_)
  exact ((models P).map_comp (residueArrow f).op (marking U).op).symm.trans
    (congrArg (fun t : R ⟶ residueAlg Y => (models P).map t.op) (marking_comp f))

/-- Morphism of formal models over the fixed target attached to a refinement. -/
@[expose] def modelRefinement : affineModel (pull x Y) ⟶ affineModel (pull x U) :=
  ULift.up (Over.homMk ((models P).map (residueArrow f).op) (pull_comp x f))

/-- Residue formal models, in the variance of presheaf evaluation. -/
@[expose] def residueModels : 𝒫 ⥤ (AsSmall.{u+1} (Over X))ᵒᵖ where
  obj Y := op (affineModel (pull x Y))
  map f := (modelRefinement x f).op
  map_id U := by
    apply Quiver.Hom.unop_inj
    refine ULift.ext (Over.OverMorphism.ext ?_)
    change (models P).map ((residues (R := R)).map (𝟙 U)).op = 𝟙 _
    rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    refine ULift.ext (Over.OverMorphism.ext ?_)
    change (models P).map ((residues (R := R)).map (f ≫ g)).op =
      (models P).map (residueArrow g).op ≫ (models P).map (residueArrow f).op
    rw [CategoryTheory.Functor.map_comp, op_comp, CategoryTheory.Functor.map_comp]
    rfl

/-- Augment the entire diagram by the original affine. -/
@[expose] def residueAugmentation : (Functor.const 𝒫).obj (op (affineModel x)) ⟶ residueModels x where
  app Y := (arrow x Y).op
  naturality U Y f := by
    refine (id_comp _).trans ?_
    apply Quiver.Hom.unop_inj
    refine ULift.ext (Over.OverMorphism.ext ?_)
    change (models P).map (marking Y).op =
      (models P).map (residueArrow f).op ≫ (models P).map (marking U).op
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, marking_comp]

end Marked

end Masullo.Foundations.PrismaticSite.NearbyAssembly
