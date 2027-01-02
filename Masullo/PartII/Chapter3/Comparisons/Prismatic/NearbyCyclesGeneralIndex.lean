module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralDescent
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralStar
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryRow
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedSlice

/-!
# The marked affine and its perfect residue models in a single diagram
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


namespace PerfectChart

open Simplicial AlgebraicTopology HomologicalComplex CochainComplex
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles Descent
open NearbyLaurent NearbyCech NearbyRoof

attribute [local instance] HasDerivedCategory.standard

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (x : target P R ⟶ X) (o : P.obj.prism.Orientation) (D : RelativeCech p R)

local notation "V" => affineModel x
local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)
local notation "S" => Coherent.chart D ⋙ Reflection.reflect (p := p) R o.ideal_eq

open ArcTopology WithInitial
local notation "𝒲" => WithInitial (𝒫)ᵒᵖᵒᵖ
local notation "T" => FixedRecovery.simplices o.ideal_eq D

variable (p R) in
/-- The residue ring functor, extended by the ring of the original affine. -/
@[expose] def rings : 𝒲 ⥤ CommRingCat.{u}ᵒᵖᵒᵖ :=
  WithInitial.lift ((MarkedCover.forget p R).op ⋙ (Over.forget (op (CommRingCat.of R))).op)
    (Z := op (op (CommRingCat.of R)))
    (fun Y => ((MarkedCover.forget p R).obj Y.unop).hom.op) fun _ _ f =>
      congrArg Quiver.Hom.op (Over.w ((MarkedCover.forget p R).map f.unop))

/-- Actual affine test for the original marking. -/
@[expose] def baseTest : AffineTests X :=
  op ((testPoints X).elementsMk R x)

/-- Affine tests associated with the perfect residue markings. -/
@[expose] def affineTests : (𝒫)ᵒᵖᵒᵖ ⥤ (AffineTests X)ᵒᵖ where
  obj Y := op ((baseTest x).restrict (Marked.marking Y.unop.unop))
  map f := Quiver.Hom.op (Quiver.Hom.op (Functor.Elements.homMk _
    (Marked.pull_comp x f.unop.unop)))
  map_id Y := Quiver.Hom.unop_inj (AffineTests.hom_ext ((Marked.residues (R := R)).map_id Y.unop.unop))
  map_comp f g := Quiver.Hom.unop_inj
    (AffineTests.hom_ext ((Marked.residues (R := R)).map_comp f.unop.unop g.unop.unop))

/-- The full augmented diagram in the affine subsite over X. -/
@[expose] def augmentedTests : 𝒲 ⥤ (AffineTests X)ᵒᵖ :=
  WithInitial.lift (affineTests x) (Z := op (baseTest x))
    (fun Y => ((baseTest x).arrow (Marked.marking Y.unop.unop)).op)
    (fun _ _ f => Quiver.Hom.unop_inj (AffineTests.hom_ext (Marked.marking_comp f.unop.unop)))

theorem tests_rings : augmentedTests x ⋙ (testRing X).op = rings p R := by
  have rule {a b : CommRingCat.{u}ᵒᵖᵒᵖ} (v : a ⟶ b) : v = 𝟙 _ ≫ v ≫ 𝟙 _ :=
    (comp_id v).symm.trans (id_comp _).symm
  refine CategoryTheory.Functor.ext (fun Z => ?_) ?_
  · cases Z <;> rfl
  · rintro (Y | _) (Z | _) f
    · exact rule ((rings p R).map f)
    · exact (f : PEmpty).elim
    · exact rule ((rings p R).map f)
    · exact rule ((rings p R).map f)

/-- The composite diagram on the actual formal models. -/
@[expose] def augmentedModels : 𝒲 ⥤ (AsSmall.{u+1} (Over X))ᵒᵖ :=
  augmentedTests x ⋙ (testModel X).op

theorem on_models :
    WithInitial.incl ⋙ augmentedModels x = (opOpEquivalence (𝒫)).functor ⋙ Marked.residueModels x := by
  rfl


theorem source_recovers [Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) R]
    (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+) :
    Total.recovers (Star.augment (T)) ((((Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj
      (augmentedModels x)).mapHomologicalComplex (.up ℤ)).obj (fixedPresheaf P X r)) :=
  Star.restrict (T) (augmentedModels x) (Marked.augment x (S)) (fun _ => rfl)
    (fixedPresheaf P X r) (fixed_recovers x o D hp r)

end PerfectChart


end Masullo.Foundations.PrismaticSite.NearbyAssembly
