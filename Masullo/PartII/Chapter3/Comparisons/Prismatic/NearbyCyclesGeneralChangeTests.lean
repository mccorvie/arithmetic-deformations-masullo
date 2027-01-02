module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeCovers

/-!
# Generic fibre of the same affine test over the target
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

variable {X : PadicFormalTarget P} {Y : PadicFormalTarget Q}
    (g : (forgetBase a).obj Y ⟶ X)

variable {A B : CommAlgCat.{u} (Q.obj.carrier ⧸ Q.obj.prism.ideal)}
local notation:max "mP" D:arg => Functor.obj (models P) (op D)
local notation:max "mQ" D:arg => Functor.obj (models Q) (op D)
local notation:max "pMap" f:arg => CategoryTheory.Functor.map (models P) (Quiver.Hom.op f)
local notation:max "qMap" f:arg => CategoryTheory.Functor.map (models Q) (Quiver.Hom.op f)

open AdicConstants

/-- A test over the source gives a test over the target with the same plus ring. -/
@[expose] def testOver (U : AffineTests Y) : AffineTests X :=
  op ((testPoints X).elementsMk (restrictAlg a U.alg)
    ((affineIso a U.alg).inv ≫ (forgetBase a).map U.unop.val ≫ g))

theorem restrict_triangle {U V : AffineTests Y} (f : V ⟶ U) :
    pMap (restrictMap a (AffineTests.mapAlg f)) ≫ (testOver a g U).unop.val =
      (testOver a g V).unop.val := by
  have e : qMap (AffineTests.mapAlg f) ≫ U.unop.val = V.unop.val := f.unop.map_val
  change _ ≫ (affineIso a U.alg).inv ≫ (forgetBase a).map U.unop.val ≫ g =
    (affineIso a V.alg).inv ≫ (forgetBase a).map V.unop.val ≫ g
  apply (cancel_epi (affineIso a V.alg).hom).mp
  rw [← assoc, ← affineIso_natural, assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc, ← assoc]
  erw [← CategoryTheory.Functor.map_comp, e]

/-- On the category of affine tests, postcomposition restricts residue scalars. -/
@[expose] def testFunctor : AffineTests Y ⥤ AffineTests X where
  obj := testOver a g
  map {V U} f := Quiver.Hom.op (show (testOver a g U).unop ⟶ (testOver a g V).unop from
    Functor.Elements.homMk (restrictMap a (AffineTests.mapAlg f)) (restrict_triangle a g f))
  map_id _ := AffineTests.hom_ext (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))
  map_comp _ _ := AffineTests.hom_ext (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))

/-- The restriction commutes with the actual formal affine models. -/
@[expose] def testIso :
    testModel Y ⋙ modelsOver a g ≅ testFunctor a g ⋙ testModel X :=
  NatIso.ofComponents (fun U =>
    { hom := ULift.up (Over.homMk (affineIso a U.alg).hom
        (Iso.hom_inv_id_assoc (affineIso a U.alg) _))
      inv := ULift.up (Over.homMk (affineIso a U.alg).inv rfl)
      hom_inv_id := ULift.ext (Over.OverMorphism.ext (affineIso a U.alg).hom_inv_id)
      inv_hom_id := ULift.ext (Over.OverMorphism.ext (affineIso a U.alg).inv_hom_id) })
    (fun f => ULift.ext (Over.OverMorphism.ext (affineIso_natural a (AffineTests.mapAlg f))))

/-- The underlying rings of all affinoids and the maps between them are unchanged. -/
@[expose] def testRingIso : testFunctor a g ⋙ testRing X ≅ testRing Y :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => (comp_id ((testRing Y).map f)).trans (id_comp _).symm

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
