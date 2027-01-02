module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralResolved
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpSections
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpSheaf
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Locally constant functions and the punctured unit in degree zero
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectChart

open CategoryTheory Category Limits Opposite DerivedCategory
open ArcTopology Masullo.ADIV.Interpolation.NearbyCycles.Descent
open ComplexShape (embeddingUpNat)

attribute [local instance] HasDerivedCategory.standard sheafify_large resolutions_large

universe u

open AlgebraicGeometry

variable (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]

local notation "H" => DerivedCategory.homologyFunctor
attribute [local instance] Big.enough

/-- The locally constant functions with coefficients in ℤ/m on the
spectrum of the punctured completion. -/
@[expose] def functions : CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1} :=
  unopUnop _ ⋙ Big.punctured p ⋙ Sharp.functions (ULift.{u+1} (ZMod m))

/-- The actual comparison in degree zero on the big ring category. -/
def ringZero :
    (H _ 0).obj (puncturedConstant.{u} p m) ≅ functions p m := by
  have : PreservesFiniteLimits (puncturedSections.{u} p) := by
    unfold puncturedSections
    infer_instance
  let G := puncturedSections.{u} p
  let Y := constantCoefficients.{u} m
  let i := @asIso _ _ _ _ _ (derivedUnit_homology G (InjectiveResolution.of Y))
  let L := restrictPresheaf.{u+1} ((Big.punctured.{u} p).op ⋙ Scheme.Spec)
  exact i.symm ≪≫ (singleFunctorCompHomologyFunctorIso _ 0).app (G.obj Y) ≪≫
    L.mapIso (Big.constantIso (ULift.{u+1} (ZMod m)))

/-- The degree zero isomorphism is obtained by the derived unit on
an injective resolution followed by the constant sheaf identification. -/
theorem ringZero_def : ringZero.{u} p m =
    (
      have : PreservesFiniteLimits (puncturedSections.{u} p) := by
        unfold puncturedSections
        infer_instance
      let G := puncturedSections.{u} p
      let Y := constantCoefficients.{u} m
      let i := @asIso _ _ _ _ _ (derivedUnit_homology G (InjectiveResolution.of Y))
      let L := restrictPresheaf.{u+1} ((Big.punctured.{u} p).op ⋙ Scheme.Spec)
      i.symm ≪≫ (singleFunctorCompHomologyFunctorIso _ 0).app (G.obj Y) ≪≫
        L.mapIso (Big.constantIso (ULift.{u+1} (ZMod m)))) := by rfl

/-- Under the comparison, a scalar section is the corresponding constant function. -/
theorem ringZero_unit (R : CommRingCat.{u}) :
    ((H _ 0).map (puncturedUnit p m)).app (op (op R)) ≫
        (ringZero p m).hom.app (op (op R)) =
      ((singleFunctorCompHomologyFunctorIso _ 0).hom.app (ringConstant m)).app (op (op R)) ≫
        AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom
          (X := PrimeSpectrum ((Big.punctured p).obj R))) := by
  let G := puncturedSections.{u} p
  let Y := constantCoefficients.{u} m
  let L := restrictPresheaf.{u+1} ((Big.punctured.{u} p).op ⋙ Scheme.Spec)
  let k := singleFunctorCompHomologyFunctorIso (CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) 0
  let j := L.mapIso (Big.constantIso (ULift.{u+1} (ZMod m)))
  have : PreservesFiniteLimits G := by unfold G puncturedSections; infer_instance
  have hi := derivedUnit_homology G (InjectiveResolution.of Y)
  let i := @asIso _ _ _ _ _ hi
  have h : (H _ 0).map (puncturedUnit p m) ≫ (ringZero p m).hom =
      k.hom.app (ringConstant m) ≫ constantUnit p m ≫ j.hom := by
    change (H _ 0).map ((singleFunctor _ 0).map (constantUnit p m) ≫
      derivedUnit G (InjectiveResolution.of Y)) ≫ i.inv ≫ k.hom.app (G.obj Y) ≫ j.hom = _
    rw [Functor.map_comp, assoc]
    change _ ≫ i.hom ≫ i.inv ≫ _ = _
    rw [i.hom_inv_id_assoc]
    exact (reassoc_of% (k.hom.naturality (constantUnit p m))) j.hom
  erw [← NatTrans.comp_app, h, NatTrans.comp_app, NatTrans.comp_app]
  exact congrArg (_ ≫ ·) (Big.constantIso_unit (ULift.{u+1} (ZMod m))
    (op (Spec ((Big.punctured p).obj R))))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectChart
