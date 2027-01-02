module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Compatibility
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Unit

/-!
# Reduction of the constant coefficients in the nearby cycles comparison

Complete, Theorem II.3.8.4.1, p. 211. The cone transition induces the ordinary
quotient map on the constant presheaves. We transport it through the comparison
of arc sections with punctured étale cochains.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory CategoryTheory.Limits ArcTopology NearbyRoof CochainComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
attribute [local instance] HasDerivedCategory.standard sheafify_large resolutions_large Big.enough

universe u

section Cone

variable {C : Type*} [Category* C] [Abelian C]
  (L : AddCommGrpCat.{0} ⥤ C) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

private theorem cone_square (p m : ℕ) (φ : ZMod (m * p) →+* ZMod m) :
    coeffStep p m _ ≫ constantCone L m = constantCone L (m * p) ≫
      (singleFunctor C 0).map (L.map (AddCommGrpCat.ofHom φ.toAddMonoidHom)) := by
  have h : AddCommGrpCat.ofHom (Int.castAddHom (ZMod (m * p))) ≫
      AddCommGrpCat.ofHom φ.toAddMonoidHom = AddCommGrpCat.ofHom (Int.castAddHom (ZMod m)) := by
    apply AddCommGrpCat.ext
    exact fun a ↦ map_intCast φ a
  have e := congrArg (L ⋙ singleFunctor C 0).map h
  rw [Functor.map_comp] at e
  apply HomologicalComplex.to_single_hom_ext
  have he := HomologicalComplex.congr_hom e 0
  simp only [Functor.comp_map, HomologicalComplex.comp_f] at he
  simp [mappingCone.ext_from_iff _ 1 0 rfl, coeffStep, mappingCone.map,
    constantCone, he]

private theorem step_eq (p M m : ℕ) [NeZero M] [NeZero m] (h : M = m * p)
    (φ : ZMod M →+* ZMod m) :
    constantStep L p M m h =
      (DerivedCategory.singleFunctor C 0).map (L.map (AddCommGrpCat.ofHom φ.toAddMonoidHom)) := by
  subst M
  rw [constantStep, Iso.inv_comp_eq, constantConeIso_hom, constantConeIso_hom]
  exact (DerivedCategory.Q.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Q.map (cone_square L p m φ)).trans (DerivedCategory.Q.map_comp _ _))

end Cone

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P)

/-- The usual reduction on residues from exponent r+1 to r. -/
@[expose] def reduction (p : ℕ) (r : ℕ+) : ZMod (p ^ (r + 1).val) →+ ZMod (p ^ r.val) :=
  (ZMod.castHom (pow_dvd_pow p (Nat.le_succ r.val)) (ZMod (p ^ r.val))).toAddMonoidHom

/-- The transition defined on two-term integral resolutions agrees with reduction. -/
theorem modelConstantStep_eq (r : ℕ+) :
    modelConstantStep P X r = modelCoefficientsMap X (reduction p r) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact step_eq (modelConstant P X) p _ _ (pow_succ p r.val)
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ r.val)) (ZMod (p ^ r.val)))

/-- The actual transition of arc sections corresponds to reduction on étale cochains. -/
theorem arcSectionsIso_step (r : ℕ+) :
    (affineSections X).map (modelConstantStep P X r) ≫ (arcSectionsIso X (p ^ r.val)).hom =
      (arcSectionsIso X (p ^ (r + 1).val)).hom ≫
        (restrictPresheaf (testRing X)).mapDerivedCategory.map
          (puncturedConstantMap (reduction p r) p) := by
  rw [modelConstantStep_eq]
  exact arcSectionsIso_coefficients X (reduction p r)

end Masullo.Foundations.PrismaticSite.AdicConstants
