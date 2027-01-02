module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Unit
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Sections

/-!
# Punctured arc sections of finite constants

Complete Theorem II.3.8.4.1, pp. 210–211; BS, arXiv:1905.08229v4, Theorem 9.1 and its proof,
pp. 71–73.

The topology `nearbyArc X` on formal models over `X` is tested on rank-one valuation rings in which
`p` is not zero. On affine formal models we compare its derived sections, with coefficients `ℤ/m`
for `m ≠ 0`, with étale cochains of `Spec (R^[1/p])`, where `R^` is the `p`-adic completion.

* `existsUnique_arcSections`: there is exactly one isomorphism compatible with the units. It is an
  isomorphism of complexes of presheaves on affine tests, so it is natural for restriction.
* `arcSectionsValue`: the resulting value on each affine test.
* `arcSectionsIso_coefficients`: the comparison is natural in the coefficient group.

The topology `JAdic`, whose tests are separated valuation rings of arbitrary rank, is a different
topology. It is not used here, and nothing here compares it with `nearbyArc X` or `familyTopology p`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ArcTopology

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory AlgebraicGeometry
open Masullo.Foundations.PrismaticSite
open Masullo.ADIV.PrimeComparison.EtaleCoefficients
open Masullo.ADIV.Interpolation.NearbyCycles.Descent

attribute [local instance] HasDerivedCategory.standard sheafify_large resolutions_large Big.enough

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P) (m : ℕ)

/-- The constant presheaf `ℤ/m` on formal models over `X`, in degree zero. -/
@[expose] def modelCoefficients :
    DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1}) :=
  (singleFunctor _ 0).obj ((modelConstant P X).obj (AddCommGrpCat.of (ZMod m)))

/-- On affine tests, constants on formal models and constants on rings are the same presheaf. -/
@[expose] def constantsIso :
    (restrictPresheaf (testModel X)).mapDerivedCategory.obj (modelCoefficients X m) ≅
      (restrictPresheaf (testRing X)).mapDerivedCategory.obj
        ((singleFunctor _ 0).obj (ringConstant.{u} m)) :=
  ((restrictPresheaf (testModel X)).mapDerivedCategorySingleFunctor 0).app
      ((modelConstant P X).obj (AddCommGrpCat.of (ZMod m))) ≪≫
    (((restrictPresheaf (testRing X)).mapDerivedCategorySingleFunctor 0).app
      (ringConstant.{u} m)).symm

variable [NeZero m]

/-- Paper: Complete Theorem II.3.8.4.1, p. 211; BS, proof of Theorem 9.1, pp. 71–73. There is
exactly one isomorphism, natural in the affine test, between punctured arc sections of `ℤ/m` and
étale cochains of the punctured completion which is compatible with the units. -/
theorem existsUnique_arcSections :
    ∃! e : (affineSections X).obj (modelCoefficients X m) ≅
        (restrictPresheaf (testRing X)).mapDerivedCategory.obj (puncturedConstant.{u} p m),
      (affineUnit X).app (modelCoefficients X m) ≫ e.hom = (constantsIso X m).hom ≫
        (restrictPresheaf (testRing X)).mapDerivedCategory.map (puncturedUnit.{u} p m) :=
  affineSections_existsUnique X _ _ (puncturedConstant_local p m) (puncturedUnit_isIso p m) _

/-- Punctured arc sections of `ℤ/m` are étale cochains of the punctured completion. -/
def arcSectionsIso : (affineSections X).obj (modelCoefficients X m) ≅
    (restrictPresheaf (testRing X)).mapDerivedCategory.obj (puncturedConstant.{u} p m) :=
  (existsUnique_arcSections X m).exists.choose

/-- The comparison takes the unit of arc sections to the unit of étale cochains. -/
theorem arcSectionsIso_unit :
    (affineUnit X).app (modelCoefficients X m) ≫ (arcSectionsIso X m).hom =
      (constantsIso X m).hom ≫
        (restrictPresheaf (testRing X)).mapDerivedCategory.map (puncturedUnit.{u} p m) :=
  (existsUnique_arcSections X m).exists.choose_spec

/-- Compatibility with the units determines the comparison. -/
theorem arcSectionsIso_unique (e : (affineSections X).obj (modelCoefficients X m) ⟶
      (restrictPresheaf (testRing X)).mapDerivedCategory.obj (puncturedConstant.{u} p m))
    (he : (affineUnit X).app (modelCoefficients X m) ≫ e = (constantsIso X m).hom ≫
      (restrictPresheaf (testRing X)).mapDerivedCategory.map (puncturedUnit.{u} p m)) :
    e = (arcSectionsIso X m).hom :=
  (local_bijective (sheafificationAdjunction (testTopology X) AddCommGrpCat.{u+1}) _
    (affineUnit_isIso X _) (testRing_local X (puncturedConstant_local p m))).1
      (he.trans (arcSectionsIso_unit X m).symm)

/-- The value of the comparison on an affine test with ring `R`: derived punctured arc sections of
`ℤ/m` on its formal model are étale cochains of `Spec (R^[1/p])`. -/
def arcSectionsValue (U : AffineTests X) :
    let R := ((testRing X).obj U).unop
    let W := AdicCompletion (Ideal.span {(p : R)}) R
    ((evaluation _ AddCommGrpCat.{u+1}).obj (op ((testModel X).obj U))).mapDerivedCategory.obj
      ((arcSections X).obj (modelCoefficients X m)) ≅
        value (Spec (CommRingCat.of (Localization.Away (p : W)))) m :=
  let E := (evaluation (AffineTests X)ᵒᵖ AddCommGrpCat.{u+1}).obj (op U)
  ((Functor.mapDerivedCategoryCompIso (restrictPresheaf (testModel X)) E).app
      ((arcSections X).obj (modelCoefficients X m))).symm ≪≫
    E.mapDerivedCategory.mapIso (arcSectionsIso X m) ≪≫
      (Functor.mapDerivedCategoryCompIso (restrictPresheaf (testRing X)) E).app
        (puncturedConstant.{u} p m) ≪≫ puncturedValue p m _

section Coefficients

variable {m} {n : ℕ} [NeZero n] (φ : ZMod m →+ ZMod n)

/-- The map of constant presheaves on formal models given by a map of coefficients. -/
@[expose] def modelCoefficientsMap : modelCoefficients X m ⟶ modelCoefficients X n :=
  (singleFunctor _ 0).map ((modelConstant P X).map (AddCommGrpCat.ofHom φ))

/-- The map of constant presheaves on rings given by a map of coefficients. -/
@[expose] def ringConstantMap : ringConstant.{u} m ⟶ ringConstant.{u} n :=
  (Functor.const _).map (AddCommGrpCat.uliftFunctor.{u+1, 0}.map (AddCommGrpCat.ofHom φ))

/-- The map of étale cochains of the punctured completion given by a map of coefficients. -/
@[expose] def puncturedConstantMap (p : ℕ) :
    puncturedConstant.{u} p m ⟶ puncturedConstant.{u} p n :=
  (derivedValue (puncturedSections.{u} p)).map
    ((constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).map
      (AddCommGrpCat.uliftFunctor.{u+1, 0}.map (AddCommGrpCat.ofHom φ)))

omit [NeZero m] [NeZero n] in
/-- The unit from constants to punctured étale cochains is natural in the coefficients. -/
theorem puncturedUnit_coefficients (p : ℕ) :
    puncturedUnit.{u} p m ≫ puncturedConstantMap φ p =
      (singleFunctor _ 0).map (ringConstantMap φ) ≫ puncturedUnit.{u} p n := by
  let k := AddCommGrpCat.uliftFunctor.{u+1, 0}.map (AddCommGrpCat.ofHom φ)
  let c := (constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).map k
  have h₁ : constantUnit.{u} p m ≫ (puncturedSections p).map c =
      ringConstantMap φ ≫ constantUnit.{u} p n :=
    congrArg (restrictPresheaf ((Big.punctured.{u} p).op ⋙ Scheme.Spec)).map
      ((sheafificationAdjunction Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).unit.naturality
        ((Functor.const _).map k)).symm
  have h₂ := derivedUnit_naturality (puncturedSections.{u} p)
    (InjectiveResolution.of (constantCoefficients.{u} m))
    (InjectiveResolution.of (constantCoefficients.{u} n)) c
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) ?_
  exact (Functor.map_comp _ _ _).symm.trans
    ((congrArg (singleFunctor _ 0).map h₁).trans (Functor.map_comp _ _ _))

omit [NeZero m] [NeZero n] in
/-- The identification of constants on affine tests is natural in the coefficients. -/
theorem constantsIso_coefficients :
    (restrictPresheaf (testModel X)).mapDerivedCategory.map (modelCoefficientsMap X φ) ≫
        (constantsIso X n).hom =
      (constantsIso X m).hom ≫ (restrictPresheaf (testRing X)).mapDerivedCategory.map
        ((singleFunctor _ 0).map (ringConstantMap φ)) := by
  have h₁ := ((restrictPresheaf (testModel X)).mapDerivedCategorySingleFunctor 0).hom.naturality
    ((modelConstant P X).map (AddCommGrpCat.ofHom φ))
  have h₂ := ((restrictPresheaf (testRing X)).mapDerivedCategorySingleFunctor 0).inv.naturality
    (ringConstantMap.{u} φ)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

/-- The comparison of arc sections with étale cochains is natural in the coefficients. In
particular it is compatible with reduction from `ℤ/p^(r+1)` to `ℤ/p^r`. -/
theorem arcSectionsIso_coefficients :
    (affineSections X).map (modelCoefficientsMap X φ) ≫ (arcSectionsIso X n).hom =
      (arcSectionsIso X m).hom ≫
        (restrictPresheaf (testRing X)).mapDerivedCategory.map (puncturedConstantMap φ p) := by
  refine (local_bijective (sheafificationAdjunction (testTopology X) AddCommGrpCat.{u+1}) _
    (affineUnit_isIso X _) (testRing_local X (puncturedConstant_local p n))).1 ?_
  change (affineUnit X).app _ ≫ _ ≫ _ = (affineUnit X).app _ ≫ _ ≫ _
  have h := (affineUnit X).naturality (modelCoefficientsMap X φ)
  rw [← Category.assoc, ← h, Category.assoc, arcSectionsIso_unit, ← Category.assoc,
    constantsIso_coefficients, Category.assoc, ← Functor.map_comp, ← puncturedUnit_coefficients,
    Functor.map_comp, ← Category.assoc, ← Category.assoc, arcSectionsIso_unit]

end Coefficients

end Masullo.Foundations.PrismaticSite.ArcTopology
