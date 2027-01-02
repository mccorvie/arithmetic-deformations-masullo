module

public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.FrobeniusDerivedGlobalSections
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.FinalCoverDerivedSquare
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Derived
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.DerivedChangeBaseResolution

/-!
# Geometric Frobenius on crystalline sections

For Complete II.3.8.2.1, the action on the crystalline term comes from the
Frobenius change of base on big thickenings. The restriction isomorphism
identifies its source and target with small-site cohomology. On injective
resolutions, `bigMap_eq_of_comparison` identifies the big arrow with the
class of `cochainMap`, whose value at a thickening is given by `cochainMap_apply`.
Finally `crystallineAction` restricts scalars to the affine PD base ring.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

open CategoryTheory AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Stacks.SheafOfModules (uliftUnit)
open DerivedCategory

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat instHasSheafifyBigAddCommGrpCat

section Frobenius

variable (T : FCrystalSituation.{u})

local notation "N" => SheafOfModules.unit (crystallineStructureSheaf T.global)
local notation "L" => Functor.obj (bigModuleULift T.global) N
local notation "P" => changeBaseBigModulePullback T.global T.global T.specSigma T.frobenius
  T.toClosedFiber_comp_closedFiberMap_specSigma

/-- Changing the two structure maps of a big thickening preserves its ambient ring. -/
theorem pullback_unit : T.frobeniusModulePullback.obj N = N := rfl

/-- The lifted pullback is the lifted structure module on the big site. -/
theorem pullback_liftedUnit : (P).obj L = uliftUnit.{u+1} (crystallineStructureSheaf T.global) :=
  rfl

/-- The small restriction of the structure crystal is the small structure module. -/
theorem restrict_unit : restrictSheafOfModules N = SheafOfModules.unit (structureSheaf T.global) :=
  rfl

/-- Restriction followed by the universe lift gives the coefficient of crystalline sections. -/
theorem restrict_pullback_liftedUnit :
    (moduleULift T.global).obj (restrictSheafOfModules (T.frobeniusModulePullback.obj N)) =
      uliftUnit.{u+1} (structureSheaf T.global) :=
  rfl

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The crystalline Frobenius on the
lifted unit, semilinear over the Frobenius lift on the PD base. -/
@[expose] def action :
    (derivedModuleGlobalSections T.global).obj (uliftUnit.{u+1} (structureSheaf T.global)) ⟶
      (frobeniusSigmaRestrictScalarsPlus T).obj
        ((derivedModuleGlobalSections T.global).obj (uliftUnit.{u+1} (structureSheaf T.global))) :=
  derivedFrobeniusRestrictGlobalSectionsMap T N

/-- The action is the big Frobenius map between the two restriction comparisons.
The coefficients on both sides are definitionally the same unit. -/
theorem action_factorization :
    action T = (derivedRestrictModuleGlobalSectionsULiftIso T.global N).inv ≫
      derivedFrobeniusBigGlobalSectionsMap T N ≫
      (frobeniusSigmaRestrictScalarsPlus T).map
        (derivedRestrictModuleGlobalSectionsULiftIso T.global N).hom := rfl

open Stacks.CechSite.FinalCover

local notation "G" => bigBaseModuleGlobalSections T.global
local notation "σΓ" => baseChangeRingHom (S := T.global) (S' := T.global) T.specSigma
local notation "α" => changeBaseBigBaseGlobalSectionsTrans (S := T.global) (S' := T.global)
  T.specSigma T.frobenius T.toClosedFiber_comp_closedFiberMap_specSigma
local notation "q" => HomotopyCategory.Plus.quotient (BigModuleSheaf T.global)

/-- The pullback of a big injective resolution admits a comparison to any injective
resolution of the twisted coefficients. It commutes with the augmentations in the
homotopy category and with the degree zero inclusions before localization. -/
theorem exists_comparison (I : InjectiveResolution L) (J : InjectiveResolution ((P).obj L)) :
    ∃ τ : ((P).mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex,
      (P).mapHomotopyCategoryPlus.map (resolutionHom I) ≫
        (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map τ) :
          (P).mapHomotopyCategoryPlus.obj ((q).obj I.plusObj) ⟶ (q).obj J.plusObj) =
        ((P).mapHomotopyCategoryPlusObjSingleIso 0 L).hom ≫ resolutionHom J ∧
      (P).map I.inclusionZero ≫ τ.f 0 = J.inclusionZero :=
  exists_lift_resolution P I J

/-- The cochain map first reads sections over the Frobenius images of thickenings,
then applies the comparison to the twisted resolution. -/
@[expose] def cochainMap (I : InjectiveResolution L) (J : InjectiveResolution ((P).obj L))
    (τ : ((P).mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex) :
    ((G).mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶
      ((ModuleCat.restrictScalars.{u+1} σΓ).mapHomologicalComplex (.up ℤ)).obj
        (((G).mapHomologicalComplex (.up ℤ)).obj J.cochainComplex) :=
  ((α).mapHomologicalComplex (.up ℤ)).app I.cochainComplex ≫
    ((ModuleCat.restrictScalars.{u+1} σΓ).mapHomologicalComplex (.up ℤ)).map
      (((G).mapHomologicalComplex (.up ℤ)).map τ)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Evaluation of the geometric
Frobenius on a section in any degree at any big crystalline thickening. -/
theorem cochainMap_apply (I : InjectiveResolution L) (J : InjectiveResolution ((P).obj L))
    (τ : ((P).mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (n : ℤ) (x : (I.cochainComplex.X n).sections)
    (A : (Thickening T.global)ᵒᵖ) :
    (show (J.cochainComplex.X n).sections from (cochainMap T I J τ).f n x).val A =
      (τ.f n).val.app A (x.val (op (T.frobeniusChangeBase.obj A.unop))) := by
  rfl

/-- The big derived sections of a coefficient module computed using an injective resolution. -/
@[expose] def resolutionIso {M : BigModuleSheaf T.global} (B : InjectiveResolution M) :
    (derivedBigModuleGlobalSections T.global).obj M ≅
      Plus.Qh.obj ((G).mapHomotopyCategoryPlus.obj ((q).obj B.plusObj)) :=
  Functor.rightDerivedFunctorPlusObjSingleIsoOfResolution G (resolutionHom B)
    (isIso_Qh_map_resolutionHom B)
    (fun n => Functor.rightAcyclic_of_injective _ (B.cochainComplex.X n))

/-- The big Frobenius arrow is the class of the sectionwise map above, for every
comparison compatible with the augmentations. No acyclicity of the pulled-back
resolution is required. -/
theorem bigMap_eq_of_comparison
    (I : InjectiveResolution L) (J : InjectiveResolution ((P).obj L))
    (τ : ((P).mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (hτ : (P).mapHomotopyCategoryPlus.map (resolutionHom I) ≫
        (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map τ) :
          (P).mapHomotopyCategoryPlus.obj ((q).obj I.plusObj) ⟶ (q).obj J.plusObj) =
      ((P).mapHomotopyCategoryPlusObjSingleIso 0 L).hom ≫ resolutionHom J) :
    derivedFrobeniusBigGlobalSectionsMap T N =
      (resolutionIso T I).hom ≫
        Plus.Qh.map (ObjectProperty.homMk
          ((HomotopyCategory.quotient _ _).map (cochainMap T I J τ)) :
            (G).mapHomotopyCategoryPlus.obj ((q).obj I.plusObj) ⟶
              (ModuleCat.restrictScalars.{u+1} σΓ).mapHomotopyCategoryPlus.obj
                ((G).mapHomotopyCategoryPlus.obj ((q).obj J.plusObj))) ≫
        (ModuleCat.restrictScalars.{u+1} σΓ).mapDerivedCategoryPlusFactorsh.inv.app
          ((G).mapHomotopyCategoryPlus.obj ((q).obj J.plusObj)) ≫
        (frobeniusSigmaRestrictScalarsPlus T).map (resolutionIso T J).inv := by
  have h := derivedChangeBaseBigGlobalSectionsMap_eq_of_resolutions
    (S := T.global) (S' := T.global) T.specSigma T.frobenius
    T.toClosedFiber_comp_closedFiberMap_specSigma (resolutionHom I)
    (isIso_Qh_map_resolutionHom I)
    (fun n => Functor.rightAcyclic_of_injective G (I.cochainComplex.X n))
    (resolutionHom J) (isIso_Qh_map_resolutionHom J)
    (fun n => Functor.rightAcyclic_of_injective G (J.cochainComplex.X n)) _ hτ
  -- Passing to the homotopy category splits the composite of the two cochain maps.
  unfold cochainMap
  rw [Functor.map_comp (HomotopyCategory.quotient _ _)]
  exact h

end Frobenius

section Transport

variable (T : FCrystalSituation.{u}) {S : GlobalCrystallineSituation.{u}}
  {D : Type u} [CommRing D]

/-- The base endomorphism on the given site, via the identification with the
underlying site of the Frobenius crystal situation. -/
@[expose] def sigmaOn (h : T.global = S) : Γ(S.S.scheme, ⊤) →+* Γ(S.S.scheme, ⊤) :=
  h ▸ T.sigma.toRingHom

/-- Restrict a semilinear arrow around a commuting square of ring homomorphisms. -/
@[expose] def restrictAction {A : Type u} [CommRing A] (ρ : D →+* A)
    (σ : A →+* A) (φ : D →+* D) (h : σ.comp ρ = ρ.comp φ)
    {X : DerivedCategory (ModuleCat.{u+1} A)}
    (f : X ⟶ (ModuleCat.restrictScalars σ).mapDerivedCategory.obj X) :
    (ModuleCat.restrictScalars ρ).mapDerivedCategory.obj X ⟶
      (ModuleCat.restrictScalars φ).mapDerivedCategory.obj
        ((ModuleCat.restrictScalars ρ).mapDerivedCategory.obj X) :=
  (ModuleCat.restrictScalars ρ).mapDerivedCategory.map f ≫
    (scalarRestrictionIso ρ σ (σ.comp ρ) rfl).inv.app X ≫
    (scalarRestrictionIso φ ρ (σ.comp ρ) h).hom.app X

/-- Forget the boundedness and restrict the geometric action to the given base ring. -/
@[expose] def actionOver (h : T.global = S) (ρ : D →+* Γ(S.S.scheme, ⊤)) (φ : D →+* D)
    (hφ : (sigmaOn T h).comp ρ = ρ.comp φ) :
    let X := Plus.ι.obj ((derivedModuleGlobalSections S).obj (uliftUnit.{u+1} (structureSheaf S)))
    (ModuleCat.restrictScalars ρ).mapDerivedCategory.obj X ⟶
      (ModuleCat.restrictScalars φ).mapDerivedCategory.obj
        ((ModuleCat.restrictScalars ρ).mapDerivedCategory.obj X) := by
  subst S
  exact restrictAction ρ (baseChangeRingHom (S := T.global) (S' := T.global) T.specSigma)
    φ ((congrArg (fun σ => RingHom.comp σ ρ) (baseChangeRingHom_specSigma T)).trans hφ)
    (Plus.ι.map (action T))

variable (p : Nat.Primes)
local instance geometricFactPrime : Fact p.val.Prime := ⟨p.property⟩
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))

local notation "ρ" => scalars p γ g
local notation "O" => crystallineSections p γ g (Ideal.mem_span_singleton_self _)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The geometric semilinear Frobenius
on the crystalline term over the original ring, for a lift inducing the specified
endomorphism through the canonical scalars of the affine PD base. -/
@[expose] def crystallineAction (h : T.global = site p γ g) (φ : D →+* D)
    (hφ : (sigmaOn T h).comp ρ = (ρ).comp φ) :
    O ⟶ (ModuleCat.restrictScalars φ).mapDerivedCategory.obj O :=
  actionOver T h ρ φ hφ

end Transport

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
