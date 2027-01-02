module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Composition
public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Sections
import StacksFrontier.CategoryTheory.Sites.Modules.GrothendieckAbelianSmall

/-! # The cup product on the small crystalline site

Complete, Theorem II.2.3.2.1, pp. 166–167. Let `Y` be a scheme over `Spec B`. The cup product on
`RΓ((Y/B)_cris, 𝒪_cris)` over `(B, 0)` is the composition product on
`Ext_𝒪(𝒪, 𝒪) = H((Y/B)_cris, 𝒪)`, `𝒪 = 𝒪_cris`, computed by an injective resolution of `𝒪` in the
category of sheaves of `𝒪`-modules. It does not depend on the resolution. The cochains with values
in `𝒪` on the chains of objects of the site, with the Alexander–Whitney product, compute crystalline
cohomology together with this product.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex
open GlobalCris FactorialNerve

universe u

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfShape
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts enoughInjectives_diagrams
attribute [local instance] GlobalCris.hasSheafify hasSheafify_crystallineModules
  enoughInjectives_crystallineModules modulesDown_additive scalarsDown_additive

variable {B : Type u} [CommRing B] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B))

/-- Sheaves of modules over the structure sheaf have enough injectives. -/
theorem enoughInjectives_modules :
    EnoughInjectives (SheafOfModules.{u + 1} (structureRings g)) := by
  have : IsGrothendieckAbelian.{u + 1} (SheafOfModules.{u + 1} (structureRings g)) :=
    inferInstance
  infer_instance

attribute [local instance] enoughInjectives_modules

section Resolutions

variable {g} (J : InjectiveResolution (structureModule g))

/-- An injective resolution by sheaves of modules as a resolution by presheaves of modules. -/
@[expose] def moduleResolution : ModuleResolution (siteFunctions g) where
  complex := ((SheafOfModules.forget (structureRings g)).mapHomologicalComplex (.up ℕ)).obj
    J.cocomplex
  unit := (moduleAugmentation J).val
  injective n := injective_val g _ (J.injective n)
  unit_d := congrArg (fun t => t.val) (moduleAugmentation_d J)
  resolves := resolves_of_exact _ _ (mono_of_sections _ (moduleAugmentation_injective J))
    (congrArg (fun t => t.val) (moduleAugmentation_d J))
    (exact_of_sections _ (module_exact_zero J))
    (fun n => congrArg (fun t => t.val) (J.cocomplex.d_comp_d n (n + 1) (n + 2)))
    (fun n => exact_of_sections _ (module_exact_succ J n))

theorem moduleResolution_sections : (moduleResolution J).sections = moduleSections J := by rfl

/-- The canonical isomorphism from the global sections of an injective resolution of `𝒪_cris` by
sheaves of `𝒪_cris`-modules to crystalline cohomology. -/
@[expose] def resolutionIso : representedBy.obj (moduleResolution J).sections ≅
    DerivedCategory.Plus.ι.obj (crystallineModules g) :=
  moduleIso J

/-- The canonical isomorphisms are compatible with maps of resolutions. -/
theorem resolutionIso_naturality {J J' : InjectiveResolution (structureModule g)}
    (ρ : (moduleResolution J).complex ⟶ (moduleResolution J').complex)
    (hρ : (moduleResolution J).unit ≫ ρ.f 0 = (moduleResolution J').unit) :
    representedBy.map (ModuleResolution.sectionsMapOf ρ) ≫ (resolutionIso J').hom =
      (resolutionIso J).hom := by
  let r : moduleComplex J ⟶ moduleComplex J' :=
    { f := fun n => ⟨(scalarsDown (siteFunctions g)).map (ρ.f n)⟩
      comm' := fun n m _ => (sheafToPresheaf _ _).map_injective
        (congrArg (scalarsDown (siteFunctions g)).map (ρ.comm n m)) }
  have hr : moduleMap J ≫ r = moduleMap J' := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    refine Subtype.ext ?_
    refine (congrArg (· ≫ r.f 0) (moduleMap_zero J)).trans (Eq.trans ?_ (moduleMap_zero J').symm)
    exact (sheafToPresheaf _ _).map_injective (congrArg unitDown hρ)
  exact toDerived_naturality (sheafToPresheaf (zariski (trivialSituation g))
    (ModuleCat.{u + 1} B) ⋙ lim) (moduleMap J) (quasiIso_of_sections _ (moduleMap_sections J))
    (moduleMap J') (quasiIso_of_sections _ (moduleMap_sections J')) r hr

/-- The cochains on chains of objects of the site compute the global sections of `J`. -/
theorem fromCochains_quasiIso : QuasiIso (moduleResolution J).fromCochains := by
  refine evaluate_quasiIso (sectionsMap (moduleMap J)) (moduleResolution J).chainsMap
    (moduleMap_sections J) ?_ (moduleComplex_acyclic J)
  refine (moduleResolution J).chainsMap_zero.trans (Eq.symm ?_)
  exact (sectionsMap_zero _).trans (congrArg (fun t => t.hom) (moduleMap_zero J))

end Resolutions

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The cup product on the crystalline cohomology
`RΓ((Y/B)_cris, 𝒪_cris)` over `(B, 0)`: the composition of `𝒪_cris`-linear maps on an injective
resolution of `𝒪_cris` by sheaves of `𝒪_cris`-modules. -/
@[expose] def siteCup : CohomologyProduct (DerivedCategory.Plus.ι.obj (crystallineModules g)) :=
  let J := injectiveResolution (structureModule g)
  CohomologyProduct.transport (resolutionIso J).inv (resolutionIso J).isIso_inv
    (moduleResolution J).cup

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The cup product on crystalline cohomology is
the composition product for every injective resolution of `𝒪_cris` by sheaves of
`𝒪_cris`-modules. -/
theorem preservesCup_resolutionIso (J : InjectiveResolution (structureModule g)) :
    PreservesCup (resolutionIso J).hom (moduleResolution J).cup (siteCup g) := by
  let J₀ := injectiveResolution (structureModule g)
  obtain ⟨ρ, hρ⟩ := (moduleResolution J).exists_map (moduleResolution J₀)
  have h₀ : PreservesCup (resolutionIso J₀).inv (siteCup g) (moduleResolution J₀).cup :=
    CohomologyProduct.preservesCup_transport _ _ _
  refine cup_cancel (b := (resolutionIso J₀).inv) h₀ ?_
  have e : (resolutionIso J).hom ≫ (resolutionIso J₀).inv =
      representedBy.map (ModuleResolution.sectionsMapOf ρ) :=
    (Iso.comp_inv_eq _).2 (resolutionIso_naturality ρ hρ).symm
  exact e ▸ ModuleResolution.preservesCup_map ρ hρ

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The cochains with values in `𝒪_cris` on the
chains of objects of the crystalline site compute crystalline cohomology. -/
@[expose] def cochainsToSite :
    representedBy.obj (algebraCochains.obj (chains (siteFunctions g))) ⟶
      DerivedCategory.Plus.ι.obj (crystallineModules g) :=
  let J := injectiveResolution (structureModule g)
  representedBy.map (moduleResolution J).fromCochains ≫ (resolutionIso J).hom

theorem cochainsToSite_isIso : IsIso (cochainsToSite g) :=
  IsIso.comp_isIso' (isIso_representedBy _ (fromCochains_quasiIso _)) (Iso.isIso_hom _)

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. The product of cochains with values in `𝒪_cris` is
the cup product on crystalline cohomology, in all degrees. -/
theorem preservesCup_cochainsToSite :
    PreservesCup (cochainsToSite g) (alternatingProduct (chains (siteFunctions g))).cup
      (siteCup g) :=
  cup_comp (ModuleResolution.preservesCup_fromCochains _) (preservesCup_resolutionIso g _)

end Masullo.PartII.Chapter2.AffineCup
