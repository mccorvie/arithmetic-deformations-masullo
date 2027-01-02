module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Modules
public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Site

/-! # Injective resolutions of the structure sheaf by modules over it

Complete, Theorem II.2.3.2.1, pp. 166–167. Let `J` be an injective resolution of `𝒪_cris` in the
category of sheaves of `𝒪_cris`-modules on the crystalline site of `Y` over `(B, 0)`. The sections
of `J` form a resolution of `𝒪_cris` on every object, and its terms are acyclic for the global
sections. Thus the global sections of `J` compute the crystalline cohomology.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex
open GlobalCris

universe u

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfShape
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts enoughInjectives_diagrams
attribute [local instance] GlobalCris.hasSheafify

variable {B : Type u} [CommRing B] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B))

/-- The structure sheaf of rings of the crystalline site. -/
@[expose] def structureRings : Sheaf (zariski (trivialSituation g)) RingCat.{u} :=
  ⟨functionRings (siteFunctions g), rings_isSheaf (trivialSituation g)⟩

/-- The sheaf of modules underlying the structure sheaf. -/
@[expose] def structureModule : SheafOfModules.{u + 1} (structureRings g) where
  val := unitModule (siteFunctions g)
  isSheaf := Presheaf.isSheaf_comp_of_isSheaf (zariski (trivialSituation g))
    (crystallineModulePresheaf g) (forget₂ (ModuleCat.{u + 1} B) AddCommGrpCat.{u + 1})
      (crystallineModulePresheaf_isSheaf g)

/-- Sheaves of modules over the structure sheaf as sheaves of `B`-modules. -/
@[expose] def modulesDown : SheafOfModules.{u + 1} (structureRings g) ⥤
    Sheaf (zariski (trivialSituation g)) (ModuleCat.{u + 1} B) where
  obj M := ⟨(scalarsDown (siteFunctions g)).obj M.val,
    Presheaf.isSheaf_of_isSheaf_comp _ _
      (forget₂ (ModuleCat.{u + 1} B) AddCommGrpCat.{u + 1}) M.isSheaf⟩
  map φ := ⟨(scalarsDown (siteFunctions g)).map φ.val⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem modulesDown_additive : (modulesDown g).Additive where
  map_add := rfl

/-- The map of sheaves of `B`-modules underlying a map from the structure sheaf. -/
@[expose] def structureDown {M : SheafOfModules.{u + 1} (structureRings g)}
    (φ : structureModule g ⟶ M) : crystallineModuleSheaf g ⟶ (modulesDown g).obj M :=
  ⟨unitDown (F := siteFunctions g) (N := M.val) φ.val⟩

section Exactness

/-- Exact sequences of sheaves of modules are exact on sections after localization. -/
theorem imageSieve_of_exact (S : ShortComplex (SheafOfModules.{u + 1} (structureRings g)))
    (hS : S.Exact) (X : Object (trivialSituation g)) (x : S.X₂.val.obj (op X))
    (hx : (S.g.val.app _).hom x = 0) :
    Presheaf.imageSieve ((modulesDown g).map S.f).hom
      (show ((modulesDown g).obj S.X₂).obj.obj (op X) from x) ∈ zariski _ X := by
  let V := SheafOfModules.evaluation.{u + 1} (structureRings g) (op X)
  have hK : (ShortComplex.mk S.iCycles S.g S.iCycles_g).Exact :=
    ShortComplex.exact_of_f_is_kernel _ S.cyclesIsKernel
  have : Mono (ShortComplex.mk S.iCycles S.g S.iCycles_g).f := inferInstanceAs (Mono S.iCycles)
  have hh := hK.map_of_mono_of_preservesKernel V inferInstance inferInstance
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hh x hx
  have : Epi S.toCycles := hS.epi_toCycles
  refine (zariski _).superset_covering ?_
    (Stacks.SheafOfModules.EpiMono.imageSieve_mem_of_epi S.toCycles y)
  rintro W f ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have e : (S.f.val.app (op W)).hom t =
      (S.iCycles.val.app (op W)).hom ((S.toCycles.val.app (op W)).hom t) :=
    congrArg (fun k => (PresheafOfModules.Hom.app (SheafOfModules.Hom.val k) (op W)).hom t)
      S.toCycles_i.symm
  refine e.trans ((congrArg (S.iCycles.val.app (op W)).hom ht).trans ?_)
  exact (PresheafOfModules.naturality_apply S.iCycles.val f.op y).trans
    (congrArg (S.X₂.val.map f.op) hy)

/-- A sequence of sheaves of modules which starts with a monomorphism is exact on sections. -/
theorem sections_of_exact (S : ShortComplex (SheafOfModules.{u + 1} (structureRings g)))
    (hS : S.Exact) (hf : Mono S.f) (X : Object (trivialSituation g)) (x : S.X₂.val.obj (op X))
    (hx : (S.g.val.app _).hom x = 0) : ∃ y, (S.f.val.app _).hom y = x :=
  (ShortComplex.moduleCat_exact_iff _).1 (hS.map_of_mono_of_preservesKernel
    (SheafOfModules.evaluation.{u + 1} (structureRings g) (op X)) inferInstance inferInstance) x hx

end Exactness

section Injective

/-- Injective sheaves of modules are injective as presheaves of modules. -/
theorem injective_val (M : SheafOfModules.{u + 1} (structureRings g)) (hM : Injective M) :
    Injective M.val := by
  have := (PresheafOfModules.sheafificationAdjunction.{u + 1}
    (𝟙 (structureRings g).obj)).map_injective M hM
  exact this

end Injective

end Masullo.PartII.Chapter2.AffineCup
