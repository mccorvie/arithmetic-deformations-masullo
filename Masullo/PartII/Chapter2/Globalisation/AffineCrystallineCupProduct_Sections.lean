module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Injectives
public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Derived
import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Descent
import Masullo.GeneralBases.Sec6_Zariski

/-! # Global sections of an injective resolution by modules over the structure sheaf

Complete, Theorem II.2.3.2.1, pp. 166–167. An injective resolution `J` of `𝒪_cris` by sheaves of
`𝒪_cris`-modules is exact on sections. We show that the canonical map from its global sections to
the crystalline cohomology `crystallineModules` is invertible, and that the cochains on chains of
objects of the site map quasi-isomorphically to the global sections of `J`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex
open GlobalCris FactorialNerve FactorialNerve.Chains

universe u

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfShape
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts enoughInjectives_diagrams
attribute [local instance] GlobalCris.hasSheafify hasSheafify_crystallineModules
  enoughInjectives_crystallineModules modulesDown_additive

variable {B : Type u} [CommRing B] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B))

section Presheaves

variable {g} {K L : CochainComplex (Sheaf (zariski (trivialSituation g)) (ModuleCat.{u + 1} B)) ℕ}
  (ι : (CochainComplex.single₀ _).obj (crystallineModuleSheaf g) ⟶ K)

/-- The complex of diagrams of sections of a complex of sheaves. -/
@[expose] def sectionsComplex :
    CochainComplex (Sheaf (zariski (trivialSituation g)) (ModuleCat.{u + 1} B)) ℕ ⥤
      CochainComplex ((Object (trivialSituation g))ᵒᵖ ⥤ ModuleCat.{u + 1} B) ℕ :=
  (sheafToPresheaf _ _).mapHomologicalComplex (.up ℕ)

/-- The map from the structure sheaf to a complex of sheaves, on sections. -/
@[expose] def sectionsMap : (CochainComplex.single₀ _).obj (coefficients (siteFunctions g)) ⟶
    (sectionsComplex (g := g)).obj K :=
  (singleMapHomologicalComplex (sheafToPresheaf (zariski (trivialSituation g))
    (ModuleCat.{u + 1} B)) (.up ℕ) 0).inv.app (crystallineModuleSheaf g) ≫
      (sectionsComplex (g := g)).map ι

theorem sectionsMap_zero : (sectionsMap ι).f 0 = (ι.f 0).hom := by
  have h : ((singleMapHomologicalComplex (sheafToPresheaf (zariski (trivialSituation g))
      (ModuleCat.{u + 1} B)) (.up ℕ) 0).inv.app (crystallineModuleSheaf g)).f 0 = 𝟙 _ := by
    rw [singleMapHomologicalComplex_inv_app_self]
    exact (Category.id_comp _).trans ((sheafToPresheaf _ _).map_id _)
  exact (congrArg (· ≫ (ι.f 0).hom) h).trans (Category.id_comp _)

theorem sectionsMap_quasiIso_iff :
    QuasiIso (sectionsMap ι) ↔ QuasiIso ((sectionsComplex (g := g)).map ι) := by
  let e := (singleMapHomologicalComplex (sheafToPresheaf (zariski (trivialSituation g))
    (ModuleCat.{u + 1} B)) (.up ℕ) 0).app (crystallineModuleSheaf g)
  exact quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk e.symm (Iso.refl _)
    (Category.comp_id (sectionsMap ι)).symm)

/-- A resolution which is exact on sections is exact. -/
theorem quasiIso_of_sections (h : QuasiIso (sectionsMap ι)) : QuasiIso ι := by
  have h₁ := (sectionsMap_quasiIso_iff ι).1 h
  let P := sheafToPresheaf (zariski (trivialSituation g)) (ModuleCat.{u + 1} B)
  let Q := presheafToSheaf (zariski (trivialSituation g)) (ModuleCat.{u + 1} B)
  let e : P ⋙ Q ≅ 𝟭 _ := asIso (sheafificationAdjunction _ _).counit
  have h₂ : QuasiIso ((Q.mapHomologicalComplex (.up ℕ)).map ((sectionsComplex (g := g)).map ι)) :=
    quasiIso_map_of_preservesHomology _ _
  let e' := NatIso.mapHomologicalComplex e (.up ℕ)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ ((Functor.mapArrowFunctor _ _).mapIso e' |>.app
    (Arrow.mk ι))).1 h₂

/-- Injective resolutions of the structure sheaf by sheaves of `B`-modules are exact on
sections. -/
theorem injectiveResolution_sections (I : InjectiveResolution (crystallineModuleSheaf g)) :
    QuasiIso (sectionsMap I.ι) := by
  rw [sectionsMap_quasiIso_iff, quasiIso_iff_evaluation]
  intro X
  have key (P : PresheafOfModules.{u} (rings (trivialSituation g)))
      (hP : P = PresheafOfModules.unit _) :
      ∃ e : ∀ T, (crystallineModuleSheaf g).obj.obj (op T) ≃+ P.obj (op T), ∀ T T' (f : T ⟶ T') m,
        e T ((crystallineModuleSheaf g).obj.map f.op m) = P.map f.op (e T' m) := by
    subst hP
    exact ⟨fun _ => AddEquiv.ulift, fun _ _ _ _ => rfl⟩
  obtain ⟨e, he⟩ := key _ (GlobalCris.coefficients_structureCrystal (trivialSituation g))
  exact crystal_resolution_sections (GlobalCris.structureCrystal (trivialSituation g))
    (crystallineModuleSheaf g) e he I X.unop

/-- The global sections of a complex of sheaves of modules. -/
@[expose] def globalComplex :
    CochainComplex (Sheaf (zariski (trivialSituation g)) (ModuleCat.{u + 1} B)) ℕ ⥤
      CochainComplex (ModuleCat.{u + 1} B) ℕ :=
  (sheafToPresheaf (zariski (trivialSituation g)) (ModuleCat.{u + 1} B) ⋙
    lim).mapHomologicalComplex (.up ℕ)

theorem globalComplex_obj (K : CochainComplex (Sheaf (zariski (trivialSituation g))
    (ModuleCat.{u + 1} B)) ℕ) :
    (globalComplex (g := g)).obj K = limitComplex.obj (sectionsComplex.obj K) := by rfl

/-- The canonical map from the global sections of a resolution of the structure sheaf to
crystalline cohomology. -/
@[expose] def toCrystalline (hι : QuasiIso ι) : representedBy.obj (globalComplex.obj K) ⟶
    DerivedCategory.Plus.ι.obj (crystallineModules g) :=
  toDerived (sheafToPresheaf (zariski (trivialSituation g)) (ModuleCat.{u + 1} B) ⋙ lim) ι hι

/-- The global sections of a resolution by sheaves which is exact on sections and has acyclic
terms compute crystalline cohomology. -/
theorem toCrystalline_isIso (h : QuasiIso (sectionsMap ι))
    (hK : ∀ n, (lim : ((Object (trivialSituation g))ᵒᵖ ⥤ ModuleCat.{u + 1} B) ⥤ _).rightAcyclic
      (K.X n).obj) : IsIso (toCrystalline ι (quasiIso_of_sections ι h)) := by
  let I := injectiveResolution (crystallineModuleSheaf g)
  let P := sheafToPresheaf (zariski (trivialSituation g)) (ModuleCat.{u + 1} B)
  have hP : P.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction _ _)
  have hI (n : ℕ) : (lim : ((Object (trivialSituation g))ᵒᵖ ⥤ ModuleCat.{u + 1} B) ⥤
      _).rightAcyclic (I.cocomplex.X n).obj :=
    injective_acyclic _ (P.injective_obj_of_injective (I.injective n))
  have hι := quasiIso_of_sections ι h
  obtain ⟨ρ, h₀, h₁⟩ := (resolves_of_quasiIso ι hι).exists_extension I.injective
    (fun n => I.cocomplex.d_comp_d _ _ _) (I.ι.f 0)
      (CochainComplex.fromSingle₀Equiv _ _ I.ι).2
  let r : K ⟶ I.cocomplex := CochainComplex.ofHom ρ fun n => (h₁ n).symm
  have hr : ι ≫ r = I.ι := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    exact Subtype.ext h₀
  refine toDerived_isIso _ ι hι I.ι inferInstance I.injective r hr ?_
  exact quasiIso_map lim (sectionsComplex.map r)
    (by
      have h' := injectiveResolution_sections I
      have e : sectionsMap ι ≫ sectionsComplex.map r = sectionsMap I.ι :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          ((sectionsComplex.map_comp ι r).symm.trans (congrArg _ hr)))
      have h₂ : QuasiIso (sectionsMap ι ≫ sectionsComplex.map r) := e.symm ▸ h'
      exact quasiIso_of_comp_left (sectionsMap ι) _) hK hI

end Presheaves

section Modules

variable {g} (J : InjectiveResolution (structureModule g))

/-- An injective resolution by modules over the structure sheaf as a complex of sheaves of
`B`-modules. -/
@[expose] def moduleComplex :
    CochainComplex (Sheaf (zariski (trivialSituation g)) (ModuleCat.{u + 1} B)) ℕ :=
  ((modulesDown g).mapHomologicalComplex (.up ℕ)).obj J.cocomplex

/-- The augmentation of a resolution by modules over the structure sheaf. -/
@[expose] def moduleAugmentation : structureModule g ⟶ J.cocomplex.X 0 :=
  (CochainComplex.fromSingle₀Equiv _ _ J.ι).1

theorem moduleAugmentation_d : moduleAugmentation J ≫ J.cocomplex.d 0 1 = 0 :=
  (CochainComplex.fromSingle₀Equiv _ _ J.ι).2

/-- The augmentation as a map of complexes of sheaves of `B`-modules. -/
@[expose] def moduleMap :
    (CochainComplex.single₀ _).obj (crystallineModuleSheaf g) ⟶ moduleComplex J :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨structureDown g (moduleAugmentation J),
    congrArg (structureDown g) (moduleAugmentation_d J)⟩

theorem moduleMap_zero : (moduleMap J).f 0 = structureDown g (moduleAugmentation J) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private theorem augmentation_exact : Mono (moduleAugmentation J) ∧
    (ShortComplex.mk _ _ (moduleAugmentation_d J)).Exact := by
  have h := (ShortComplex.quasiIso_iff_of_zeros _ rfl rfl
    (J.cocomplex.shape _ _ (by decide))).1 ((CochainComplex.quasiIsoAt₀_iff J.ι).1 inferInstance)
  exact ⟨h.2, h.1⟩

theorem moduleAugmentation_injective (X : (Object (trivialSituation g))ᵒᵖ) :
    Function.Injective ((moduleAugmentation J).val.app X).hom := by
  have := (augmentation_exact J).1
  have h := (SheafOfModules.evaluation.{u + 1} (structureRings g) X).map_mono
    (moduleAugmentation J)
  exact (ModuleCat.mono_iff_injective ((SheafOfModules.evaluation.{u + 1}
    (structureRings g) X).map (moduleAugmentation J))).1 h

theorem module_exact_zero (X : (Object (trivialSituation g))ᵒᵖ)
    (x : (J.cocomplex.X 0).val.obj X) (hx : ((J.cocomplex.d 0 1).val.app X).hom x = 0) :
    ∃ y, ((moduleAugmentation J).val.app X).hom y = x :=
  sections_of_exact g _ (augmentation_exact J).2 (augmentation_exact J).1 X.unop x hx

/-- Resolutions by injective modules over the structure sheaf are exact on sections in positive
degrees. -/
theorem module_exact_succ (n : ℕ) (X : (Object (trivialSituation g))ᵒᵖ)
    (x : (J.cocomplex.X (n + 1)).val.obj X)
    (hx : ((J.cocomplex.d (n + 1) (n + 2)).val.app X).hom x = 0) :
    ∃ y, ((J.cocomplex.d n (n + 1)).val.app X).hom y = x :=
  sections_exact g (K := (moduleComplex J).X) (structureDown g (moduleAugmentation J))
    (fun n => (moduleComplex J).d n (n + 1))
    (congrArg (structureDown g) (moduleAugmentation_d J)) (fun _ => (moduleComplex J).d_comp_d _ _ _)
    (fun X => module_exact_zero J (op X)) (fun n => imageSieve_of_exact g _ (J.exact_succ n))
    (fun n _ _ f _ => surjective_of_injective _ (injective_val g _ (J.injective n)) f) n X.unop x hx

/-- Resolutions by injective modules over the structure sheaf are exact on sections. -/
theorem moduleMap_sections : QuasiIso (sectionsMap (moduleMap J)) := by
  have hz : (sectionsMap (moduleMap J)).f 0 = unitDown (moduleAugmentation J).val :=
    (sectionsMap_zero _).trans (congrArg (fun t => t.hom) (moduleMap_zero J))
  have hw : (sectionsMap (moduleMap J)).f 0 ≫ (sectionsComplex.obj (moduleComplex J)).d 0 1 = 0 :=
    (CochainComplex.fromSingle₀Equiv _ _ (sectionsMap (moduleMap J))).2
  refine quasiIso_of_exact _ hw ?_ ?_ fun n => exact_of_app (module_exact_succ J n)
  · rw [hz]
    have hi (X : (Object (trivialSituation g))ᵒᵖ) :
        Mono ((unitDown (moduleAugmentation J).val).app X) := by
      rw [ModuleCat.mono_iff_injective]
      exact moduleAugmentation_injective J X
    exact @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ hi
  · refine exact_of_app fun X x hx => ?_
    obtain ⟨y, hy⟩ := module_exact_zero J X x hx
    exact ⟨y, (congrArg (fun t => (t.app X).hom y) hz).trans hy⟩

theorem moduleComplex_acyclic (n : ℕ) :
    (lim : ((Object (trivialSituation g))ᵒᵖ ⥤ ModuleCat.{u + 1} B) ⥤ _).rightAcyclic
      ((moduleComplex J).X n).obj :=
  acyclic_of_injective _ (injective_val g _ (J.injective n))

/-- The global sections of an injective resolution of `𝒪_cris` by `𝒪_cris`-modules. -/
@[expose] def moduleSections : CochainComplex (ModuleCat.{u + 1} B) ℕ :=
  globalComplex.obj (moduleComplex J)

/-- The canonical isomorphism from the global sections of an injective resolution of `𝒪_cris` by
`𝒪_cris`-modules to crystalline cohomology. -/
@[expose] def moduleIso : representedBy.obj (moduleSections J) ≅
    DerivedCategory.Plus.ι.obj (crystallineModules g) :=
  @asIso _ _ _ _ (toCrystalline (moduleMap J) (quasiIso_of_sections _ (moduleMap_sections J)))
    (toCrystalline_isIso (moduleMap J) (moduleMap_sections J) (moduleComplex_acyclic J))

theorem moduleIso_hom : (moduleIso J).hom =
    toCrystalline (moduleMap J) (quasiIso_of_sections _ (moduleMap_sections J)) := by rfl

end Modules

end Masullo.PartII.Chapter2.AffineCup
