module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsComparison
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsTheta_Imports

/-!
# Unit classes under maps of derived global sections

Complete, Theorem II.3.7.1.2, p. 202 (setup). For a map `θ : F₀ ⟶ F` from a sheaf of `R`-modules to a
sheaf of `S`-modules read over `R`, `sectionsMap` is the induced map `RΓ(F₀) ⟶ RΓ(F)`, built from the
base change isomorphism of the derived global sections. `sectionsMap_unit` proves that it preserves
the unit classes of compatible families of sections. The computation of the derived unit follows
`CrystallineLinearTransition.ScalarUnit` and `PrismaticSite.SectionDiagram_Models`.
-/

public section
noncomputable section

namespace Masullo.ADIV.StringCobar

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.ChartSite Stacks.Cohomology.BoundedBelowComplexes
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Exact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (U : C ⥤ D) [U.Additive]

/-- An object in degree zero of the bounded below derived category, as the class of a complex. -/
@[expose] def zeroIso (M : C) :
    Plus.Q.obj (inDegreeZero M) ≅ (Plus.singleFunctor C 0).obj M :=
  Plus.ι.preimageIso ((Plus.QCompιIso C).app (inDegreeZero M) ≪≫
    ((singleFunctorIsoCompQ C 0).app M).symm)

/-- The bounded below complex of the image of an object in degree zero. -/
private def ctu_single (M : C) : inDegreeZero (U.obj M) ⟶
    U.mapCochainComplexPlus.obj (inDegreeZero M) :=
  ObjectProperty.homMk
    ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).inv.app M)

variable [PreservesFiniteLimits U] [PreservesFiniteColimits U]

private def ctu_factors :
    Plus.Q ⋙ U.mapDerivedCategoryPlus ≅ U.mapCochainComplexPlus ⋙ Plus.Q :=
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _ (U.mapDerivedCategoryFactors.app K.obj))
    (by intro K M g; apply ObjectProperty.hom_ext
        exact U.mapDerivedCategoryFactors.hom.naturality g.hom)

private theorem ctu_factorPlus (K : CochainComplex.Plus C) :
    (Plus.quotientCompQhIso D).inv.app (U.mapCochainComplexPlus.obj K) ≫
        U.mapDerivedCategoryPlusFactorsh.inv.app ((HomotopyCategory.Plus.quotient _).obj K) =
      (ctu_factors U).inv.app K ≫
        U.mapDerivedCategoryPlus.map ((Plus.quotientCompQhIso C).inv.app K) := by
  apply Plus.ι.map_injective
  rw [Functor.map_comp, Functor.map_comp]
  have h := Stacks.DerivedCategoryComparisons.mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso_hom U K.obj
  have eh : (U.mapDerivedCategoryFactorsh.app
        ((HomotopyCategory.quotient _ _).obj K.obj) ≪≫
          (quotientCompQhIso D).app ((U.mapHomologicalComplex (.up ℤ)).obj K.obj)) =
      U.mapDerivedCategory.mapIso ((quotientCompQhIso C).app K.obj) ≪≫
        U.mapDerivedCategoryFactors.app K.obj := Iso.ext h
  exact congrArg Iso.inv eh

private theorem ctu_factorPlus_hom (K : CochainComplex.Plus C) :
    (Plus.quotientCompQhIso D).hom.app (U.mapCochainComplexPlus.obj K) ≫
        (ctu_factors U).inv.app K =
      U.mapDerivedCategoryPlusFactorsh.inv.app ((HomotopyCategory.Plus.quotient _).obj K) ≫
        U.mapDerivedCategoryPlus.map ((Plus.quotientCompQhIso C).hom.app K) := by
  apply (cancel_epi ((Plus.quotientCompQhIso D).inv.app (U.mapCochainComplexPlus.obj K))).mp
  erw [Iso.inv_hom_id_app_assoc, ← Category.assoc, ctu_factorPlus, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, U.mapDerivedCategoryPlus.map_id, Category.comp_id]

omit [Abelian C] [Abelian D] in
private theorem ctu_chain {X₀ X₁ X₂ X₃ X₄ X₅ : C}
    {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} {d : X₃ ⟶ X₄} {l : X₂ ⟶ X₅} {s : X₅ ⟶ X₄}
    {a' : X₁ ⟶ X₀} {f : X₀ ⟶ X₅} {t : X₀ ⟶ X₄} (h₀ : t = a ≫ b ≫ c ≫ d)
    (h₁ : c ≫ d = l ≫ s) (h₂ : b ≫ l = a' ≫ f) (h₃ : a ≫ a' = 𝟙 _) : t = f ≫ s := by
  rw [h₀, h₁, reassoc_of% h₂, reassoc_of% h₃]

private theorem ctu_mapSingle_hom (M : C) : (U.mapDerivedCategorySingleFunctor 0).hom.app M =
    U.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor C 0).obj M) ≫
      Q.map ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).hom.app M) :=
  ((Iso.hom_inv_id_app_assoc U.mapDerivedCategoryFactors _ _).symm.trans (congrArg (_ ≫ ·)
    (U.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app M)))

private theorem ctu_single_hom [EnoughInjectives C] (M : C) :
    Plus.ι.map (U.mapDerivedCategoryPlusObjSingleIso M).hom =
      (U.mapDerivedCategorySingleFunctor 0).hom.app M := by
  have h := congrArg Plus.ι.map (U.mapDerivedCategoryPlusObjSingleIso_hom M)
  have hC := (Stacks.DerivedIndexing.ι_map_singleFunctorPlusIsoCompQh_hom_app (C := C) 0 M).trans
    (Stacks.DerivedIndexing.singleFunctorIsoCompQh_hom_app 0 M)
  have hD : Plus.ι.map ((Functor.singleFunctorPlusIsoCompQh (A := D) 0).inv.app (U.obj M)) =
      (quotientCompQhIso D).hom.app ((CochainComplex.singleFunctor D 0).obj (U.obj M)) :=
    congrArg Iso.inv (Iso.ext
      ((Stacks.DerivedIndexing.ι_map_singleFunctorPlusIsoCompQh_hom_app (C := D) 0 (U.obj M)).trans
        (Stacks.DerivedIndexing.singleFunctorIsoCompQh_hom_app 0 (U.obj M))) :
      Plus.ι.mapIso ((Functor.singleFunctorPlusIsoCompQh (A := D) 0).app (U.obj M)) =
        ((quotientCompQhIso D).app _).symm)
  have hs := quotientCompQhIso_hom_naturality
    ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).hom.app M)
  have hf := Stacks.DerivedCategoryComparisons.mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso_hom
    U ((HomologicalComplex.single C (.up ℤ) 0).obj M)
  have hq : U.mapDerivedCategory.map ((quotientCompQhIso C).inv.app
        ((HomologicalComplex.single C (.up ℤ) 0).obj M)) ≫
      U.mapDerivedCategory.map ((quotientCompQhIso C).hom.app
        ((HomologicalComplex.single C (.up ℤ) 0).obj M)) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have hm : Plus.ι.map (Plus.Qh.map (U.mapHomotopyCategoryPlusObjSingleIso 0 M).hom) =
      Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).hom.app M)) :=
    congrArg Qh.map ((HomotopyCategory.Plus.ι D).map_preimage _)
  have hh : Plus.ι.map (U.mapDerivedCategoryPlusObjSingleIso M).hom =
      U.mapDerivedCategory.map ((quotientCompQhIso C).inv.app
        ((HomologicalComplex.single C (.up ℤ) 0).obj M)) ≫
      U.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient _ _).obj
        ((HomologicalComplex.single C (.up ℤ) 0).obj M)) ≫
      Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).hom.app M)) ≫
      (quotientCompQhIso D).hom.app ((CochainComplex.singleFunctor D 0).obj (U.obj M)) := by
    refine h.trans ?_
    erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hm, hD]
    exact congrArg (· ≫ _) (congrArg U.mapDerivedCategory.map hC)
  exact (ctu_chain hh hs hf hq).trans (ctu_mapSingle_hom U M).symm

omit [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] [Abelian D] in
private theorem ctu_zeroIso_hom (M : C) : Plus.ι.map (zeroIso M).hom =
    𝟙 (Q.obj ((CochainComplex.singleFunctor C 0).obj M)) :=
  (Plus.ι.map_preimage _).trans (Category.comp_id _)

omit [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] [Abelian D] in
private theorem ctu_zeroIso_inv (M : C) : Plus.ι.map (zeroIso M).inv =
    𝟙 (Q.obj ((CochainComplex.singleFunctor C 0).obj M)) :=
  congrArg Iso.inv (Iso.ext (ctu_zeroIso_hom M) :
    Plus.ι.mapIso (zeroIso M) = Iso.refl (Q.obj ((CochainComplex.singleFunctor C 0).obj M)))

private theorem ctu_single_inv [EnoughInjectives C] (M : C) :
    Plus.ι.map (U.mapDerivedCategoryPlusObjSingleIso M).inv =
      (U.mapDerivedCategorySingleFunctor 0).inv.app M :=
  congrArg Iso.inv (Iso.ext (ctu_single_hom U M) :
    Plus.ι.mapIso (U.mapDerivedCategoryPlusObjSingleIso M) =
      (U.mapDerivedCategorySingleFunctor 0).app M)

private theorem ctu_mapSingle_inv (M : C) : (U.mapDerivedCategorySingleFunctor 0).inv.app M =
    Q.map ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).inv.app M) ≫
      U.mapDerivedCategoryFactors.inv.app ((CochainComplex.singleFunctor C 0).obj M) :=
  congrArg Iso.inv (Iso.ext (ctu_mapSingle_hom U M) :
    (U.mapDerivedCategorySingleFunctor 0).app M =
      U.mapDerivedCategoryFactors.app ((CochainComplex.singleFunctor C 0).obj M) ≪≫
        Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).app M))

omit [Abelian C] in
private theorem ctu_drop {X Y : C} {a : X ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Y} (ha : a = 𝟙 _)
    (hc : c = 𝟙 _) : a ≫ b ≫ c = b := by
  rw [ha, hc, Category.id_comp, Category.comp_id]

private theorem ctu_restrict [EnoughInjectives C] (M : C) :
    (zeroIso (U.obj M)).hom ≫ (U.mapDerivedCategoryPlusObjSingleIso M).inv ≫
        U.mapDerivedCategoryPlus.map (zeroIso M).inv =
      Plus.Q.map (ctu_single U M) ≫ (ctu_factors U).inv.app (inDegreeZero M) := by
  apply Plus.ι.map_injective
  refine Eq.trans ?_ ((ctu_mapSingle_inv U M).trans
    (Plus.ι.map_comp (Plus.Q.map (ctu_single U M)) ((ctu_factors U).inv.app (inDegreeZero M))).symm)
  refine (Plus.ι.map_comp _ _).trans ((congrArg (_ ≫ ·) (Plus.ι.map_comp _ _)).trans ?_)
  exact (ctu_drop (ctu_zeroIso_hom _) ((congrArg U.mapDerivedCategory.map
    (ctu_zeroIso_inv M)).trans (U.mapDerivedCategory.map_id _))).trans (ctu_single_inv U M)

end Exact

section
variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
  [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B]
  (α : A ⥤ A') [α.Additive] [PreservesFiniteLimits α] [PreservesFiniteColimits α]
  (β : B ⥤ B') [β.Additive] [PreservesFiniteLimits β] [PreservesFiniteColimits β]
  (F : A ⥤ B) [F.Additive] (G : A' ⥤ B') [G.Additive]

omit [EnoughInjectives B] in
private theorem ctu_unitPlus (K : CochainComplex.Plus A) :
    F.rightDerivedFunctorPlusUnit.app K =
      (Plus.quotientCompQhIso B).inv.app (F.mapCochainComplexPlus.obj K) ≫
        F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient _).obj K) ≫
          F.rightDerivedFunctorPlus.map ((Plus.quotientCompQhIso A).hom.app K) := by
  have h : F.quotientCompMapHomotopyCategoryPlusIso.inv.app K = 𝟙 _ := rfl
  have aux : F.rightDerivedFunctorPlusUnit.app K =
      (Plus.quotientCompQhIso B).inv.app (F.mapCochainComplexPlus.obj K) ≫
        Plus.Qh.map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K) ≫
        F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient _).obj K) ≫
          F.rightDerivedFunctorPlus.map ((Plus.quotientCompQhIso A).hom.app K) :=
    F.rightDerivedFunctorPlusUnit_app K
  rw [aux]
  erw [h, Plus.Qh.map_id, Category.id_comp]

private theorem ctu_exchange (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) (K : CochainComplex.Plus A) :
    G.rightDerivedFunctorPlusUnit.app (α.mapCochainComplexPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map ((ctu_factors α).inv.app K) ≫
        (derivedBaseChangePlusIso α β F G e ha).hom.app (Plus.Q.obj K) =
      Plus.Q.map (e.hom.mapCochainComplexPlus.app K) ≫
        (ctu_factors β).inv.app (F.mapCochainComplexPlus.obj K) ≫
          β.mapDerivedCategoryPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  let d := derivedBaseChangePlusIso α β F G e ha
  have hd := d.hom.naturality ((Plus.quotientCompQhIso A).hom.app K)
  dsimp only [Functor.comp_map] at hd
  have he := (Plus.quotientCompQhIso B').inv.naturality (e.hom.mapCochainComplexPlus.app K)
  dsimp only [Functor.comp_map] at he
  have h := PrimeComparison.CrystallineTower.Linear.Transition.scalar_unit α β F G e ha
    ((HomotopyCategory.Plus.quotient _).obj K)
  erw [ctu_unitPlus G, ctu_unitPlus F, Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
    ctu_factorPlus_hom, Functor.map_comp, Category.assoc (G.rightDerivedFunctorPlus.map _), hd,
    ← Category.assoc _ (d.hom.app _), ← Category.assoc (G.rightDerivedFunctorPlusUnith.app _), h]
  erw [← Category.assoc, ← Category.assoc, ← he, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc ((Plus.quotientCompQhIso B').inv.app _),
    ctu_factorPlus β (F.mapCochainComplexPlus.obj K),
    Category.assoc, β.mapDerivedCategoryPlus.map_comp ((Plus.quotientCompQhIso B).inv.app _),
    β.mapDerivedCategoryPlus.map_comp (F.rightDerivedFunctorPlusUnith.app _)]

omit [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B]
  [PreservesFiniteLimits α] [PreservesFiniteColimits α] [PreservesFiniteLimits β]
  [PreservesFiniteColimits β] in
private theorem ctu_complex (e : α ⋙ G ≅ F ⋙ β) {M : A} {R₁ : B'} {S₁ : B}
    (u : R₁ ⟶ G.obj (α.obj M)) (v : S₁ ⟶ F.obj M) (b : R₁ ⟶ β.obj S₁)
    (h : b ≫ β.map v = u ≫ e.hom.app M) :
    ((HomologicalComplex.single B' (.up ℤ) 0).map u ≫
      (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app (α.obj M)) ≫
      (G.mapHomologicalComplex (.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex α (.up ℤ) 0).inv.app M) ≫
      (NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app
        ((HomologicalComplex.single A (.up ℤ) 0).obj M) =
    (HomologicalComplex.single B' (.up ℤ) 0).map b ≫
      (HomologicalComplex.singleMapHomologicalComplex β (.up ℤ) 0).inv.app S₁ ≫
      (β.mapHomologicalComplex (.up ℤ)).map ((HomologicalComplex.single B (.up ℤ) 0).map v ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app M) := by
  apply HomologicalComplex.from_single_hom_ext
  have n := e.hom.naturality (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv
  simp only [Functor.comp_map] at n
  simp only [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    Functor.mapHomologicalComplex_map_f, NatTrans.mapHomologicalComplex_app_f,
    HomologicalComplex.single_map_f_self, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_map_assoc]
  rw [n, reassoc_of% h]

/-- The base change map on unit classes in degree zero, in the bounded below derived category. -/
private theorem ctu_zero (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) {M : A} {R₁ : B'} {S₁ : B}
    (u : R₁ ⟶ G.obj (α.obj M)) (v : S₁ ⟶ F.obj M) (b : R₁ ⟶ β.obj S₁)
    (h : b ≫ β.map v = u ≫ e.hom.app M)
    (x : inDegreeZero R₁ ⟶ G.mapCochainComplexPlus.obj (inDegreeZero (α.obj M)))
    (hx : x.hom = (HomologicalComplex.single B' (.up ℤ) 0).map u ≫
      (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app (α.obj M))
    (y : inDegreeZero S₁ ⟶ F.mapCochainComplexPlus.obj (inDegreeZero M))
    (hy : y.hom = (HomologicalComplex.single B (.up ℤ) 0).map v ≫
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app M)
    (z : inDegreeZero R₁ ⟶ inDegreeZero (β.obj S₁))
    (hz : z.hom = (HomologicalComplex.single B' (.up ℤ) 0).map b) :
    (Plus.Q.map x ≫ G.rightDerivedFunctorPlusUnit.app (inDegreeZero (α.obj M))) ≫
      G.rightDerivedFunctorPlus.map ((zeroIso (α.obj M)).hom ≫
        (α.mapDerivedCategoryPlusObjSingleIso M).inv ≫
          α.mapDerivedCategoryPlus.map (zeroIso M).inv) ≫
      (derivedBaseChangePlusIso α β F G e ha).hom.app (Plus.Q.obj (inDegreeZero M)) =
    (Plus.Q.map z ≫ Plus.Q.map (ctu_single β S₁) ≫ (ctu_factors β).inv.app (inDegreeZero S₁)) ≫
      β.mapDerivedCategoryPlus.map
        (Plus.Q.map y ≫ F.rightDerivedFunctorPlusUnit.app (inDegreeZero M)) := by
  have hc : x ≫ G.mapCochainComplexPlus.map (ctu_single α M) ≫
      e.hom.mapCochainComplexPlus.app (inDegreeZero M) =
        z ≫ ctu_single β S₁ ≫ β.mapCochainComplexPlus.map y := by
    apply ObjectProperty.hom_ext
    change x.hom ≫ (G.mapHomologicalComplex (.up ℤ)).map _ ≫ _ = z.hom ≫ _ ≫
      (β.mapHomologicalComplex (.up ℤ)).map y.hom
    rw [hx, hy, hz]
    exact ctu_complex α β F G e u v b h
  have n₁ := G.rightDerivedFunctorPlusUnit.naturality (ctu_single α M)
  have n₂ := (ctu_factors β).inv.naturality y
  have hq := congrArg Plus.Q.map hc
  simp only [Functor.map_comp] at hq
  have hK := ctu_exchange α β F G e ha (inDegreeZero M)
  rw [ctu_restrict α M]
  dsimp only [Functor.comp_map, Functor.comp_obj] at n₁ n₂ hK
  simp only [Functor.map_comp, Category.assoc]
  erw [← reassoc_of% n₁, hK, reassoc_of% hq, reassoc_of% n₂]

end

section Site

open PrimewiseComparisonUncompleted

universe u w

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {C : Type w} [Category.{u} C] [EssentiallySmall.{u} C] (J : GrothendieckTopology C)


private theorem ctu_lift (H : Sheaf J (ModuleCat.{u} S)) (x : ∀ Y, ModuleCat.of S S ⟶ H.obj.obj Y)
    (hx : ∀ {Y Y' : Cᵒᵖ} (g : Y ⟶ Y'), x Y ≫ H.obj.map g = x Y') (Y : Cᵒᵖ) :
    sheafUnitSections J H x hx ≫ limit.π H.obj Y = x Y := limit.lift_π _ _

/-- Global sections of sheaves of modules commute with restriction of scalars. -/
@[expose] def sectionsScalars [PreservesLimitsOfShape Cᵒᵖ (ModuleCat.restrictScalars.{u} (algebraMap R S))] :
    sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S)) ⋙ globalSections R J ≅ globalSections S J ⋙ ModuleCat.restrictScalars.{u} (algebraMap R S) :=
  Functor.isoWhiskerLeft (sheafToPresheaf _ _)
    (preservesLimitNatIso (ModuleCat.restrictScalars.{u} (algebraMap R S)) (J := Cᵒᵖ)).symm

variable [PreservesLimitsOfShape Cᵒᵖ (ModuleCat.restrictScalars.{u} (algebraMap R S))] [(sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).Additive] [PreservesFiniteLimits (sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S)))]
  [PreservesFiniteColimits (sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S)))]
  (F : Sheaf J (ModuleCat.{u} S)) (F₀ : Sheaf J (ModuleCat.{u} R))
  (θ : F₀ ⟶ (sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj F)

/-- The map of derived global sections of a map `θ : F₀ ⟶ F` from a sheaf of `R`-modules to a sheaf
of `S`-modules read over `R`. -/
@[expose] def sectionsMap (ha : ∀ I : Sheaf J (ModuleCat.{u} S), Injective I →
    (globalSections R J).rightAcyclic ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj I)) :
    (derivedGlobalSections R J).obj (Plus.Q.obj (inDegreeZero F₀)) ⟶
    (ModuleCat.restrictScalars.{u} (algebraMap R S)).mapDerivedCategoryPlus.obj
      ((derivedGlobalSections S J).obj (Plus.Q.obj (inDegreeZero F))) :=
  (derivedGlobalSections R J).map (Plus.Q.map (Y := inDegreeZero ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj F))
      (ObjectProperty.homMk ((CochainComplex.singleFunctor _ 0).map θ))) ≫
    (derivedGlobalSections R J).map ((zeroIso ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj F)).hom ≫
      ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).mapDerivedCategoryPlusObjSingleIso F).inv ≫
        (sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).mapDerivedCategoryPlus.map (zeroIso F).inv) ≫
    (derivedBaseChangePlusIso (sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))) (ModuleCat.restrictScalars.{u} (algebraMap R S)) (globalSections S J) (globalSections R J)
      (sectionsScalars J) ha).hom.app (Plus.Q.obj (inDegreeZero F))

local notation "v(" u₀ ")" => restrictedFamily (algebraMap R S) J F F₀ θ u₀
local notation "hv(" u₀ ", " hu ")" => restrictedFamily_naturality (algebraMap R S) J F F₀ θ u₀ hu
local notation "w(" u₀ ")" => spanFamily (algebraMap R S) J F v(u₀)
local notation "hw(" u₀ ", " hu ")" =>
  spanFamily_naturality (algebraMap R S) J F v(u₀) hv(u₀, hu)

omit [(sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).Additive] [PreservesFiniteLimits (sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S)))] [PreservesFiniteColimits (sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S)))] in
private theorem ctu_sections
    (u₀ : ∀ Y, ModuleCat.of R R ⟶ F₀.obj.obj Y)
    (hu : ∀ {Y Y' : Cᵒᵖ} (g : Y ⟶ Y'), u₀ Y ≫ F₀.obj.map g = u₀ Y') :
    baseOne R S ≫ (ModuleCat.restrictScalars.{u} (algebraMap R S)).map (sheafUnitSections J F w(u₀) hw(u₀, hu)) =
    sheafUnitSections J ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj F) v(u₀) hv(u₀, hu) ≫ (sectionsScalars J).hom.app F := by
  have h : (sectionsScalars J).hom.app F ≫ (preservesLimitIso (ModuleCat.restrictScalars.{u} (algebraMap R S)) F.obj).hom = 𝟙 _ :=
    Iso.inv_hom_id _
  apply (cancel_mono (preservesLimitIso (ModuleCat.restrictScalars.{u} (algebraMap R S)) F.obj).hom).mp
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h).trans (Category.comp_id _))).symm
  refine limit.hom_ext fun Y => ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (preservesLimitIso_hom_π _ _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (((ModuleCat.restrictScalars.{u} (algebraMap R S)).map_comp _ _).symm.trans
      (congrArg (ModuleCat.restrictScalars.{u} (algebraMap R S)).map (ctu_lift J F w(u₀) hw(u₀, hu) Y)))).trans ?_)))
  refine Eq.trans ?_ (ctu_lift J ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj F) v(u₀) hv(u₀, hu) Y).symm
  refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
  refine ((v(u₀) Y).hom.map_smul r (1 : R)).symm.trans (congrArg (v(u₀) Y).hom ?_)
  exact mul_one r

omit [PreservesLimitsOfShape Cᵒᵖ (ModuleCat.restrictScalars.{u} (algebraMap R S))] [(sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).Additive] [PreservesFiniteLimits (sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S)))]
  [PreservesFiniteColimits (sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S)))] in
private theorem ctu_push
    (u₀ : ∀ Y, ModuleCat.of R R ⟶ F₀.obj.obj Y)
    (hu : ∀ {Y Y' : Cᵒᵖ} (g : Y ⟶ Y'), u₀ Y ≫ F₀.obj.map g = u₀ Y') :
    sheafUnitClass J F₀ u₀ hu ≫ (derivedGlobalSections R J).map
      (Plus.Q.map (Y := inDegreeZero ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj F))
        (ObjectProperty.homMk ((CochainComplex.singleFunctor _ 0).map θ))) =
    sheafUnitClass J ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj F) v(u₀) hv(u₀, hu) := by
  let t : inDegreeZero F₀ ⟶ inDegreeZero ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj F) :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor _ 0).map θ)
  have n := (globalSections R J).rightDerivedFunctorPlusUnit.naturality t
  have hc : sheafUnitComplex J F₀ u₀ hu ≫ (globalSections R J).mapCochainComplexPlus.map t =
      sheafUnitComplex J ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj F) v(u₀) hv(u₀, hu) := by
    apply ObjectProperty.hom_ext
    have hs : sheafUnitSections J F₀ u₀ hu ≫ (globalSections R J).map θ =
        sheafUnitSections J ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj F) v(u₀) hv(u₀, hu) := by
      refine limit.hom_ext fun Y => ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (limMap_π _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ctu_lift J F₀ u₀ hu Y)).trans ?_)
      exact (ctu_lift J ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj F) v(u₀) hv(u₀, hu) Y).symm
    have m := (HomologicalComplex.singleMapHomologicalComplex (globalSections R J)
      (.up ℤ) 0).inv.naturality θ
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) m.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact ((HomologicalComplex.single _ (.up ℤ) 0).map_comp _ _).symm.trans (congrArg _ hs)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (Plus.Q.map_comp _ _).symm.trans (congrArg Plus.Q.map hc)

private def ctu_one : inDegreeZero (ModuleCat.of R R) ⟶
    inDegreeZero ((ModuleCat.restrictScalars.{u} (algebraMap R S)).obj (ModuleCat.of S S)) :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor _ 0).map (baseOne R S))

private theorem ctu_base : Plus.ι.map (Plus.Q.map (ctu_one (R := R) (S := S)) ≫
      Plus.Q.map (ctu_single (ModuleCat.restrictScalars.{u} (algebraMap R S)) (ModuleCat.of S S)) ≫
        (ctu_factors (ModuleCat.restrictScalars.{u} (algebraMap R S))).inv.app (inDegreeZero (ModuleCat.of S S))) = baseClass R S :=
  (Plus.ι.map_comp (Plus.Q.map (ctu_one (R := R) (S := S)))
    (Plus.Q.map (ctu_single (ModuleCat.restrictScalars.{u} (algebraMap R S)) (ModuleCat.of S S)) ≫
      (ctu_factors (ModuleCat.restrictScalars.{u} (algebraMap R S))).inv.app (inDegreeZero (ModuleCat.of S S)))).trans
    (congrArg (Q.map ((CochainComplex.singleFunctor _ 0).map (baseOne R S)) ≫ ·)
      ((Plus.ι.map_comp (Plus.Q.map (ctu_single (ModuleCat.restrictScalars.{u} (algebraMap R S)) (ModuleCat.of S S)))
        ((ctu_factors (ModuleCat.restrictScalars.{u} (algebraMap R S))).inv.app (inDegreeZero (ModuleCat.of S S)))).trans
        (ctu_mapSingle_inv (ModuleCat.restrictScalars.{u} (algebraMap R S)) (ModuleCat.of S S)).symm))

private theorem ctu_plus (ha : ∀ I : Sheaf J (ModuleCat.{u} S), Injective I →
    (globalSections R J).rightAcyclic ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj I))
    (u₀ : ∀ Y, ModuleCat.of R R ⟶ F₀.obj.obj Y)
    (hu : ∀ {Y Y' : Cᵒᵖ} (g : Y ⟶ Y'), u₀ Y ≫ F₀.obj.map g = u₀ Y') :
    sheafUnitClass J F₀ u₀ hu ≫ sectionsMap J F F₀ θ ha =
    (Plus.Q.map (ctu_one (R := R) (S := S)) ≫
      Plus.Q.map (ctu_single (ModuleCat.restrictScalars.{u} (algebraMap R S)) (ModuleCat.of S S)) ≫
        (ctu_factors (ModuleCat.restrictScalars.{u} (algebraMap R S))).inv.app (inDegreeZero (ModuleCat.of S S))) ≫
      (ModuleCat.restrictScalars.{u} (algebraMap R S)).mapDerivedCategoryPlus.map (sheafUnitClass J F w(u₀) hw(u₀, hu)) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ctu_push J F F₀ θ u₀ hu)).trans
    (ctu_zero (sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))) (ModuleCat.restrictScalars.{u} (algebraMap R S)) (globalSections S J) (globalSections R J) (sectionsScalars J) ha _ _ _
      (ctu_sections J F F₀ θ u₀ hu) (sheafUnitComplex J ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj F) v(u₀) hv(u₀, hu)) rfl
      (sheafUnitComplex J F w(u₀) hw(u₀, hu)) rfl _ rfl))

/-- **The map of derived global sections preserves unit classes.** If `u₀` is a compatible family of
sections of `F₀`, then the structure map `R → S` followed by the class of the induced `S`-linear
family of sections of `F` is the class of `u₀` followed by `sectionsMap`. -/
theorem sectionsMap_unit (ha : ∀ I : Sheaf J (ModuleCat.{u} S), Injective I →
    (globalSections R J).rightAcyclic ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj I))
    (u₀ : ∀ Y, ModuleCat.of R R ⟶ F₀.obj.obj Y)
    (hu : ∀ {Y Y' : Cᵒᵖ} (g : Y ⟶ Y'), u₀ Y ≫ F₀.obj.map g = u₀ Y') :
    ((singleFunctorIsoCompQ (ModuleCat.{u} R) 0).hom.app (ModuleCat.of R R) ≫
        Plus.ι.map (sheafUnitClass J F₀ u₀ hu)) ≫ Plus.ι.map (sectionsMap J F F₀ θ ha) =
      baseClass R S ≫ (ModuleCat.restrictScalars.{u} (algebraMap R S)).mapDerivedCategory.map
        ((Plus.singleFunctorιIso (ModuleCat.{u} S) 0).inv.app (ModuleCat.of S S) ≫
          Plus.ι.map ((zeroIso (ModuleCat.of S S)).inv ≫ sheafUnitClass J F w(u₀) hw(u₀, hu))) := by
  have h := (Plus.ι.map_comp _ _).symm.trans ((congrArg Plus.ι.map
    (ctu_plus J F F₀ θ ha u₀ hu)).trans (Plus.ι.map_comp _ _))
  have hz : (Plus.singleFunctorιIso (ModuleCat.{u} S) 0).inv.app (ModuleCat.of S S) ≫
      Plus.ι.map ((zeroIso (ModuleCat.of S S)).inv ≫ sheafUnitClass J F w(u₀) hw(u₀, hu)) =
        Plus.ι.map (sheafUnitClass J F w(u₀) hw(u₀, hu)) :=
    (Category.id_comp _).trans ((Plus.ι.map_comp _ _).trans
      ((congrArg (· ≫ _) (ctu_zeroIso_inv (ModuleCat.of S S))).trans (Category.id_comp _)))
  refine (Category.assoc _ _ _).trans ((Category.id_comp _).trans (h.trans ?_))
  exact (congrArg (· ≫ _) (ctu_base (R := R) (S := S))).trans (congrArg (_ ≫ ·) (congrArg (ModuleCat.restrictScalars.{u} (algebraMap R S)).mapDerivedCategory.map hz.symm))

end Site

end Masullo.ADIV.StringCobar
