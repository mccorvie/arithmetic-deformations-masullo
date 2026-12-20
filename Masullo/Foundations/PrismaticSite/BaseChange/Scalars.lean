module

public import Masullo.Foundations.PrismaticSite.BaseChange.Restriction
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Sites.Adjunction
import StacksFrontier.Algebra.Category.ModuleCat.ExtendScalarsFromInt
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.InjectiveModuleGlobalSections
import TauCeti.RingTheory.Prismatic.QDeRham
import StacksFrontier.Homology.Tor.Presentation
import TauCeti.RingTheory.Prismatic.Crystalline

/-!
# Scalar restriction on bounded below derived sections

We compare the derived functors through the right derived functor of
sections followed by scalar restriction. The comparison commutes with
restriction of the points of a test. The ring map can be nonflat.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite
attribute [local instance] HasDerivedCategory.standard

universe u

section DerivedScalars

open DerivedCategory
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D E E' : Type*} [Category* C] [Category* D] [Category* E] [Category* E']
  [Abelian C] [Abelian D] [Abelian E] [Abelian E'] [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ E) (G : D ⥤ E) (L : C ⥤ D) [F.Additive] [G.Additive] [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (U : E ⥤ E') [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- The comparison between applying an exact functor before and after localization. -/
@[expose] def plusFactors :
    Plus.Q ⋙ U.mapDerivedCategoryPlus ≅ U.mapCochainComplexPlus ⋙ Plus.Q :=
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _ (U.mapDerivedCategoryFactors.app K.obj))
    (by intro K M g; apply ObjectProperty.hom_ext; exact U.mapDerivedCategoryFactors.hom.naturality g.hom)

/-- Postcompose the derived unit by an exact functor. -/
@[expose] def postDerived :
    (F ⋙ U).rightDerivedFunctorPlus ⟶ F.rightDerivedFunctorPlus ⋙ U.mapDerivedCategoryPlus :=
  (F ⋙ U).rightDerivedFunctorPlus.rightDerivedDesc (F ⋙ U).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso C) _
    (Functor.whiskerLeft F.mapCochainComplexPlus (plusFactors U).inv ≫
      Functor.whiskerRight F.rightDerivedFunctorPlusUnit U.mapDerivedCategoryPlus)

theorem postDerived_unit (K : CochainComplex.Plus C) :
    (F ⋙ U).rightDerivedFunctorPlusUnit.app K ≫ (postDerived F U).app (Plus.Q.obj K) =
      (plusFactors U).inv.app (F.mapCochainComplexPlus.obj K) ≫
        U.mapDerivedCategoryPlus.map (F.rightDerivedFunctorPlusUnit.app K) :=
  congrArg (fun t => t.app K)
    ((F ⋙ U).rightDerivedFunctorPlus.rightDerived_fac (F ⋙ U).rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso C) (F.rightDerivedFunctorPlus ⋙ U.mapDerivedCategoryPlus)
      (Functor.whiskerLeft F.mapCochainComplexPlus (plusFactors U).inv ≫
        Functor.whiskerRight F.rightDerivedFunctorPlusUnit U.mapDerivedCategoryPlus))

theorem transfer_postDerived (t : F ⟶ L ⋙ G) (K : CochainComplex.Plus C) :
    (transfer (F ⋙ U) (G ⋙ U) L (Functor.whiskerRight t U)).app K ≫
        (postDerived G U).app (Plus.Q.obj (L.mapCochainComplexPlus.obj K)) =
      (postDerived F U).app (Plus.Q.obj K) ≫
        U.mapDerivedCategoryPlus.map ((transfer F G L t).app K) := by
  let T := transfer (F ⋙ U) (G ⋙ U) L (Functor.whiskerRight t U)
  let s := T ≫ Functor.whiskerLeft (L.mapCochainComplexPlus ⋙ Plus.Q) (postDerived G U)
  let r := Functor.whiskerLeft Plus.Q (postDerived F U) ≫
    Functor.whiskerRight (transfer F G L t) U.mapDerivedCategoryPlus
  suffices s = r from congrArg (fun a => a.app K) this
  apply NatTrans.ext
  funext M
  obtain ⟨n, hn⟩ := M.property
  have : M.obj.IsStrictlyGE n := hn
  obtain ⟨I, -, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective M n
  have := transfer_inverts G L i hi
  let V := (L.mapCochainComplexPlus ⋙ Plus.Q ⋙ G.rightDerivedFunctorPlus) ⋙ U.mapDerivedCategoryPlus
  have : IsIso (V.map i) := U.mapDerivedCategoryPlus.map_isIso _
  erw [← cancel_mono (V.map i), ← s.naturality, ← r.naturality]
  apply congrArg (_ ≫ ·)
  apply (cancel_epi ((F ⋙ U).rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj I))).mp
  dsimp only [s, r, T, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj]
  erw [← Category.assoc, transfer_unit, Category.assoc, postDerived_unit,
    ← Category.assoc ((F ⋙ U).rightDerivedFunctorPlusUnit.app _), postDerived_unit,
    Category.assoc, ← Functor.map_comp, transfer_unit,
    Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) ((plusFactors U).inv.naturality (t.mapCochainComplexPlus.app _))

theorem transferZero_postDerived (t : F ⟶ L ⋙ G) {M : C} {N : D} (v : L.obj M ⟶ N) :
    transferZero (F ⋙ U) (G ⋙ U) L (Functor.whiskerRight t U) v ≫
        (postDerived G U).app (Plus.Q.obj (inDegreeZero N)) =
      (postDerived F U).app (Plus.Q.obj (inDegreeZero M)) ≫
        U.mapDerivedCategoryPlus.map (transferZero F G L t v) := by
  unfold transferZero
  rw [Category.assoc, (postDerived G U).naturality, ← Category.assoc, transfer_postDerived,
    Category.assoc, Functor.map_comp]
  rfl

theorem acyclicUnit (K : CochainComplex.Plus D) (hK : ∀ n, G.rightAcyclic (K.obj.X n)) :
    IsIso (G.rightDerivedFunctorPlusUnit.app K) := by
  have := Functor.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic G
    ((HomotopyCategory.Plus.quotient D).obj K) hK
  -- Factor through the homotopy-category unit and use uniqueness of the derived functor.
  let a : G.mapCochainComplexPlus ⋙ Plus.Q ⟶ Plus.Q ⋙ G.rightDerivedFunctorPlus :=
    Functor.whiskerLeft _ (Plus.quotientCompQhIso E).inv ≫
      Functor.whiskerRight G.quotientCompMapHomotopyCategoryPlusIso.inv Plus.Qh ≫
      Functor.whiskerLeft (HomotopyCategory.Plus.quotient D) G.rightDerivedFunctorPlusUnith ≫
      Functor.whiskerRight (Plus.quotientCompQhIso D).hom G.rightDerivedFunctorPlus
  have ha : G.rightDerivedFunctorPlus.IsRightDerivedFunctor a (CochainComplex.Plus.quasiIso D) := by
    apply (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus G).isRightDerivedFunctor_of_isIso
    dsimp [a]
    infer_instance
  let b := G.rightDerivedFunctorPlus.rightDerivedDesc G.rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso D) _ a
  have hb : IsIso b :=
    (G.rightDerivedFunctorPlus.isRightDerivedFunctor_iff_isIso_rightDerivedDesc
      G.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso D) _ a).mp ha
  have h : G.rightDerivedFunctorPlusUnit ≫ Functor.whiskerLeft Plus.Q b = a :=
    G.rightDerivedFunctorPlus.rightDerived_fac _ _ _ _
  rw [← isIso_comp_right_iff _ (b.app (Plus.Q.obj K)),
    show G.rightDerivedFunctorPlusUnit.app K ≫ b.app (Plus.Q.obj K) = a.app K from
      congrArg (fun t => t.app K) h]
  dsimp only [a, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  infer_instance

theorem transfer_iso (e : F ≅ L ⋙ G)
    (ha : ∀ I, Injective I → G.rightAcyclic (L.obj I)) (K : CochainComplex.Plus C) :
    IsIso ((transfer F G L e.hom).app K) := by
  obtain ⟨n, hn⟩ := K.property
  have : K.obj.IsStrictlyGE n := hn
  obtain ⟨I, -, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  have hI : IsIso (G.rightDerivedFunctorPlusUnit.app (L.mapCochainComplexPlus.obj J)) := by
    exact acyclicUnit G _ (fun k => ha (I.obj.X k).obj (I.obj.X k).property)
  have ht : IsIso ((transfer F G L e.hom).app J) := by
    rw [← isIso_comp_left_iff (F.rightDerivedFunctorPlusUnit.app J), transfer_unit]
    have he : IsIso (e.hom.mapCochainComplexPlus.app J) := by
      let i : F.mapCochainComplexPlus.obj J ≅ (L ⋙ G).mapCochainComplexPlus.obj J :=
        ObjectProperty.isoMk _ ((NatIso.mapHomologicalComplex e (.up ℤ)).app J.obj)
      exact i.isIso_hom
    exact IsIso.comp_isIso' (Plus.Q.map_isIso _) hI
  have := transfer_inverts G L i hi
  have : IsIso (Plus.Q.map i) := Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso C) i hi
  rw [← isIso_comp_right_iff _ ((L.mapCochainComplexPlus ⋙ Plus.Q ⋙
    G.rightDerivedFunctorPlus).map i), ← NatTrans.naturality]
  exact IsIso.comp_isIso' (F.rightDerivedFunctorPlus.map_isIso (Plus.Q.map i)) ht

end DerivedScalars

section ScalarRestriction

-- We need the two-ring variant of Basic.twistAcyclic. The abelian
-- acyclicity and exactness helpers of that proof are private to Basic.
open Stacks.Cohomology

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  (R : Type u) [CommRing R] (S : Type u) [CommRing S] (σ : R →+* S)

local instance instEnoughAbBaseChange : EnoughInjectives (Sheaf J AddCommGrpCat.{u}) :=
  letI := Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u} J AddCommGrpCat.{u}
  inferInstance

private theorem instGammaAddBaseChange : (Sheaf.Γ J AddCommGrpCat.{u}).Additive :=
  GlobalSections.additive_Γ.{u} J

attribute [local instance] instGammaAddBaseChange

private theorem abAcyclic (I : Sheaf J (ModuleCat.{u} R)) [Injective I] :
    (Sheaf.Γ J AddCommGrpCat.{u}).rightAcyclic
      ((sheafCompose J (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj I) := by
  -- Use the torsion-free resolving class of abelian sheaves (Stacks, Tag 03FD).
  refine GlobalSections.rightAcyclic_Γ_of_ext_eq_zero.{_,_,u} J _ fun n e =>
    ModuleSheafCohomology.ext_eq_zero_of_adjunction _ _
      (Sheaf.adjunction J (ModuleCat.extendScalarsFromIntAdj.{u} R))
      (fun M => ∀ V, Module.IsTorsionFree ℤ (M.obj.obj V))
      (fun f _ h => ModuleSheafCohomology.isTorsionFree_of_mono J f h)
      (ModuleSheafCohomology.exists_isTorsionFree_epi J) ?_ I n _
      (ModuleSheafCohomology.isTorsionFree_sheafify J _
        (fun _ => (Module.Flat.isTorsionFree : Module.IsTorsionFree ℤ (ULift.{u} ℤ)))) e
  intro S hS hfree
  have := hS.mono_f
  let L := ModuleCat.extendScalarsFromInt.{u} R
  have hmono (V : Cᵒᵖ) : Mono ((Functor.whiskerRight S.f.hom L).app V) := by
    let E := sheafToPresheaf J AddCommGrpCat.{u} ⋙ (evaluation _ _).obj V
    obtain ⟨he, hm⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp
      inferInstance S hS
    have : Module.IsTorsionFree ℤ (S.map E).X₃ := hfree V
    have : Mono (S.map E).f := hm
    exact ModuleCat.mono_extendScalarsFromInt_map R (S.map E) he
  have := NatTrans.mono_of_mono_app (Functor.whiskerRight S.f.hom L)
  exact Functor.map_mono (presheafToSheaf J _) (Functor.whiskerRight S.f.hom L)

private theorem forgetColimits :
    PreservesFiniteColimits (sheafCompose J (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})) := by
  let U := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let adj := (ModuleCat.restrictCoextendScalarsAdj.{u} (Int.castRingHom R)).comp
    (Adjunction.ofIsLeftAdjoint (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}))
  let e : Sheaf.composeAndSheafify J U ≅ sheafCompose J U :=
    Functor.isoWhiskerLeft (sheafCompose J U)
      (asIso (sheafificationAdjunction J AddCommGrpCat.{u}).counit)
  have := ((Sheaf.adjunction J adj).ofNatIsoLeft e).isLeftAdjoint
  infer_instance

/-- Restriction of scalars carries injective sheaves to sheaves acyclic for sections. -/
theorem baseChangeAcyclic (I : Sheaf J (ModuleCat.{u} S)) (h : Injective I) :
    (globalSections R J).rightAcyclic
      ((sheafCompose J (ModuleCat.restrictScalars.{u} σ)).obj I) := by
  let V := sheafCompose J (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  let G := Sheaf.Γ J AddCommGrpCat.{u}
  have : V.IsRightAdjoint :=
    (Sheaf.adjunction J (ModuleCat.extendScalarsFromIntAdj.{u} R)).isRightAdjoint
  have : PreservesFiniteColimits V := forgetColimits J R
  refine (globalSections R J).le_rightAcyclic (fun M => G.rightAcyclic (V.obj M))
    (fun M => ⟨Injective.under M, abAcyclic J R _, Injective.ι M, inferInstance⟩)
    ?_ _ (abAcyclic J S I)
  intro L hL h₁ h₂
  obtain ⟨h₃, hm⟩ := (G.rightAcyclic_and_shortExact_map_of_shortExact (L.map V)
    (hL.map_of_exact V)).2.1 h₁ h₂
  let U := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let e : V ⋙ G ≅ globalSections R J ⋙ U :=
    Functor.isoWhiskerLeft V (Sheaf.ΓNatIsoLim J _) ≪≫
      Functor.isoWhiskerLeft (sheafToPresheaf J _) (preservesLimitNatIso U).symm
  exact ⟨h₃, ShortExact.reflects_shortExact_of_faithful U
    (ShortComplex.shortExact_of_iso (L.mapNatIso e) hm)⟩

instance instRestrictAdditiveBaseChange :
    (sheafCompose J (ModuleCat.restrictScalars.{u} σ)).Additive where
  map_add := by intros; rfl

instance instRestrictLimitsBaseChange :
    PreservesFiniteLimits (sheafCompose J (ModuleCat.restrictScalars.{u} σ)) := by
  have := (Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj.{u} σ)).isRightAdjoint
  infer_instance

instance instRestrictColimitsBaseChange :
    PreservesFiniteColimits (sheafCompose J (ModuleCat.restrictScalars.{u} σ)) := by
  let U := ModuleCat.restrictScalars.{u} σ
  let e : Sheaf.composeAndSheafify J U ≅ sheafCompose J U :=
    Functor.isoWhiskerLeft (sheafCompose J U)
      (asIso (sheafificationAdjunction J (ModuleCat.{u} R)).counit)
  have := ((Sheaf.adjunction J (ModuleCat.restrictCoextendScalarsAdj.{u} σ)).ofNatIsoLeft e).isLeftAdjoint
  infer_instance

/-- Restriction of scalars on the limit of a sheaf of modules. -/
@[expose] def restrictLimit : globalSections S J ⋙ (ModuleCat.restrictScalars.{u} σ) ≅
    sheafCompose J (ModuleCat.restrictScalars.{u} σ) ⋙ globalSections R J :=
  Functor.isoWhiskerLeft (sheafToPresheaf J _) (preservesLimitNatIso (ModuleCat.restrictScalars.{u} σ))

open DerivedCategory

/-- First restrict scalars on the section functor, then derive. -/
@[expose] def sectionsRes (M : Sheaf J (ModuleCat.{u} S)) :=
  (globalSections S J ⋙ (ModuleCat.restrictScalars.{u} σ)).rightDerivedFunctorPlus.obj (Plus.Q.obj (inDegreeZero M))

/-- Restriction on sheaves computes the derived functor of restricted sections. -/
@[expose] def resTransfer (M : Sheaf J (ModuleCat.{u} S)) :
    sectionsRes J R S σ M ⟶
      (derivedGlobalSections R J).obj
      (Plus.Q.obj (inDegreeZero ((sheafCompose J (ModuleCat.restrictScalars.{u} σ)).obj M))) :=
  transferZero _ _ (sheafCompose J (ModuleCat.restrictScalars.{u} σ)) (restrictLimit J R S σ).hom (M := M) (𝟙 _)

instance instIsoResTransfer (M : Sheaf J (ModuleCat.{u} S)) :
    IsIso (resTransfer J R S σ M) := by
  have := transfer_iso _ _ (sheafCompose J (ModuleCat.restrictScalars.{u} σ)) (restrictLimit J R S σ)
    (baseChangeAcyclic J R S σ) (inDegreeZero M)
  let L := sheafCompose J (ModuleCat.restrictScalars.{u} σ)
  have h : IsIso (singleMap L (M := M) (𝟙 _)) := by
    let i : L.mapCochainComplexPlus.obj (inDegreeZero M) ≅ inDegreeZero (L.obj M) :=
      ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).app M)
    have he : singleMap L (M := M) (𝟙 _) = i.hom := by
      apply ObjectProperty.hom_ext
      dsimp only [singleMap]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    rw [he]
    infer_instance
  unfold resTransfer transferZero
  exact IsIso.comp_isIso' this ((derivedGlobalSections R J).map_isIso (Plus.Q.map _))

/-- Scalar comparison on derived sections, with its direction fixed by the units. -/
@[expose] def resSections (M : Sheaf J (ModuleCat.{u} S)) :
    (derivedGlobalSections R J).obj
      (Plus.Q.obj (inDegreeZero ((sheafCompose J (ModuleCat.restrictScalars.{u} σ)).obj M))) ⟶
      (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.obj
        ((derivedGlobalSections S J).obj (Plus.Q.obj (inDegreeZero M))) :=
  inv (resTransfer J R S σ M) ≫ (postDerived (globalSections S J) (ModuleCat.restrictScalars.{u} σ)).app _

end ScalarRestriction

section Naturality

open DerivedCategory
variable {C : Type (u+1)} [Category.{u} C] (J : GrothendieckTopology Cᵒᵖ)
  (R S : Type (u+1)) [CommRing R] [CommRing S] (σ : R →+* S)
  {F G : C ⥤ Type u} (η : F ⟶ G)
  {M : Sheaf (onElements G J) (ModuleCat.{u+1} S)} {N : Sheaf (onElements F J) (ModuleCat.{u+1} S)}
  (v : (restrictPoints J S η).obj M ⟶ N)

theorem resTransfer_square :
    resTransfer (onElements G J) R S σ M ≫ transferZero _ _ (restrictPoints J R η)
        (restrictSections J R η)
        (M := (sheafCompose (onElements G J) (ModuleCat.restrictScalars.{u+1} σ)).obj M)
        ((sheafCompose (onElements F J) (ModuleCat.restrictScalars.{u+1} σ)).map v) =
      transferZero (globalSections S (onElements G J) ⋙ (ModuleCat.restrictScalars.{u+1} σ))
        (globalSections S (onElements F J) ⋙ (ModuleCat.restrictScalars.{u+1} σ))
        (restrictPoints J S η) (Functor.whiskerRight (restrictSections J S η) (ModuleCat.restrictScalars.{u+1} σ)) v ≫
      resTransfer (onElements F J) R S σ N := by
  have e : (restrictLimit (onElements G J) R S σ).hom ≫
        Functor.whiskerLeft (sheafCompose (onElements G J) (ModuleCat.restrictScalars.{u+1} σ))
        (restrictSections J R η) =
      Functor.whiskerRight (restrictSections J S η) (ModuleCat.restrictScalars.{u+1} σ) ≫
        Functor.whiskerLeft (restrictPoints J S η) (restrictLimit (onElements F J) R S σ).hom := by
    apply NatTrans.ext
    funext X
    exact (limit.pre_post (onPoints η).op X.obj (ModuleCat.restrictScalars.{u+1} σ)).symm
  unfold resTransfer
  erw [← transferZero_comp, ← transferZero_comp, e, CategoryTheory.Functor.map_id,
    Category.id_comp]
  rfl

theorem resSections_square :
    transferZero _ _ (restrictPoints J R η) (restrictSections J R η)
        (M := (sheafCompose (onElements G J) (ModuleCat.restrictScalars.{u+1} σ)).obj M)
        ((sheafCompose (onElements F J) (ModuleCat.restrictScalars.{u+1} σ)).map v) ≫
      resSections (onElements F J) R S σ N =
    resSections (onElements G J) R S σ M ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategoryPlus.map
      (transferZero _ _ (restrictPoints J S η) (restrictSections J S η) v) := by
  unfold resSections
  apply (cancel_epi (resTransfer (onElements G J) R S σ M)).mp
  erw [← Category.assoc, resTransfer_square J R S σ η v, Category.assoc,
    IsIso.hom_inv_id_assoc, Category.assoc (inv _), IsIso.hom_inv_id_assoc]
  exact transferZero_postDerived _ _ _ _ _ _

variable (B : C ⥤ ModuleCat.{u+1} S) {D : C ⥤ ModuleCat.{u+1} R}
  (τ : D ⟶ B ⋙ ModuleCat.restrictScalars.{u+1} σ)

/-- Extend the coefficient map uniquely through sheafification. -/
@[expose] def scalarCoeff (F : C ⥤ Type u) :
    onTests J R D F ⟶
      (sheafCompose (onElements F J) (ModuleCat.restrictScalars.{u+1} σ)).obj (onTests J S B F) :=
  ObjectProperty.homMk (sheafifyLift (onElements F J)
    (Functor.whiskerLeft (forgetPoint F).leftOp τ ≫
        Functor.whiskerRight (toSheafify (onElements F J) ((forgetPoint F).leftOp ⋙ B))
          (ModuleCat.restrictScalars.{u+1} σ))
    ((sheafCompose (onElements F J) (ModuleCat.restrictScalars.{u+1} σ)).obj (onTests J S B F)).property)

theorem scalarCoeff_unit (F : C ⥤ Type u) :
    toSheafify (onElements F J) ((forgetPoint F).leftOp ⋙ D) ≫
      (scalarCoeff J R S σ B τ F).hom =
      Functor.whiskerLeft (forgetPoint F).leftOp τ ≫
        Functor.whiskerRight (toSheafify (onElements F J) ((forgetPoint F).leftOp ⋙ B))
          (ModuleCat.restrictScalars.{u+1} σ) :=
  toSheafify_sheafifyLift _ _ _

private theorem pasteRight {I E E' : Type*} [Category* I] [Category* E] [Category* E']
    (V : E ⥤ E') {A A' : I ⥤ E'} {M N T : I ⥤ E}
    (u : A ⟶ A') (v : A' ⟶ N ⋙ V) (d : A ⟶ M ⋙ V)
    (a : M ⟶ N) (b : N ⟶ T) (c : M ⟶ T)
    (h : u ≫ v = d ≫ Functor.whiskerRight a V) (k : a ≫ b = c) :
    u ≫ v ≫ Functor.whiskerRight b V = d ≫ Functor.whiskerRight c V := by
  rw [← Category.assoc, h, Category.assoc, ← Functor.whiskerRight_comp, k]

theorem scalarCoeff_square :
    (restrictCoefficients J R η D).hom ≫ scalarCoeff J R S σ B τ F =
      (restrictPoints J R η).map (scalarCoeff J R S σ B τ G) ≫
        (sheafCompose (onElements F J) (ModuleCat.restrictScalars.{u+1} σ)).map (restrictCoefficients J S η B).hom := by
  let a := restrictCoefficients J R η D
  let b := (sheafCompose (onElements F J) (ModuleCat.restrictScalars.{u+1} σ)).mapIso (restrictCoefficients J S η B)
  suffices scalarCoeff J R S σ B τ F ≫ b.inv =
      a.inv ≫ (restrictPoints J R η).map (scalarCoeff J R S σ B τ G) by
    change a.hom ≫ _ = _ ≫ b.hom
    erw [← cancel_mono b.inv, Category.assoc, this, a.hom_inv_id_assoc,
      Category.assoc, b.hom_inv_id, Category.comp_id]
  apply ObjectProperty.hom_ext
  apply sheafify_hom_ext _ _ _
    ((sheafCompose (onElements F J) (ModuleCat.restrictScalars.{u+1} σ)).obj
      ((restrictPoints J S η).obj (onTests J S B G))).property
  change toSheafify (onElements F J) ((forgetPoint F).leftOp ⋙ D) ≫
      (scalarCoeff J R S σ B τ F).hom ≫
        Functor.whiskerRight (restrictCoefficients J S η B).inv.hom (ModuleCat.restrictScalars.{u+1} σ) =
    _ ≫ (restrictCoefficients J R η D).inv.hom ≫
      Functor.whiskerLeft (onPoints η).op (scalarCoeff J R S σ B τ G).hom
  exact (pasteRight (ModuleCat.restrictScalars.{u+1} σ) _ _ _ _ _ _
    (scalarCoeff_unit J R S σ B τ F) (restrictCoefficients_unit J S η B)).trans
      (pasteCoeff (onPoints η).op _ _ _ _ _
        (restrictCoefficients_unit J R η D) (scalarCoeff_unit J R S σ B τ G)).symm

/-- Map on derived sections of the sheafified system with coefficients restricted. -/
@[expose] def scalarSections (F : C ⥤ Type u) :
    (derivedGlobalSections R (onElements F J)).obj (Plus.Q.obj (inDegreeZero (onTests J R D F))) ⟶
    (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategoryPlus.obj
      ((derivedGlobalSections S (onElements F J)).obj (Plus.Q.obj (inDegreeZero (onTests J S B F)))) :=
  transferZero (globalSections R (onElements F J)) (globalSections R (onElements F J)) (𝟭 _) (𝟙 _)
      (M := onTests J R D F) (scalarCoeff J R S σ B τ F) ≫
    resSections (onElements F J) R S σ _

theorem scalarSections_natural :
    pullSections J R η D ≫ scalarSections J R S σ B τ F =
      scalarSections J R S σ B τ G ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategoryPlus.map (pullSections J S η B) := by
  unfold scalarSections pullSections
  erw [Category.assoc _ (resSections (onElements G J) R S σ _), ← resSections_square J R S σ η,
    ← Category.assoc, ← Category.assoc _ _ (resSections (onElements F J) R S σ _)]
  apply congrArg (· ≫ _)
  erw [← transferZero_comp, ← transferZero_comp, CategoryTheory.Functor.id_map,
    scalarCoeff_square, Category.id_comp]
  have e : Functor.whiskerLeft (restrictPoints J R η) (𝟙 (globalSections R (onElements F J))) =
      𝟙 (restrictPoints J R η ⋙ globalSections R (onElements F J)) := rfl
  erw [e, Category.comp_id]
  rfl

end Naturality

end Masullo.Foundations.PrismaticSite
