module

public import Masullo.Foundations.PrismaticSite.BaseChange

/-!
# Composition of scalar restrictions on derived sections
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits DerivedCategory Opposite TauCeti
open Masullo.Foundations.ChartSite
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

section Composition

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive]
  (U : B ⥤ C) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  (V : C ⥤ D) [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]

private def compPlus :
    U.mapDerivedCategoryPlus ⋙ V.mapDerivedCategoryPlus ≅ (U ⋙ V).mapDerivedCategoryPlus :=
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _ ((U.mapDerivedCategoryCompIso V).app K.obj))
    (by intro K M g; apply ObjectProperty.hom_ext; exact (U.mapDerivedCategoryCompIso V).hom.naturality g.hom)

private theorem compPlus_unit (K : CochainComplex.Plus B) :
    (plusFactors V).inv.app (U.mapCochainComplexPlus.obj K) ≫
      V.mapDerivedCategoryPlus.map ((plusFactors U).inv.app K) ≫
        (compPlus U V).hom.app (Plus.Q.obj K) = (plusFactors (U ⋙ V)).inv.app K := by
  apply ObjectProperty.hom_ext
  change V.mapDerivedCategoryFactors.inv.app ((U.mapHomologicalComplex _).obj K.obj) ≫
    V.mapDerivedCategory.map (U.mapDerivedCategoryFactors.inv.app K.obj) ≫
      (U.mapDerivedCategoryCompIso V).hom.app (Q.obj K.obj) = _
  have hi : (Functor.mapHomologicalComplexCompIso (Iso.refl (U ⋙ V)) (.up ℤ)).hom.app K.obj = 𝟙 _ := by
    ext n : 1
    rfl
  erw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, hi, Q.map_id,
    Category.id_comp, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id_app_assoc]
  rfl

private theorem post_unit (M : CochainComplex.Plus A) :
    ((F ⋙ U) ⋙ V).rightDerivedFunctorPlusUnit.app M ≫
      (postDerived (F ⋙ U) V).app (Plus.Q.obj M) ≫
      V.mapDerivedCategoryPlus.map ((postDerived F U).app (Plus.Q.obj M)) ≫
        (compPlus U V).hom.app (F.rightDerivedFunctorPlus.obj (Plus.Q.obj M)) =
    (F ⋙ U ⋙ V).rightDerivedFunctorPlusUnit.app M ≫ (postDerived F (U ⋙ V)).app (Plus.Q.obj M) := by
  erw [postDerived_unit F (U ⋙ V), ← Category.assoc, postDerived_unit (F ⋙ U) V, Category.assoc,
    ← Functor.map_comp_assoc, postDerived_unit F U, Functor.map_comp, Category.assoc,
    (compPlus U V).hom.naturality, ← Category.assoc _ ((compPlus U V).hom.app _),
    ← Category.assoc, compPlus_unit U V (F.mapCochainComplexPlus.obj M)]

private theorem post_comp (K : CochainComplex.Plus A) :
    (postDerived (F ⋙ U) V).app (Plus.Q.obj K) ≫
      V.mapDerivedCategoryPlus.map ((postDerived F U).app (Plus.Q.obj K)) ≫
        (compPlus U V).hom.app (F.rightDerivedFunctorPlus.obj (Plus.Q.obj K)) =
    (postDerived F (U ⋙ V)).app (Plus.Q.obj K) := by
  let t := postDerived (F ⋙ U) V ≫ Functor.whiskerRight (postDerived F U) V.mapDerivedCategoryPlus ≫
    Functor.whiskerLeft F.rightDerivedFunctorPlus (compPlus U V).hom
  suffices t = postDerived F (U ⋙ V) from NatTrans.congr_app this (Plus.Q.obj K)
  apply Functor.rightDerived_ext _ ((F ⋙ U) ⋙ V).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso A)
  apply NatTrans.ext
  funext M
  dsimp only [t, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  exact post_unit F U V M

end Composition

section Scalars
variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)
  (M : Sheaf J (ModuleCat.{u} T))

local notation:max "gs" A:arg => globalSections A J

private theorem limit_comp :
    Functor.whiskerRight (restrictLimit J S T g).hom (ModuleCat.restrictScalars.{u} f) ≫
      Functor.whiskerLeft (sheafCompose J (ModuleCat.restrictScalars.{u} g)) (restrictLimit J R S f).hom =
    (restrictLimit J R T (g.comp f)).hom := by
  apply NatTrans.ext
  funext X
  apply limit.hom_ext
  intro j
  change (ModuleCat.restrictScalars.{u} f).map (limit.post X.obj (ModuleCat.restrictScalars.{u} g)) ≫
      limit.post (X.obj ⋙ ModuleCat.restrictScalars.{u} g) (ModuleCat.restrictScalars.{u} f) ≫ _ =
    limit.post X.obj (ModuleCat.restrictScalars.{u} (g.comp f)) ≫ _
  erw [limit.post_π, ← Functor.map_comp, limit.post_π, limit.post_π]
  rfl

private theorem resTransfer_comp :
    transferZero (gs T ⋙ ModuleCat.restrictScalars.{u} g ⋙ ModuleCat.restrictScalars.{u} f)
      (gs S ⋙ ModuleCat.restrictScalars.{u} f)
      (sheafCompose J (ModuleCat.restrictScalars.{u} g))
        (Functor.whiskerRight (restrictLimit J S T g).hom (ModuleCat.restrictScalars.{u} f)) (M := M) (𝟙 _) ≫
      resTransfer J R S f ((sheafCompose J (ModuleCat.restrictScalars.{u} g)).obj M) =
        resTransfer J R T (g.comp f) M := by
  unfold resTransfer
  erw [← transferZero_comp, CategoryTheory.Functor.map_id, Category.id_comp, limit_comp]
  rfl

private theorem resSections_comp :
    resSections J R S f ((sheafCompose J (ModuleCat.restrictScalars.{u} g)).obj M) ≫
      (ModuleCat.restrictScalars.{u} f).mapDerivedCategoryPlus.map (resSections J S T g M) ≫
        (compPlus (ModuleCat.restrictScalars.{u} g) (ModuleCat.restrictScalars.{u} f)).hom.app
          ((derivedGlobalSections T J).obj (Plus.Q.obj (inDegreeZero M))) =
    resSections J R T (g.comp f) M := by
  apply (cancel_epi (resTransfer J R T (g.comp f) M)).mp
  unfold resSections
  erw [IsIso.hom_inv_id_assoc, ← resTransfer_comp, Category.assoc, Category.assoc (inv _), IsIso.hom_inv_id_assoc]
  erw [← Category.assoc, transferZero_postDerived (gs T ⋙ ModuleCat.restrictScalars.{u} g) (gs S)
    (sheafCompose J (ModuleCat.restrictScalars.{u} g)) (ModuleCat.restrictScalars.{u} f)
      (restrictLimit J S T g).hom (M := M) (𝟙 _), Category.assoc,
    ← Functor.map_comp_assoc, IsIso.hom_inv_id_assoc, post_comp (gs T)
      (ModuleCat.restrictScalars.{u} g) (ModuleCat.restrictScalars.{u} f) (inDegreeZero M)]
  rfl

private theorem resSections_map {X Y : Sheaf J (ModuleCat.{u} S)} (v : X ⟶ Y) :
    resSections J R S f X ≫ (ModuleCat.restrictScalars.{u} f).mapDerivedCategoryPlus.map
        (transferZero (gs S) (gs S) (𝟭 _) (𝟙 _) (M := X) v) =
      transferZero (gs R) (gs R) (𝟭 _) (𝟙 _) (M := (sheafCompose J
        (ModuleCat.restrictScalars.{u} f)).obj X)
        ((sheafCompose J (ModuleCat.restrictScalars.{u} f)).map v) ≫ resSections J R S f Y := by
  let U := ModuleCat.restrictScalars.{u} f
  let L := sheafCompose J U
  have h : resTransfer J R S f X ≫
      transferZero (gs R) (gs R) (𝟭 _) (𝟙 _) (M := L.obj X) (L.map v) =
      transferZero (gs S ⋙ U) (gs S ⋙ U) (𝟭 _) (Functor.whiskerRight (𝟙 (gs S)) U)
        (M := X) v ≫ resTransfer J R S f Y := by
    unfold resTransfer
    have e : Functor.whiskerRight (𝟙 (gs S)) U = 𝟙 (gs S ⋙ U) :=
      Functor.whiskerRight_id _
    have d : Functor.whiskerLeft L (𝟙 (gs R)) = 𝟙 (L ⋙ gs R) := rfl
    erw [e, ← transferZero_comp, ← transferZero_comp, Category.id_comp, Category.id_comp,
      d, Category.comp_id]
    rfl
  unfold resSections
  apply (cancel_epi (resTransfer J R S f X)).mp
  erw [Category.assoc (inv _), IsIso.hom_inv_id_assoc, ← Category.assoc _ (transferZero _ _ _ _ _),
    h, Category.assoc, IsIso.hom_inv_id_assoc]
  exact (transferZero_postDerived (gs S) (gs S) (𝟭 _) U (𝟙 _) (M := X) v).symm

end Scalars
section Coefficients

variable {C : Type (u+1)} [Category.{u} C] (J : GrothendieckTopology Cᵒᵖ)
  {R S T : Type (u+1)} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)
  {A : C ⥤ ModuleCat.{u+1} R} (B : C ⥤ ModuleCat.{u+1} S) (D : C ⥤ ModuleCat.{u+1} T)
  (v : A ⟶ B ⋙ ModuleCat.restrictScalars.{u+1} f)
  (w : B ⟶ D ⋙ ModuleCat.restrictScalars.{u+1} g) (H : C ⥤ Type u)

local notation "JH" => onElements H J

/-- Composition of coefficient maps after sheafification, with the action
on the target restricted along the composite ring homomorphism. -/
theorem scalarCoeff_comp :
    scalarCoeff J R S f B v H ≫ (sheafCompose JH (ModuleCat.restrictScalars.{u+1} f)).map (scalarCoeff J S T g D w H) =
      scalarCoeff J R T (g.comp f) D (v ≫ Functor.whiskerRight w (ModuleCat.restrictScalars.{u+1} f)) H := by
  apply ObjectProperty.hom_ext
  apply sheafify_hom_ext _ _ _
    ((sheafCompose JH (ModuleCat.restrictScalars.{u+1} (g.comp f))).obj (onTests J T D H)).property
  change toSheafify JH ((forgetPoint H).leftOp ⋙ A) ≫
    (scalarCoeff J R S f B v H).hom ≫
      Functor.whiskerRight (scalarCoeff J S T g D w H).hom (ModuleCat.restrictScalars.{u+1} f) =
    _ ≫ (scalarCoeff J R T (g.comp f) D (v ≫ Functor.whiskerRight w (ModuleCat.restrictScalars.{u+1} f)) H).hom
  erw [← Category.assoc, scalarCoeff_unit, Category.assoc, ← Functor.whiskerRight_comp,
    scalarCoeff_unit, scalarCoeff_unit]
  erw [Functor.whiskerRight_comp, Functor.whiskerLeft_comp, Category.assoc]
  rfl

private theorem scalarSectionsPlus_comp :
    scalarSections J R S f B v H ≫
      (ModuleCat.restrictScalars.{u+1} f).mapDerivedCategoryPlus.map (scalarSections J S T g D w H) ≫
      (compPlus (ModuleCat.restrictScalars.{u+1} g) (ModuleCat.restrictScalars.{u+1} f)).hom.app
        ((derivedGlobalSections T JH).obj (Plus.Q.obj (inDegreeZero (onTests J T D H)))) =
    scalarSections J R T (g.comp f) D (v ≫ Functor.whiskerRight w (ModuleCat.restrictScalars.{u+1} f)) H := by
  unfold scalarSections
  let U := (ModuleCat.restrictScalars.{u+1} f).mapDerivedCategoryPlus
  let a := transferZero (globalSections R JH) (globalSections R JH) (𝟭 _) (𝟙 _)
    (M := onTests J R A H) (scalarCoeff J R S f B v H)
  let b := transferZero (globalSections S JH) (globalSections S JH) (𝟭 _) (𝟙 _)
    (M := onTests J S B H) (scalarCoeff J S T g D w H)
  erw [U.map_comp b, Category.assoc a, Category.assoc (U.map b),
    ← Category.assoc (resSections JH R S f _) (U.map b), resSections_map JH f (scalarCoeff J S T g D w H),
    Category.assoc _ (resSections JH R S f _), resSections_comp JH f g (onTests J T D H),
    ← Category.assoc a]
  erw [← transferZero_comp, Category.id_comp, CategoryTheory.Functor.id_map, scalarCoeff_comp]
  rfl

/-- The composite of the two semilinear maps, identified by the canonical
comparison for the two exact functors of restriction of scalars. -/
theorem scalarSections_comp :
    Plus.ι.map (scalarSections J R S f B v H) ≫
      (ModuleCat.restrictScalars.{u+1} f).mapDerivedCategory.map
        (Plus.ι.map (scalarSections J S T g D w H)) ≫
      (Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{u+1} g)
        (ModuleCat.restrictScalars.{u+1} f)).hom.app
          (Plus.ι.obj ((derivedGlobalSections T JH).obj (Plus.Q.obj (inDegreeZero (onTests J T D H))))) =
    Plus.ι.map (scalarSections J R T (g.comp f) D
      (v ≫ Functor.whiskerRight w (ModuleCat.restrictScalars.{u+1} f)) H) := by
  let c := (compPlus (ModuleCat.restrictScalars.{u+1} g) (ModuleCat.restrictScalars.{u+1} f)).hom.app
    ((derivedGlobalSections T JH).obj (Plus.Q.obj (inDegreeZero (onTests J T D H))))
  let t := (ModuleCat.restrictScalars.{u+1} f).mapDerivedCategoryPlus.map (scalarSections J S T g D w H)
  refine (Plus.ι.map_comp (scalarSections J R S f B v H) (t ≫ c) |>.trans ?_).symm.trans ?_
  · rw [Plus.ι.map_comp]
    rfl
  apply congrArg (Plus.ι.map ·)
  exact scalarSectionsPlus_comp J f g B D v w H

end Coefficients
end Masullo.Foundations.PrismaticSite
