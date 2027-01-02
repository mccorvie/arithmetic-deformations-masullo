module

public import Masullo.Foundations.PrismaticSite.EtaleDirectImage
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective

public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Testing the derived unit on an injective model
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite DerivedCategory

attribute [local instance] HasDerivedCategory.standard

variable {B D E : Type*} [Category* B] [Category* D] [Category* E]
    [Abelian B] [Abelian D] [Abelian E]
    {L : B ⥤ D} {U : D ⥤ B} [L.Additive] [U.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [TauCeti.HasKInjectiveResolutions D] (a : L ⊣ U)
    (F : B ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem derivedUnit_app (K : HomotopyCategory B (.up ℤ)) :
    (derivedReflection a).unit.app (DerivedCategory.Qh.obj K) ≫
        U.rightDerivedFunctor.map (L.mapDerivedCategoryFactorsh.hom.app K) =
      DerivedCategory.Qh.map ((a.mapHomotopyCategory (.up ℤ)).unit.app K) ≫
        U.rightDerivedFunctorUnith.app ((L.mapHomotopyCategory (.up ℤ)).obj K) := by
  have : L.mapDerivedCategory.IsLeftDerivedFunctor L.mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso B (.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ L.mapDerivedCategoryFactorsh
  have : (L.mapDerivedCategory ⋙ U.rightDerivedFunctor).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫
        Functor.whiskerRight L.mapDerivedCategoryFactorsh.hom U.rightDerivedFunctor)
      (HomotopyCategory.quasiIso B (.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight L.mapDerivedCategoryFactorsh U.rightDerivedFunctor)
  exact (a.mapHomotopyCategory (.up ℤ)).derivedη_fac_app (HomotopyCategory.quasiIso B (.up ℤ))
    L.mapDerivedCategoryFactorsh.hom U.rightDerivedFunctorUnith K

private theorem map_unit (K : HomotopyCategory B (.up ℤ))
    (h : ∀ n, IsIso (F.map (a.unit.app (K.as.X n)))) :
    IsIso (F.mapDerivedCategory.map
      (Qh.map ((a.mapHomotopyCategory (.up ℤ)).unit.app K))) := by
  let f := (NatTrans.mapHomologicalComplex a.unit (.up ℤ)).app K.as
  have (n : ℤ) : IsIso (((F.mapHomologicalComplex (.up ℤ)).map f).f n) := h n
  have := HomologicalComplex.Hom.isIso_of_components ((F.mapHomologicalComplex (.up ℤ)).map f)
  have hf : IsIso (F.mapDerivedCategory.map (Q.map f)) :=
    (NatIso.isIso_map_iff F.mapDerivedCategoryFactors f).mpr (Q.map_isIso _)
  rw [Adjunction.mapHomotopyCategory_unit_app]
  exact (NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (quotientCompQhIso B) F.mapDerivedCategory) f).mpr hf

private theorem derived_homotopy (K : HomotopyCategory B (.up ℤ))
    [CochainComplex.IsKInjective ((L.mapHomotopyCategory (.up ℤ)).obj K).as]
    (h : ∀ n, IsIso (F.map (a.unit.app (K.as.X n)))) :
    IsIso (F.mapDerivedCategory.map ((derivedReflection a).unit.app (Qh.obj K))) := by
  have he := map_unit a F K h
  have hi : IsIso (F.mapDerivedCategory.map ((derivedReflection a).unit.app (Qh.obj K)) ≫
      F.mapDerivedCategory.map (U.rightDerivedFunctor.map
        (L.mapDerivedCategoryFactorsh.hom.app K))) := by
    rw [← CategoryTheory.Functor.map_comp, derivedUnit_app, CategoryTheory.Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (F.mapDerivedCategory.map (U.rightDerivedFunctor.map (L.mapDerivedCategoryFactorsh.hom.app K)))

theorem unit_congr {R S : Type*} [Category* R] [Category* S] {G : R ⥤ R}
    (e : 𝟭 R ⟶ G) (T : R ⥤ S) {X Y : R} (i : X ≅ Y)
    (h : IsIso (T.map (e.app Y))) : IsIso (T.map (e.app X)) := by
  have hv : IsIso (T.map (e.app X) ≫ T.map (G.map i.hom)) := by
    rw [← CategoryTheory.Functor.map_comp, ← e.naturality, CategoryTheory.Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (T.map (G.map i.hom))

theorem derived_complex (K : CochainComplex B ℤ)
    [CochainComplex.IsKInjective ((L.mapHomologicalComplex (.up ℤ)).obj K)]
    (h : ∀ n, IsIso (F.map (a.unit.app (K.X n)))) :
    IsIso (F.mapDerivedCategory.map ((derivedReflection a).unit.app (Q.obj K))) := by
  apply unit_congr (derivedReflection a).unit _ ((quotientCompQhIso B).app K).symm
  have : CochainComplex.IsKInjective ((L.mapHomotopyCategory (.up ℤ)).obj
      ((HomotopyCategory.quotient B _).obj K)).as :=
    inferInstanceAs (CochainComplex.IsKInjective ((L.mapHomologicalComplex (.up ℤ)).obj K))
  exact derived_homotopy a F ((HomotopyCategory.quotient B _).obj K) h

variable {S : Type*} [Category* S] [Abelian S] [TauCeti.HasKInjectiveResolutions S]
    (G : S ⥤ B) [G.Additive]

theorem derived_inclusion (Z : S) (I : InjectiveResolution Z)
    (hi : ∀ T : S, Injective T → Injective (L.obj (G.obj T)))
    (hu : ∀ T : S, Injective T → IsIso (F.map (a.unit.app (G.obj T)))) :
    IsIso (F.mapDerivedCategory.map ((derivedReflection a).unit.app
      (G.rightDerivedFunctor.obj ((singleFunctor S 0).obj Z)))) := by
  have : I.cochainComplex.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  let e := G.rightDerivedFunctor.mapIso (asIso (Q.map I.ι')) ≪≫
    G.rightDerivedFunctorObjIso I.cochainComplex
  apply unit_congr (derivedReflection a).unit _ e
  let T := (G.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex
  let Y : CochainComplex D ℤ := (L.mapHomologicalComplex (.up ℤ)).obj T
  have (n : ℤ) : Injective (Y.X n) := hi (I.cochainComplex.X n) inferInstance
  have : Y.IsStrictlyGE 0 := by
    apply (CochainComplex.isStrictlyGE_iff _ _).mpr
    intro n hn
    exact (G ⋙ L).map_isZero (I.cochainComplex.isZero_of_isStrictlyGE 0 n hn)
  have : CochainComplex.IsKInjective Y := CochainComplex.isKInjective_of_injective Y 0
  exact derived_complex a F T (fun n => hu (I.cochainComplex.X n) inferInstance)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
