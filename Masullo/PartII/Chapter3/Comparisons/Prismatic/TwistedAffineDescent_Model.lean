module

public import Masullo.Foundations.PrismaticSite.EtaleDescent
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# Injective models of complexes satisfying descent

BS Construction 4.4, p. 37.

A bounded below complex of presheaves satisfying descent is isomorphic to a complex of injective
sheaves on which the inclusion into presheaves is applied termwise (`injective_model`). A comparison
of an exact functor with a derived functor may be tested on such a model (`isIso_compare`).
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.OpenDescent

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Models

variable {B D : Type*} [Category* B] [Abelian B] [Category* D] [Abelian D]
    [EnoughInjectives D] [TauCeti.HasKInjectiveResolutions D]
    {L : B ⥤ D} {U : D ⥤ B} [L.Additive] [U.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] [U.Full] [U.Faithful]

/-- A bounded below complex satisfying descent has a model by injective sheaves, on which the
inclusion into presheaves is applied without deriving it. -/
theorem injective_model (a : L ⊣ U) (K : CochainComplex.Plus B)
    (hK : IsLocalComplex L (Q.obj K.obj)) :
    ∃ I : CochainComplex.Plus D, (∀ n, Injective (I.obj.X n)) ∧
      Nonempty (Plus.Q.obj K ≅ Plus.Q.obj (U.mapCochainComplexPlus.obj I)) := by
  let M := L.mapCochainComplexPlus.obj K
  obtain ⟨n, hn⟩ := M.property
  have : M.obj.IsStrictlyGE n := hn
  obtain ⟨I, hI, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective M n
  let J := (InjectiveObject.ι D).mapCochainComplexPlus.obj I
  have hj : ∀ m, Injective (J.obj.X m) := fun m => (I.obj.X m).property
  have : J.obj.IsStrictlyGE n := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)] at hI
    exact hI
  have : CochainComplex.IsKInjective J.obj := CochainComplex.isKInjective_of_injective J.obj n
  have : QuasiIso i.hom := hi
  have := isIso_unit_of_local a _ hK
  refine ⟨J, hj, ⟨ObjectProperty.isoMk _ ?_⟩⟩
  exact asIso ((derivedReflection a).unit.app (Q.obj K.obj)) ≪≫
    U.rightDerivedFunctor.mapIso (L.mapDerivedCategoryFactors.app K.obj ≪≫ asIso (Q.map i.hom)) ≪≫
      U.rightDerivedFunctorObjIso J.obj

end Models

section Compare

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ E) (G : D ⥤ E) (L : C ⥤ D) [F.Additive] [G.Additive] [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] (t : F ⟶ L ⋙ G)

private theorem unit_exact [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex.Plus C) : IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨n, hn⟩ := K.property
  have : K.obj.IsStrictlyGE n := hn
  obtain ⟨I, -, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  have : QuasiIso i.hom := hi
  have h1 : IsIso (Plus.Q.map i) := Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ hi
  have h2 : IsIso (Plus.Q.map (F.mapCochainComplexPlus.map i)) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso E) _
      (inferInstance : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map i.hom))
  have h3 : IsIso (F.rightDerivedFunctorPlusUnit.app J) :=
    acyclicUnit F J fun m => by
      have : Injective (J.obj.X m) := (I.obj.X m).property
      exact F.rightAcyclic_of_injective _
  have h4 : IsIso (F.rightDerivedFunctorPlus.map (Plus.Q.map i)) := Functor.map_isIso _ _
  rw [← isIso_comp_right_iff _ (F.rightDerivedFunctorPlus.map (Plus.Q.map i))]
  erw [← F.rightDerivedFunctorPlusUnit.naturality i]
  exact IsIso.comp_isIso' h2 h3

private theorem transfer_invariant {K K' : CochainComplex.Plus C}
    (e : Plus.Q.obj K ≅ Plus.Q.obj K') (h : IsIso ((transfer F G L t).app K')) :
    IsIso ((transfer F G L t).app K) := by
  let H := L.mapCochainComplexPlus ⋙ Plus.Q ⋙ G.rightDerivedFunctorPlus
  let f := Localization.fac H (transfer_inverts G L) Plus.Q
  let d := F.rightDerivedFunctorPlus.rightDerivedDesc F.rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso C) (Localization.lift H (transfer_inverts G L) Plus.Q)
      (beforeTransfer F G L t ≫ f.inv)
  have key (M : CochainComplex.Plus C) :
      (transfer F G L t).app M = d.app (Plus.Q.obj M) ≫ f.hom.app M := rfl
  rw [key, isIso_comp_right_iff] at h ⊢
  rw [← isIso_comp_right_iff _ ((Localization.lift H (transfer_inverts G L) Plus.Q).map e.hom),
    ← d.naturality]
  infer_instance

/-- The comparison from an exact functor to a derived one may be tested on an isomorphic object
of the derived category whose terms are injective, and acyclic after restriction. -/
theorem isIso_compare [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K K' : CochainComplex.Plus C} (e : Plus.Q.obj K ≅ Plus.Q.obj K')
    (h₁ : ∀ n, G.rightAcyclic (L.obj (K'.obj.X n))) (h₂ : ∀ n, IsIso (t.app (K'.obj.X n))) :
    IsIso (Plus.Q.map (t.mapCochainComplexPlus.app K) ≫
      G.rightDerivedFunctorPlusUnit.app (L.mapCochainComplexPlus.obj K)) := by
  have h3 := acyclicUnit G (L.mapCochainComplexPlus.obj K') h₁
  have h4 : IsIso ((t.mapHomologicalComplex (.up ℤ)).app K'.obj) := by
    have : ∀ n, IsIso (((t.mapHomologicalComplex (.up ℤ)).app K'.obj).f n) := h₂
    exact HomologicalComplex.Hom.isIso_of_components _
  have h5 : IsIso (t.mapCochainComplexPlus.app K') := by
    have : IsIso ((CochainComplex.Plus.ι _).map (t.mapCochainComplexPlus.app K')) := h4
    exact isIso_of_reflects_iso _ (CochainComplex.Plus.ι _)
  have h6 : IsIso (F.rightDerivedFunctorPlusUnit.app K' ≫ (transfer F G L t).app K') := by
    rw [transfer_unit]
    exact IsIso.comp_isIso' (Functor.map_isIso _ _) h3
  have h7 := unit_exact F K'
  have h8 : IsIso ((transfer F G L t).app K') :=
    (isIso_comp_left_iff (F.rightDerivedFunctorPlusUnit.app K') _).mp h6
  have h9 := transfer_invariant F G L t e h8
  have h10 := unit_exact F K
  rw [← transfer_unit]
  exact IsIso.comp_isIso' h10 h9

end Compare

end Masullo.Foundations.PrismaticSite.OpenDescent

end
end
