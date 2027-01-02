module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericResolve
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Restriction on bounded below complexes

Complete, Theorem II.3.8.4.1, p. 211. The comparison for an exact change
of site is induced by the restriction of ordinary sections. We localize
the target functor on complexes and use the universal property of the
right derived functor on the source.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections

open CategoryTheory Category Limits DerivedCategory
open Masullo.ADIV.Interpolation.NearbyCycles.Descent

variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
  [Abelian A] [Abelian B] [Abelian E]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory E]
  [EnoughInjectives A] [EnoughInjectives B]
  {G : A ⥤ E} {H : B ⥤ E} {F : A ⥤ B} [G.Additive] [H.Additive] [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local notation "Q₊" => DerivedCategory.Plus.Q
local notation "ι₊" => DerivedCategory.Plus.ι
local notation "Z" => ComplexShape.up ℤ

section Localization

/-- Derived sections after exact restriction invert quasi-isomorphisms. -/
theorem restriction_inverts (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (H : B ⥤ E) [H.Additive] :
    (CochainComplex.Plus.quasiIso A).IsInvertedBy
      (F.mapCochainComplexPlus ⋙ Q₊ ⋙ H.rightDerivedFunctorPlus) := by
  intro K L f hf
  have : QuasiIso f.hom := hf
  have : IsIso (Q₊.map (F.mapCochainComplexPlus.map f)) :=
    Localization.inverts Q₊ (CochainComplex.Plus.quasiIso B) _
      (show QuasiIso ((F.mapHomologicalComplex Z).map f.hom) from inferInstance)
  exact inferInstanceAs (IsIso (H.rightDerivedFunctorPlus.map
    (Q₊.map (F.mapCochainComplexPlus.map f))))

end Localization

variable (α : G ⟶ F ⋙ H)

/-- Derive a restriction of sections with the exact functor applied to
the input complex. The target already inverts quasi-isomorphisms. -/
@[expose] def deriveRestriction :
    Q₊ ⋙ G.rightDerivedFunctorPlus ⋙ ι₊ ⟶
      F.mapCochainComplexPlus ⋙ Q₊ ⋙ H.rightDerivedFunctorPlus ⋙ ι₊ :=
  let e := Localization.fac _ (restriction_inverts F H) Q₊
  let t := Functor.whiskerRight α.mapCochainComplexPlus Q₊ ≫
    Functor.whiskerLeft F.mapCochainComplexPlus H.rightDerivedFunctorPlusUnit
  let δ := G.rightDerivedFunctorPlus.rightDerivedDesc G.rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso A) _ (t ≫ e.inv)
  Functor.whiskerRight (Functor.whiskerLeft Q₊ δ ≫ e.hom) ι₊

/-- On arbitrary complexes, taking the unit before restriction gives
the same map as restricting degreewise and then taking the unit. -/
theorem deriveRestriction_unit (K : CochainComplex.Plus A) :
    GenericUnit.derive G K ≫ (deriveRestriction α).app K =
      Q.map ((NatTrans.mapHomologicalComplex α Z).app K.obj) ≫
        GenericUnit.derive H (F.mapCochainComplexPlus.obj K) := by
  let e := Localization.fac _ (restriction_inverts F H) Q₊
  let t := Functor.whiskerRight α.mapCochainComplexPlus Q₊ ≫
    Functor.whiskerLeft F.mapCochainComplexPlus H.rightDerivedFunctorPlusUnit
  have h := G.rightDerivedFunctorPlus.rightDerived_fac_app G.rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso A) _ (t ≫ e.inv) K
  have h₁ := congrArg (· ≫ e.hom.app K) h
  rw [assoc, NatTrans.comp_app t, assoc (t.app K), Iso.inv_hom_id_app, comp_id] at h₁
  have h₂ := congrArg ι₊.map h₁
  rw [Functor.map_comp] at h₂
  exact h₂.trans (ι₊.map_comp (Q₊.map (α.mapCochainComplexPlus.app K))
    (H.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)))

/-- The actual derived unit is invertible on every bounded below complex
of injectives, regardless of the chosen lower bound. -/
theorem derive_isIso (G : A ⥤ E) [G.Additive] (I : CochainComplex.Plus A)
    [∀ i, Injective (I.obj.X i)] : IsIso (GenericUnit.derive G I) := by
  obtain ⟨j, hj⟩ := I.property
  let L : CochainComplex (InjectiveObject A) ℤ :=
    HomologicalComplex.liftObjectProperty _ I.obj inferInstance
  have hL : L.IsStrictlyGE j := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι A)]
    exact hj
  let M : CochainComplex.Plus (InjectiveObject A) := ⟨L, j, hL⟩
  have : IsIso (G.rightDerivedFunctorPlusUnit.app I) :=
    inferInstanceAs (IsIso (G.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι A).mapCochainComplexPlus.obj M)))
  unfold GenericUnit.derive
  infer_instance

/-- Compute restriction by the termwise cochain map between the two
injective complexes, using the actual units as the identifications. -/
theorem deriveRestriction_injective [F.PreservesInjectiveObjects]
    (I : CochainComplex.Plus A) [∀ i, Injective (I.obj.X i)] :
    letI := derive_isIso G I
    letI : ∀ i, Injective ((F.mapCochainComplexPlus.obj I).obj.X i) :=
      fun i => F.injective_obj (I.obj.X i)
    letI := derive_isIso H (F.mapCochainComplexPlus.obj I)
    (deriveRestriction α).app I =
      (asIso (GenericUnit.derive G I)).inv ≫
        Q.map ((NatTrans.mapHomologicalComplex α Z).app I.obj) ≫
          (asIso (GenericUnit.derive H (F.mapCochainComplexPlus.obj I))).hom := by
  have := derive_isIso G I
  exact (IsIso.eq_inv_comp _).mpr (deriveRestriction_unit α I)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections
