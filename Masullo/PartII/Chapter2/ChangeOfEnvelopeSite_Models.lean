module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_PrecisionRestriction
import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Resolutions
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedResidueFactor

/-!
# Naturality of maps built on fixed injective resolutions

Complete, Part II, §II.2.3.1, p. 164. The maps `C_A^fac(X) → C_A^et(X)` and
`C_A^Zar(X) → C_A^et(X)` of `Globalisation.GlobalMaps` have a common form: a map into derived
sections of a fixed injective resolution of a complex `K` of étale sheaves, followed by the inverse
of a restriction map `RΓ(K) → RL(V J)` (`modelRestriction`). This module shows that maps of this
form are natural under isomorphisms of the complex `K` (`modelComparison_natural`). The chosen
resolutions are not functorial, so the squares are compared through a lift up to homotopy.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.ChangeOfEnvelope

open CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter3.EtaleRestriction
open DerivedCategory.Plus (Q)

attribute [local instance] HasDerivedCategory.standard

section Models

variable {B E M : Type*} [Category* B] [Category* E] [Category* M]
  [Abelian B] [Abelian E] [Abelian M] [EnoughInjectives B] [EnoughInjectives E]

/-- The fixed injective resolution of a bounded below complex is K-injective. -/
theorem injectiveModel_isKInjective (K : CochainComplex.Plus B) :
    (injectiveModel K).obj.IsKInjective := by
  obtain ⟨n, hn⟩ := (injectiveModel K).property
  have := injectiveModel_injective K
  exact CochainComplex.isKInjective_of_injective _ n

/-- A map of bounded below complexes lifts, up to homotopy, to the fixed injective resolutions. -/
theorem exists_modelLift {K K' : CochainComplex.Plus B} (a : K ⟶ K') :
    ∃ l : injectiveModel K ⟶ injectiveModel K',
      Nonempty (Homotopy (toInjectiveModel K ≫ l).hom (a ≫ toInjectiveModel K').hom) := by
  have := injectiveModel_isKInjective K'
  have hq : QuasiIso (toInjectiveModel K).hom := (exists_injectiveModel K).choose_spec.choose_spec
  obtain ⟨l, hl⟩ := ADIV.Interpolation.NearbyCycles.Descent.FixedResidue.factor
    (a ≫ toInjectiveModel K').hom (toInjectiveModel K).hom
  exact ⟨ObjectProperty.homMk l, hl⟩

/-- In the derived category a lift to the resolutions commutes with the resolution maps. -/
theorem modelLift_Q {K K' : CochainComplex.Plus B} {a : K ⟶ K'}
    {l : injectiveModel K ⟶ injectiveModel K'}
    (h : Homotopy (toInjectiveModel K ≫ l).hom (a ≫ toInjectiveModel K').hom) :
    Q.map (toInjectiveModel K) ≫ Q.map l = Q.map a ≫ Q.map (toInjectiveModel K') := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact DerivedCategory.Plus.ι.map_injective (DerivedCategory.Q_map_eq_of_homotopy _ h)

/-- A lift of an isomorphism to the resolutions is carried to an isomorphism in the derived category
by every additive functor. -/
theorem modelLift_isIso (V : B ⥤ E) [V.Additive] {K K' : CochainComplex.Plus B} {a : K ⟶ K'}
    (ha : IsIso a) {l : injectiveModel K ⟶ injectiveModel K'}
    (h : Homotopy (toInjectiveModel K ≫ l).hom (a ≫ toInjectiveModel K').hom) :
    IsIso (Q.map (V.mapCochainComplexPlus.map l)) := by
  have h₁ := isIso_Q_toInjectiveModel K
  have h₂ := isIso_Q_toInjectiveModel K'
  have h₃ : IsIso (Q.map l) := by
    have : IsIso (Q.map (toInjectiveModel K) ≫ Q.map l) := by
      rw [modelLift_Q h]
      infer_instance
    exact IsIso.of_isIso_comp_left (Q.map (toInjectiveModel K)) _
  have h₄ : QuasiIso l.hom := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    (DerivedCategory.Plus.ι.map_isIso (Q.map l))
  have h₅ := injectiveModel_isKInjective K
  have h₆ := injectiveModel_isKInjective K'
  have h₇ : QuasiIso ((V.mapHomologicalComplex (.up ℤ)).map l.hom) :=
    homotopyEquivalences_le_quasiIso _ _ _ (V.homotopyEquivalences_mapHomologicalComplex_map _
      ((CochainComplex.IsKInjective.quasiIso_iff _).mp h₄))
  have h₈ : IsIso (DerivedCategory.Plus.ι.map (Q.map (V.mapCochainComplexPlus.map l))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr h₇
  exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι

/-- A derived functor is computed on the fixed resolutions, naturally for lifts up to homotopy. -/
theorem derivedByModel_natural (F : B ⥤ M) [F.Additive] {K K' : CochainComplex.Plus B} {a : K ⟶ K'}
    {l : injectiveModel K ⟶ injectiveModel K'}
    (h : Homotopy (toInjectiveModel K ≫ l).hom (a ≫ toInjectiveModel K').hom) :
    F.rightDerivedFunctorPlus.map (Q.map a) ≫ (derivedByModel F K').hom =
      (derivedByModel F K).hom ≫ Q.map (F.mapCochainComplexPlus.map l) := by
  have hu := isIso_unit_injectiveModel F K
  have hv := isIso_unit_injectiveModel F K'
  have hn := F.rightDerivedFunctorPlusUnit.naturality l
  simp only [Functor.comp_map] at hn
  simp only [derivedByModel, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [← Category.assoc, ← Functor.map_comp, ← modelLift_Q h, Functor.map_comp, Category.assoc,
    Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  symm
  rw [IsIso.inv_comp_eq, ← Category.assoc, ← hn, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

variable (Γ : B ⥤ M) (V : B ⥤ E) (L : E ⥤ M) [Γ.Additive] [V.Additive] [L.Additive]
  (ρ : Γ ⟶ V ⋙ L)

/-- Restriction of derived sections, computed on the fixed resolution `K → J`:
`RΓ(K) ≃ Γ(J) → L(V J) → RL(V J)`. -/
@[expose] def modelRestriction (K : CochainComplex.Plus B) :
    Γ.rightDerivedFunctorPlus.obj (Q.obj K) ⟶
      L.rightDerivedFunctorPlus.obj (Q.obj (V.mapCochainComplexPlus.obj (injectiveModel K))) :=
  (derivedByModel Γ K).hom ≫ Q.map (ρ.mapCochainComplexPlus.app (injectiveModel K)) ≫
    L.rightDerivedFunctorPlusUnit.app (V.mapCochainComplexPlus.obj (injectiveModel K))

/-- Restriction of derived sections is natural for lifts up to homotopy. -/
theorem modelRestriction_natural {K K' : CochainComplex.Plus B} {a : K ⟶ K'}
    {l : injectiveModel K ⟶ injectiveModel K'}
    (h : Homotopy (toInjectiveModel K ≫ l).hom (a ≫ toInjectiveModel K').hom) :
    modelRestriction Γ V L ρ K ≫
        L.rightDerivedFunctorPlus.map (Q.map (V.mapCochainComplexPlus.map l)) =
      Γ.rightDerivedFunctorPlus.map (Q.map a) ≫ modelRestriction Γ V L ρ K' := by
  have h₁ := derivedByModel_natural Γ h
  have h₂ := L.rightDerivedFunctorPlusUnit.naturality (V.mapCochainComplexPlus.map l)
  have h₃ : Q.map (Γ.mapCochainComplexPlus.map l) ≫
      Q.map (ρ.mapCochainComplexPlus.app (injectiveModel K')) =
      Q.map (ρ.mapCochainComplexPlus.app (injectiveModel K)) ≫
        Q.map (L.mapCochainComplexPlus.map (V.mapCochainComplexPlus.map l)) :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map (ρ.mapCochainComplexPlus.naturality l)).trans
      (Q.map_comp _ _))
  simp only [Functor.comp_map] at h₂
  simp only [modelRestriction, Category.assoc]
  rw [← h₂, reassoc_of% h₁, reassoc_of% h₃]

/-- If restriction of derived sections is an isomorphism for a complex, then it is one for every
isomorphic complex. -/
theorem modelRestriction_isIso {K K' : CochainComplex.Plus B} (a : K ⟶ K') (ha : IsIso a)
    (h' : IsIso (modelRestriction Γ V L ρ K')) : IsIso (modelRestriction Γ V L ρ K) := by
  obtain ⟨l, ⟨h⟩⟩ := exists_modelLift a
  have h₁ := modelLift_isIso V ha h
  have h₂ : IsIso (modelRestriction Γ V L ρ K ≫
      L.rightDerivedFunctorPlus.map (Q.map (V.mapCochainComplexPlus.map l))) := by
    rw [modelRestriction_natural Γ V L ρ h]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (L.rightDerivedFunctorPlus.map (Q.map (V.mapCochainComplexPlus.map l)))

/-- Let `z : Z → V K` be a map of complexes. If restriction of derived sections of `K` is an
isomorphism, `z` gives a map `RL(Z) → RL(V J) ≃ RΓ(K)`. -/
@[expose] def modelComparison {K : CochainComplex.Plus B} {Z : CochainComplex.Plus E}
    (z : Z ⟶ V.mapCochainComplexPlus.obj K) (h : IsIso (modelRestriction Γ V L ρ K)) :
    L.rightDerivedFunctorPlus.obj (Q.obj Z) ⟶ Γ.rightDerivedFunctorPlus.obj (Q.obj K) :=
  L.rightDerivedFunctorPlus.map
      (Q.map (z ≫ V.mapCochainComplexPlus.map (toInjectiveModel K))) ≫
    inv (modelRestriction Γ V L ρ K)

/-- The maps `modelComparison` are natural: a strictly commutative square of complexes, in which
`a : K → K'` is an isomorphism, gives a commutative square of derived sections. -/
theorem modelComparison_natural {K K' : CochainComplex.Plus B} {Z Z' : CochainComplex.Plus E}
    (z : Z ⟶ V.mapCochainComplexPlus.obj K) (z' : Z' ⟶ V.mapCochainComplexPlus.obj K')
    (h : IsIso (modelRestriction Γ V L ρ K)) (h' : IsIso (modelRestriction Γ V L ρ K'))
    (a : K ⟶ K') (x : Z ⟶ Z') (sq : z ≫ V.mapCochainComplexPlus.map a = x ≫ z') :
    modelComparison Γ V L ρ z h ≫ Γ.rightDerivedFunctorPlus.map (Q.map a) =
      L.rightDerivedFunctorPlus.map (Q.map x) ≫ modelComparison Γ V L ρ z' h' := by
  obtain ⟨l, ⟨hl⟩⟩ := exists_modelLift a
  have h₁ := modelRestriction_natural Γ V L ρ hl
  have h₂ : Q.map (z ≫ V.mapCochainComplexPlus.map (toInjectiveModel K)) ≫
      Q.map (V.mapCochainComplexPlus.map l) =
      Q.map x ≫ Q.map (z' ≫ V.mapCochainComplexPlus.map (toInjectiveModel K')) := by
    have h₃ := Resolutions.map_homotopy V (g := toInjectiveModel K ≫ l)
      (h := a ≫ toInjectiveModel K') hl
    rw [← Q.map_comp, Category.assoc, ← Functor.map_comp, Q.map_comp, h₃, ← Q.map_comp x,
      ← Q.map_comp z, V.mapCochainComplexPlus.map_comp, ← Category.assoc z, sq, Category.assoc]
  rw [← cancel_mono (modelRestriction Γ V L ρ K')]
  simp only [modelComparison, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [← h₁, IsIso.inv_hom_id_assoc, ← Functor.map_comp, h₂, Functor.map_comp]

end Models

end Masullo.PartII.Chapter2.ChangeOfEnvelope
