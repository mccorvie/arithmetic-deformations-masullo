module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_DerivedLimit
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Isomorphisms in the derived category of diagrams are detected on the levels

Complete, §II.3.8.2, p. 207.

Evaluation at an object of `J` is exact on diagrams `J ⥤ A`. A map in the derived category of
diagrams is therefore an isomorphism as soon as its value at every object of `J` is one. The
hypothesis concerns the values of one given map. Isomorphisms of the values which are not known to
come from a map of the derived category of diagrams do not suffice.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

open CategoryTheory CategoryTheory.Limits DerivedCategory

section Complexes

variable {J : Type*} [Category* J] {A : Type*} [Category* A] [Abelian A]

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

/-- A map of complexes of diagrams is a quasi-isomorphism if its values are. -/
theorem quasiIso_of_evaluations {K L : CochainComplex (J ⥤ A) ℤ} (g : K ⟶ L)
    (h : ∀ j, QuasiIso ((mc ((evaluation J A).obj j)).map g)) : QuasiIso g := by
  refine ⟨fun q => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hj (j : J) : IsIso ((HomologicalComplex.homologyMap g q).app j) := by
    have h₁ : IsIso (ShortComplex.homologyMap (((evaluation J A).obj j).mapShortComplex.map
        ((HomologicalComplex.shortComplexFunctor _ _ q).map g))) :=
      (quasiIsoAt_iff_isIso_homologyMap ((mc ((evaluation J A).obj j)).map g) q).1
        ((h j).quasiIsoAt q)
    have h₂ := ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ q).map g) ((evaluation J A).obj j)
    have h₃ : IsIso (((HomologicalComplex.sc K q).mapHomologyIso ((evaluation J A).obj j)).hom ≫
        ((evaluation J A).obj j).map (HomologicalComplex.homologyMap g q)) := by
      refine (congrArg (fun t => IsIso t) h₂).mp ?_
      exact IsIso.comp_isIso' h₁ inferInstance
    exact IsIso.of_isIso_comp_left
      ((HomologicalComplex.sc K q).mapHomologyIso ((evaluation J A).obj j)).hom
      (((evaluation J A).obj j).map (HomologicalComplex.homologyMap g q))
  exact NatIso.isIso_of_isIso_app _

end Complexes

section Derived

variable {J : Type*} [Category* J] {A : Type*} [Category* A] [Abelian A]
  [HasDerivedCategory A] [HasDerivedCategory (J ⥤ A)]

/-- Paper: Complete §II.3.8.2, p. 207. A map in the derived category of diagrams is an isomorphism
if the map of underlying diagrams in the derived category is an isomorphism at every object. -/
theorem isIso_of_underlying {X Y : DerivedCategory (J ⥤ A)} (φ : X ⟶ Y)
    (h : ∀ j, IsIso (((underlying J A).map φ).app j)) : IsIso φ := by
  suffices H : ∀ (K L : CochainComplex (J ⥤ A) ℤ) (ψ : Q.obj K ⟶ Q.obj L),
      (∀ j, IsIso (((evaluation J A).obj j).mapDerivedCategory.map ψ)) → IsIso ψ by
    let K := Q.objPreimage X
    let L := Q.objPreimage Y
    let a : Q.obj K ≅ X := Q.objObjPreimageIso X
    let b : Q.obj L ≅ Y := Q.objObjPreimageIso Y
    have h' (j : J) : IsIso (((evaluation J A).obj j).mapDerivedCategory.map φ) := h j
    have hψ : IsIso (a.hom ≫ φ ≫ b.inv) := H K L _ fun j => by
      rw [Functor.map_comp, Functor.map_comp]
      infer_instance
    have e : φ = a.inv ≫ (a.hom ≫ φ ≫ b.inv) ≫ b.hom := by simp
    rw [e]
    infer_instance
  intro K L ψ hψ
  obtain ⟨K', s, hs, g, rfl⟩ := right_fac ψ
  have hg (j : J) : QuasiIso ((((evaluation J A).obj j).mapHomologicalComplex (.up ℤ)).map g) := by
    let F := ((evaluation J A).obj j)
    have h₁ : IsIso (F.mapDerivedCategory.map (Q.map g)) := by
      have e : Q.map g = Q.map s ≫ inv (Q.map s) ≫ Q.map g := by simp
      have := hψ j
      rw [e, Functor.map_comp]
      infer_instance
    have h₂ := F.mapDerivedCategoryFactors.hom.naturality g
    have h₃ : IsIso (F.mapDerivedCategoryFactors.hom.app K' ≫
        Q.map ((F.mapHomologicalComplex (.up ℤ)).map g)) := by
      refine (congrArg (fun t => IsIso t) h₂).mp ?_
      exact IsIso.comp_isIso' h₁ inferInstance
    exact (isIso_Q_map_iff_quasiIso _ _).1 (IsIso.of_isIso_comp_left
      (F.mapDerivedCategoryFactors.hom.app K') _)
  have := quasiIso_of_evaluations g hg
  infer_instance

/-- The same criterion in the bounded below derived category of diagrams. -/
theorem isIso_plus_of_underlying {X Y : DerivedCategory.Plus (J ⥤ A)} (φ : X ⟶ Y)
    (h : ∀ j, IsIso (((underlying J A).map (Plus.ι.map φ)).app j)) : IsIso φ := by
  have := isIso_of_underlying (Plus.ι.map φ) h
  exact isIso_of_reflects_iso _ Plus.ι

end Derived

end Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
