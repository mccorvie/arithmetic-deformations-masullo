module

public import Masullo.Foundations.PrismaticSite.EtaleDirectImage
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomologyFactorsh

/-!
# Cohomology of a complex and of its derived underlying object

Complete, Theorem II.3.8.3.1, p. 209. Let `L ⊣ U` be an adjunction of abelian categories with `L`
exact and `U` fully faithful, as for sheafification and the inclusion of sheaves in presheaves.
For every object `K` of the derived category of the target, `L` carries the cohomology of the
derived image `RU K` to the cohomology of `K`. The isomorphism is the counit of the derived
adjunction, and its transpose is a natural map `Hⁿ(RU K) ⟶ U(Hⁿ K)`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

section Transformation

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

private theorem homology_square (τ : F ⟶ G) (n : ℤ) (M : CochainComplex C ℤ) :
    HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app M) n ≫
        (G.mapHomologicalComplexHomologyIso (.up ℤ) n).hom.app M =
      (F.mapHomologicalComplexHomologyIso (.up ℤ) n).hom.app M ≫ τ.app (M.homology n) := by
  have h := NatTrans.app_homology τ (M.sc n)
  exact ((Iso.inv_comp_eq _).mp h.symm)

private theorem paste {A : Type*} [Category* A] {a b c d e a' b' c' d' e' : A}
    {f₁ : a ⟶ b} {f₂ : b ⟶ c} {f₃ : c ⟶ d} {f₄ : d ⟶ e} {g₁ : a' ⟶ b'} {g₂ : b' ⟶ c'}
    {g₃ : c' ⟶ d'} {g₄ : d' ⟶ e'} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'} {w : d ⟶ d'}
    {v : e ⟶ e'} (h₁ : x ≫ g₁ = f₁ ≫ y) (h₂ : y ≫ g₂ = f₂ ≫ z) (h₃ : z ≫ g₃ = f₃ ≫ w)
    (h₄ : w ≫ g₄ = f₄ ≫ v) :
    x ≫ g₁ ≫ g₂ ≫ g₃ ≫ g₄ = (f₁ ≫ f₂ ≫ f₃ ≫ f₄) ≫ v := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]
  simp only [Category.assoc]

private theorem cancel_inv {A : Type*} [Category* A] {a b c d : A} {f : a ⟶ d} {g : a ⟶ b}
    {h : b ⟶ c} {i : d ≅ c} (e : f = g ≫ h ≫ i.inv) : f ≫ i.hom = g ≫ h := by
  simp only [e, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The comparison of an exact functor with cohomology is natural in the functor. -/
theorem exactHomology_transformation (τ : F ⟶ G) (n : ℤ) (K : DerivedCategory C) :
    (DerivedCategory.homologyFunctor D n).map ((NatTrans.mapDerivedCategory τ).app K) ≫
        (G.mapDerivedCategoryHomologyIso n).hom.app K =
      (F.mapDerivedCategoryHomologyIso n).hom.app K ≫
        τ.app ((DerivedCategory.homologyFunctor C n).obj K) := by
  suffices h : Functor.whiskerRight (NatTrans.mapDerivedCategory τ)
      (DerivedCategory.homologyFunctor D n) ≫ (G.mapDerivedCategoryHomologyIso n).hom =
      (F.mapDerivedCategoryHomologyIso n).hom ≫
        Functor.whiskerLeft (DerivedCategory.homologyFunctor C n) τ from NatTrans.congr_app h K
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) fun M => ?_
  let H := DerivedCategory.homologyFunctor D n
  have h₁ : H.map ((NatTrans.mapDerivedCategory τ).app (DerivedCategory.Q.obj M)) ≫
      H.map (G.mapDerivedCategoryFactors.hom.app M) =
      H.map (F.mapDerivedCategoryFactors.hom.app M) ≫
        H.map (DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app M)) :=
    (H.map_comp _ _).symm.trans ((congrArg H.map
      (cancel_inv (i := G.mapDerivedCategoryFactors.app M)
        (NatTrans.mapDerivedCategory_app_Q_obj τ M))).trans (H.map_comp _ _))
  refine (congrArg (_ ≫ ·) (G.mapDerivedCategoryHomologyIso_hom_app_Q n M)).trans
    (Eq.trans ?_ (congrArg (· ≫ _) (F.mapDerivedCategoryHomologyIso_hom_app_Q n M)).symm)
  exact paste h₁ ((DerivedCategory.homologyFunctorFactors D n).hom.naturality _)
    (homology_square τ n M) (τ.naturality _).symm

end Transformation

section Reflection

variable {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
  {L : B ⥤ D} {U : D ⥤ B} [L.Additive] [U.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [TauCeti.HasKInjectiveResolutions D] (a : L ⊣ U) (n : ℤ)

/-- The map from the reflection of the cohomology of `RU K` to the cohomology of `K`, given by the
derived counit. It exists for every adjunction with exact left adjoint. -/
@[expose] def reflectHomologyHom : U.rightDerivedFunctor ⋙ DerivedCategory.homologyFunctor B n ⋙ L ⟶
    DerivedCategory.homologyFunctor D n where
  app K := (L.mapDerivedCategoryHomologyIso n).inv.app (U.rightDerivedFunctor.obj K) ≫
    (DerivedCategory.homologyFunctor D n).map ((derivedReflection a).counit.app K)
  naturality K K' φ := by
    have h₁ := (L.mapDerivedCategoryHomologyIso n).inv.naturality (U.rightDerivedFunctor.map φ)
    have h₂ := congrArg (DerivedCategory.homologyFunctor D n).map
      ((derivedReflection a).counit.naturality φ)
    rw [Functor.map_comp, Functor.map_comp] at h₂
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

theorem reflectHomologyHom_app (K : DerivedCategory D) : (reflectHomologyHom a n).app K =
    (L.mapDerivedCategoryHomologyIso n).inv.app (U.rightDerivedFunctor.obj K) ≫
      (DerivedCategory.homologyFunctor D n).map ((derivedReflection a).counit.app K) := by rfl

theorem reflectHomologyHom_isIso [U.Full] [U.Faithful] : IsIso (reflectHomologyHom a n) := by
  have (K : DerivedCategory D) : IsIso ((reflectHomologyHom a n).app K) := by
    have := derivedReflection_counit a K
    rw [reflectHomologyHom_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- If `U` is fully faithful, the reflection of the cohomology of `RU K` is the cohomology
of `K`, naturally in the derived category. -/
@[expose] def reflectHomology [U.Full] [U.Faithful] :
    U.rightDerivedFunctor ⋙ DerivedCategory.homologyFunctor B n ⋙ L ≅
      DerivedCategory.homologyFunctor D n :=
  @asIso _ _ _ _ (reflectHomologyHom a n) (reflectHomologyHom_isIso a n)

theorem reflectHomology_hom [U.Full] [U.Faithful] :
    (reflectHomology a n).hom = reflectHomologyHom a n := by rfl

/-- The natural map from the cohomology of `RU K` to the object underlying the cohomology of `K`. -/
@[expose] def underlyingHomology : U.rightDerivedFunctor ⋙ DerivedCategory.homologyFunctor B n ⟶
    DerivedCategory.homologyFunctor D n ⋙ U where
  app K := a.unit.app _ ≫ U.map ((reflectHomologyHom a n).app K)
  naturality K K' φ := by
    have h₁ := a.unit.naturality
      ((DerivedCategory.homologyFunctor B n).map (U.rightDerivedFunctor.map φ))
    have h₂ := congrArg U.map ((reflectHomologyHom a n).naturality φ)
    rw [Functor.map_comp, Functor.map_comp] at h₂
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

theorem underlyingHomology_app (K : DerivedCategory D) : (underlyingHomology a n).app K =
    a.unit.app _ ≫ U.map ((reflectHomologyHom a n).app K) := by rfl

/-- The underlying map and the reflected map determine each other by adjunction. -/
theorem underlyingHomology_transpose (K : DerivedCategory D) :
    (a.homEquiv _ _).symm ((underlyingHomology a n).app K) = (reflectHomologyHom a n).app K := by
  rw [Equiv.symm_apply_eq, Adjunction.homEquiv_unit]
  rfl


/-- On the reflection of a derived object `G` of the source, the unit `G ⟶ RU(L G)` followed by the
reflected map is the comparison of the exact functor `L` with cohomology. -/
theorem reflectHomologyHom_unit (G : DerivedCategory B) :
    L.map ((DerivedCategory.homologyFunctor B n).map ((derivedReflection a).unit.app G)) ≫
        (reflectHomologyHom a n).app (L.mapDerivedCategory.obj G) =
      (L.mapDerivedCategoryHomologyIso n).inv.app G := by
  have h₁ := (L.mapDerivedCategoryHomologyIso n).inv.naturality ((derivedReflection a).unit.app G)
  have h₂ := congrArg (DerivedCategory.homologyFunctor D n).map
    ((derivedReflection a).left_triangle_components G)
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h₂
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.comp_id _))))

/-- The underlying map, restricted along the unit `G ⟶ RU(L G)`, is the unit of the adjunction
followed by the comparison of the exact functor `L` with cohomology. -/
theorem underlyingHomology_unit (G : DerivedCategory B) :
    (DerivedCategory.homologyFunctor B n).map ((derivedReflection a).unit.app G) ≫
        (underlyingHomology a n).app (L.mapDerivedCategory.obj G) =
      a.unit.app _ ≫ U.map ((L.mapDerivedCategoryHomologyIso n).inv.app G) := by
  have h₁ := a.unit.naturality
    ((DerivedCategory.homologyFunctor B n).map ((derivedReflection a).unit.app G))
  have h₂ := congrArg U.map (reflectHomologyHom_unit a n G)
  rw [Functor.map_comp] at h₂
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂)))

end Reflection

end Masullo.ADIV.PrimeComparison.HodgeTateChart
