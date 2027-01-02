module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Families
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily

/-!
# The coherent Habiro algebras and the canonical equivalence from every list

Paper: Complete Theorems I.1.6.3.1, p. 43, and I.1.6.4.3, p. 46.
One limit of the universal family supplies the functor on all smooth algebras,
all maps of generating lists, and the equivalences to the common algebra.
The maps underlying these equivalences are identified in the derived category.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.HabiroFamily

open CategoryTheory Limits SSet SSet.HomotopyCategory TauCeti
open Masullo.ADII.Affine Masullo.ADII.Hab
open CAlgEndpoint SectionLimit AlgebraTotalization
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "HH" => CommRingCat.of Habiro

/-- The coherent normalization comparison on all cosimplicial Habiro algebras and every map. -/
@[expose] def normalization : NormalizationFamily allFamily :=
  (normalizationFamily_of_cosimplicial HH allFamily).some

/-- One universal family of limits in commutative algebras over the derived category. -/
@[expose] def universal : TotalFamily allFamily :=
  (exists_totalFamily allFamily fun X ↦ ⟨normalization.pointwise X⟩).some

/-- Paper: Complete I.1.6.4.3, p. 46. The limit algebra functor restricted to smooth rings. -/
@[expose] def affine : TotalFamily commonFamily := commonRestriction universal

/-- The comparison of functors obtained by restriction of the universal comparison. -/
def affineUnderlying :
    commonFamily ⋙ diagram universal.functor ⋙ algebraToDerived HH ≅ habiroCohomology :=
  Functor.isoWhiskerLeft commonFamily (universal.comparison normalization) ≪≫ commonCohomologyIso

theorem affineUnderlying_app (A : SmoothZ) :
    affineUnderlying.app A = commonUnderlying universal normalization A := by
  rw [commonUnderlying_formula]
  rfl

/-- Paper: Complete I.1.6.4.3, p. 46, c1. The map on nerves is defined for every smooth algebra
homomorphism. Its underlying functor is the prescribed affine cohomology. -/
theorem affine_functor :
    affine.functor = nerveMap commonFamily ≫ universal.functor ∧
      Nonempty (diagram affine.functor ⋙ algebraToDerived HH ≅ habiroCohomology) := by
  refine ⟨commonRestriction_functor universal, ?_⟩
  rw [affine, commonRestriction_functor, diagram_pre]
  exact ⟨affineUnderlying⟩

/-- Paper: Complete I.1.6.4.3, p. 46, c2. At every smooth algebra the limit is computed in
the quasicategory of commutative algebras, with the given diagram of discrete levels. -/
theorem affine_limit (A : SmoothZ) :
    join.inr _ _ ≫ affine.cone ≫ evalAt (nerveEquiv.symm A) (TotalLoc.derivedAlgebras HH).obj =
        nerveMap ((levels commonFamily).obj A) ≫ DiscreteResolution.toCAlg HH ∧
      IsLimitCone (affine.cone ≫ evalAt (nerveEquiv.symm A) (TotalLoc.derivedAlgebras HH).obj) :=
  ⟨over_at affine.over A, affine.isLimit_at A⟩

/-- Paper: Complete I.1.6.3.1, p. 43, c3. The arrow through the filtered colimit and derived
completion is the underlying arrow of the indicated equivalence of commutative algebras. -/
theorem listToHabiro_equivalence (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    (listAlgebraMap universal A V hV).IsEquivalence ∧
      (algebraToDerived HH).map (homMk (listAlgebraMap universal A V hV)) ≫
        affineUnderlying.hom.app A =
        (listUnderlying universal normalization A V hV).hom ≫ listToHabiro A V hV :=
  ⟨listAlgebraMap_isEquivalence universal normalization A V hV,
    by
      have h := listAlgebraMap_underlying universal normalization A V hV
      rw [← affineUnderlying_app] at h
      exact h⟩

/-- Paper: Complete I.1.6.3.1, p. 43. Substitutions are equivalences over the common algebra. -/
theorem list_change_over_affine (A : SmoothZ) {n m : ℕ}
    (V : Fin n → A.obj) (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (W : Fin m → A.obj) (hW : Algebra.adjoin ℤ (Set.range W) = ⊤)
    (u : Fin n → Fin m) (hu : ∀ i, V i = W (u i)) :
    (listAlgebraChange universal A V hV W hW u hu).IsEquivalence ∧
      Nonempty ((listAlgebraChange universal A V hV W hW u hu).CompStruct
        (listAlgebraMap universal A W hW) (listAlgebraMap universal A V hV)) :=
  ⟨listAlgebraChange_isEquivalence universal normalization A V hV W hW u hu,
    listAlgebra_triangle universal A V hV W hW u hu⟩

end Masullo.Complete.EInfinity.HabiroFamily
