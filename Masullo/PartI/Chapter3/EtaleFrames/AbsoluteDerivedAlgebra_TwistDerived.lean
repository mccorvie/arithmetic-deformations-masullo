module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_TwistedCochains

/-!
# Identifying the semilinear map on derived cochains

Paper: Complete I.3.5.2.2, p. 101. Identify the arrow induced by the
twisted simplicial algebras with the existing semilinear Frobenius by
its coefficients in every nonnegative degree.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear

open CategoryTheory Limits Opposite HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Scholze
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "Nerv" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1) ⋙ DerivedCategory.Q)
local notation "tw" D:max σ:max => (D ⋙ restrictAlg σ)

open DerivedCategory (Q)
local notation "eN" => ComplexShape.embeddingUpNat

/-- Restricting the normalized derived complex gives the underlying
object of the normalized twisted algebra. -/
def twistDerived (ρ : Sh →+* Sh) (D : Nerv) :
    (Qℕ).obj (normalize (tw D ρ)) ≅
      (ModuleCat.restrictScalars.{0} ρ).mapDerivedCategory.obj ((Qℕ).obj (normalize D)) :=
  (Qℕ).mapIso (@asIso _ _ _ _ _ (twistMap_iso ρ D)) ≪≫
    Q.mapIso (mapHomologicalComplexExtendIso (ModuleCat.restrictScalars.{0} ρ) (normalize D) eN) ≪≫
      (ModuleCat.restrictScalars.{0} ρ).mapDerivedCategoryFactors.symm.app ((normalize D).extend eN)

variable {p : Nat.Primes} (F : Frobenius p) (A : Sm)
local notation "ρ" => qPow (p : ℕ)
local notation "T" => (ModuleCat.restrictScalars ρ)
local notation "D" => completedCommon p A

theorem extendFrobenius :
    extendMap (F.normalizedMap A) eN ≫ (mapHomologicalComplexExtendIso T (normalize D) eN).hom =
      F.cochainMap A := by
  refine (F.existsUnique_cochainMap A).unique ?_ (F.cochainMap_apply A)
  intro n x
  have h : (eN).f n = (n : ℤ) := rfl
  rw [extendMap_mapHomologicalComplexExtendIso_f T (normalize D) (F.normalizedMap A) eN h]
  let i := (normalize D).extendXIso eN h
  change (i.hom (i.inv ((F.normalizedMap A).f n (i.hom (i.inv x))))).val = _
  erw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  exact F.normalizedMap_apply_val A n x

theorem frobenius_derived :
    (Qℕ).map (normalizeMap (F.toCosimplicialHom A)) ≫ (twistDerived ρ D).hom =
      qOmegaShFrobenius F A := by
  have he : (Qℕ).map (F.normalizedMap A) ≫
      Q.map (mapHomologicalComplexExtendIso T (normalize D) eN).hom = Q.map (F.cochainMap A) :=
    (Q.map_comp _ _).symm.trans (congrArg Q.map (extendFrobenius F A))
  erw [twistDerived, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp, frobenius_normalized,
    ← Category.assoc, he, qOmegaShFrobenius_def]
  rfl

end Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear
