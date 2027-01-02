module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitMark_Span

/-!
# The prescribed comparison on injective complexes

Paper: Complete I.3.5.3.1, pp. 102–103. Compute the comparison by the two arrows from ordinary limits. Check the square for every map of resolved complexes.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.Foundations.PrismaticSite Masullo.Roos
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

namespace Detection

variable {R : Type} [CommRing R] {J : Type} [SmallCategory J]

local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "L" => (lim : (J ⥤ M) ⥤ M)
local notation "F" => (lim : (J ⥤ N) ⥤ N)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "A" => CategoryTheory.Functor.obj (Functor.whiskeringRight J M N) U

local notation "Sep" => (complexOfFunctorsToFunctorToComplex :
  CochainComplex (J ⥤ M) ℤ ⥤ (J ⥤ CochainComplex M ℤ))


attribute [local instance] additive

namespace Marks
open Masullo.Complete.EInfinity.CechLimit
local notation "Ch" => CochainComplex (J ⥤ M) ℤ
local notation "X₀" => CategoryTheory.Functor.mapHomologicalComplex (A) Z
local notation "SmallTest" => (Sep) ⋙ totalFunctor R J ⋙ Q
local notation "LargeTest" => CategoryTheory.Functor.mapHomologicalComplex (A) Z ⋙ Q ⋙ coverDerivedLimit J R
local notation "Str" => (Sep) ⋙ totalFunctor R J ⋙ Q ⋙ CategoryTheory.Functor.mapDerivedCategory (U)
local notation "Ord" => CategoryTheory.Functor.mapHomologicalComplex (L) Z

variable {K T : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ}

/-- Compare both limits on a nonnegative complex of injective diagrams. -/
@[expose] def onResolved (h : Resolved K) : (Str).obj K ≅ (LargeTest).obj K := by
  have := strings_iso h
  have := derived_iso h
  exact (asIso ((toStrings R J).app K)).symm ≪≫ asIso ((toDerived R J).app K)

theorem onResolved_natural (h : Resolved K) (k : Resolved T) (f : K ⟶ T) :
    (Str).map f ≫ (onResolved k).hom = (onResolved h).hom ≫ (LargeTest).map f := by
  have := strings_iso h
  have := strings_iso k
  apply (cancel_epi ((toStrings R J).app K)).mp
  rw [← Category.assoc, ← (toStrings R J).naturality f, Category.assoc,
    onResolved, onResolved, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    asIso_inv, asIso_inv, asIso_hom, asIso_hom, IsIso.hom_inv_id_assoc,
    Category.assoc, IsIso.hom_inv_id_assoc, (toDerived R J).naturality]

end Marks

end Detection

end Masullo.Complete.EInfinity.Holim
