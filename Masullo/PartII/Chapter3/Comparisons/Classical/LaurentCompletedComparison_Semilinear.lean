module

public import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.Comparison
public import StacksFrontier.Homology.DerivedCategory.MapDerivedCategorySquare
public import StacksFrontier.Homology.Tor.DerivedChangeOfRingsAdjunction
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars

/-!
# Semilinear maps and completed derived extension of scalars

Complete, Theorem II.3.8.4.1, pp. 210–211 (`2:thm:p-etale`, lines 17454–17524).

A map semilinear for a ring endomorphism `φ` is written as a linear map into restriction of scalars
along `φ`. Let `q : S → S'` intertwine `φ` and `φ'`. A `φ`-semilinear map in the derived category of
`S` extends to a `φ'`-semilinear map on derived extensions of scalars along `q`, which is determined
by its restriction along the unit of the adjunction (`scalarFrobenius_unique`). If `φ'` maps a
finitely generated ideal `I` into itself then the extension passes uniquely to the derived
`I`-completion, because restriction of scalars along `φ'` preserves derived `I`-completeness.
Both extensions are constructed from the given semilinear map, and the two comparison theorems
`scalarFrobenius_square` and `completionFrobenius_square` use these uniqueness statements.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.SemilinearBaseChange

open CategoryTheory CochainComplex.DerivedExtensionScalars HomologicalComplex AlgebraicTopology
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

local notation:max "U" r:arg => ModuleCat.restrictScalars r
local notation:max "res" r:arg => Functor.mapDerivedCategory (U r)
local notation:max "Cpx" r:arg => Functor.mapHomologicalComplex (U r) (ComplexShape.up ℤ)

section Maps

variable {S S' : Type u} [CommRing S] [CommRing S'] (φ : S →+* S')

/-- A semilinear map of complexes as a map in the derived category, with target the derived
restriction of scalars. -/
@[expose] def derivedMap {X : CochainComplex (ModuleCat.{u} S) ℤ}
    {Y : CochainComplex (ModuleCat.{u} S') ℤ} (f : X ⟶ (Cpx φ).obj Y) :
    DerivedCategory.Q.obj X ⟶ (res φ).obj (DerivedCategory.Q.obj Y) :=
  DerivedCategory.Q.map f ≫ (U φ).mapDerivedCategoryFactors.inv.app Y

/-- Derived extension of scalars is left adjoint to restriction of scalars. -/
@[expose] def scalarAdjunction : scalarExtension φ ⊣ res φ :=
  let D := totalDerivedExtensionScalars.{u,u,0} φ
  @derivedExtensionScalarsAdjunction.{u,u,0} _ _ _ _ _ _ _ D.functor D.comparison D.isLeftDerived

end Maps

section Square

variable {S S' : Type u} [CommRing S] [CommRing S'] {q : S →+* S'} {φ : S →+* S} {φ' : S' →+* S'}

/-- The two restrictions of scalars along `φ' ∘ q = q ∘ φ` agree. -/
@[expose] def restrictSwap (hq : φ'.comp q = q.comp φ) : U φ' ⋙ U q ≅ U q ⋙ U φ :=
  (ModuleCat.restrictScalarsComp'.{u} q φ' (φ'.comp q) rfl).symm ≪≫
    ModuleCat.restrictScalarsComp'.{u} φ q (φ'.comp q) hq

/-- The identification of the two restrictions is the identity on elements. -/
theorem restrictSwap_apply (hq : φ'.comp q = q.comp φ) (M : ModuleCat.{u} S') (x : M) :
    (restrictSwap hq).hom.app M x = x := rfl

/-- The identification of the two restrictions of scalars on derived categories. -/
@[expose] def derivedSwap (hq : φ'.comp q = q.comp φ) : res φ' ⋙ res q ≅ res q ⋙ res φ :=
  Functor.mapDerivedCategorySquareIso (restrictSwap hq)

/-- A commutative square of semilinear maps of complexes gives a square in the derived category. -/
theorem derivedMap_square (hq : φ'.comp q = q.comp φ) {X X' : CochainComplex (ModuleCat.{u} S) ℤ}
    {Y Y' : CochainComplex (ModuleCat.{u} S') ℤ} (f : X ⟶ (Cpx φ).obj X') (g : X ⟶ (Cpx q).obj Y)
    (g' : X' ⟶ (Cpx q).obj Y') (f' : Y ⟶ (Cpx φ').obj Y')
    (h : f ≫ (Cpx φ).map g' = g ≫ (Cpx q).map f' ≫
      (Functor.mapHomologicalComplexCompIso (restrictSwap hq) (.up ℤ)).hom.app Y') :
    derivedMap φ f ≫ (res φ).map (derivedMap q g') =
      derivedMap q g ≫ (res q).map (derivedMap φ' f') ≫ (derivedSwap hq).hom.app _ := by
  have hs := Functor.mapDerivedCategorySquareIso_hom_app_Q (restrictSwap hq) Y'
  have h₁ := (U φ).mapDerivedCategoryFactors.inv.naturality g'
  have h₂ := (U q).mapDerivedCategoryFactors.inv.naturality f'
  have h₃ := congrArg DerivedCategory.Q.map h
  have h₄ : (res q).map ((U φ').mapDerivedCategoryFactors.inv.app Y') ≫
      (res q).map ((U φ').mapDerivedCategoryFactors.hom.app Y') = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact CategoryTheory.Functor.map_id _ _
  simp only [Functor.map_comp, Functor.comp_map] at h₁ h₂ h₃
  dsimp only [derivedMap, derivedSwap]
  rw [hs, Functor.map_comp, Functor.map_comp, Category.assoc, ← reassoc_of% h₁, reassoc_of% h₃,
    Category.assoc, Category.assoc, ← reassoc_of% h₂, reassoc_of% h₄, Iso.inv_hom_id_app_assoc]

end Square

section Adjunction

variable {S S' : Type u} [CommRing S] [CommRing S'] {q : S →+* S'} {φ : S →+* S} {φ' : S' →+* S'}

/-- The `φ'`-semilinear extension of a `φ`-semilinear map to derived extensions of scalars. -/
@[expose] def scalarFrobenius (hq : φ'.comp q = q.comp φ) {X X' : DerivedCategory (ModuleCat.{u} S)}
    (a : X ⟶ (res φ).obj X') : (scalarExtension q).obj X ⟶
      (res φ').obj ((scalarExtension q).obj X') :=
  ((scalarAdjunction q).homEquiv _ _).symm
    (a ≫ (res φ).map ((scalarAdjunction q).unit.app X') ≫ (derivedSwap hq).inv.app _)

/-- A map out of the derived extension of scalars is compatible with the semilinear extension as
soon as its transpose is compatible with the original semilinear map. -/
theorem scalarFrobenius_square (hq : φ'.comp q = q.comp φ)
    {X X' : DerivedCategory (ModuleCat.{u} S)}
    {Y Y' : DerivedCategory (ModuleCat.{u} S')} (a : X ⟶ (res φ).obj X')
    (c : (scalarExtension q).obj X ⟶ Y) (c' : (scalarExtension q).obj X' ⟶ Y')
    (f : Y ⟶ (res φ').obj Y')
    (h : a ≫ (res φ).map ((scalarAdjunction q).homEquiv _ _ c') =
      (scalarAdjunction q).homEquiv _ _ c ≫ (res q).map f ≫ (derivedSwap hq).hom.app _) :
    scalarFrobenius hq a ≫ (res φ').map c' = c ≫ f := by
  apply ((scalarAdjunction q).homEquiv _ _).injective
  have hn := (derivedSwap hq).inv.naturality c'
  simp only [Functor.comp_map] at hn
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right, scalarFrobenius,
    Equiv.apply_symm_apply, Category.assoc, Category.assoc, ← hn, ← (res φ).map_comp_assoc,
    ← Adjunction.homEquiv_unit, reassoc_of% h, Iso.hom_inv_id_app]
  exact congrArg _ (Category.comp_id _)

/-- The semilinear extension is the only map which restricts to the original one along the unit. -/
theorem scalarFrobenius_unique (hq : φ'.comp q = q.comp φ)
    {X X' : DerivedCategory (ModuleCat.{u} S)}
    (a : X ⟶ (res φ).obj X')
    (F : (scalarExtension q).obj X ⟶ (res φ').obj ((scalarExtension q).obj X')) :
    F = scalarFrobenius hq a ↔
      (scalarAdjunction q).unit.app X ≫ (res q).map F ≫ (derivedSwap hq).hom.app _ =
        a ≫ (res φ).map ((scalarAdjunction q).unit.app X') := by
  rw [scalarFrobenius, Equiv.eq_symm_apply, Adjunction.homEquiv_unit, ← Category.assoc a]
  refine (Iso.eq_comp_inv ((derivedSwap hq).app _)).trans ?_
  rw [Category.assoc]
  rfl

end Adjunction

section Complete

variable {S' : Type u} [CommRing S'] (I : Ideal S') {φ' : S' →+* S'}

/-- Restriction of scalars along `φ'` preserves derived `I`-completeness if `φ'(I) ⊆ I`. -/
theorem restrict_complete (h : I.map φ' ≤ I) {Y : DerivedCategory (ModuleCat.{u} S')}
    (hY : IsDerivedComplete I Y) : IsDerivedComplete I ((res φ').obj Y) :=
  (isDerivedComplete_restrictScalars_iff S' S' φ' I Y).mpr fun x hx => hY x (h hx)

/-- Maps into a derived complete object extend uniquely along the completion map. -/
theorem completionUnit_bijective (hI : I.FG) (X : DerivedCategory (ModuleCat.{u} S'))
    {Y : DerivedCategory (ModuleCat.{u} S')} (hY : IsDerivedComplete I Y) :
    Function.Bijective fun g : (completionFunctor I hI).obj X ⟶ Y =>
      (completionUnit I hI).app X ≫ g := by
  have H := DerivedCompletion.derivedCompletion_isReflection S' (completionGenerators I hI).val
  rw [(completionGenerators I hI).property] at H
  exact H.2 X Y hY

/-- The derived completion is derived complete. -/
theorem completion_complete (hI : I.FG) (X : DerivedCategory (ModuleCat.{u} S')) :
    IsDerivedComplete I ((completionFunctor I hI).obj X) := by
  have H := DerivedCompletion.derivedCompletion_isReflection S' (completionGenerators I hI).val
  rw [(completionGenerators I hI).property] at H
  exact H.1 X

/-- A semilinear map extends uniquely to the derived completions. -/
theorem completionFrobenius_existsUnique (hI : I.FG) (h : I.map φ' ≤ I)
    {X X' : DerivedCategory (ModuleCat.{u} S')} (a : X ⟶ (res φ').obj X') :
    ∃! F : (completionFunctor I hI).obj X ⟶ (res φ').obj ((completionFunctor I hI).obj X'),
      (completionUnit I hI).app X ≫ F = a ≫ (res φ').map ((completionUnit I hI).app X') :=
  (completionUnit_bijective I hI X
    (restrict_complete I h (completion_complete I hI X'))).existsUnique _

/-- The semilinear map on derived completions extending a given semilinear map. -/
def completionFrobenius (hI : I.FG) (h : I.map φ' ≤ I) {X X' : DerivedCategory (ModuleCat.{u} S')}
    (a : X ⟶ (res φ').obj X') :
    (completionFunctor I hI).obj X ⟶ (res φ').obj ((completionFunctor I hI).obj X') :=
  (completionFrobenius_existsUnique I hI h a).exists.choose

/-- The semilinear map on completions restricts to the given one along the completion maps. -/
theorem unit_completionFrobenius (hI : I.FG) (h : I.map φ' ≤ I)
    {X X' : DerivedCategory (ModuleCat.{u} S')}
    (a : X ⟶ (res φ').obj X') :
    (completionUnit I hI).app X ≫ completionFrobenius I hI h a =
      a ≫ (res φ').map ((completionUnit I hI).app X') :=
  (completionFrobenius_existsUnique I hI h a).exists.choose_spec

/-- A map from the completion to a derived complete object is compatible with the semilinear maps as
soon as this holds before completion. -/
theorem completionFrobenius_square (hI : I.FG) (h : I.map φ' ≤ I)
    {X X' Y Y' : DerivedCategory (ModuleCat.{u} S')} (hY' : IsDerivedComplete I Y')
    (a : X ⟶ (res φ').obj X') (f : Y ⟶ (res φ').obj Y')
    (c : (completionFunctor I hI).obj X ⟶ Y) (c' : (completionFunctor I hI).obj X' ⟶ Y')
    (hs : a ≫ (res φ').map ((completionUnit I hI).app X' ≫ c') =
      ((completionUnit I hI).app X ≫ c) ≫ f) :
    completionFrobenius I hI h a ≫ (res φ').map c' = c ≫ f := by
  apply (completionUnit_bijective I hI X (restrict_complete I h hY')).injective
  change (completionUnit I hI).app X ≫ _ ≫ _ = (completionUnit I hI).app X ≫ c ≫ f
  rw [← Category.assoc, unit_completionFrobenius, Category.assoc, ← Functor.map_comp, hs,
    Category.assoc]

end Complete
end Masullo.ADIV.PrimeComparison.SemilinearBaseChange
