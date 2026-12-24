module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodNormalization.Cochains
public import Masullo.PartI.Chapter3.Periods.PeriodRing.Quotients
public import Masullo.PartI.Chapter3.Periods.PeriodRing.TaylorBaseChange
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.RingHom.Flat
import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodFlat
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# Additive period comparison through normalization

ADII v1, Theorem 9.2.1, p. 24 (`thm:s2-period`, lines 1530–1533).
Complete, Theorem I.3.5.3.1, p. 102 (`1:thm:s2-period`, (I.3.5.3.2),
lines 7898–7919 and 7941–7950).

Change the underlying modules of the common Taylor nerve along
`periodBase`, then take the joint kernels of the new codegeneracies.
The comparison is natural on smooth ℤ-algebras. Derived completion
and derived reduction are both performed over the period ring.
This only compares additive complexes through the normalization step.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PeriodNormalization

open CategoryTheory Limits CochainComplex.DerivedExtensionScalars
  _root_.Masullo.ADII.Affine TaylorBaseChange
open scoped Simplicial ChangeOfRings

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Sm" => smoothRings.FullSubcategory
local notation "emb" => ComplexShape.embeddingUpNat

section Flat

variable {R B : Type} [CommRing R] [CommRing B]

-- Flatness is used on the coefficient map, without a bound on the complex.
private theorem flat_comparison (f : R →+* B) (hf : f.Flat) :
    IsIso (totalDerivedExtensionScalars.{0,0,0} f).comparison := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  apply Functor.isIso_of_isLeftDerivedFunctor_of_inverts
    (W := HomologicalComplex.quasiIso (ModuleCat.{0} R) (.up ℤ))
  intro K M u hu
  have : QuasiIso u := hu
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (HomologicalComplex.quasiIso_map_of_preservesHomology u (ModuleCat.extendScalars f))

private def extendIso (f : R →+* B) :
    (emb).extendFunctor (ModuleCat.{0} R) ⋙
        (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ) ≅
      (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℕ) ⋙ (emb).extendFunctor _ :=
  NatIso.ofComponents (fun K => (HomologicalComplex.mapHomologicalComplexExtendIso
    (ModuleCat.extendScalars f) K (emb)).symm)
    (fun u => HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality
      (ModuleCat.extendScalars f) _ u (emb))

private def flatExtensionIso (f : R →+* B) (hf : f.Flat) :
    ((emb).extendFunctor (ModuleCat.{0} R) ⋙ DerivedCategory.Q) ⋙ (totalDerivedExtensionScalars.{0,0,0} f).functor ≅
      (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℕ) ⋙
        (emb).extendFunctor _ ⋙ DerivedCategory.Q :=
  have := flat_comparison f hf
  Functor.isoWhiskerLeft ((emb).extendFunctor _) (asIso
    (totalDerivedExtensionScalars.{0,0,0} f).comparison) ≪≫
      Functor.isoWhiskerRight (extendIso f) DerivedCategory.Q

/-- A flat extension of scalars on any nonnegative complex is computed
term by term after extending the complex by zero in negative degrees. -/
def nonnegativeExtensionIso (f : R →+* B) (hf : f.Flat) :
    ((emb).extendFunctor (ModuleCat.{0} R) ⋙ DerivedCategory.Q) ⋙ (totalDerivedExtensionScalars.{0,0,0} f).functor ≅
      (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℕ) ⋙
        (emb).extendFunctor _ ⋙ DerivedCategory.Q :=
  flatExtensionIso f hf

/-- Defining formula of `nonnegativeExtensionIso`: the derived extension comparison on the
extended complex, followed by commuting extension by zero with extension of scalars
(additive, task 2486). -/
theorem nonnegativeExtensionIso_hom_app (f : R →+* B) (hf : f.Flat)
    (K : CochainComplex (ModuleCat.{0} R) ℕ) :
    (nonnegativeExtensionIso f hf).hom.app K =
      (totalDerivedExtensionScalars.{0,0,0} f).comparison.app ((emb).extendFunctor _ |>.obj K) ≫
        DerivedCategory.Q.map (HomologicalComplex.mapHomologicalComplexExtendIso
          (ModuleCat.extendScalars f) K (emb)).inv := by
  rfl

end Flat

section Taylor

variable {B : Type} [CommRing B] (f : Sh →+* B)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Extend each module of the
common cosimplicial Taylor algebra, with all its simplex maps. -/
@[expose] def extendedNerve : Sm ⥤ CosimplicialObject (ModuleCat.{0} B) :=
  Affine.commonFunctor ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj Affine.Comparison.underlying ⋙
    (Functor.whiskeringRight SimplexCategory _ _).obj (ModuleCat.extendScalars f)

/-- Simplex operators act on the original coefficient in a pure tensor. -/
theorem extendedNerve_simplex (A : Sm) {a b : SimplexCategory} (u : a ⟶ b) (r : B)
    (x : (Affine.common A).obj a) :
    ((extendedNerve f).obj A).map u (r ⊗ₜ[Sh,f] x) =
      r ⊗ₜ[Sh,f] (Affine.common A).map u x := rfl

/-- Smooth algebra maps act by the original relabelling on the Taylor factor. -/
theorem extendedNerve_map {A A' : Sm} (g : A ⟶ A') (a : SimplexCategory) (r : B)
    (x : (Affine.common A).obj a) :
    ((extendedNerve f).map g).app a (r ⊗ₜ[Sh,f] x) =
      r ⊗ₜ[Sh,f] (Affine.commonMap g).app a x := rfl

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The natural comparison of
ordinary complexes induced by the splitting of the joint kernels. -/
def cochainsIso :
    cochains ⋙ (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℕ) ≅
      extendedNerve f ⋙ moduleNormalization B :=
  Functor.isoWhiskerLeft Affine.commonFunctor (affineNormalizationIso (ModuleCat.extendScalars f))

/-- In the extended ambient term the comparison sends `r ⊗ x` to `r ⊗ ↑x`. -/
theorem cochainsIso_tmul (A : Sm) (n : ℕ) (r : B) (x : normalizedTerm (Affine.common A) n) :
    inclusion ((extendedNerve f).obj A) n
        (((cochainsIso f).hom.app A).f n (r ⊗ₜ[Sh,f] x)) = r ⊗ₜ[Sh,f] x.val :=
  ConcreteCategory.congr_hom
    (affineNormalizationIso_inclusion (Affine.common A) (ModuleCat.extendScalars f) n)
    (r ⊗ₜ[Sh,f] x)

/-- Normalize the extended nerve, extend by zero to integer degrees and
pass to the derived category over the new base. -/
@[expose] def normalizedExtension : Sm ⥤ DerivedCategory (ModuleCat.{0} B) :=
  extendedNerve f ⋙ moduleNormalization B ⋙ (emb).extendFunctor _ ⋙ DerivedCategory.Q

/-- A flat change of the Taylor coefficients computes the derived tensor
product by normalizing the termwise extended nerve. -/
def taylorNormalizationIso (hf : f.Flat) :
    taylorCochains ⋙ (totalDerivedExtensionScalars.{0,0,0} f).functor ≅ normalizedExtension f :=
  Functor.isoWhiskerLeft cochains (flatExtensionIso f hf) ≪≫
    Functor.isoWhiskerRight (cochainsIso f) ((emb).extendFunctor _ ⋙ DerivedCategory.Q)

end Taylor

section Period

open Scholze DerivedCompletion

variable (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C]
  [Fact ¬IsUnit ((p : ℕ) : valuationRing C)]
  [IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p) (hε : IsRootSystem p C ε)

local notation "Ainf" => WittVector p (PreTilt (valuationRing C) p)
local notation "β" => periodBase p C ε hε
local notation "b" => ![(p : Ainf), xi p C ε hε]
local notation "π(" k "," m ")" => Ideal.Quotient.mk (periodIdeal p C ε hε k m)

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102, lines 7946–7948. Before
completion, derived extension along `q ↦ [ε]` is naturally isomorphic
to the normalization of the termwise extended Taylor nerve. -/
def periodNormalizationIso :
    taylorCochains ⋙ (totalDerivedExtensionScalars.{0,0,0} β).functor ≅
      normalizedExtension β :=
  taylorNormalizationIso β (periodBase_flat p C ε hε)

/-- The common map over the period ring, before completion or reduction.
Its first step is the adjoint of the comparison from Habiro cohomology. -/
@[expose] def periodMap :
    habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0} ((periodBase p C ε hε).comp taylor)).functor ⟶
      normalizedExtension β :=
  baseChangeMap β ≫ (periodNormalizationIso p C ε hε).hom

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102, (I.3.5.3.2). The first
arrow followed by normalization after scalar extension, with derived
`(p, ξ)`-completion on both sides. -/
def completedPeriodIso :
    (habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0}
        ((periodBase p C ε hε).comp taylor)).functor) ⋙ derivedCompletionFunctor Ainf b ≅
      normalizedExtension β ⋙ derivedCompletionFunctor Ainf b :=
  periodComparison p C ε hε ≪≫
    Functor.isoWhiskerRight (periodNormalizationIso p C ε hε) (derivedCompletionFunctor Ainf b)

/-- The completed comparison is induced by the same map as the finite comparisons. -/
theorem completedPeriodIso_hom :
    (completedPeriodIso p C ε hε).hom =
      Functor.whiskerRight (periodMap p C ε hε) (derivedCompletionFunctor Ainf b) := by
  rw [completedPeriodIso, Iso.trans_hom, periodComparison_hom, periodMap,
    Functor.whiskerRight_comp]
  rfl

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, lines 1530–1533. At independent
precisions, extend the Taylor cochains directly to `A_inf/(p^k, ξ^m)`.
On the normalized side the quotient is taken in the derived sense. -/
def finiteTaylorIso (k m : ℕ) :
    taylorCochains ⋙ (totalDerivedExtensionScalars.{0,0,0} ((π(k,m)).comp β)).functor ≅
      normalizedExtension β ⋙ (totalDerivedExtensionScalars.{0,0,0} π(k,m)).functor :=
  Functor.isoWhiskerLeft taylorCochains (totalDerivedExtensionScalarsComp.{0,0} β π(k,m)).symm ≪≫
    Functor.isoWhiskerRight (periodNormalizationIso p C ε hε)
      (totalDerivedExtensionScalars.{0,0,0} π(k,m)).functor

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. The derived quotient of
the map from Habiro cohomology is an isomorphism at each pair of precisions. -/
theorem isIso_periodMap_reduction (k m : ℕ) :
    IsIso (Functor.whiskerRight (periodMap p C ε hε)
      (totalDerivedExtensionScalars.{0,0,0} π(k,m)).functor) := by
  rw [periodMap, Functor.whiskerRight_comp]
  exact IsIso.comp_isIso' (period_reduction p C ε hε k m) inferInstance

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102, lines 7910–7919, 7946–7949.
Direct derived extension of Habiro cohomology to the finite ring agrees
with the derived quotient of the normalized, extended Taylor nerve. -/
def finitePeriodIso (k m : ℕ) :
    habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0}
        ((π(k,m)).comp ((periodBase p C ε hε).comp taylor))).functor ≅
      normalizedExtension β ⋙ (totalDerivedExtensionScalars.{0,0,0} π(k,m)).functor :=
  have := isIso_periodMap_reduction p C ε hε k m
  Functor.isoWhiskerLeft habiroCohomology
      (totalDerivedExtensionScalarsComp.{0,0} ((periodBase p C ε hε).comp taylor) π(k,m)).symm ≪≫
    asIso (Functor.whiskerRight (periodMap p C ε hε)
      (totalDerivedExtensionScalars.{0,0,0} π(k,m)).functor)

end Period
end Masullo.ADII.Hab.PeriodNormalization
