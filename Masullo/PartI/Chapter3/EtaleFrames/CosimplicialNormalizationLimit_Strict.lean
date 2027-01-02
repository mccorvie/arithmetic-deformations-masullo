module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Diagram

/-!
# Strict diagrams of K-injective complexes

A functor with values in K-injective complexes is a functor to the underlying category of the
differential graded category of K-injective complexes, with a natural map to its K-injective
replacement.

Paper: Complete, I.1.6.4.3, p. 46.
-/

public section
noncomputable section

open CategoryTheory TauCeti TauCeti.DGNerve
open CochainComplex CochainComplex.HomComplex

namespace Masullo.Complete.EInfinity.Holim

universe v u

variable {R : Type} [CommRing R]

/-- A diagram of K-injective complexes, as a functor to the category of closed morphisms. -/
@[expose] def strict {C : Type u} [Category.{v} C] (F : C ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    (h : ∀ c, (F.obj c).IsKInjective) :
    C ⥤ ForgetEnrichment (CochainComplex (ModuleCat.{0} R) ℤ) (KInj R) where
  obj c := ForgetEnrichment.of _ (⟨F.obj c, h c⟩ : KInj R)
  map {c d} f := closedOf ⟨F.obj c, h c⟩ ⟨F.obj d, h d⟩ (F.map f)
  map_id c := by rw [F.map_id]; exact closedOf_id ⟨F.obj c, h c⟩
  map_comp f g := by
    rw [F.map_comp]
    exact closedOf_comp ⟨F.obj _, h _⟩ ⟨F.obj _, h _⟩ ⟨F.obj _, h _⟩ _ _

/-- The natural map from a diagram of K-injective complexes to its replacement. -/
def strictToReplacement {C : Type u} [Category.{v} C]
    (F : C ⥤ CochainComplex (ModuleCat.{0} R) ℤ) (h : ∀ c, (F.obj c).IsKInjective) :
    strict F h ⟶ F ⋙ replacementFunctor R where
  app c := closedOf ⟨F.obj c, h c⟩ (replacement (F.obj c))
    ((ιInjectiveReplacement (ModuleCat.{0} R)).app (F.obj c))
  naturality c d f := by
    refine (closedOf_comp ⟨F.obj c, h c⟩ ⟨F.obj d, h d⟩
      (replacement (F.obj d)) _ _).symm.trans (Eq.trans ?_
      (closedOf_comp ⟨F.obj c, h c⟩ (replacement (F.obj c))
        (replacement (F.obj d)) _
          ((injectiveReplacement (ModuleCat.{0} R)).map (F.map f))))
    exact congrArg _ ((ιInjectiveReplacement (ModuleCat.{0} R)).naturality (F.map f))

theorem strictToReplacement_app {C : Type u} [Category.{v} C]
    (F : C ⥤ CochainComplex (ModuleCat.{0} R) ℤ) (h : ∀ c, (F.obj c).IsKInjective) (c : C) :
    (strictToReplacement F h).app c = closedOf ⟨F.obj c, h c⟩ (replacement (F.obj c))
      ((ιInjectiveReplacement (ModuleCat.{0} R)).app (F.obj c)) := (rfl)

end Masullo.Complete.EInfinity.Holim
