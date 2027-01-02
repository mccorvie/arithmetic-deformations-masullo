module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TransposeBack
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ReductionTest

/-!
# Ordinary cohomology implies the reduced test

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
It is enough to check the ordinary transpose on each cohomology
group, before any reduction of the complexes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
open CategoryTheory CategoryTheory.Limits DerivedCategory CochainComplex
open Masullo.ADIV.PrimeComparison.FiniteFixed

attribute [local instance] HasDerivedCategory.standard
variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)

local notation "H(" R "," n ")" => homologyFunctor (ModuleCat R : Type 2) n


theorem from_plainTranspose (hf : f.Flat) (p : ℕ)
    {X : DerivedCategory (ModuleCat.{1} R)} {Y : DerivedCategory (ModuleCat.{1} S)}
    (b : X ⟶ (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.obj Y)
    (I : Set S) (hI : ∀ x ∈ I, ∃ y ∈ I, ∃ z ∈ I, x = y * z)
    (h : ∀ i : ℤ, ∀ x ∈ I, killsDefect x (plainTranspose f i b)) :
    ∀ i : ℤ, ∀ x ∈ I, killsDefect x (transposeH f p i b) := by
  let u := ((extendAdj f).homEquiv X Y).symm b
  have hu (i : ℤ) (x : S) (hx : x ∈ I) : killsDefect x ((H(S,i)).map u) :=
    killsDefect.derived_transpose f hf i b x (h i x hx)
  intro i x hx
  exact transposeH_of_reduced f hf p i b x (reduce_defect p u I hI hu i x hx)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
