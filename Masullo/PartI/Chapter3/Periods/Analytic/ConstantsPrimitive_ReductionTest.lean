module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConeTest

/-!
# Passing the annihilator test through derived reduction

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The annihilators of interest split into products of annihilators
of the same kind. This permits both cone passages.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory Limits
open Masullo.ADIV.PrimeComparison.FiniteFixed ModMuBypass

attribute [local instance] HasDerivedCategory.standard
variable {A : Type 1} [CommRing A]
local notation "H(" n ")" => homologyFunctor (ModuleCat A : Type 2) (n : ℤ)
local notation "D" => DerivedCategory (ModuleCat A : Type 2)

/-- The kernel and cokernel test survives reduction for any family
of scalars in which every member is a product of two members. -/
theorem reduce_defect (p : ℕ) {X Y : D} (a : X ⟶ Y)
    (I : Set A) (hI : ∀ x ∈ I, ∃ y ∈ I, ∃ z ∈ I, x = y * z)
    (h : ∀ i : ℤ, ∀ x ∈ I, killsDefect x ((H(i)).map a)) :
    ∀ i : ℤ, ∀ x ∈ I, killsDefect x ((derivedReduction p ⋙ H(i)).map a) := by
  obtain ⟨Z,b,d,ht⟩ := distinguished_cocone_triangle a
  have hz (x : A) (hx : x ∈ I) (i : ℤ) (m : (H(i)).obj Z) : x • m = 0 := by
    obtain ⟨u,hu,v,hv,rfl⟩ := hI x hx
    exact third_of_defect _ ht u v i (h i u hu) (h (i+1) v hv) m
  obtain ⟨W,u,v,hs⟩ := distinguished_cocone_triangle ((derivedReduction p).map a)
  obtain ⟨e⟩ := reducedConeIso p _ ht u v hs
  intro i x hx
  refine defect_of_third _ hs x ?_ i
  intro j w
  obtain ⟨r,hr,s,hs',rfl⟩ := hI x hx
  apply (ModuleCat.mono_iff_injective ((H(j)).map e.inv)).mp inferInstance
  rw [map_smul, map_zero]
  exact reduced_smul p Z r s (hz r hr) (hz s hs') j _

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
