module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodTensorDegree

/-!
# Recognizing the coefficient map from its values
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period

open CategoryTheory CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)

attribute [local instance] HasDerivedCategory.standard

local notation "R" t:max => ModuleCat.restrictScalars t

variable {A B S : Type} [CommRing A] [CommRing B] [CommRing S] (f : A →+* B) (g : B →+* S)
local notation "U" t:max => Functor.mapHomologicalComplex (R t) (ComplexShape.up ℤ)
open HomologicalComplex
open scoped TensorProduct ChangeOfRings

local notation "ι" => ComplexShape.embeddingUpNat
local notation "N" T:max => CochainComplex (ModuleCat T : Type 1) ℕ
local notation "U₀" t:max => Functor.mapHomologicalComplex (R t) (ComplexShape.up ℕ)
local notation "E₀" t:max => Functor.mapHomologicalComplex (ModuleCat.extendScalars t) (ComplexShape.up ℕ)
variable {X : N A} {Y : N B} {Z : N S}
local notation "atNat" T:max n:max => HomologicalComplex.extendXIso T ι (ComplexShape.embeddingUpNat_f n)

/-- The value on ordinary cochains determines the actual transpose
on the two-sided alternating complexes. Negative terms vanish. -/
theorem compound_eq (k : X ⟶ (U₀ f).obj Y) (t : (E₀ g).obj Y ⟶ Z)
    (a : X.extend ι ⟶ (U (g.comp f)).obj (Z.extend ι))
    (ha : ∀ (n : ℕ) (x : (X.extend ι).X n),
      (atNat Z n).hom (a.f n x) =
        t.f n ((1 : S) ⊗ₜ[B,g] k.f n ((atNat X n).hom x))) :
    compound f g (restrict_chain f k) (tensor_chain g t) = a := by
  ext i : 1
  by_cases hi : ∃ n : ℕ, (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
    apply (ModuleCat.mono_iff_injective (atNat Z n).hom).mp inferInstance
    rw [compound_apply]
    refine (tensor_apply g t n (((restrict_chain f k).f n) x)).trans ?_
    rw [ha]
    exact congrArg (fun y => t.f n ((1 : S) ⊗ₜ[B,g] y)) (restrict_apply f k n x)
  · exact (X.isZero_extend_X ι i (fun n h => hi ⟨n, h⟩)).eq_of_src _ _

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
