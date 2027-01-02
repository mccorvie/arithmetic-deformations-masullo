module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraPowers_Comparison

/-!
# Naturality of the derived quotient comparison in the complex

Paper: Complete I.3.5.1.1, p. 98. Complement the comparison for
varying powers with the map induced by any commutative square
between the two strict quotient presentations.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.PrincipalTensor
open CategoryTheory Limits MonoidalCategory HomologicalComplex
open CochainComplex.DerivedTensor DerivedCategory
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open scoped TensorProduct Pointwise
universe u
variable {R : Type u} [CommRing R]
local notation "upZ" => ComplexShape.up ℤ
local notation "ι₀" => CochainComplex.singleFunctor (ModuleCat R) 0
local notation "R₀" => ModuleCat.of R R
local notation "unitR" => (𝟙_ (CochainComplex (ModuleCat R) ℤ))
variable (r : R)
local notation "I" => (Ideal.span (singleton r : Set R))
local notation "Y" => (ModuleCat.of R (R ⧸ (I)))

attribute [local instance] HasDerivedCategory.standard

variable {K L L' : CochainComplex (ModuleCat.{u} R) ℤ}
local notation "τ" => canonicalDerivedTensorProductFunctor R
local notation "ιD" => DerivedCategory.singleFunctor (ModuleCat R) 0
local notation "G" => Functor.obj τ (DerivedCategory.Q.obj K)

variable {q : K ⟶ L}


variable {K' : CochainComplex (ModuleCat.{u} R) ℤ} {v : K' ⟶ L'}

theorem derived_left (hr : IsRegular r) (hK : ∀ i, IsSMulRegular (K.X i) r)
    (hK' : ∀ i, IsSMulRegular (K'.X i) r) (hq : IsQuotient r q) (hv : IsQuotient r v)
    (f : K ⟶ K') (g : L ⟶ L') (he : q ≫ g = f ≫ v) :
    ((τ).map (Q.map f)).app ((ιD).obj Y) ≫ (derived r hr hK' hv).hom =
      (derived r hr hK hq).hom ≫ Q.map g := by
  have hh : (f ⊗ₘ 𝟙 ((ι₀).obj Y)) ≫ (identify r hv hK').hom =
      (identify r hq hK).hom ≫ g := by
    have := reduce_epi r hK
    apply (cancel_epi (reduce r K)).mp
    rw [← Category.assoc, ← reduce_natural, Category.assoc, reduce_identify,
      ← Category.assoc, reduce_identify, he]
  have hm : ((τ).map (Q.map f)).app ((ιD).obj Y) =
      tensorMap (Q.map f) (Q.map (𝟙 ((ι₀).obj Y))) := by
    rw [tensorMap, Q.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  rw [hm, derived_hom, derived_hom, tensorComparison_naturality_assoc,
    ← Q.map_comp, hh, Q.map_comp, Category.assoc]

end Masullo.Complete.EInfinity.PrincipalTensor
