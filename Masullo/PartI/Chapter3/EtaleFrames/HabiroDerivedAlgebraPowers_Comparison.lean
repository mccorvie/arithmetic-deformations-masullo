module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraPowers_Regular

/-!
# Comparing power quotients with derived tensors, including the maps

Paper: Complete I.3.2.1.4, p. 85. The underlying complex of a quotient
algebra can be compared using the canonical tensor comparison, and the
comparison is compatible with transition to every lower precision.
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

/-- The comparison from the derived tensor to the explicit quotient. -/
def derived (hr : IsRegular r) (hK : ∀ i, IsSMulRegular (K.X i) r)
    (hq : IsQuotient r q) : (G).obj ((ιD).obj Y) ≅ Q.obj L :=
  @asIso _ _ _ _ _ (comparison_iso r hr hK) ≪≫ Q.mapIso (identify r hq hK)

theorem derived_hom (hr : IsRegular r) (hK : ∀ i, IsSMulRegular (K.X i) r)
    (hq : IsQuotient r q) : (derived r hr hK hq).hom =
      tensorComparison K ((ι₀).obj Y) ≫ Q.map (identify r hq hK).hom := (rfl)

theorem derived_unit (hr : IsRegular r) (hK : ∀ i, IsSMulRegular (K.X i) r)
    (hq : IsQuotient r q) :
    (G).map ((ιD).map (quotient r)) ≫ (derived r hr hK hq).hom =
      (derivedTensorProductRightUnitorIso (Q.obj K)).hom ≫ Q.map q := by
  have he : (G).map ((ιD).map (quotient r)) =
      tensorMap (Q.map (𝟙 K)) (Q.map ((ι₀).map (quotient r))) := by
    rw [tensorMap, Q.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rfl
  have h : (𝟙 K ⊗ₘ (ι₀).map (quotient r)) ≫ (identify r hq hK).hom =
      (ρ_ K).hom ≫ q := by
    refine Eq.trans ?_ (congrArg ((ρ_ K).hom ≫ ·) (reduce_identify r hq hK))
    rw [reduce, Category.assoc, Iso.hom_inv_id_assoc]
  rw [he, derived_hom, tensorComparison_naturality_assoc, ← Q.map_comp, h,
    Q.map_comp, ← Category.assoc]
  exact congrArg (· ≫ Q.map q) (tensorComparison_right_unit K)

variable (s : R) {v : K ⟶ L'}
local notation "Z" => ModuleCat.of R (R ⧸ Ideal.span (singleton s : Set R))

private theorem comm (hK : ∀ i, IsSMulRegular (K.X i) r)
    (hK' : ∀ i, IsSMulRegular (K.X i) s) (hq : IsQuotient r q) (hv : IsQuotient s v)
    (g : Y ⟶ Z) (hg : quotient r ≫ g = quotient s)
    (f : L ⟶ L') (hf : q ≫ f = v) :
    (𝟙 K ⊗ₘ (ι₀).map g) ≫ (identify s hv hK').hom = (identify r hq hK).hom ≫ f := by
  have := reduce_epi r hK
  apply (cancel_epi (reduce r K)).mp
  rw [← Category.assoc, ← Category.assoc _ (identify r hq hK).hom, reduce_identify, hf]
  have e : reduce r K ≫ (𝟙 K ⊗ₘ (ι₀).map g) = reduce s K := by
    rw [reduce, reduce, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp,
      ← Functor.map_comp, hg]
  rw [e, reduce_identify]

theorem derived_natural (hr : IsRegular r) (hs : IsRegular s)
    (hK : ∀ i, IsSMulRegular (K.X i) r) (hK' : ∀ i, IsSMulRegular (K.X i) s)
    (hq : IsQuotient r q) (hv : IsQuotient s v)
    (g : Y ⟶ Z) (hg : quotient r ≫ g = quotient s)
    (f : L ⟶ L') (hf : q ≫ f = v) :
    (G).map ((ιD).map g) ≫ (derived s hs hK' hv).hom =
      (derived r hr hK hq).hom ≫ Q.map f := by
  have he : (G).map ((ιD).map g) =
      tensorMap (Q.map (𝟙 K)) (Q.map ((ι₀).map g)) := by
    rw [tensorMap, Q.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rfl
  rw [he, derived_hom, derived_hom, tensorComparison_naturality_assoc,
    ← Q.map_comp, comm r s hK hK' hq hv g hg f hf, Q.map_comp, Category.assoc]

end Masullo.Complete.EInfinity.PrincipalTensor
