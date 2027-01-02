module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodChainMaps

/-!
# Evaluation of the extended tensor comparison
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period

open CategoryTheory CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)

attribute [local instance] HasDerivedCategory.standard

local notation "R" t:max => ModuleCat.restrictScalars t
local notation "H" t:max =>
  Adjunction.mapHomologicalComplex (ModuleCat.extendRestrictScalarsAdj t) (ComplexShape.up ℤ)

variable {A B S : Type} [CommRing A] [CommRing B] [CommRing S] (f : A →+* B) (g : B →+* S)
open HomologicalComplex
open scoped TensorProduct ChangeOfRings

local notation "ι" => ComplexShape.embeddingUpNat
local notation "N" T:max => CochainComplex (ModuleCat T : Type 1) ℕ
local notation "U₀" t:max => Functor.mapHomologicalComplex (R t) (ComplexShape.up ℕ)
local notation "E₀" t:max => Functor.mapHomologicalComplex (ModuleCat.extendScalars t) (ComplexShape.up ℕ)

variable {Y : N B} {Z : N S} (t : (E₀ g).obj Y ⟶ Z) (n : ℕ)
local notation "b" T:max => HomologicalComplex.extendXIso T ι (ComplexShape.embeddingUpNat_f n)

theorem tensor_chain_f :
    (tensor_chain g t).f n ≫ (b Z).hom =
      (ModuleCat.extendScalars g).map (b Y).hom ≫ t.f n := by
  let m := mapHomologicalComplexExtendIso (ModuleCat.extendScalars g) Y ι
  have h : m.hom ≫ tensor_chain g t = extendMap t ι := Iso.hom_inv_id_assoc m _
  apply (cancel_epi (m.hom.f n)).mp
  rw [← Category.assoc, ← HomologicalComplex.comp_f, h]
  dsimp only [m]
  rw [mapHomologicalComplexExtendIso_hom_f _ _ _ (ComplexShape.embeddingUpNat_f n),
    extendMap_f _ _ (ComplexShape.embeddingUpNat_f n)]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    ← Functor.map_comp_assoc,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

theorem tensor_apply (y : (Y.extend ι).X n) :
    (b Z).hom ((((H g).homEquiv _ _ (tensor_chain g t)).f n) y) =
      (t.f n) ((1 : S) ⊗ₜ[B,g] ((b Y).hom y)) := by
  exact ConcreteCategory.congr_hom (tensor_chain_f g t n) ((1 : S) ⊗ₜ[B,g] y)

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
