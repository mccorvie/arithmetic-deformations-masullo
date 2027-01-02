module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodCompound
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# The maps on alternating cochains extended to integral degrees
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period

open CategoryTheory CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)

attribute [local instance] HasDerivedCategory.standard

local notation "E" t:max => Functor.mapHomologicalComplex (ModuleCat.extendScalars t) (ComplexShape.up ℤ)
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

/-- The unnormalized restriction arrow, extended by zero. -/
@[expose] def restrict_chain (k : X ⟶ (U₀ f).obj Y) : X.extend ι ⟶ (U f).obj (Y.extend ι) :=
  extendMap k ι ≫ (mapHomologicalComplexExtendIso (R f) Y ι).hom

theorem restrict_apply (k : X ⟶ (U₀ f).obj Y) (n : ℕ) (x : (X.extend ι).X n) :
    (Y.extendXIso ι (ComplexShape.embeddingUpNat_f n)).hom
        (((restrict_chain f k).f n) x) =
      k.f n ((X.extendXIso ι (ComplexShape.embeddingUpNat_f n)).hom x) := by
  unfold restrict_chain
  rw [extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ (ComplexShape.embeddingUpNat_f n)]
  exact ConcreteCategory.congr_hom
    ((Y.extendXIso ι (ComplexShape.embeddingUpNat_f n)).inv_hom_id)
    (k.f n ((X.extendXIso ι (ComplexShape.embeddingUpNat_f n)).hom x))

/-- The extended coefficientwise tensor map. -/
@[expose] def tensor_chain (t : (E₀ g).obj Y ⟶ Z) :
    (E g).obj (Y.extend ι) ⟶ Z.extend ι :=
  (mapHomologicalComplexExtendIso (ModuleCat.extendScalars g) Y ι).inv ≫ extendMap t ι

theorem tensor_chain_natural (t : (E₀ g).obj Y ⟶ Z) {N' : N B} (n : N' ⟶ Y) :
    tensor_chain g ((E₀ g).map n ≫ t) =
      (E g).map (extendMap n ι) ≫ tensor_chain g t := by
  unfold tensor_chain
  rw [extendMap_comp, ← Category.assoc, ← mapHomologicalComplexExtendIso_inv_naturality,
    Category.assoc]

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
