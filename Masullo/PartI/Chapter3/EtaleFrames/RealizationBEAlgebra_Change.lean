module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Core

/-! # Extension of coefficients on the action maps and their derived tensor domains -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory MonoidalCategory HomologicalComplex
open Masullo.ADII.Higher BarrattEccles InjectionBar Masullo.ADII.Hab.PrimePower.CosimplicialCup
open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)
open scoped Mixed
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}} {S : Type} [CommRing S] (φ : R →+* S)
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "D" => DerivedCategory (ModuleCat S : Type 1)
local notation "G" => TotalDerivedExtensionScalars.functor (scalarExtension φ)
local notation "T(" X "," Y ")" =>
  Functor.obj (Functor.obj (DerivedTensorProduct.tensor (canonicalDerivedTensorProduct S)) X) Y
local notation "V(" X ")" => Functor.obj G (Q.obj X)
local notation "M(" X "," r ")" => many (fun _ : Fin r ↦ X)
local notation "m(" f "," r ")" => manyMap (fun _ : Fin r ↦ f)

/-- Change of coefficients on underlying complexes, functorial on strict dg maps. -/
@[expose] def BEAlgebra.change : BEAlgebra R ⥤ CochainComplex (ModuleCat.{0} S) ℤ :=
  BEAlgebra.forget R ⋙ changeComplex φ

/-- This change computes total derived extension over the original ring. -/
def BEAlgebra.changeComparison :
    BEAlgebra.change φ ⋙ Q ≅ BEAlgebra.forget R ⋙ Q ⋙ G :=
  Functor.isoWhiskerLeft (BEAlgebra.forget R) (changeIso φ)

theorem BEAlgebra.change_weak {A B : BEAlgebra R} (u : A ⟶ B) (h : BEQuasiIso R u) :
    QuasiIso ((BEAlgebra.change φ).map u) :=
  changeComplex_quasiIso φ u.map h

theorem BEZigzag.change {A B : BEAlgebra R} (h : BEZigzag A B) :
    Nonempty (Q.obj ((BEAlgebra.change φ).obj A) ≅ Q.obj ((BEAlgebra.change φ).obj B)) := by
  induction h with
  | rel A B h =>
    obtain ⟨f,hf⟩ := h
    have := BEAlgebra.change_weak φ f hf
    exact ⟨asIso (Q.map ((BEAlgebra.change φ).map f))⟩
  | refl => exact ⟨Iso.refl _⟩
  | symm _ _ _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ _ _ _ ih ik => exact ⟨ih.some ≪≫ ik.some⟩

namespace RealizationBE

/-- Compare the derived tensor of two scalar extensions with the
scalar extension of their ordinary tensor, without a flatness hypothesis. -/
@[expose] def comparePair (X Y : Ch) : T(V(X),V(Y)) ⟶ V(X ⊗ Y) :=
  (scalarTensorIso φ (Q.obj X) (Q.obj Y)).hom ≫ (G).map (tensorComparison X Y)

@[reassoc]
theorem comparePair_natural {X X' Y Y' : Ch} (a : X ⟶ X') (b : Y ⟶ Y') :
    tensorMap ((G).map (Q.map a)) ((G).map (Q.map b)) ≫ comparePair φ X' Y' =
      comparePair φ X Y ≫ (G).map (Q.map (a ⊗ₘ b)) := by
  rw [comparePair, comparePair, scalarTensorIso_natural_assoc, Category.assoc,
    ← Functor.map_comp, tensorComparison_naturality, Functor.map_comp]

/-- Right-associated derived tensor inputs, including the empty tensor. -/
@[expose] def inputs (X : Ch) : ℕ → D
  | 0 => V(𝟙_ Ch)
  | r+1 => T(V(X),inputs X r)

@[expose] def inputsMap {X Y : Ch} (f : X ⟶ Y) : ∀ r, inputs φ X r ⟶ inputs φ Y r
  | 0 => 𝟙 _
  | r+1 => tensorMap ((G).map (Q.map f)) (inputsMap f r)

/-- The natural comparison, iterated over all the inputs. -/
@[expose] def compareInputs (X : Ch) : ∀ r, inputs φ X r ⟶ V(M(X,r))
  | 0 => 𝟙 _
  | r+1 => tensorMap (𝟙 V(X)) (compareInputs X r) ≫ comparePair φ X M(X,r)

theorem compareInputs_natural {X Y : Ch} (f : X ⟶ Y) (r : ℕ) :
    inputsMap φ f r ≫ compareInputs φ Y r =
      compareInputs φ X r ≫ (G).map (Q.map m(f,r)) := by
  induction r with
  | zero =>
    change 𝟙 V(𝟙_ Ch) ≫ 𝟙 _ = 𝟙 _ ≫ (G).map (Q.map (𝟙 (𝟙_ Ch)))
    rw [Q.map_id, (G).map_id]
  | succ r ih =>
    erw [inputsMap, compareInputs, compareInputs, ← Category.assoc, tensorMap_comp,
      Category.comp_id, ih, ← Category.id_comp ((G).map (Q.map f)), ← tensorMap_comp,
      Category.assoc, comparePair_natural, ← Category.assoc]
    rfl

local notation "P" r:max => beCochains R r
local notation "Z" A:max => Functor.obj (realization R) A

/-- Scalar extension of the actual arity map on the resolved tensor complex. -/
@[expose] def changeAction (A : ChainAlgebra R) (r : ℕ) :
    (changeComplex φ).obj (P r ⊗ M(Z A,r)) ⟶ (BEAlgebra.change φ).obj (realizationBEAlgebra A) :=
  (changeComplex φ).map (dgAction A r)

theorem changeAction_natural {A B : ChainAlgebra R} (f : A ⟶ B) (r : ℕ) :
    changeAction φ A r ≫ (BEAlgebra.change φ).map ((realizationBEFunctor R).map f) =
      (changeComplex φ).map (𝟙 (P r) ⊗ₘ m((realization R).map f,r)) ≫ changeAction φ B r := by
  change (changeComplex φ).map _ ≫ (changeComplex φ).map ((realization R).map f) =
    _ ≫ (changeComplex φ).map (dgAction B r)
  rw [← Functor.map_comp, ← Functor.map_comp, dgAction_natural]

theorem changeAction_comparison (A : ChainAlgebra R) (r : ℕ) :
    Q.map (changeAction φ A r) ≫ (BEAlgebra.changeComparison φ).hom.app (realizationBEAlgebra A) =
      (changeIso φ).hom.app (P r ⊗ M(Z A,r)) ≫ (G).map (Q.map (dgAction A r)) :=
  (changeIso φ).hom.naturality (dgAction A r)

/-- The arity operation with derived tensor inputs after extension of scalars.
The parameter complex is extended along the same homomorphism. -/
@[expose] def derivedAction (A : ChainAlgebra R) (r : ℕ) :
    T(V(P r),inputs φ (Z A) r) ⟶ V(Z A) :=
  tensorMap (𝟙 V(P r)) (compareInputs φ (Z A) r) ≫ comparePair φ (P r) M(Z A,r) ≫
    (G).map (Q.map (dgAction A r))

theorem derivedAction_natural {A B : ChainAlgebra R} (f : A ⟶ B) (r : ℕ) :
    tensorMap (𝟙 V(P r)) (inputsMap φ ((realization R).map f) r) ≫ derivedAction φ B r =
      derivedAction φ A r ≫ (G).map (Q.map ((realization R).map f)) := by
  have ht := comparePair_natural φ (𝟙 (P r)) m((realization R).map f,r)
  rw [Q.map_id, (G).map_id] at ht
  rw [derivedAction, derivedAction, ← Category.assoc, tensorMap_comp, compareInputs_natural,
    ← tensorMap_comp, Category.assoc, ← Category.assoc (tensorMap _ ((G).map _)), ht]
  simp only [Category.assoc, ← Functor.map_comp, dgAction_natural]

end RealizationBE
end Masullo.Complete.EInfinity
