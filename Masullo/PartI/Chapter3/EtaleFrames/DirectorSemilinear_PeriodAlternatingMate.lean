module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodCompoundEq

/-!
# The composite mate with prescribed markings
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period

open CategoryTheory CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)

attribute [local instance] HasDerivedCategory.standard

local notation "D" T:max => DerivedCategory (ModuleCat T : Type 1)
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

/-- Read the iterated derived extension on the given alternating
complex. The two chain-level inputs are the marked first transpose and
the equality of the composite coefficient maps on original elements. -/
theorem alternating_mate {N' : N B} {M : D A}
    (d : Q.obj (X.extend ι) ⟶ M)
    (v : (totalDerivedExtensionScalars.{0,0,0} f).functor.obj M ⟶ Q.obj (N'.extend ι))
    (i : N' ⟶ Y) (k : X ⟶ (U₀ f).obj Y) (t : (E₀ g).obj Y ⟶ Z)
    (a : X.extend ι ⟶ (U (g.comp f)).obj (Z.extend ι))
    (hv : d ≫ (totalDerivedExtensionScalars.{0,0,0} f).adjunction.homEquiv _ _ v ≫
        (R f).mapDerivedCategory.map (Q.map (extendMap i ι)) =
      Q.map (restrict_chain f k) ≫ (R f).mapDerivedCategoryFactors.inv.app (Y.extend ι))
    (ha : ∀ (n : ℕ) (x : (X.extend ι).X n),
      (atNat Z n).hom (a.f n x) =
        t.f n ((1 : S) ⊗ₜ[B,g] k.f n ((atNat X n).hom x))) :
    (totalDerivedExtensionScalars.{0,0,0} (g.comp f)).adjunction.homEquiv _ _
      ((totalDerivedExtensionScalars.{0,0,0} (g.comp f)).functor.map d ≫
        (totalDerivedExtensionScalarsComp.{0,0} f g).inv.app M ≫
          (totalDerivedExtensionScalars.{0,0,0} g).functor.map v ≫
            (totalDerivedExtensionScalars.{0,0,0} g).comparison.app (N'.extend ι) ≫
            Q.map (tensor_chain g ((E₀ g).map i ≫ t))) =
      Q.map a ≫ (R (g.comp f)).mapDerivedCategoryFactors.inv.app (Z.extend ι) := by
  rw [tensor_chain_natural, compound_mate f g d v _ _ _ hv, compound_eq f g k t a ha]

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
