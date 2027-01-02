module

public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Agreement
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Unit
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineCoherentNormalization_Family
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineCoherentNormalization_Ordinary

/-!
# The canonical tensor map on the regular string family
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineExtended

open CategoryTheory HomologicalComplex SSet SSet.HomotopyCategory TauCeti
open Masullo.ADIV.SmallModel Masullo.Complete.EInfinity
open MonoidalClosed Holim.OrdinalResolution
open CAlgEndpoint DiscreteResolution AlgebraScalar SectionLimit AlgebraTotalization OperatorDescent
open CrystallineCoefficientAlgebras MarkedDescent CrystallineScalarAlgebra CoherentNormalization
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard uliftCategory modAdditive

variable {B : Type} [CommRing B] (H : Ideal B) (I : Type) [SmallCategory I]
local notation "S" => B ⧸ H
local notation "q" => Ideal.Quotient.mk H
local notation "F" => cartierFibre H
local notation "T" => ObjectProperty.FullSubcategory (regular H I)
local notation "Zt" t:max => Functor.obj (beforeStrings H I) t
local notation "Wt" t:max => Functor.obj (afterStrings H I) t
local notation "apexAt" t:max => NatTrans.app (Iso.hom (familyIso H I)) t

local notation "lin" t:max => linear H (ObjectProperty.FullSubcategory.obj t)
  (ObjectProperty.FullSubcategory.property t)
local notation "coeff" t:max => NatTrans.app
  (Iso.hom (reindexIso (q) (Zt t) (Wt t) (lin t))) indexCone.pt
local notation "Alg" V:max => algebraToDerived (CommRingCat.of V)
local notation "K" t:max => HomologicalComplex.extend (Functor.obj (cochains B) (Zt t))
  ComplexShape.embeddingUpNat

theorem scalar_on_family (t : T) :
    (Alg (S)).map (apexAt t) ≫ (output (S)).hom.app (Wt t) =
      toOrdinary (q) (a := .mk (derivedAlgebra (Zt t))) (X := K t) ((output B).app (Zt t)) ≫ DerivedCategory.Q.map (coeff t) := by
  obtain ⟨b,hb,he,h₀⟩ := crystalline_level H I t
  have h := family_realizes H I t
  rw [← he] at h
  exact agreement_toOrdinary (q) (Zt t) (Wt t) (lin t) (total_regular H t.obj t.property)
    b hb h₀ (apexAt t) h

variable {I} (D : I ⥤ CommAlgCat.{0} B)
local notation "reg" => Fibre.Regular H (D ⋙ forgetMod B)
local notation "Z₀" => strings D
local notation "W₀" => strings (D ⋙ F)
local notation "C" => HomologicalComplex.extend (Functor.obj (cochains B) (Z₀))
  ComplexShape.embeddingUpNat

/-- Paper: Complete II.3.8.2.1, p. 208. The actual algebra comparison on regular
strings induces the ordinary map on cochains under the marked normalization. -/
theorem scalar_on_strings (h : reg) :
    (Alg (S)).map (atStrings H D h).hom ≫ (derivedUnderlying (W₀)).hom =
      toOrdinary (q) (X := C) (derivedUnderlying (Z₀)) ≫ DerivedCategory.Q.map (ordinary H D) := by
  erw [derivedUnderlying_marked, derivedUnderlying_marked, ← coefficient_ordinary H D h]
  exact scalar_on_family H I ⟨D,h⟩

end Masullo.ADIV.PrimeComparison.CrystallineExtended
