module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Unit
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineExtended_Criterion

/-!
# The exact cochain compatibility test

Paper: Complete II.3.8.2.1, p. 208. Reduce comparison of the two readings
to one square with the fixed cochain normalizations and the ordinary
tensor of the small alternating complexes. This calculation eliminates
all changes of universe and all resolutions.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineExtended

open CategoryTheory HomologicalComplex SSet SSet.HomotopyCategory TauCeti
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.SmallModel Masullo.Complete.EInfinity
open CAlgEndpoint AlgebraScalar AlgebraTotalization CochainComplex.DerivedExtensionScalars
open CrystallineCoefficientAlgebras MarkedDescent CrystallineScalarAlgebra Fibre.Transpose
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
attribute [local instance] HasDerivedCategory.standard modAdditive

section Adjunction

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
  {a : (TotalLoc.derivedAlgebras R).obj.HomotopyCategory}
  {X : CochainComplex (ModuleCat.{0} R) ℤ}
local notation "U" T:max => algebraToDerived (CommRingCat.of T)
local notation "E" => Functor.mapHomologicalComplex (ModuleCat.extendScalars φ) (ComplexShape.up ℤ)

/-- The three adjunctions, with no normalization assumptions. -/
theorem tensor_on_complex (i : (U R).obj a ≅ DerivedCategory.Q.obj X)
    {Y : CochainComplex (ModuleCat.{0} S) ℤ} (g : (E).obj X ⟶ Y) :
    (totalDerivedExtensionScalars.{0,0,1} φ).adjunction.homEquiv _ _
      ((tensor φ).app a ≫ (raise S).map (toOrdinary φ i ≫ DerivedCategory.Q.map g)) =
    (raise R).map i.hom ≫ (raise R).map
      (DerivedCategory.Q.map (((ModuleCat.extendRestrictScalarsAdj.{0,0,0} φ).mapHomologicalComplex
        (.up ℤ)).homEquiv _ _ g) ≫
          (ModuleCat.restrictScalars.{0} φ).mapDerivedCategoryFactors.inv.app Y) ≫
      (exchange φ).hom.app (DerivedCategory.Q.obj Y) := by
  erw [Adjunction.homEquiv_naturality_right, tensor_adjoint, Category.assoc,
    ← (exchange φ).hom.naturality (toOrdinary φ i ≫ DerivedCategory.Q.map g), ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, unit_comp, CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

end Adjunction

section Cochains

variable {B : Type} [CommRing B] (H : Ideal B) {I : Type} [SmallCategory I]
  (D : I ⥤ CommAlgCat.{0} B)

local notation "S" => B ⧸ H
local notation "q" => Ideal.Quotient.mk H
local notation "ex" => extend (q)
local notation "F" => cartierFibre H
local notation "Z" => strings D
local notation "W" => strings (D ⋙ F)
local notation "K" => HomologicalComplex.extend (Functor.obj (cochains B) (Z)) ComplexShape.embeddingUpNat
local notation "L" => HomologicalComplex.extend (Functor.obj (cochains S) (W)) ComplexShape.embeddingUpNat
local notation "U" T:max => algebraToDerived (CommRingCat.of T)
local notation "V" T:max => U T ⋙ raise T
local notation "Y" => HomotopyCategory.mk (derivedAlgebra (Z))
local notation "reg" => Fibre.Regular H (D ⋙ forgetMod B)

/-- The candidate determined directly by ordinary scalar extension of
the alternating cochains and the two normalization maps. -/
@[expose] def cochainMap :
    (U (S)).obj ((mapHomotopyCategory (ex)).obj (Y)) ⟶
      (U (S)).obj (.mk (derivedAlgebra (W))) :=
  (toOrdinary (q) (X := K) (derivedUnderlying (Z)) ≫ DerivedCategory.Q.map (ordinary H D)) ≫
    (derivedUnderlying (W)).inv

theorem cochainMap_adjoint :
    (totalDerivedExtensionScalars.{0,0,1} q).adjunction.homEquiv _ _
        ((tensor (q)).app (Y) ≫ (raise (S)).map (cochainMap H D)) = algebraProjection H D := by
  have a := tensor_on_complex (q) (a := Y) (X := K) (derivedUnderlying (Z))
    («Y» := L) (ordinary H D)
  erw [ordinary, Equiv.apply_symm_apply] at a
  erw [cochainMap, CategoryTheory.Functor.map_comp, ← Category.assoc, Adjunction.homEquiv_naturality_right, a,
    Category.assoc, Category.assoc, algebraProjection, totalProjection]
  symm
  refine congrArg ((CrystallineScalarAlgebra.underlying D).hom ≫ ·) ?_
  exact Category.assoc _ ((exchange (q)).hom.app (DerivedCategory.Q.obj (L))) _

private theorem check_adjoint {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {P : C ⥤ D} {R : D ⥤ C} (a : P ⊣ R) {G : E ⥤ D} (hG : G.FullyFaithful)
    {x : C} {y z : E} (f : P.obj x ⟶ G.obj y) (hf : IsIso f) (v w : y ⟶ z)
    {g : x ⟶ R.obj (G.obj z)} (e : a.homEquiv x _ (f ≫ G.map v) = g) :
    a.homEquiv x _ (f ≫ G.map w) = g ↔ w = v := by
  rw [← e, Equiv.apply_eq_iff_eq, cancel_epi]
  exact ⟨fun h => hG.map_injective h, congrArg G.map⟩

/-- Test the projection formula for any arrow between the two actual
derived algebras, using only small complexes. -/
theorem cochainMap_iff (h : reg) (u : (mapHomotopyCategory (ex)).obj (Y) ⟶
    HomotopyCategory.mk (derivedAlgebra (W))) :
    (totalDerivedExtensionScalars.{0,0,1} q).adjunction.homEquiv _ _
        ((tensor (q)).app (Y) ≫ (V (S)).map u) = algebraProjection H D ↔
      (U (S)).map u ≫ (derivedUnderlying (W)).hom =
        toOrdinary (q) (X := K) (derivedUnderlying (Z)) ≫ DerivedCategory.Q.map (ordinary H D) := by
  refine (check_adjoint (totalDerivedExtensionScalars.{0,0,1} q).adjunction
    (raiseFullyFaithful (S)) _ (tensor_isIso (q) (Y) (algebraIso H D h))
    (cochainMap H D) ((U (S)).map u) (cochainMap_adjoint H D)).trans ?_
  exact (Iso.eq_comp_inv (derivedUnderlying (W)))

end Cochains

section Marking
open AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.Interpolation.HodgeTateSpectral Masullo.PartII.Chapter2
open Prismatic CrystallineTower.Marked CanonicalComparison
open scoped Simplicial
attribute [local instance] smoothJoint crystallineBaseFactPrime
variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f] {N : AllOrders.Normalized G}
  {p : Nat.Primes} [Fact p.val.Prime] {J : JointCompletion N}
  (k : AllOrders.Choice)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "IB" => Ideal.map (toCompletedBase (JointCompletion.prism J) p)
  (GlobalPrism.I (JointCompletion.prism J))
local notation "S" => B ⧸ IB
local notation "π" => crystallineProjection p (JointCompletion.normalization J)
local notation "F" => algebraToDerived (CommRingCat.of B) ⋙ raise B
local notation "U" => algebraToDerived (CommRingCat.of S)
local notation "κ" => KpAlgebraUnderlying f N k p J
local notation "f̂" => JointCompletion.structureMap J f
variable (M : MarkedFamily p J.normalization (J.structureMap f))
local notation "q" => Ideal.Quotient.mk (IB)
local notation "D" => CrystallineTower.Marked.MarkedFamily.algebras M
local notation "Z" => strings (D)
local notation "W" => strings ((D) ⋙ cartierFibre (IB))
local notation "C" => HomologicalComplex.extend (Functor.obj (cochains B) (Z))
  ComplexShape.embeddingUpNat

/-- The two identifications at Kp agree exactly when the fixed normalization
of the integral and reduced cochains carries the underlying quotient edge
to the ordinary chain comparison. -/
theorem moduleTensor_iff_cochains :
    (moduleTensor (f := f) (J := J) (p := p) k).hom = (source k M).inv ↔
      (U).map (homMk (reduction M)) ≫ (derivedUnderlying (W)).hom =
        toOrdinary (q) (X := C) (derivedUnderlying (Z)) ≫
          DerivedCategory.Q.map (ordinary (IB) M.algebras) :=
  (source_iff_adjoint k M).trans
    (cochainMap_iff (IB) M.algebras (marked_kernel M) (homMk (reduction M)))

end Marking

end Masullo.ADIV.PrimeComparison.CrystallineExtended
