module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedFirstAlgebra
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedFirstFrobenius
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedSecondFrobenius

/-!
# The two arrows of the crystalline comparison

Paper: Complete II.3.8.2.1, pp. 208–209. We use the same marked family
and the same middle object for the two arrows in (II.3.8.2.3).
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CanonicalComparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti
open Masullo.Foundations.PrismaticSite Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.PartII.Chapter2
open Prismatic CrystallineTower CrystallineTower.Marked CrystallineTower.CechClosureAbelian
open MarkedDescent MarkedDescent.StringMaps
attribute [local instance] HasDerivedCategory.standard smoothJoint instCocontinuous_of_bs_3_12
attribute [local instance] crystallineBaseFactPrime

universe u

section
open CochainComplex.DerivedExtensionScalars

private theorem extend_target {B R : Type u} [CommRing B] [CommRing R]
    (q : B →+* R) (σ : B →+* B) (τ ρ : R →+* R) (e : τ = ρ)
    (h : q.comp σ = τ.comp q) (g : q.comp σ = ρ.comp q)
    {X : DerivedCategory (ModuleCat.{u+1} B)} {Y : DerivedCategory (ModuleCat.{u+1} R)}
    (x : X ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj X)
    (y : Y ⟶ (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.obj Y)
    (i : (totalDerivedExtensionScalars.{u,u,u+1} q).functor.obj X ⟶ Y)
    (w : Semilinear.extend q σ τ h x ≫ (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.map i =
      i ≫ y) :
    Semilinear.extend q σ ρ g x ≫ (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map i =
      i ≫ (show Y ⟶ (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.obj Y from e ▸ y) := by
  subst ρ
  exact w

private theorem compose_squares {C : Type*} [Category* C] (U : C ⥤ C) {X Y Z : C}
    (a : X ⟶ Y) (b : Y ⟶ Z) (x : X ⟶ U.obj X) (y : Y ⟶ U.obj Y) (z : Z ⟶ U.obj Z)
    (ha : x ≫ U.map a = a ≫ y) (hb : b ≫ z = y ≫ U.map b) :
    (a ≫ b) ≫ z = x ≫ U.map (a ≫ b) := by
  rw [Category.assoc, hb, U.map_comp, ← Category.assoc x, ha, Category.assoc]
end

section Frobenius
variable (p : Nat.Primes) {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (J : JointCompletion N) [Smooth f]

local notation "π" => crystallineProjection p J.normalization
local notation "𝐐" => crystallineBP p J.normalization
local notation "f̂" => J.structureMap f
local notation "Y" => MarkedFamily.twistedTarget f̂ p J.normalization
local notation "σ" => completedFrobenius p J.normalization
local notation "ρ" => basePhi p J.normalization
local notation "first" => globalPrimewiseProjection p f N k J
local notation "second" => canonicalComparison p J.normalization f̂
local notation "Φ" => chartCrystallineAction p J.normalization f̂
local notation "Δ" => StringMaps.action 𝐐 Y ρ (crystalline_phi p J.normalization)

/-- Compatibility of the completed and quotient ring endomorphisms. -/
theorem scalar_square_prime :
    (π).hom.toRingHom.comp σ = (ρ).comp (π).hom.toRingHom := by
  rw [← completedBP_frobenius p J.normalization, ← crystalline_phi p J.normalization]
  exact prism_frob_square π

/-- Scalar extension of the completed Adams Frobenius to the crystalline base. -/
@[expose] def extendedKpFrobenius :
    (ext π).obj (KpB f N k p J) ⟶
      (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.obj ((ext π).obj (KpB f N k p J)) :=
  Semilinear.extend (π).hom.toRingHom σ ρ (scalar_square_prime p N J) (KpBFrobenius f N k p J)

local notation "Ψ" => extendedKpFrobenius p f N k J

/-- The first square expressed over the endomorphism of the quotient ring
used by the crystalline action. -/
theorem projection_basePhi :
    (Ψ) ≫ (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map (first).hom = (first).hom ≫ (Δ) :=
  extend_target (π).hom.toRingHom σ _ ρ (crystalline_phi p J.normalization)
    (by rw [← completedBP_frobenius p J.normalization]; exact prism_frob_square π)
    (scalar_square_prime p N J) (KpBFrobenius f N k p J) (deltaFrob 𝐐 Y) (first).hom
    (globalPrimewiseProjection_frobenius p f N k J)

/-- Paper: Complete II.3.8.2.1, pp. 208–209. The geometric square on the
marked fibre gives both printed squares and equivariance of the composite
identified by comparison_pair. -/
theorem comparison_pair_frobenius (M : MarkedFamily p J.normalization f̂)
    (K : InjectiveResolution M.fibreModules)
    (geom : (canonicalCrystallineIso K).hom ≫ Φ =
      largeProjection ρ M.fibreModulePhi K K ≫
        (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map (canonicalCrystallineIso K).hom) :
    (Ψ) ≫ (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map (first).hom = (first).hom ≫ (Δ) ∧
    (second).hom ≫ Φ = (Δ) ≫ (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map (second).hom ∧
    (first ≪≫ second).hom ≫ Φ =
      (Ψ) ≫ (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map (first ≪≫ second).hom ∧
    first ≪≫ second = (ext π).mapIso (adamsAlphaB f N k p J).symm ≪≫
      (ext π).mapIso (markedSourceComparison M) ≪≫ Fibre.sectionsIso M K ≪≫
        canonicalCrystallineIso K := by
  have h := projection_basePhi p f N k J
  have g := canonicalComparison_frobenius M K geom
  exact ⟨h, g, compose_squares (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory
      (first).hom (second).hom (Ψ) (Δ) Φ h g,
    ((comparison_pair p f N k J).2 M K).2⟩

end Frobenius

section Algebras

open Masullo.ADIV.SmallModel Masullo.ADIV.Interpolation.HodgeTateSpectral
open Prismatic.CrystallineFlatAlgebra CrystallineCoefficientAlgebras
open SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.SectionLimit
open CrystallineEvaluationAlgebra CrystallineScalarAlgebra
open scoped Simplicial
attribute [local instance] uliftCategory

private theorem algebra_edge (R : Type) [CommRing R]
    {X Y : (TotalLoc.derivedAlgebras (CommRingCat.of R)).obj _⦋0⦌}
    (i : HomotopyCategory.mk X ≅ HomotopyCategory.mk Y) :
    ∃ a : Edge X Y, a.IsEquivalence ∧ homMk a = i.hom := by
  have : Quasicategory (TotalLoc.derivedAlgebras (CommRingCat.of R)).obj :=
    (TotalLoc.derivedAlgebras (CommRingCat.of R)).property
  obtain ⟨a, h⟩ := homMk_surjective i.hom
  exact ⟨a, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk a).2 (h ▸ inferInstance), h⟩

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f] {N : AllOrders.Normalized G}
  {p : Nat.Primes} [Fact p.val.Prime] {J : JointCompletion N}
  (k : AllOrders.Choice) (M : MarkedFamily p J.normalization (J.structureMap f))

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "IB" => Ideal.map (toCompletedBase (JointCompletion.prism J) p)
  (GlobalPrism.I (JointCompletion.prism J))
local notation "S" => B ⧸ IB
local notation "π" => crystallineProjection p (JointCompletion.normalization J)
local notation "F" => algebraToDerived (CommRingCat.of B) ⋙ raise B
local notation "U" => algebraToDerived (CommRingCat.of S)
local notation "κ" => KpAlgebraUnderlying f N k p J
local notation "f̂" => JointCompletion.structureMap J f
local notation "cmp" => toDelta (crystallineBP p (JointCompletion.normalization J))
  (MarkedFamily.twistedTarget f̂ p (JointCompletion.normalization J))

/-- The integral algebra equivalence before extension of scalars. Under
adjunction, the identification of the first source is this equivalence
followed by reduction of the strict diagrams of algebras. -/
theorem integralComparison_edge :
    ∃ i : Edge (KpDerivedAlgebra f N k p J) (integralAlgebra M),
      i.IsEquivalence ∧ homMk i = (integralComparison k M).hom ∧
      (extAdj π).homEquiv _ _ (extendedUnderlying k M).inv =
        (κ).inv ≫ (F).map (homMk i) ≫ algebraProjection IB M.algebras := by
  obtain ⟨i, hi, ei⟩ := algebra_edge B (integralComparison k M)
  refine ⟨i, hi, ei, ?_⟩
  rw [ei]
  change (extAdj π).homEquiv _ _ (((ext π).map (κ).inv ≫
    (ext π).map ((F).map (integralComparison k M).hom)) ≫ (markedTensor M).hom) = _
  erw [Category.assoc]
  erw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left,
    markedTensor_adjoint]
  rfl

/-- Paper: Complete II.3.8.2.1, pp. 208–209. Both comparison arrows are
represented by equivalences of coherent commutative algebras. Their
underlying arrows share the middle identification. The first source uses
the scalar extension computed in integralComparison_edge. -/
theorem comparison_pair_algebras (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution (MarkedFamily.completedModules p J.normalization f̂)) :
    ∃ (a : Edge (markedAlgebra M) (middleAlgebra cmp))
      (b : Edge (middleAlgebra cmp) (crystallineAlgebra p J.normalization f̂)),
      a.IsEquivalence ∧ b.IsEquivalence ∧
      homMk a = (firstAlgebra M).hom ∧ homMk b = crystallineEvaluation M ∧
      (raise S).map ((U).map (homMk a)) ≫ (middleUnderlying cmp).hom =
        (extendedUnderlying k M).hom ≫ (globalPrimewiseProjection p f N k J).hom ∧
      (raise S).map ((U).map (homMk b)) ≫ (crystallineUnderlying M K L).hom =
        (middleUnderlying cmp).hom ≫ (canonicalComparison p J.normalization f̂).hom := by
  obtain ⟨a, ha, ea⟩ := algebra_edge S (firstAlgebra M)
  obtain ⟨b, hb, eb⟩ := algebra_edge S (secondAlgebra M)
  refine ⟨a, b, ha, hb, ea, eb, ?_, ?_⟩
  · rw [ea]
    exact firstAlgebra_underlying k M
  · rw [eb]
    exact (secondAlgebra_sections M K L).2

end Algebras
end Masullo.ADIV.PrimeComparison.CanonicalComparison
