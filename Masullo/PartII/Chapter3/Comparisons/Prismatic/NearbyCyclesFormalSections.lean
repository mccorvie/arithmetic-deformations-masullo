module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalSections_Sites
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Formal

/-!
# One restriction for both comparisons on the perfect marked tests

Complete, Theorem II.3.8.4.1, p. 211. For a formal arrow use its action
on perfect markings. A map of coefficients after this change of site gives
a map of derived sections. Both comparison squares follow from squares of
complexes of sheaves, with the same map on locally constant coefficients.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections

open CategoryTheory Category Limits DerivedCategory
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough pushAdditive

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (g : target P S ⟶ target P R)

local notation "J" => LiftConstants.testTopology p S
local notation "K" => LiftConstants.testTopology p R
local notation "ΓR" => ResidueFibre.sections p R
local notation "ΓS" => ResidueFibre.sections p S
local notation "DR" => ResidueFibre.derivedSections p R
local notation "DS" => ResidueFibre.derivedSections p S
local notation "Z" => ComplexShape.up ℤ

variable [(pullPerfect g).op.IsContinuous
  (LiftConstants.testTopology p S) (LiftConstants.testTopology p R)]

/-- Restrict a bounded below complex of sheaves termwise along the
formal arrow on the perfect marked tests. -/
@[expose] def reindex :
    CochainComplex.Plus (Sheaf (LiftConstants.testTopology p R) AddCommGrpCat.{u+1}) ⥤
      CochainComplex.Plus (Sheaf (LiftConstants.testTopology p S) AddCommGrpCat.{u+1}) :=
  ((pullPerfect g).op.sheafPushforwardContinuous AddCommGrpCat.{u+1} J K).mapCochainComplexPlus

variable {A B : CochainComplex.Plus (Sheaf (LiftConstants.testTopology p R) AddCommGrpCat.{u+1})}
  {L M : CochainComplex.Plus (Sheaf (LiftConstants.testTopology p S) AddCommGrpCat.{u+1})}

/-- On ordinary cochains first restrict families, then apply the coefficient map. -/
@[expose] def cochains (a : (reindex g).obj A ⟶ L) :
    ((ΓR).mapHomologicalComplex Z).obj A.obj ⟶ ((ΓS).mapHomologicalComplex Z).obj L.obj :=
  (NatTrans.mapHomologicalComplex (restrict.{u+1} (pullPerfect g).op J K) Z).app A.obj ≫
    ((ΓS).mapHomologicalComplex Z).map a.hom

/-- Every component of the cochain map is determined on every marked test. -/
theorem cochains_π (a : (reindex g).obj A ⟶ L) (i : ℤ)
    (X : (Reflection.tests p S).FullSubcategoryᵒᵖᵒᵖ) :
    (cochains g a).f i ≫ limit.π (L.obj.X i).obj X =
      limit.π (A.obj.X i).obj ((pullPerfect g).op.op.obj X) ≫ (a.hom.f i).hom.app X := by
  change (limit.pre (A.obj.X i).obj (pullPerfect g).op.op ≫ lim.map (a.hom.f i).hom) ≫ _ = _
  erw [assoc, limit.map_π, limit.pre_π_assoc]

variable [PreservesFiniteLimits ((pullPerfect g).op.sheafPushforwardContinuous
    AddCommGrpCat.{u+1} (LiftConstants.testTopology p S) (LiftConstants.testTopology p R))]
  [PreservesFiniteColimits ((pullPerfect g).op.sheafPushforwardContinuous
    AddCommGrpCat.{u+1} (LiftConstants.testTopology p S) (LiftConstants.testTopology p R))]

/-- The same restriction on derived sections for all bounded below complexes
on the perfect marked site. -/
@[expose] def marked : DR ⟶ reindex g ⋙ DS :=
  derived.{u+1} (pullPerfect g).op J K

/-- Follow restriction by the given comparison of complexes on the target site. -/
@[expose] def along (a : (reindex g).obj A ⟶ L) : (DR).obj A ⟶ (DS).obj L :=
  (marked g).app A ≫ (DS).map a

/-- The map on ordinary cochains represents the restriction under the
derived units, including on complexes before taking any resolution. -/
theorem along_unit (a : (reindex g).obj A ⟶ L) :
    GenericUnit.derive ΓR A ≫ along g a =
      Q.map (cochains g a) ≫ GenericUnit.derive ΓS L := by
  have h : GenericUnit.derive ΓR A ≫ (marked g).app A =
      Q.map ((NatTrans.mapHomologicalComplex (restrict.{u+1} (pullPerfect g).op J K) Z).app A.obj) ≫
        GenericUnit.derive ΓS ((reindex g).obj A) := derived_unit.{u+1} (pullPerfect g).op J K A
  have t := congrArg DerivedCategory.Plus.ι.map ((ΓS).rightDerivedFunctorPlusUnit.naturality a)
  rw [Functor.map_comp, Functor.map_comp] at t
  erw [along, cochains, Functor.map_comp]
  erw [← assoc, h, assoc, assoc]
  exact congrArg (_ ≫ ·) t.symm

/-- For any pair of bounded below injective models, the comparison
is the cochain map specified by the projections in `cochains_π`. -/
theorem along_injective (a : (reindex g).obj A ⟶ L)
    [∀ i, Injective (A.obj.X i)] [∀ i, Injective (L.obj.X i)] :
    letI := derive_isIso ΓR A
    letI := derive_isIso ΓS L
    along g a = (asIso (GenericUnit.derive ΓR A)).inv ≫
      Q.map (cochains g a) ≫ (asIso (GenericUnit.derive ΓS L)).hom := by
  apply (Iso.eq_inv_comp _).mpr
  exact along_unit g a

/-- A commutative square of complexes over restriction gives the corresponding
square of derived sections. -/
theorem along_square (a : (reindex g).obj A ⟶ L) (b : (reindex g).obj B ⟶ M)
    (f : A ⟶ B) (k : L ⟶ M) (h : a ≫ k = (reindex g).map f ≫ b) :
    along g a ≫ (DS).map k = (DR).map f ≫ along g b := by
  have n := (marked g).naturality f
  rw [Functor.comp_map] at n
  rw [along, along, assoc, ← Functor.map_comp, h, Functor.map_comp, ← assoc, ← n, assoc]

variable {e : P.obj.carrier}

local notation:max "C₀" T:arg => ResidueFibre.source (ResidueFibre.sheafSequence p T e)
local notation:max "F₀" T:arg => ResidueFibre.fibre (ResidueFibre.sheafSequence p T e)

/-- The integral generic comparison square with the prescribed restriction
of locally constant coefficients. -/
theorem generic_square (he : P.obj.prism.ideal = Ideal.span {e})
    (a : (reindex g).obj (C₀ R) ⟶ C₀ S)
    (b : (reindex g).obj (GenericZero.model p R) ⟶ GenericZero.model p S)
    (h : a ≫ GenericZero.comparison he = (reindex g).map (GenericZero.comparison he) ≫ b) :
    along g a ≫ GenericZero.lift he = GenericZero.lift he ≫ along g b :=
  along_square g a b (GenericZero.comparison he) (GenericZero.comparison he) h

/-- The integral completed Frobenius square with that same restriction
of locally constant coefficients. -/
theorem fixed_square (a : (reindex g).obj (C₀ R) ⟶ C₀ S)
    (b : (reindex g).obj (F₀ R) ⟶ F₀ S)
    (h : a ≫ ResidueFibre.comparison (ResidueFibre.sheafSequence p S e) =
      (reindex g).map (ResidueFibre.comparison (ResidueFibre.sheafSequence p R e)) ≫ b) :
    along g a ≫ ResidueFibre.restriction p S e = ResidueFibre.restriction p R e ≫ along g b :=
  along_square g a b _ _ h

end Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections
