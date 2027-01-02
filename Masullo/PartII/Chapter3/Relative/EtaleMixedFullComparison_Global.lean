module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Nerves
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Descent
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Coefficients

/-!
# Global crystalline sections on the fibre at each base order
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift
open StacksDraft.Perfect (IsPerfect isPerfect_of_iso)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f] [IsProper f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

open DiagramRoof
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
attribute [local instance 2000] instHasLimitsModule

open PolynomialChange
open AmbientForms (polynomial)
open CrisRoof Opposite DividedPowers

attribute [local instance] CrisNerve.finiteType ModuleCat.hasLimitsOfShape
local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "Dn" => truncation (baseEnvelope C (SimplexCategory.len a)) n
local notation "Faces(" ι ")" => {j : Finset ι // j.Nonempty}

variable (C a n) {ι : Type u} (U : ι → (pullback f C.U.hom).Opens)
local notation "sheaf(" n ")" => structureSheaf (A := truncation
  (baseEnvelope C (SimplexCategory.len a)) n) (crystallineBase f C a n) U

/-- Resolution of the actual structure module on the affine crystalline basis. -/
theorem crystalline_resolution : Nonempty (InjectiveResolution (sheaf(n))) := by
  have := enough (A := Dn) (crystallineBase f C a n) U
  exact HasInjectiveResolution.out

/-- Lift the tower modules to the universe of the crystalline structure sheaf. -/
@[expose] def moduleLift : ModuleCat.{u} (levelRing C a n) ⥤ ModuleCat.{u+1} Dn :=
  ModuleCat.uliftFunctor.{u+1} Dn

instance instLiftAdditive : (moduleLift C a n).Additive :=
  inferInstanceAs (ModuleCat.uliftFunctor.{u+1} Dn).Additive

instance instLiftLimits : PreservesLimitsOfSize.{u,u} (moduleLift C a n) :=
  inferInstanceAs (PreservesLimitsOfSize.{u,u} (ModuleCat.uliftFunctor.{u+1} Dn))

instance instLiftFiniteLimits : PreservesFiniteLimits (moduleLift C a n) :=
  inferInstanceAs (PreservesFiniteLimits (ModuleCat.uliftFunctor.{u+1} Dn))

instance instLiftFiniteColimits : PreservesFiniteColimits (moduleLift C a n) :=
  inferInstanceAs (PreservesFiniteColimits (ModuleCat.uliftFunctor.{u+1} Dn))

theorem lift_injective (J : Type u) [SmallCategory J] :
    (liftAt J (moduleLift C a n)).PreservesInjectiveObjects :=
  inferInstanceAs (Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation.diagramLift J Dn).PreservesInjectiveObjects

/-- The lifted alternating complexes, expressed over the PD coefficient ring. -/
@[expose] def onFacesIso (Z : Faces(ι) ⥤ Chart (fibreStructure f C))
    (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) :
    (Z ⋙ AlternatingRoof.diagram f C a n) ⋙ (moduleLift C a n).mapHomologicalComplex (.up ℕ) ≅
    siteNerves f C a n U Z h hr ⋙ functions (A := Dn) (crystallineBase f C a n) U :=
  siteNervesIso f C a n U Z h hr

/-- Restriction to the intersection diagram, over the PD base. -/
@[expose] def toFaces [Finite ι] (Z : Faces(ι) ⥤ Chart (fibreStructure f C))
    (hc : (⨆ i, U i) = ⊤) (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) :
    nerveSections f C a n ≅ sections (plus ((Z ⋙ AlternatingRoof.diagram f C a n))) :=
  facesIso (R := levelRing C a n) Z (AlternatingRoof.diagram f C a n)
    (nerve_descent f Z a n U hc h hr)

/-- Compute the derived limit of the intersection diagram. -/
@[expose] def onFacesLimit [Finite ι] (Z : Faces(ι) ⥤ Chart (fibreStructure f C))
    (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) (I : InjectiveResolution (sheaf(n))) :
    (moduleLift C a n).mapDerivedCategoryPlus.obj
      (sections (plus ((Z ⋙ AlternatingRoof.diagram f C a n)))) ≅ crystallineSections I :=
  (crystallineAtlas f C a n U Z h hr).withCoefficients I
    (siteNerves f C a n U Z h hr) (moduleLift C a n) (lift_injective C a n _)
    (siteNerves_presented f C a n U Z h hr)
    ((Z ⋙ AlternatingRoof.diagram f C a n)) (onFacesIso f C a n U Z h hr)

/-- Paper: Complete II.3.5.2.2, p. 189, (II.3.5.2.4). The alternating
nerve model at order n computes the derived sections of the crystalline
structure module on X_U over the indicated PD base. -/
@[expose] def globalCrystalline [Finite ι] (Z : Faces(ι) ⥤ Chart (fibreStructure f C))
    (hc : (⨆ i, U i) = ⊤) (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i)))
    (I : InjectiveResolution (sheaf(n))) :
    (moduleLift C a n).mapDerivedCategoryPlus.obj
      (nerveSections f C a n) ≅ crystallineSections I :=
  (moduleLift C a n).mapDerivedCategoryPlus.mapIso
    (toFaces f C a n U Z hc h hr) ≪≫
  onFacesLimit f C a n U Z h hr I

/-- The nerve computes derived crystalline sections independently of resolution. -/
@[expose] def ComputesCrystalline : Prop :=
  Nonempty (InjectiveResolution (sheaf(n))) ∧
    ∀ I : InjectiveResolution (sheaf(n)),
      Nonempty ((moduleLift C a n).mapDerivedCategoryPlus.obj
        (nerveSections f C a n) ≅ crystallineSections I)

theorem computes_crystalline [Finite ι] (Z : Faces(ι) ⥤ Chart (fibreStructure f C))
    (hc : (⨆ i, U i) = ⊤) (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) :
    ComputesCrystalline f C a n U :=
  ⟨crystalline_resolution f C a n U, fun I ↦ ⟨globalCrystalline f C a n U Z hc h hr I⟩⟩

/-- One affine cover computes all levels of the inverse system of crystalline sections. -/
theorem crystalline_models :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → (pullback f C.U.hom).Opens),
      (∀ i, IsAffineOpen (U i)) ∧ (⨆ i, U i) = ⊤ ∧
      ∀ n : ℕ+, ComputesCrystalline f C a n U := by
  obtain ⟨ι, hi, V, Z, hv, hc, hz, _⟩ := nerve_cover f C
  exact ⟨ι, hi, V, hv, hc, fun m ↦ computes_crystalline f C a m V Z hc
    (fun j ↦ (hz j).1) (fun j ↦ (hz j).2)⟩

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
