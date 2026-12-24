module

public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale
import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_FiniteEtale_Imports

/-!
# Finite étale maps of affine generic fibres

For the charts used in Complete, Theorems I.3.5.3.1–2, pp. 102–104,
finite étale maps are obtained by ordinary base change, first to the
completed integral model and then by inverting p. The finite module
topology and the integral closure condition are checked separately.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory TauCeti Huber Filter
open affineGeneric

local notation "SmoothZ" => smoothZ.FullSubcategory

section Auxiliary

private theorem finite_pushout {A B C D : CommRingCat.{0}} {u : A ⟶ B} {v : A ⟶ C}
    {i : B ⟶ D} {j : C ⟶ D} (h : IsPushout u v i j) (hf : v.hom.Finite) :
    i.hom.Finite := by
  have : (RingHom.toMorphismProperty RingHom.Finite).IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr RingHom.finite_isStableUnderBaseChange
  exact MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty RingHom.Finite) h hf

private theorem etale_pushout {A B C D : CommRingCat.{0}} {u : A ⟶ B} {v : A ⟶ C}
    {i : B ⟶ D} {j : C ⟶ D} (h : IsPushout u v i j) (he : v.hom.Etale) :
    i.hom.Etale :=
  MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty RingHom.Etale) h he

private theorem finite_etale_projective {A B : Type} [CommRing A] [CommRing B]
    {u : A →+* B} (hf : u.Finite) (he : u.Etale) :
    letI := u.toAlgebra
    Module.Projective A B := by
  let := u.toAlgebra
  have : Module.Finite A B := hf
  have : Algebra.Etale A B := he
  have : Module.FinitePresentation A B := .of_finite_of_finitePresentation A B
  exact Module.Flat.projective_of_finitePresentation

private theorem finite_module_topology {A B : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [T2Space B] [CompleteSpace B]
    (f : A →+* B) (hc : Continuous f) (hf : f.Finite) :
    letI := f.toAlgebra
    IsModuleTopology A B := by
  let := f.toAlgebra
  have : Module.Finite A B := hf
  have : ContinuousSMul A B := continuousSMul_of_algebraMap A B hc
  have : (uniformity B).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact IsTateRing.isModuleTopology (A := A) (M := B)

private theorem closure_le {D : Type} [CommRing D] {R S : Subring D}
    [IsIntegrallyClosedIn S D] (h : R ≤ S) :
    (integralClosure R D).toSubring ≤ S := by
  intro z hz
  have hi : IsIntegral R z := hz
  exact Subring.isIntegrallyClosedIn_iff.mp inferInstance
    (hi.map_of_comp_eq (Subring.inclusion h) (RingHom.id D) (RingHom.ext fun _ => rfl))

private theorem integral_image {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (u : A →+* B) (hf : u.Finite) (g : B →+* D) (R : Subring D)
    (h : ∀ x, g (u x) ∈ R) : g.range ≤ (integralClosure R D).toSubring := by
  let := u.toAlgebra
  have : Module.Finite A B := hf
  rintro _ ⟨y, rfl⟩
  exact (Algebra.IsIntegral.isIntegral (R := A) y).map_of_comp_eq
    ((g.comp u).codRestrict R h) g (RingHom.ext fun _ => rfl)

end Auxiliary

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {A B : SmoothZ}

local notation "Model" A:max => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) A)
local notation "Fibre" A:max => GenericRing p.val (Model A)

/-- Inverting p in a map of integral models gives a pushout of rings. -/
theorem affineGeneric.invert_isPushout (u : A ⟶ B) :
    IsPushout (CommRingCat.ofHom (coefficient c A)) (CommRingCat.ofHom (modelMap c u))
      (CommRingCat.ofHom (affineMap c u).toRingHom) (CommRingCat.ofHom (coefficient c B)) := by
  have : IsLocalization ((Submonoid.powers (p.val : Model A)).map (modelMap c u)) (Fibre B) := by
    rw [Submonoid.map_powers, map_natCast]
    exact GenericRing.instAway p.val (Model B)
  exact (CommRingCat.isPushout_of_isLocalization (modelMap c u) (affineMap c u).toRingHom
    (RingHom.ext (affineMap_apply c u)) (.powers (p.val : Model A))).flip

/-- If the model extension is finite, the target plus ring is the integral
closure of the image of the source plus ring. -/
theorem affineGeneric.affineMap_plus_eq (u : A ⟶ B) (hf : (modelMap c u).Finite) :
    (affinePair c B).plus =
      (integralClosure ((affinePair c A).plus.map (affineMap c u).toRingHom) (Fibre B)).toSubring := by
  apply le_antisymm
  · rw [affinePair_plus]
    apply closure_le
    apply integral_image (modelMap c u) hf
    intro x
    exact ⟨coefficient c A x, GenericRing.map_mem p.val (Model A) x, affineMap_apply c u x⟩
  · have := (affinePair c B).isRingOfIntegralElements.isIntegrallyClosedIn
    apply closure_le
    rintro _ ⟨x, hx, rfl⟩
    exact (affineMap c u).map_mem_plus x hx

/-- Finite étale homomorphisms give finite étale maps of Huber pairs. -/
theorem affineGeneric.affineMap_isFiniteEtale (u : A ⟶ B) (hf : u.hom.hom.Finite)
    (he : u.hom.hom.Etale) : (affineMap c u).IsFiniteEtale := by
  have hm := modelMap_isPushout c u hf (finite_etale_projective hf he)
  have hl := invert_isPushout c u
  have hfm : (modelMap c u).Finite := finite_pushout hm hf
  have hfg : (affineMap c u).toRingHom.Finite := finite_pushout hl hfm
  exact ⟨hfg, etale_pushout hl (etale_pushout hm he),
    finite_module_topology _ (affineMap c u).continuous_toRingHom hfg, affineMap_plus_eq c u hfm⟩

/-- The map of adic generic fibres of a finite étale algebra map is finite étale. -/
theorem affineGenericMap_isFiniteEtale (u : A ⟶ B) (hf : u.hom.hom.Finite)
    (he : u.hom.hom.Etale) : AdicSpace.IsFiniteEtale (affineGenericMap c u) :=
  AdicSpace.isFiniteEtale_comapOfPair _ _ _ (affineMap_isFiniteEtale c u hf he)

/-- Principal restrictions are étale in the local description of adic spaces. -/
theorem affineGeneric.toAway_isEtale (A : SmoothZ) (f : A.obj) :
    AdicSpace.IsEtaleLocalDescription (affineGenericMap c (toAway A f)) := by
  have := isOpenImmersion_toAway c A f
  exact .of_isOpenImmersion _ (affineGeneric_isAnalytic c A)

end Masullo.Foundations.PrismaticSite
