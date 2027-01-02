module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralLocalRows

/-!
# Descent of the fixed complex on the perfect marked site
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal


namespace PerfectChart

open Simplicial AlgebraicTopology HomologicalComplex CochainComplex
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles Descent
open NearbyLaurent NearbyCech NearbyRoof

attribute [local instance] HasDerivedCategory.standard

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (x : target P R ⟶ X) (o : P.obj.prism.Orientation) (D : RelativeCech p R)

local notation "V" => affineModel x
local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)
local notation "S" => Coherent.chart D ⋙ Reflection.reflect (p := p) R o.ideal_eq

open ArcTopology WithInitial
local notation "𝒲" => WithInitial (𝒫)ᵒᵖᵒᵖ
local notation "T" => FixedRecovery.simplices o.ideal_eq D

attribute [local instance] sheafify_large resolutions_large
open DerivedCategory FixedResidue

local notation "ℛ" =>
  (Equivalence.functor (opOpEquivalence (𝒫)) ⋙ Marked.residueModels x)
local notation "𝒥" => LiftConstants.testTopology p R
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ

local notation "j" => modelTests P X (affineModel x)
local notation "ℒ" => additiveLocalization (denominators P)
local notation "𝒢" => laurentFamilies X _ (denominators P)
local notation "𝓊" => untwistFamilies X _ (denominators P) (liftedFrobenius P) (frob_denominators P)
local notation "𝒯" => frobTwist P X
local notation "𝒪" => deltaO P X
local notation "𝒬" => Equivalence.functor (opOpEquivalence (𝒫)) ⋙ ObjectProperty.ι (Reflection.tests p R)
local notation "𝒩" => (𝒬) ⋙ Marked.pointed P R
local notation "I₀" => InjectiveResolution.of 𝒪
local notation "I₁" => InjectiveResolution.of (Functor.obj (𝒯) 𝒪)

open NearbyTotal

include o in
/-- The actual fixed presheaf restricted to the perfect residue
models satisfies derived descent on the singleton marked site. -/
theorem local_source (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+) :
    IsLocalComplex (presheafToSheaf (𝒥) AddCommGrpCat.{u+1})
      (((Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (ℛ)).mapDerivedCategory.obj
        (Q.obj (fixedPresheaf P X r))) := by
  let m := p.val ^ r.val
  let L := presheafToSheaf (𝒥) AddCommGrpCat.{u+1}
  let E := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (ℛ)
  let G := (𝒢) ⋙ E
  let i := valuesIso x o hp
  let F := modFunctor ((𝒫)ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) m ⋙ Q
  have hF : F.Additive := by unfold F modFunctor; infer_instance
  have h := local_values x o hp r.val
  have ha := local_column L m i (I₀).ι (values_augmentation x) h
  have hf := values_frob x
  have hb := local_column L m i (twistedAugmentation (𝒯) (I₀).ι) (values_twisted x)
    (local_congr L (F.mapIso ((CochainComplex.single₀ _).mapIso
      (@asIso _ _ _ _ _ hf))) h)
  have ht (Y) (hy : Injective Y) : Injective ((𝒯).obj Y) := by
    have hu : Function.Bijective (liftedFrobenius P) :=
      ULift.ringEquiv.symm.bijective.comp (hp.bijective.comp ULift.ringEquiv.bijective)
    let e := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u+1} (RingEquiv.ofBijective _ hu)
    exact (Sheaf.adjunction (flatTopology P X) e.symm.toAdjunction).map_injective Y hy
  have hc := local_twist L m (𝒯) ht I₀ I₁ hb
  have hq := quasiIso_fixedValue E (𝓊) (deltaOFrob P X) I₀ I₁ m
  have iQ := @asIso _ _ _ _ _ ((isIso_Q_map_iff_quasiIso _ _).mpr hq)
  rw [fixedPresheaf_eq]
  refine local_congr L ((E.mapDerivedCategoryFactors.app _ ≪≫ iQ).symm) ?_
  exact local_finite L m (fixedDifferential (𝒯) I₀ I₁ G (evalUntwist E (𝓊)) (deltaOFrob P X))
    (local_pair L F ha hb) (local_pair L F ha hc)

end PerfectChart


end Masullo.Foundations.PrismaticSite.NearbyAssembly
