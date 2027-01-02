module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralProjection
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralDiagram
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPass

/-!
# The alternating complex of Laurent families on a diagram of perfect tests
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


namespace Marked

open Simplicial AlgebraicTopology HomologicalComplex CochainComplex
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.Interpolation.NearbyCycles Descent Generic
open NearbyLaurent NearbyCech NearbyRoof

attribute [local instance] HasDerivedCategory.standard

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)
variable (x : target P R ⟶ X) {U Y : (Reflection.tests p R).FullSubcategory} (f : U ⟶ Y)


local notation "j" => modelTests P X (affineModel x)
local notation "ℒ" => additiveLocalization (denominators P)
local notation "𝒢" => laurentFamilies X _ (denominators P)
local notation "𝓊" => untwistFamilies X _ (denominators P) (liftedFrobenius P) (frob_denominators P)
local notation "𝒯" => frobTwist P X
local notation "𝒥" => flatTopology P X
local notation "𝒬" => ObjectProperty.ι (Reflection.tests p R) ⋙ pointed P R
variable (S : SimplexCategory ⥤ (Reflection.tests p R).FullSubcategory)
local notation "𝒮" => S ⋙ residueModels x
local notation "𝒩" => S ⋙ (𝒬)
local notation "𝒱" => affineModel x
local notation "𝒞" => chartModel P X (𝒱) (𝒩)

private theorem extend_square {K L M N : CochainComplex (AddCommGrpCat.{u+1}) ℕ}
    {a : K ⟶ L} {b : L ⟶ N} {c : K ⟶ M} {d : M ⟶ N} (h : a ≫ b = c ≫ d) :
    extendMap a embeddingUpNat ≫ extendMap b embeddingUpNat =
      extendMap c embeddingUpNat ≫ extendMap d embeddingUpNat :=
  (extendMap_comp _ _ _).symm.trans
    ((congrArg (extendMap · embeddingUpNat) h).trans (extendMap_comp _ _ _))

/-- Projection to initial tests on all terms of a cosimplicial diagram. -/
@[expose] def chartProjection : (𝒢) ⋙ (Total.diagram (𝒮) AddCommGrpCat.{u+1}) ⟶ (𝒞) where
  app H := extendMap ((alternatingCofaceMapComplex AddCommGrpCat.{u+1}).map
    (Functor.whiskerLeft S (evaluate x H))) embeddingUpNat
  naturality _ _ v := by
    refine extend_square ?_
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    exact ((ℒ).map_comp _ _).symm.trans
      ((congrArg (ℒ).map (projection_sheaf x v.hom (S.obj ⦋n⦌))).trans ((ℒ).map_comp _ _))

theorem chartProjection_iso (o : P.obj.prism.Orientation) (hp : DeltaRing.IsPerfect p.val A) :
    IsIso (chartProjection x S) := by
  have h (H) : IsIso ((chartProjection x S).app H) := by
    have := evaluate_iso x H o hp
    let e := ((Functor.whiskeringLeft _ _ _).obj S).mapIso (asIso (evaluate x H))
    exact ((embeddingUpNat.extendFunctor AddCommGrpCat.{u+1}).mapIso
      ((alternatingCofaceMapComplex AddCommGrpCat.{u+1}).mapIso e)).isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- The prescribed augmentation of the diagram by the marked affine. -/
@[expose] def augment : (Functor.const _).obj (op (𝒱)) ⟶ (𝒮) :=
  Functor.whiskerLeft S (residueAugmentation x)

private theorem zero_transfer {B : Type*} [Category* B] [Abelian B]
    {K L : CochainComplex B ℕ} {Z : B} (a : Z ⟶ K.X 0) (ha : a ≫ K.d 0 1 = 0)
    (f : K ⟶ L) (g : (CochainComplex.single₀ B).obj Z ⟶ L) (h : a ≫ f.f 0 = g.f 0) :
    zeroSection K a ha ≫ extendMap f embeddingUpNat =
      (singleExt B).inv.app Z ≫ extendMap g embeddingUpNat := by
  have hg : g.f 0 ≫ L.d 0 1 = 0 := ((fromSingle₀Equiv L Z) g).property
  exact (zeroSection_comp _ ha f _ h hg).trans (zeroSection_eq g hg).symm

theorem chartProjection_unit (H : Sheaf 𝒥 (ModuleCat.{u+1} (ULift.{u+1} A))) :
    (Total.sectionMap (augment x S) AddCommGrpCat.{u+1}).app ((𝒢).obj H) ≫ (chartProjection x S).app H =
      (chartUnit P X (𝒱) (𝒩)).app H :=
  zero_transfer _ (Total.section_closed (augment x S) ((𝒢).obj H))
    ((alternatingCofaceMapComplex AddCommGrpCat.{u+1}).map (Functor.whiskerLeft S (evaluate x H)))
    ((familyAugmentation (𝒩) (ℒ)).app ((j) ⋙ H.obj))
    ((evaluate_arrow x H (S.obj ⦋0⦌)).trans (familyAugmentation_zero (𝒩) (ℒ) ((j) ⋙ H.obj)).symm)

theorem chartProjection_twist (H : Sheaf 𝒥 (ModuleCat.{u+1} (ULift.{u+1} A))) :
    (Total.diagram (𝒮) AddCommGrpCat.{u+1}).map ((𝓊).app H) ≫ (chartProjection x S).app H =
      (chartProjection x S).app ((𝒯).obj H) ≫ (chartAction P X (𝒱) (𝒩)).app H := by
  refine extend_square ?_
  exact HomologicalComplex.hom_ext _ _ fun n => evaluate_twist x H (S.obj ⦋n⦌)

local notation "𝒪" => deltaO P X
local notation "I₀" => InjectiveResolution.of 𝒪
local notation "I₁" => InjectiveResolution.of (Functor.obj (𝒯) 𝒪)

/-- The fixed presheaf satisfies descent on a diagram of perfect residues
exactly when the left leg of the specified comparison on those tests is invertible. -/
theorem recovers_iff (o : P.obj.prism.Orientation) (hp : DeltaRing.IsPerfect p.val A)
    (r : ℕ+) :
    Total.recovers (augment x S) (fixedPresheaf P X r) ↔
      QuasiIso (chartLeft P X (𝒱) (𝒩) r) := by
  let a := Total.sectionMap (augment x S) AddCommGrpCat.{u+1}
  let E := evalAt P X (𝒱)
  have hi := chartProjection_iso x S o hp
  have hv := quasiIso_fixedValue E (𝓊) (deltaOFrob P X) I₀ I₁ (p.val ^ r.val)
  have h := Total.change_iff (F := (𝒢) ⋙ (Total.diagram (𝒮) AddCommGrpCat.{u+1})) (G := (𝒞)) (evalUntwist E (𝓊))
    (deltaOFrob P X) I₀ I₁ (Functor.whiskerLeft (𝒢) a) (chartUnit P X (𝒱) (𝒩))
    (Functor.whiskerRight (𝓊) (Total.diagram (𝒮) AddCommGrpCat.{u+1})) (chartAction P X (𝒱) (𝒩)) (chartProjection x S)
    (fun H => (a.naturality ((𝓊).app H)).symm) (chartUnit_action P X (𝒱) (𝒩))
    (chartProjection_twist x S) (chartProjection_unit x S) (p.val ^ r.val)
  unfold Total.recovers
  rw [fixedPresheaf_eq]
  refine (Total.augmentation_iff (𝓊) (deltaOFrob P X) I₀ I₁ a (p.val ^ r.val)).trans (h.trans ?_)
  exact (quasiIso_iff_comp_left (hφ := hv) _ _).symm

end Marked

end Masullo.Foundations.PrismaticSite.NearbyAssembly
