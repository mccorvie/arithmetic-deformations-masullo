module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralTests
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralProject

/-!
# Evaluation of compatible families at the initial pointed residue test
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


local notation "point₀" => fun Y : 𝒫 => op (op (markedPoint P (residueMark Y)))
local notation "origin₀" => modelTests P X (affineModel x)
local notation "slice₀" => fun Y : 𝒫 => modelTests P X (affineModel (pull x Y))
local notation "ℒ" => additiveLocalization (denominators P)
local notation "𝒢" => laurentFamilies X _ (denominators P)
local notation "𝓊" => untwistFamilies X _ (denominators P) (liftedFrobenius P) (frob_denominators P)
local notation "𝒯" => frobTwist P X
local notation "𝒥" => flatTopology P X
local notation "𝒬" => ObjectProperty.ι (Reflection.tests p R) ⋙ pointed P R

section Generic

variable {V W : AsSmall.{u+1} (Over X)} (k : W ⟶ V)
    (G : (Site P X)ᵒᵖ ⥤ ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier))
    {i : (Site P (ULift.down V).left)ᵒᵖ} {l : (Site P (ULift.down W).left)ᵒᵖ}
    (t : i ⟶ (siteMap k.down.left).op.obj l)
local notation "s₁" => modelTests P X V
local notation "s₂" => modelTests P X W

private theorem along_link (β : (s₁).obj i ≅ (s₂).obj l) (h : link k t = β.hom) :
    familyMap G _ (modelTriangle X k) ≫ limit.π ((s₂) ⋙ G) l ≫ G.map β.inv =
      limit.π ((s₁) ⋙ G) i :=
  Family.along (a := (s₂)) (b := (s₁)) G _ (modelTriangle X k) t β h

private theorem square_link {z y : (Site P X)ᵒᵖ}
    (α : z ≅ (s₁).obj i) (β : y ≅ (s₂).obj l) (d : z ⟶ y) (h : α.hom ≫ link k t = d ≫ β.hom) :
    familyMap G _ (modelTriangle X k) ≫ limit.π ((s₂) ⋙ G) l ≫ G.map β.inv =
      (limit.π ((s₁) ⋙ G) i ≫ G.map α.inv) ≫ G.map d :=
  Family.square (a := (s₂)) (b := (s₁)) G _ (modelTriangle X k) t α β d h

end Generic

variable (M : (Site P X)ᵒᵖ ⥤ ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier))

/-- Project to the initial object of the residue slice and transport
along the identity on the underlying prism. -/
@[expose] def projection (Y : (Reflection.tests p R).FullSubcategory) :
    limit ((slice₀) Y ⋙ M) ⟶ M.obj (test x Y.obj.point) :=
  limit.π ((slice₀) Y ⋙ M) ((point₀) Y) ≫ M.map (overIso x Y).inv

theorem projection_iso (Y : (Reflection.tests p R).FullSubcategory)
    (o : P.obj.prism.Orientation) (hp : DeltaRing.IsPerfect p.val A) :
    IsIso (projection x M Y) := by
  obtain ⟨h⟩ := markedPoint_initial (residueMark Y) o hp Y.property Function.bijective_id
  exact IsIso.comp_isIso' (Family.initial_projection h ((slice₀) Y ⋙ M))
    (M.mapIso (overIso x Y)).symm.isIso_hom

theorem projection_arrow (Y : (Reflection.tests p R).FullSubcategory) :
    familyMap M _ (modelTriangle X (arrow x Y)) ≫ projection x M Y =
      limit.π ((origin₀) ⋙ M) ((pointed P R).obj Y.obj) :=
  along_link (arrow x Y) M (i := (pointed P R).obj Y.obj) (l := (point₀) Y)
    (liftIdentity x Y) (overIso x Y) rfl

theorem projection_map :
    familyMap M _ (modelTriangle X (modelRefinement x f)) ≫ projection x M Y =
      projection x M U ≫ M.map ((origin₀).map ((pointed P R).map f.hom)) :=
  square_link (modelRefinement x f) M (i := (point₀) U) (l := (point₀) Y)
    (liftRefinement x f) (overIso x U) (overIso x Y)
    ((origin₀).map ((pointed P R).map f.hom)) (overIso_natural x f)

theorem projection_sheaf {M N : (Site P X)ᵒᵖ ⥤ ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier)}
    (v : M ⟶ N) (Y : (Reflection.tests p R).FullSubcategory) :
    lim.map (Functor.whiskerLeft ((slice₀) Y) v) ≫ projection x N Y =
      projection x M Y ≫ v.app (test x Y.obj.point) :=
  Family.hom (a := (slice₀) Y) (l := (point₀) Y) v (overIso x Y)

theorem projection_twist (Y : (Reflection.tests p R).FullSubcategory) :
    let T := ModuleCat.restrictScalars.{u+1} (liftedFrobenius P)
    (preservesLimitIso T ((slice₀) Y ⋙ M)).inv ≫ T.map (projection x M Y) =
      projection x (M ⋙ T) Y := by
  intro T
  unfold projection
  exact (congrArg (_ ≫ ·) (T.map_comp _ _)).trans ((assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (preservesLimitIso_inv_π T ((slice₀) Y ⋙ M) ((point₀) Y))))

section Laurent

variable (H : Sheaf (flatTopology P X) (ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier)))

/-- The projections after localization, natural on the entire category of perfect tests. -/
@[expose] def evaluate :
    residueModels x ⋙ (𝒢).obj H ⟶ (𝒬) ⋙ (origin₀) ⋙ H.obj ⋙ (ℒ) where
  app Y := (ℒ).map (projection x H.obj Y)
  naturality _ _ f := ((ℒ).map_comp _ _).symm.trans
    ((congrArg (ℒ).map (projection_map x f H.obj)).trans ((ℒ).map_comp _ _))

theorem evaluate_iso (o : P.obj.prism.Orientation) (hp : DeltaRing.IsPerfect p.val A) :
    IsIso (evaluate x H) := by
  have h (Y : 𝒫) : IsIso ((evaluate x H).app Y) := by
    have := projection_iso x H.obj Y o hp
    exact (ℒ).map_isIso (projection x H.obj Y)
  exact NatIso.isIso_of_isIso_app _

theorem evaluate_arrow (Y : (Reflection.tests p R).FullSubcategory) :
    ((𝒢).obj H).map (arrow x Y).op ≫ (evaluate x H).app Y =
      (ℒ).map (limit.π ((origin₀) ⋙ H.obj) ((pointed P R).obj Y.obj)) :=
  ((ℒ).map_comp _ _).symm.trans (congrArg (ℒ).map (projection_arrow x H.obj Y))

theorem evaluate_twist (Y : (Reflection.tests p R).FullSubcategory) :
    ((𝓊).app H).app (op (affineModel (pull x Y))) ≫ (evaluate x H).app Y =
      (evaluate x ((𝒯).obj H)).app Y ≫ (laurentUntwist P).app (H.obj.obj (test x Y.obj.point)) := by
  let T := ModuleCat.restrictScalars.{u+1} (liftedFrobenius P)
  let a := projection x H.obj Y
  let z := (preservesLimitIso T ((slice₀) Y ⋙ H.obj)).inv
  have h := (laurentUntwist P).naturality a
  refine (assoc _ _ _).trans ((congrArg ((ℒ).map z ≫ ·) h.symm).trans ?_)
  refine (assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact ((ℒ).map_comp z (T.map a)).symm.trans (congrArg (ℒ).map (projection_twist x H.obj Y))

end Laurent

end Marked

end Masullo.Foundations.PrismaticSite.NearbyAssembly
