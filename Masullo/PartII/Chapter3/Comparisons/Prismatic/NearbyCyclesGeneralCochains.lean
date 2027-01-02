module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralFractions
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralConstant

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
attribute [local instance] HasDerivedCategory.standard

open Masullo.ADIV.Interpolation.NearbyCycles Descent Descent.Choices
open NearbyLaurent NearbyCech NearbyRoof

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
  {B : CommAlgCat.{u} P.obj.carrier} (x : target P R ⟶ X)
  (Z : RelativeMark p R B) (o : P.obj.prism.Orientation)

local notation "L" => Localization (Completed.orbit p o.gen B)
local notation "λ₀" => Realization.loc (canonical Z o.gen)
local notation "φ₀" => Realization.frob (canonical Z o.gen)

local notation "V" => affineModel x
local notation "N" => nerve x Z
local notation "Y" => (((N ⋙ modelTests P X V) ⋙ ObjectProperty.FullSubcategory.obj (deltaO P X)) ⋙
  additiveLocalization (denominators P))
local notation "K" => Functor.obj (alternatingCofaceMapComplex _) (Y)
local notation "T" => Functor.obj (Functor.const SimplexCategory) (group o B)

private theorem constant_map {a b : SimplexCategory} (θ : a ⟶ b) :
    (Y).map θ = 𝟙 ((Y).obj a) :=
  (modelTests P X V ⋙ ObjectProperty.FullSubcategory.obj (deltaO P X) ⋙ additiveLocalization (denominators P)).map_id _

theorem zero_d {U : AddCommGrpCat.{u+1}} (k : U ⟶ (Y).obj ⦋0⦌) :
    k ≫ (K).d 0 1 = 0 :=
  coface_cocycle (Y) k ((congrArg (k ≫ ·) (constant_map x Z (SimplexCategory.δ 0))).trans
    (congrArg (k ≫ ·) (constant_map x Z (SimplexCategory.δ 1))).symm)

/-- The comparison of the orbit localization with the Laurent cochains
at the marked test, supported in degree zero. -/
@[expose] def cochains : (singleFunctor AddCommGrpCat.{u+1} 0).obj (group o B) ⟶ laurentCechComplex P X V N :=
  zeroSection (K) (toSheaf x Z o) (zero_d x Z _)

private def diagram : (T) ⟶ (Y) where
  app _ := toSheaf x Z o
  naturality _ _ θ := (Category.id_comp _).trans
    ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (constant_map x Z θ).symm))

private theorem cochains_eq :
    constantInclusion (group o B) ≫
      extendMap ((alternatingCofaceMapComplex _).map (diagram x Z o)) embeddingUpNat =
      cochains x Z o :=
  zeroSection_comp _ _ _ _ (Category.id_comp _) _

/-- The fraction comparison identifies derived reductions at all finite precisions. -/
theorem cochains_quasi (r : ℕ) : QuasiIso (reduceMap (p.val ^ r) (cochains x Z o)) := by
  have h₁ := quasiIso_reduceMap (p.val ^ r) _ (quasiIso_constantInclusion (group o B))
  have h₂ := quasiIso_mod_extend (p.val ^ r) ((alternatingCofaceMapComplex _).map (diagram x Z o))
    (fun _ => toSheaf_exact x Z o r)
  have h := (congrArg (reduceMap (p.val ^ r)) (cochains_eq x Z o).symm).trans
    (reduceMap_comp (p.val ^ r) _ _)
  exact (congrArg (fun f => QuasiIso f) h).mpr (quasiIso_comp _ _ (hφ := h₁) (hφ' := h₂))

private def diagramFrob : (Y) ⟶ (Y) :=
  Functor.whiskerRight (Functor.whiskerLeft (N ⋙ modelTests P X V) (deltaOFrob P X).hom)
      (additiveLocalization (denominators P)) ≫
    Functor.whiskerLeft ((N ⋙ modelTests P X V) ⋙ ObjectProperty.FullSubcategory.obj (deltaO P X)) (laurentUntwist P)

theorem cochains_frob :
    (singleFunctor AddCommGrpCat.{u+1} 0).map (frob Z o) ≫ cochains x Z o =
      cochains x Z o ≫ laurentCechFrobenius P X V N := by
  let W := alternatingCofaceMapComplex AddCommGrpCat.{u+1} ⋙ embeddingUpNat.extendFunctor _
  have h : W.map (diagramFrob x Z) = laurentCechFrobenius P X V N := W.map_comp _ _
  have e := zeroSection_precomp (frob Z o) (toSheaf x Z o) (zero_d x Z _)
    (toSheaf x Z o ≫ sheafFrob x Z) (toSheaf_frob x Z o) (zero_d x Z _)
  refine e.trans (Eq.trans ?_ (congrArg (cochains x Z o ≫ ·) h))
  exact (zeroSection_comp _ _ ((alternatingCofaceMapComplex _).map (diagramFrob x Z)) _ rfl _).symm

end Marked

end Masullo.Foundations.PrismaticSite.NearbyAssembly
