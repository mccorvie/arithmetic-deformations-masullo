module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralLocalValues

/-!
# Descent of the individual localized resolutions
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

section Transfer

variable {B C D : Type*} [Category* B] [Category* C] [Category* D] [Abelian B] [Abelian C] [Abelian D]
    (L : B ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] (m : ℕ)
    {F G : C ⥤ B} [F.Additive] [G.Additive]
local notation "N₀" => modFunctor B m ⋙ Q

theorem local_column (i : F ≅ G) {U : C} {K : CochainComplex C ℕ}
    (f : (CochainComplex.single₀ _).obj U ⟶ K)
    (hf : QuasiIso ((G.mapHomologicalComplex upN).map f))
    (h : IsLocalComplex L ((N₀).obj ((CochainComplex.single₀ _).obj (G.obj U)))) :
    IsLocalComplex L ((N₀).obj ((F.mapHomologicalComplex upN).obj K)) := by
  have := (isIso_Q_map_iff_quasiIso _ _).mpr (mod_quasi m _ hf)
  let e := ((singleMapHomologicalComplex G upN 0).app U).symm
  exact local_congr L ((N₀).mapIso e ≪≫
    asIso (Q.map ((modFunctor _ m).map ((G.mapHomologicalComplex upN).map f))) ≪≫
    (N₀).mapIso ((NatIso.mapHomologicalComplex i upN).app K).symm) h

theorem local_twist (T₀ : C ⥤ C) [T₀.Additive]
    [PreservesFiniteLimits T₀] [PreservesFiniteColimits T₀]
    (ht : ∀ Y, Injective Y → Injective (T₀.obj Y))
    {M : C} (I : InjectiveResolution M) (W₁ : InjectiveResolution (T₀.obj M))
    (h : IsLocalComplex L ((N₀).obj ((G.mapHomologicalComplex upN).obj
      ((T₀.mapHomologicalComplex upN).obj I.cocomplex)))) :
    IsLocalComplex L ((N₀).obj ((G.mapHomologicalComplex upN).obj W₁.cocomplex)) := by
  have hq := mod_quasi m _ (quasiIso_twistComparison T₀ ht I W₁ G)
  have := (isIso_Q_map_iff_quasiIso _ _).mpr hq
  exact local_congr _ (asIso (Q.map ((modFunctor _ m).map
    ((G.mapHomologicalComplex upN).map (twistComparison T₀ I W₁))))) h

end Transfer

private theorem exact_single {U W : AddCommGrpCat.{u}} {m : ℕ} {f : U ⟶ W}
    (h : exactMod m f) :
    QuasiIso ((modFunctor _ m).map ((CochainComplex.single₀ _).map f)) := by
  apply quasiIso_mod_extend
  intro i
  by_cases hi : i = 0
  · subst i
    exact h
  · have := AddCommGrpCat.subsingleton_of_isZero (isZero_single_obj_X upN 0 U i hi)
    have := AddCommGrpCat.subsingleton_of_isZero (isZero_single_obj_X upN 0 W i hi)
    exact ⟨fun _ => ⟨0, 0, Subsingleton.elim _ _⟩,
      fun _ _ _ => ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ _ => Subsingleton.elim _ _⟩

include o in
theorem local_values (hp : DeltaRing.IsPerfect p.val A) (r : ℕ) :
    IsLocalComplex (presheafToSheaf (𝒥) AddCommGrpCat.{u+1})
      (Q.obj ((modFunctor _ (p.val ^ r)).obj ((CochainComplex.single₀ _).obj
        ((values x).obj (𝒪))))) := by
  let a := Functor.whiskerLeft (𝒬) (Marked.onTests x o)
  have ha := mod_single (p.val ^ r) a fun Y =>
    exact_single (Marked.toSheaf_exact x Y.unop.unop.obj.point o r)
  have i := @asIso _ _ _ _ _ ((isIso_Q_map_iff_quasiIso _ _).mpr ha)
  exact local_congr _ i (local_laurent P.obj.prism R o.ideal_eq hp.bijective r)


end PerfectChart


end Masullo.Foundations.PrismaticSite.NearbyAssembly
