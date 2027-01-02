module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeTests
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeConstants
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicConstants_Local

/-!
# Restriction of the analytic unit across a change of formal base
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

variable {X : PadicFormalTarget P} {Y : PadicFormalTarget Q}
    (g : (forgetBase a).obj Y ⟶ X)

open DerivedCategory NearbyCriterion NearbyCoverage AdicConstants
attribute [local instance] HasDerivedCategory.standard

local notation "T" => restriction a g

open Masullo.ADIV.Interpolation.NearbyCycles.Descent
attribute [local instance] sheafify_large resolutions_large Big.enough

section Transfer

variable {C E I H : Type*} [Category* C] [Category* E] [Category* I] [Category* H]
    [Abelian C] [Abelian E] [Abelian I] [Abelian H]
    (M : C ⥤ I) [M.Additive] [PreservesFiniteLimits M] [PreservesFiniteColimits M]
    (N : E ⥤ I) [N.Additive] [PreservesFiniteLimits N] [PreservesFiniteColimits N]
    (L : I ⥤ H) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

private theorem transfer {U V : DerivedCategory C} {W Z : DerivedCategory E}
    (f : U ⟶ V) (w : W ⟶ Z)
    (i : M.mapDerivedCategory.obj U ≅ N.mapDerivedCategory.obj W)
    (j : M.mapDerivedCategory.obj V ≅ N.mapDerivedCategory.obj Z)
    (e : M.mapDerivedCategory.map f ≫ j.hom = i.hom ≫ N.mapDerivedCategory.map w)
    (h : IsIso ((N ⋙ L).mapDerivedCategory.map w)) :
    IsIso ((M ⋙ L).mapDerivedCategory.map f) := by
  have : IsIso (L.mapDerivedCategory.map (N.mapDerivedCategory.map w)) :=
    (NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIso N L) w).mpr h
  apply (NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIso M L) f).mp
  have b : L.mapDerivedCategory.map (M.mapDerivedCategory.map f) ≫ L.mapDerivedCategory.map j.hom =
      L.mapDerivedCategory.map i.hom ≫ L.mapDerivedCategory.map (N.mapDerivedCategory.map w) := by
    rw [← Functor.map_comp, e, Functor.map_comp]
  have : IsIso (L.mapDerivedCategory.map (M.mapDerivedCategory.map f) ≫
      L.mapDerivedCategory.map j.hom) := by rw [b]; infer_instance
  change IsIso (L.mapDerivedCategory.map (M.mapDerivedCategory.map f))
  exact IsIso.of_isIso_comp_right _ (L.mapDerivedCategory.map j.hom)

private theorem transport {M N : C ⥤ I}
    [M.Additive] [PreservesFiniteLimits M] [PreservesFiniteColimits M]
    [N.Additive] [PreservesFiniteLimits N] [PreservesFiniteColimits N]
    (e : N ≅ M) {U V : DerivedCategory C} (f : U ⟶ V)
    (h : IsIso (M.mapDerivedCategory.map f)) : IsIso (N.mapDerivedCategory.map f) := by
  rw [isIso_map_iff] at h ⊢
  exact fun n => (NatIso.isIso_map_iff e _).mpr (h n)

end Transfer

/-- On the analytic site of Y, models regarded over X can equivalently
be evaluated on the same affine rings as tests over X. -/
@[expose] def analyticTests :
    restrictPresheaf (modelsOver a g) ⋙ analyticPull Y ≅
      restrictPresheaf (testModel X) ⋙ restrictPresheaf (tests Y ⋙ testFunctor a g) ⋙
        presheafToSheaf (JAdic (eta Y)) AddCommGrpCat.{u+1} :=
  let i := Functor.isoWhiskerLeft (tests Y) (testIso a g)
  Functor.isoWhiskerRight
    ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).mapIso (NatIso.op i.symm))
    (presheafToSheaf (JAdic (eta Y)) AddCommGrpCat.{u+1})

/-- The arc unit from the old base is inverted by the actual analytic
restriction to the new base, with all valuation ranks in the topology. -/
theorem analytic_restriction (m : ℕ) [NeZero m] :
    IsIso ((analyticPull Y).mapDerivedCategory.map
      ((T).map ((arcUnit X).app (modelCoefficients X m)))) := by
  let H := tests Y ⋙ testFunctor a g
  let L := restrictPresheaf H ⋙ presheafToSheaf (JAdic (eta Y)) AddCommGrpCat.{u+1}
  let K := (Big.punctured.{u} p).op ⋙ Scheme.Spec
  let i : (H ⋙ testRing X) ⋙ K ≅ (tests Y ⋙ testRing Y) ⋙ K :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (tests Y) (testRingIso a g)) K
  obtain ⟨e⟩ := generic_iso Y
  have k := (Functor.IsCocontinuous.iff_of_iso (e ≪≫ i.symm)).mp (generic_isCocontinuous Y)
  have hu := puncturedUnit_local (JAdic (eta Y)) p m (H ⋙ testRing X) k
  apply (NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIso
    (restrictPresheaf (modelsOver a g)) (analyticPull Y)) _).mpr
  apply transport (analyticTests a g)
  exact transfer (restrictPresheaf (testModel X)) (restrictPresheaf (testRing X)) L
    ((arcUnit X).app (modelCoefficients X m)) (puncturedUnit p m)
    (ArcTopology.constantsIso X m) (arcSectionsIso X m) (arcSectionsIso_unit X m) hu

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
