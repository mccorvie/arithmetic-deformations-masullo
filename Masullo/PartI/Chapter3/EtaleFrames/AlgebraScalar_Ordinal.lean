module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Complex
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDiscrete_Leg
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalMarking_Universal
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDetection_Post
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsRealize

/-!
# Testing scalar extension on ordinal sums

Paper: Complete I.1.6.4.3, p. 46 and II.3.8.2.1, p. 208.
Index by endofunctors of the simplex category so that both the original
diagram and the diagrams obtained by fixing the first ordinal belong
to the same family. The comparison on complexes is natural on this whole
category. In particular it compares cones, not just their vertices.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory CategoryTheory.Limits SSet TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADII.Higher
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.Foundations.ChartSite Holim Holim.OrdinalResolution
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory modAdditive HasDerivedCategory.standard

local notation "Δ" => SimplexCategory
local notation "I" => (ULift (SimplexCategory ⥤ SimplexCategory) : Type 1)
local notation "M" R:max => (ModuleCat R : Type 1)
local notation "AC" R:max => affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor (M R)
local notation "N" R:max => SimplexCategory ⥤ (CommAlgCat R : Type 1)

section Sums

/-- The second summand exhibits the original diagram as the cone point. -/
@[expose] def indices : Δ ⥤ I := ordinalSum ⋙ ULift.upFunctor

@[expose] def indexCone : Cone indices where
  pt := ULift.up (𝟭 Δ)
  π :=
    { app m := (show 𝟭 Δ ⟶ ordinalSum.obj m from
        { app n := secondBlock m n
          naturality := by
            intro n l g
            have h := secondBlock_map (𝟙 m) g
            rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
            exact h.symm })
      naturality := by
        intro m l f
        apply NatTrans.ext
        funext n
        have h := secondBlock_map f (𝟙 n)
        rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h
        exact (Category.id_comp _).trans h.symm }

variable {R : Type} [CommRing R] (Z : N R)

/-- Simultaneously reindex all the levels of the cosimplicial algebra. -/
@[expose] def reindex : I ⥤ N R :=
  ULift.downFunctor ⋙ (Functor.whiskeringRight Δ Δ _).obj Z

theorem ordinal_post :
    RowLimit.strict indices indexCone ≫ nerveMap (reindex Z) = RowLimit.strict (blocks Z) (source Z) := by
  apply ext_strict
  · rw [← Category.assoc, RowLimit.strict_left, RowLimit.strict_left]
    exact (SSet.const_comp (nerveEquiv.symm indexCone.pt) (nerveMap (reindex Z))).trans
      (congrArg SSet.const (nerveMap_app_nerveEquiv_symm (reindex Z) indexCone.pt))
  · rw [← Category.assoc, RowLimit.strict_right, RowLimit.strict_right]
    rfl
  · intro k
    change (nerveMap (reindex Z)).app _ (((joinLeg k).map (RowLimit.strict indices indexCone)).edge) = _
    rw [leg_value, leg_value, nerve.edgeMk_edge, nerveMap_app_mk₁, nerve.edgeMk_edge]
    exact congrArg ComposableArrows.mk₁ (by
      apply NatTrans.ext
      funext n
      exact (backColumn_app Z _ _).symm)

end Sums

section Cochains
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
  (Z : SimplexCategory ⥤ CommAlgCat.{0} R) (W : SimplexCategory ⥤ CommAlgCat.{0} S)
local notation "E" => (ModuleCat.extendScalars φ : (M R) ⥤ (M S))
local notation "L" => Functor.mapHomologicalComplex E (ComplexShape.up ℤ)
local notation "U" R:max => DiscreteResolution.underlying (CommRingCat.of R)
open Masullo.ADIV.StringCobar

/-- Ordinary extension of the alternating complex of every reindexing. -/
@[expose] def reindexIso (e : Z ⋙ U R ⋙ E ≅ W ⋙ U S) :
    (reindex Z ⋙ AC R) ⋙ L ≅ reindex W ⋙ AC S := by
  let A : I ⥤ CosimplicialObject (M R) :=
    ULift.downFunctor ⋙ (Functor.whiskeringRight Δ Δ _).obj (Z ⋙ U R)
  let x := Functor.isoWhiskerLeft (ULift.downFunctor : I ⥤ Δ ⥤ Δ)
    ((Functor.whiskeringRight Δ Δ _).mapIso e)
  let b := Functor.isoWhiskerRight x (cochains (M S))
  refine Iso.trans ?_ b
  exact NatIso.ofComponents (fun i => (cochainsIso (E) (A.obj i)).symm) (fun {i j} f => by
    apply (cancel_epi (cochainsIso (E) (A.obj i)).hom).mp
    erw [Iso.symm_hom, Iso.symm_hom, Iso.hom_inv_id_assoc,
      ← Category.assoc, ← cochainsIso_naturality (E) (A.map f), Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl)

end Cochains

section Preservation
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
  (Z : SimplexCategory ⥤ CommAlgCat.{0} R) (W : SimplexCategory ⥤ CommAlgCat.{0} S)
local notation "E" => (ModuleCat.extendScalars φ : (M R) ⥤ (M S))
local notation "L" => Functor.mapHomologicalComplex E (ComplexShape.up ℤ)
local notation "U" R:max => DiscreteResolution.underlying (CommRingCat.of R)
local notation "T" R:max => TotalFamily.functor (RelativeTower.universal R)
local notation "c" Z:max => RowLimit.strict (blocks Z) (source Z)
local notation "K" => nerve (ULift SimplexCategory : Type 1)

theorem indexed_total (e : Z ⋙ U R ⋙ E ≅ W ⋙ U S)
    (h : ∀ i : I, IsIso ((derived φ).comparison.app ((AC R).obj ((reindex Z).obj i)))) :
    Alike (nerveMap (reindex Z) ≫ T R ≫ extend φ ≫ TotalLoc.underlying S)
      (nerveMap (reindex W) ≫ nerveMap (AC S) ≫ toSingleton S) := by
  rw [extend_underlying]
  have k := ((alternating_alike R).pre (nerveMap (reindex Z))).post (modules φ)
  rw [Category.assoc, Category.assoc] at k
  refine k.trans ((modules_on_complexes φ (reindex Z ⋙ AC R) h).trans ?_)
  exact singleton_quasi (reindexIso φ Z W e).hom (fun _ => inferInstance)

theorem singleton_ordinal :
    IsLimitCone ((c W) ≫ nerveMap (AC S) ≫ toSingleton S) := by
  have := TotalLoc.quasicategory_singleton S
  obtain ⟨g, hg, d, hd⟩ := (replaced_isLocalization (R := S)).exists_isCategoricalEquivalence
    (toSingleton_localizes S (TotalLoc.endpoint S).2)
  have hi : Alike (replaced S ≫ g) (toSingleton S) := alike_iff_exists.mpr ⟨d, hd⟩
  apply ((hi.pre (nerveMap (AC S))).pre (c W)).related.isLimitCone_iff.mp
  rw [← Category.assoc, ← Category.assoc]
  exact (isLimitCone_comp_iff_of_isCategoricalEquivalence hg _).mpr (complex_limit W)

/-- Preservation on the ordinal resolution. The cochain criterion
includes all ordinal sums and the cone point. -/
theorem ordinal_limit (e : Z ⋙ U R ⋙ E ≅ W ⋙ U S)
    (h : ∀ i : I, IsIso ((derived φ).comparison.app ((AC R).obj ((reindex Z).obj i)))) :
    IsLimitCone (((c Z) ≫ T R) ≫ extend φ) := by
  apply TotalLoc.isLimitCone_of_underlying
  have := TotalLoc.quasicategory_singleton S
  have k := (indexed_total φ Z W e h).pre (RowLimit.strict indices indexCone)
  rw [← Category.assoc, ordinal_post, ← Category.assoc _ (nerveMap (reindex W)), ordinal_post] at k
  rw [Category.assoc, Category.assoc]
  exact k.related.isLimitCone_iff.mpr (singleton_ordinal W)

/-- The base of this limit is naturally equivalent to the original
diagram of discrete algebras. -/
theorem ordinal_base :
    Alike (join.inr Δ[0] K ≫ (c Z) ≫ T R) (cosimplicialDiagram (CommRingCat.of R) Z) := by
  have := (TotalLoc.derivedAlgebras R).property
  rw [← Category.assoc, RowLimit.strict_right]
  have k := alike_iff_exists.mpr ⟨_, coherent_levels Z⟩
  have p := alike_iff_exists.mpr ⟨_, constantLeg_equiv R⟩
  exact k.symm.trans (p.pre (nerveMap (deltaIndex ⋙ Z)))

end Preservation

end Masullo.Complete.EInfinity.AlgebraScalar
