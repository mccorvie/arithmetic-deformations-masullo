module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Values
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Total
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# Restriction between charts with nerves

Used for Complete, Theorem II.3.8.4.1, p. 211. Let `j : C ⥤ Bᵒᵖ` index the tests of a chart, with a
nerve `N`. A second chart `j' : C' ⥤ Bᵒᵖ` with a nerve `N'` maps to the first by a functor
`k : C' ⥤ C` over `Bᵒᵖ` and a map of cosimplicial objects `N ⟶ N' ⋙ k`. We define the restriction of
the alternating complexes, and prove that it is compatible with the restriction of compatible
families and with semilinear actions.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial AlgebraicTopology Opposite
open ComplexShape (embeddingUpNat)
open HomologicalComplex

universe u

namespace Masullo.Foundations.PrismaticSite.NearbyRoof

open Masullo.ADIV.PrimeComparison.ChaoticNerve NearbyCech

variable {B : Type (u + 1)} [SmallCategory B] (K : GrothendieckTopology B)
  {C C' : Type (u + 1)} [SmallCategory C] [SmallCategory C'] (j : C ⥤ Bᵒᵖ) (j' : C' ⥤ Bᵒᵖ)
  (N : SimplexCategory ⥤ C) (N' : SimplexCategory ⥤ C') {R : Type (u + 1)} [CommRing R]
  (L : ModuleCat.{u + 1} R ⥤ AddCommGrpCat.{u + 1}) [L.Additive]

private theorem extend_square {X Y Z W : CochainComplex AddCommGrpCat.{u + 1} ℕ} {a : X ⟶ Y}
    {b : Y ⟶ W} {c : X ⟶ Z} {d : Z ⟶ W} (h : a ≫ b = c ≫ d) :
    extendMap a embeddingUpNat ≫ extendMap b embeddingUpNat =
      extendMap c embeddingUpNat ≫ extendMap d embeddingUpNat := by
  rw [← extendMap_comp, h, extendMap_comp]

section Augmentation

/-- The augmentation of the alternating complex by the compatible families, placed in degree zero
by the explicit isomorphism `singleExt`. -/
@[expose] def nerveAugmentation :
    chartFamilies K j L ⋙ single _ (.up ℤ) 0 ⟶ chartCochains K j N L :=
  Functor.whiskerLeft (chartDiagram K j R)
    (Functor.whiskerLeft (familySections L) (singleExt _).inv ≫
      Functor.whiskerRight (familyAugmentation N L) (embeddingUpNat.extendFunctor _))

variable {N} in
theorem quasiIso_nerveAugmentation [L.PreservesHomology] (hN : IsNerve N)
    (M : Sheaf K (ModuleCat.{u + 1} R)) (hM : Injective ((chartDiagram K j R).obj M)) :
    QuasiIso ((nerveAugmentation K j N L).app M) := by
  have h := quasiIso_familyAugmentation L hN _ hM
  have h' : QuasiIso (extendMap ((familyAugmentation N L).app ((chartDiagram K j R).obj M))
      embeddingUpNat) := (quasiIso_extendMap_iff _ _).mpr h
  exact quasiIso_comp (hφ' := h') ((singleExt _).inv.app _) _

theorem nerveAugmentation_untwist (σ : R →+* R) {L : ModuleCat.{u + 1} R ⥤ AddCommGrpCat.{u + 1}}
    [L.Additive] (t : ModuleCat.restrictScalars.{u + 1} σ ⋙ L ⟶ L) (M : Sheaf K (ModuleCat.{u + 1} R)) :
    (nerveAugmentation K j N L).app ((sheafCompose K (ModuleCat.restrictScalars.{u + 1} σ)).obj M) ≫
        (chartCochainUntwist K j N σ t).app M =
      (single _ (.up ℤ) 0).map ((chartUntwist K j σ t).app M) ≫ (nerveAugmentation K j N L).app M := by
  let D := (chartDiagram K j R).obj M
  have h := congrArg (embeddingUpNat.extendFunctor AddCommGrpCat.{u + 1}).map
    (familyAugmentation_untwist (N := N) σ t D)
  rw [Functor.map_comp, Functor.map_comp] at h
  have n := (singleExt AddCommGrpCat.{u + 1}).inv.naturality ((familyUntwist σ t).app D)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n.symm).trans (Category.assoc _ _ _))

end Augmentation

section Restriction

variable {N N'} (k : C' ⥤ C) (α : N ⟶ N' ⋙ k)

/-- The map of the tests in the nerves, over the site. -/
@[expose] def testMap (e : k ⋙ j = j') : N ⋙ j ⟶ N' ⋙ j' :=
  Functor.whiskerRight α j ≫ Functor.whiskerLeft N' (eqToHom e)

/-- Restriction of a compatible family. -/
@[expose] def familiesRestriction (e : k ⋙ j = j') : chartFamilies K j L ⟶ chartFamilies K j' L where
  app M := L.map (familyMap M.obj k e)
  naturality _ _ v := (L.map_comp _ _).symm.trans
    ((congrArg L.map (familyMap_naturality v.hom k e).symm).trans (L.map_comp _ _))

private def cochainsNat (e : k ⋙ j = j') : chartDiagram K j R ⋙ nerveCochains N L ⟶
    chartDiagram K j' R ⋙ nerveCochains N' L where
  app M := (alternatingCofaceMapComplex _).map
    (Functor.whiskerRight (Functor.whiskerRight (testMap j j' k α e) M.obj) L)
  naturality _ _ v := HomologicalComplex.hom_ext _ _ fun n =>
    (L.map_comp _ _).symm.trans ((congrArg L.map
      (v.hom.naturality ((testMap j j' k α e).app ⦋n⦌)).symm).trans (L.map_comp _ _))

/-- Restriction of the alternating complexes. -/
def cochainsRestriction (e : k ⋙ j = j') : chartCochains K j N L ⟶ chartCochains K j' N' L :=
  Functor.whiskerRight (cochainsNat K j j' L k α e) (embeddingUpNat.extendFunctor _)

theorem cochainsRestriction_app (e : k ⋙ j = j') (M : Sheaf K (ModuleCat.{u + 1} R)) :
    (cochainsRestriction K j j' L k α e).app M = extendMap ((alternatingCofaceMapComplex _).map
      (Functor.whiskerRight (Functor.whiskerRight (testMap j j' k α e) M.obj) L)) embeddingUpNat := by
  rfl

private theorem family_zero (e : k ⋙ j = j') (M : Sheaf K (ModuleCat.{u + 1} R)) :
    limit.π (j ⋙ M.obj) (N.obj ⦋0⦌) ≫ M.obj.map ((testMap j j' k α e).app ⦋0⦌) =
      familyMap M.obj k e ≫ limit.π (j' ⋙ M.obj) (N'.obj ⦋0⦌) := by
  subst e
  have w := limit.w (j ⋙ M.obj) (α.app ⦋0⦌)
  have p := limit.pre_π (j ⋙ M.obj) k (N'.obj ⦋0⦌)
  have t : (testMap j (k ⋙ j) k α rfl).app ⦋0⦌ = j.map (α.app ⦋0⦌) := Category.comp_id _
  have f : familyMap M.obj k (rfl : k ⋙ j = k ⋙ j) = limit.pre (j ⋙ M.obj) k := Category.comp_id _
  rw [t, f]
  exact w.trans p.symm

/-- The augmentation is compatible with restriction. -/
theorem nerveAugmentation_restriction (e : k ⋙ j = j') (M : Sheaf K (ModuleCat.{u + 1} R)) :
    (nerveAugmentation K j N L).app M ≫ (cochainsRestriction K j j' L k α e).app M =
      (single _ (.up ℤ) 0).map ((familiesRestriction K j j' L k e).app M) ≫
        (nerveAugmentation K j' N' L).app M := by
  have h₀ : (familyAugmentation N L).app ((chartDiagram K j R).obj M) ≫
        (cochainsNat K j j' L k α e).app M =
      (CochainComplex.single₀ _).map ((familiesRestriction K j j' L k e).app M) ≫
        (familyAugmentation N' L).app ((chartDiagram K j' R).obj M) := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    simp only [CochainComplex.fromSingle₀Equiv_apply_coe, HomologicalComplex.comp_f]
    refine (congrArg (· ≫ _) (familyAugmentation_zero N L _)).trans
      (Eq.trans ?_ (congrArg (_ ≫ ·) (familyAugmentation_zero N' L _)).symm)
    exact (L.map_comp _ _).symm.trans ((congrArg L.map (family_zero K j j' k α e M)).trans
      (L.map_comp _ _))
  have h := extend_square h₀
  have n := (singleExt AddCommGrpCat.{u + 1}).inv.naturality ((familiesRestriction K j j' L k e).app M)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n.symm).trans (Category.assoc _ _ _))

/-- Semilinear actions on the alternating complexes commute with restriction. -/
theorem cochainsRestriction_untwist (e : k ⋙ j = j') (σ : R →+* R)
    {L : ModuleCat.{u + 1} R ⥤ AddCommGrpCat.{u + 1}}
    [L.Additive] (t : ModuleCat.restrictScalars.{u + 1} σ ⋙ L ⟶ L) (M : Sheaf K (ModuleCat.{u + 1} R)) :
    (chartCochainUntwist K j N σ t).app M ≫ (cochainsRestriction K j j' L k α e).app M =
      (cochainsRestriction K j j' L k α e).app
          ((sheafCompose K (ModuleCat.restrictScalars.{u + 1} σ)).obj M) ≫
        (chartCochainUntwist K j' N' σ t).app M := by
  have h : (cochainUntwist N σ t).app ((chartDiagram K j R).obj M) ≫
        (cochainsNat K j j' L k α e).app M =
      (cochainsNat K j j' L k α e).app
          ((sheafCompose K (ModuleCat.restrictScalars.{u + 1} σ)).obj M) ≫
        (cochainUntwist N' σ t).app ((chartDiagram K j' R).obj M) :=
    HomologicalComplex.hom_ext _ _ fun n =>
      (t.naturality (M.obj.map ((testMap j j' k α e).app ⦋n⦌))).symm
  exact extend_square h

end Restriction

end Masullo.Foundations.PrismaticSite.NearbyRoof
