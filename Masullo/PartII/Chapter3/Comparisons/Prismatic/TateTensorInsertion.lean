module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTensorCollapse
public import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateCoefficientRead

/-!
# Insertion of a coefficient through derived functors

Complete II.3.8.1.2, p. 207. The comparison obtained by exact
postcomposition and collapse takes an inserted coefficient to the
same coefficient on cohomology.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits Stacks.DerivedIndexing
open Stacks.Cohomology.AffineComparison

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives C] (G : C ⥤ D) [G.Additive] (T : D ⥤ D) [T.Additive]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T] (ε : 𝟭 D ⟶ T)

private theorem insert_cycles (K : CochainComplex D ℕ) (n : ℕ)
    (f : K ⟶ (T.mapHomologicalComplex (ComplexShape.up ℕ)).obj K)
    (hf : f.f n = ε.app (K.X n)) :
    HomologicalComplex.homologyMap f n ≫ (mapExactHomologyIso T K n).hom =
      ε.app (K.homology n) := by
  have hc : HomologicalComplex.cyclesMap f n ≫ (mapExactCyclesIso T K n).hom =
      ε.app (K.cycles n) := by
    rw [← cancel_mono (T.map (K.iCycles n)), Category.assoc, mapExactCyclesIso_hom_iCycles,
      HomologicalComplex.cyclesMap_i, hf]
    exact ε.naturality (K.iCycles n)
  rw [← cancel_epi (K.homologyπ n), HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_mapExactHomologyIso_hom, ← Category.assoc, hc]
  exact (ε.naturality (K.homologyπ n)).symm

private theorem insert_resolution (ρ : G ⟶ G ⋙ T) (h : ∀ X, ρ.app X = ε.app (G.obj X))
    (X : C) (n : ℕ) :
    (NatTrans.rightDerived ρ n).app X ≫ (G.rightDerivedCompIso T n).hom.app X =
      ε.app ((G.rightDerived n).obj X) := by
  let I := injectiveResolution X
  let K := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let f := (NatTrans.mapHomologicalComplex ρ (ComplexShape.up ℕ)).app I.cocomplex
  have he := insert_cycles T ε K n f (h _)
  rw [← cancel_mono (T.map (I.isoRightDerivedObj G n).hom), Category.assoc,
    postcompose_resolution, InjectiveResolution.rightDerived_app_eq ρ I n]
  erw [Category.assoc (I.isoRightDerivedObj G n).hom, Category.assoc
    ((HomologicalComplex.homologyFunctor _ _ _).map _), Iso.inv_hom_id_assoc,
    he]
  exact ε.naturality (I.isoRightDerivedObj G n).hom

/-- A section of the coefficient functor commutes with the comparison
of right derived functors. -/
theorem coefficient_insertion (L : C ⥤ C) [L.Additive] [L.PreservesInjectiveObjects]
    (η : 𝟭 C ⟶ L) (i : G ⋙ T ≅ L ⋙ G)
    (hi : ∀ X, G.map (η.app X) ≫ i.inv.app X = ε.app (G.obj X))
    (h : ∀ I : C, Injective I → G.rightAcyclic (L.obj I)) (X : C) (hX : L.rightAcyclic X)
    (n : ℕ) :
    (G.rightDerived n).map (η.app X) ≫ (rightDerivedCollapseIso L G h X hX n).inv ≫
      (CategoryTheory.Functor.rightDerivedIsoOfNatIso i n).inv.app X ≫
      (G.rightDerivedCompIso T n).hom.app X =
    ε.app ((G.rightDerived n).obj X) := by
  have he := insert_resolution G T ε (CategoryTheory.Functor.whiskerRight η G ≫ i.inv) hi X n
  rw [NatTrans.rightDerived_comp, NatTrans.comp_app] at he
  rw [collapse_inv, ← Category.assoc, edge_map]
  rw [Category.assoc] at he
  exact he

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
