module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Sites

/-!
# Tests for lifting along maps of abelian presheaves
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite ArcTopology

universe u

section Covers

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P)

/-- A jointly covering family of algebras suffices on the actual model site. -/
theorem covering_of_family (U : AffineTests X) (S : Sieve ((testModel X).obj U))
    {ι : Type} [Finite ι] {T : ι → CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (g : ∀ i, U.alg ⟶ T i) (h : JointArc p fun i => (g i).hom.toRingHom)
    (hg : ∀ i, S ((testModel X).map (U.arrow (g i)))) :
    S ∈ nearbyArc X ((testModel X).obj U) := by
  have := testModel_isDenseSubsite X
  let R := Sieve.functorPullback (testModel X) (X := U) S
  have hR : R ∈ ArcTopology.testTopology X U :=
    (mem_testTopology_iff X R).mpr ⟨ι, inferInstance, T, g, hg, h⟩
  exact (nearbyArc X).superset_covering
    ((Sieve.functorPushforward_le_iff_le_functorPullback (testModel X) R S).mpr le_rfl)
    (((testModel X).functorPushforward_mem_iff (ArcTopology.testTopology X) (nearbyArc X)).mpr hR)

end Covers

section Chase

variable {A B C D E F : AddCommGrpCat.{u}}

/-- Transport injectivity across an isomorphism of arrows. -/
theorem injective_of_square {f : A ⟶ B} {g : C ⟶ D} (i : A ≅ C) (j : B ≅ D)
    (h : f ≫ j.hom = i.hom ≫ g) (hg : Function.Injective g) :
    Function.Injective f := by
  intro x y e
  apply (ConcreteCategory.bijective_of_isIso i.hom).1
  apply hg
  exact (ConcreteCategory.congr_hom h x).symm.trans ((congrArg j.hom e).trans
    (ConcreteCategory.congr_hom h y))

/-- Lift a restricted section using two compatible comparison squares. -/
theorem lift_of_squares {f : A ⟶ B} {g : C ⟶ D} (i : A ≅ C) (j : B ≅ D)
    {k : E ⟶ B} {l : F ⟶ D} (a : E ≅ F)
    (h : f ≫ j.hom = i.hom ≫ g) (hk : k ≫ j.hom = a.hom ≫ l)
    (x : E) (z : C) (hz : g z = l (a.hom x)) :
    ∃ w, f w = k x := by
  refine ⟨i.inv z, (ConcreteCategory.bijective_of_isIso j.hom).1 ?_⟩
  exact (ConcreteCategory.congr_hom h (i.inv z)).trans
    ((congrArg g (ConcreteCategory.congr_hom i.inv_hom_id z)).trans
      (hz.trans (ConcreteCategory.congr_hom hk x).symm))

end Chase

end Masullo.Foundations.PrismaticSite.NearbyAssembly
