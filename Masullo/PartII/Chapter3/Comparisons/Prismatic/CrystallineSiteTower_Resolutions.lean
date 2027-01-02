module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Derived
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# Comparison of injective resolutions of one complex

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `R` and `R'` be bounded below injective resolutions of one complex `X`. An additive functor `F`
has values `F R` and `F R'` in the derived category. They are isomorphic by one canonical
isomorphism `compareIso`. Any map `R ⟶ R'` which respects the augmentations up to homotopy computes
it, so it does not depend on choices. It is natural in `F`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower

open CategoryTheory CategoryTheory.Limits DerivedCategory

variable {E A : Type*} [Category* E] [Abelian E] [Category* A] [Abelian A]
  [HasDerivedCategory A] (F : E ⥤ A) [F.Additive]
  {X : CochainComplex E ℤ}

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

private theorem kInjective (R : CochainComplex.InjectiveResolution X) :
    R.cocomplex.IsKInjective := by
  obtain ⟨b, hb⟩ := R.boundedBelow
  exact CochainComplex.isKInjective_of_injective R.cocomplex b

/-- Maps of resolutions over the identity exist. -/
theorem compare_exists (R R' : CochainComplex.InjectiveResolution X) :
    ∃ x : R.cocomplex ⟶ R'.cocomplex, Nonempty (Homotopy (R.ι ≫ x) R'.ι) :=
  have := kInjective R'
  (CochainComplex.IsKInjective.exists_factorization_of_quasiIso R.ι R'.ι).1

/-- A map between two resolutions of the same complex. -/
@[expose] def compareMap (R R' : CochainComplex.InjectiveResolution X) :
    R.cocomplex ⟶ R'.cocomplex := (compare_exists R R').choose

/-- The map respects the augmentations up to homotopy. -/
theorem compareMap_spec (R R' : CochainComplex.InjectiveResolution X) :
    Nonempty (Homotopy (R.ι ≫ compareMap R R') R'.ι) := (compare_exists R R').choose_spec

/-- Any map which respects the augmentations up to homotopy induces the same map on the values
of `F`. -/
theorem compareMap_eq {R R' : CochainComplex.InjectiveResolution X}
    (x : R.cocomplex ⟶ R'.cocomplex) (h : Nonempty (Homotopy (R.ι ≫ x) R'.ι)) :
    Q.map ((mc F).map (compareMap R R')) = Q.map ((mc F).map x) := by
  have := kInjective R'
  obtain ⟨t⟩ := CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso R.ι
    ((compareMap_spec R R').some.trans h.some.symm)
  exact Q_map_eq_of_homotopy _ (F.mapHomotopy t)

/-- The comparison of a resolution with itself is the identity. -/
theorem compareMap_refl (R : CochainComplex.InjectiveResolution X) :
    Q.map ((mc F).map (compareMap R R)) = 𝟙 _ :=
  (compareMap_eq F (𝟙 _) ⟨Homotopy.ofEq (Category.comp_id _)⟩).trans
    ((congrArg (fun t => Q.map t) ((mc F).map_id _)).trans (Q.map_id _))

/-- Comparisons compose. -/
theorem compareMap_trans (R R' R'' : CochainComplex.InjectiveResolution X) :
    Q.map ((mc F).map (compareMap R R')) ≫ Q.map ((mc F).map (compareMap R' R'')) =
      Q.map ((mc F).map (compareMap R R'')) := by
  refine Eq.trans ?_ (compareMap_eq F (compareMap R R' ≫ compareMap R' R'')
    ⟨(Homotopy.ofEq (Category.assoc _ _ _).symm).trans
      (((compareMap_spec R R').some.compRight _).trans (compareMap_spec R' R'').some)⟩).symm
  rw [(mc F).map_comp, Q.map_comp]

/-- The canonical isomorphism between the values of `F` on two resolutions. -/
@[expose] def compareIso (R R' : CochainComplex.InjectiveResolution X) :
    Q.obj ((mc F).obj R.cocomplex) ≅ Q.obj ((mc F).obj R'.cocomplex) where
  hom := Q.map ((mc F).map (compareMap R R'))
  inv := Q.map ((mc F).map (compareMap R' R))
  hom_inv_id := (compareMap_trans F R R' R).trans (compareMap_refl F R)
  inv_hom_id := (compareMap_trans F R' R R').trans (compareMap_refl F R')

/-- The canonical isomorphisms are natural in the functor. -/
theorem compareIso_natural {F F' : E ⥤ A} [F.Additive] [F'.Additive] (a : F ⟶ F')
    (R R' : CochainComplex.InjectiveResolution X) :
    Q.map ((NatTrans.mapHomologicalComplex a (.up ℤ)).app R.cocomplex) ≫ (compareIso F' R R').hom =
      (compareIso F R R').hom ≫
        Q.map ((NatTrans.mapHomologicalComplex a (.up ℤ)).app R'.cocomplex) :=
  (Q.map_comp _ _).symm.trans ((congrArg (fun t => Q.map t)
    ((NatTrans.mapHomologicalComplex a (.up ℤ)).naturality (compareMap R R')).symm).trans
      (Q.map_comp _ _))

end Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower
