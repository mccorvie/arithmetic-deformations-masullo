module

public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Charts
public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Systems

/-! # Descent data indexed by pairs of charts

An index consists of a whole affine étale chart, a smooth affine test,
and an arrow from the latter to the former. A comparison is a commutative
square. This keeps the actual changes of polynomial labels, simplex and
precision. The pair category works with any subfamily of charts.

There are two distinct comparisons. Extending the modules on the étale
charts to pairs is an equivalence by the adjunction with identity pairs.
Forgetting the factorization of a test through a chart is the geometric
effectivity question. The final criterion separates these two steps.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
open TestPull MonoidalCategory

local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)
local notation:max "Ix" Y:arg => (Index (etaleRings Y) × ℕ+)
namespace EtaleDescent

section
variable {T I : Type*} [Category.{0} T] [Category.{0} I] (v : I ⥤ T)

/-- A chart with its tautological factorization. -/
@[expose] def identityPairs : I ⥤ Comma (𝟭 T) v where
  obj i := ⟨v.obj i, i, 𝟙 _⟩
  map f := ⟨v.map f, f, (Category.comp_id _).trans (Category.id_comp _).symm⟩
  map_id _ := Comma.hom_ext _ _ (v.map_id _) rfl
  map_comp _ _ := Comma.hom_ext _ _ (v.map_comp _ _) rfl

private def adj : Comma.snd (𝟭 T) v ⊣ identityPairs v where
  unit := {
    app a := ⟨a.hom, 𝟙 _, (congrArg (a.hom ≫ ·) (v.map_id a.right)).symm⟩
    naturality := fun _ _ f => Comma.hom_ext _ _ f.w
      ((Category.comp_id _).trans (Category.id_comp _).symm) }
  counit := { app _ := 𝟙 _
              naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm }
  left_triangle_components _ := Category.id_comp _
  right_triangle_components _ := Comma.hom_ext _ _
    ((Category.id_comp _).trans (v.map_id _)) (Category.id_comp _)

variable (R : Tᵒᵖ ⥤ CommRingCat.{0}) {B : Iᵒᵖ ⥤ CommRingCat.{0}}

/-- The scalar diagram of a pair is that of its test. -/
@[expose] def pairRings := (Comma.fst (𝟭 T) v).op ⋙ R

/-- Pull a cartesian system back to all factorizations. -/
@[expose] def toPairs : Cart R ⥤ Cart (pairRings v R) :=
  TestPull.restrict (Comma.fst (𝟭 T) v) R

/-- Evaluate on the identity pairs. -/
@[expose] def readPairs (h : v.op ⋙ R = B) : Cart (pairRings v R) ⥤ Cart B :=
  along (pairRings v R) (identityPairs v) h

theorem readPairs_isEquivalence (h : v.op ⋙ R = B) :
    (readPairs v R h).IsEquivalence := by
  subst B
  exact restrictFinite_equivalence _ _ (adj v)

theorem toPairs_read (h : v.op ⋙ R = B) :
    toPairs v R ⋙ readPairs v R h = along R v h := by
  subst B
  rfl

/-- Evaluation of a local system at a factorization is scalar extension
along the specified map of the two test rings. -/
def atFactorization (a : Comma (𝟭 T) v) :
    ev (pairRings v R) (op ((identityPairs v).obj a.right)) ⋙
      ModuleCat.extendScalars (R.map a.hom.op).hom ≅ ev (pairRings v R) (op a) :=
  transition (pairRings v R) ((adj v).unit.app a).op

theorem toPairs_iff (h : v.op ⋙ R = B) :
    (toPairs v R).IsEquivalence ↔ (along R v h).IsEquivalence := by
  have := readPairs_isEquivalence v R h
  rw [← toPairs_read]
  constructor
  · intro h'
    infer_instance
  · intro h'
    exact Functor.isEquivalence_of_comp_right _ (readPairs v R h)

end
end EtaleDescent

open EtaleDescent
section
variable (Y : SmSch) {B : (Ix Y)ᵒᵖ ⥤ CommRingCat.{0}}
  (f : modRings (etaleRings Y) ⟶ B)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 96–97. Restrict a
completed crystal along a cover of the whole chart diagram. The cover
is given on rings at both finite precisions, with the maps for all
changes of labels and all simplicial operators. -/
@[expose] def restrictEt (h : ∀ i, (f.app i).hom.FaithfullyFlat) :
    HatCrys Y ⥤ EtaleData f :=
  EtaleData.compare (exists_extension f).some h

/-- Effective descent for any levelwise faithfully flat cover of the
whole diagram of the smooth scheme. -/
theorem restrictEt_isEquivalence (h : ∀ i, (f.app i).hom.FaithfullyFlat) :
    (restrictEt Y f h).IsEquivalence :=
  EtaleData.compare_isEquivalence _ _

/-- The underlying coefficient functor really is scalar extension. -/
theorem restrictEt_forget (h : ∀ i, (f.app i).hom.FaithfullyFlat) :
    restrictEt Y f h ⋙ EtaleData.forgetData f = (exists_extension f).some.push :=
  EtaleData.compare_forget _ _

/-- The pair comparison for the entire affine étale basis. It takes
a cartesian system on all tests to the same system at each factorization. -/
@[expose] def allToPairs := toPairs (charts Y) (rings Y)

/-- Restriction to affine étale tests is equivalently the forgetful
comparison on all factorizations. -/
theorem descentAt_iff_pairs : DescentAt Y ↔ (allToPairs Y).IsEquivalence :=
  (toPairs_iff (charts Y) (rings Y) (charts_rings Y)).symm

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Use the very same
cover comparison after reading the local pairs. -/
@[expose] def allToEt (h : ∀ i, (f.app i).hom.FaithfullyFlat) :
    Cart (rings Y) ⥤ EtaleData f :=
  (allToPairs Y ⋙ readPairs (charts Y) (rings Y) (charts_rings Y)) ⋙ restrictEt Y f h

theorem allToEt_eq (h : ∀ i, (f.app i).hom.FaithfullyFlat) :
    allToEt Y f h = onCharts Y ⋙ restrictEt Y f h := by
  have w : allToPairs Y ⋙ readPairs (charts Y) (rings Y) (charts_rings Y) = onCharts Y :=
    toPairs_read _ _ _
  exact congrArg (· ⋙ restrictEt Y f h) w

/-- The unit, counit and full faithfulness can all be checked after
passing to the chartwise descent data. -/
theorem descentAt_iff_cover (h : ∀ i, (f.app i).hom.FaithfullyFlat) :
    DescentAt Y ↔ (allToEt Y f h).IsEquivalence := by
  rw [allToEt_eq]
  have := restrictEt_isEquivalence Y f h
  unfold DescentAt
  constructor
  · intro h'
    infer_instance
  · intro h'
    exact Functor.isEquivalence_of_comp_right _ (restrictEt Y f h)

end
end Masullo.Complete.Crystals
