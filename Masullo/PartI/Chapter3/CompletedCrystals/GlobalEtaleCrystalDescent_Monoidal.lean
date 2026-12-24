module

public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent

/-! # Monoidality of the identity and composition comparisons for completed crystals -/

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
namespace TestPull
open BraidedCategory Functor.LaxMonoidal


section
variable {A B C D E F : Type*} [Category* A] [Category* B] [Category* C]
  [Category* D] [Category* E] [Category* F]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory F]
  [BraidedCategory A] [BraidedCategory B] [BraidedCategory C]
  [BraidedCategory D] [BraidedCategory E] [BraidedCategory F]

attribute [local instance] instBraidedBack transportBraided

private theorem counit_monoidal (v : B ⥤ A) [v.Braided] (h : v.IsEquivalence) :
    (backCounit v h).hom.IsMonoidal := by
  apply (backCounit_monoidal_iff v h).mpr
  let : v.asEquivalence.functor.Braided := inferInstanceAs v.Braided
  let := v.asEquivalence.inverseMonoidal
  have : v.asEquivalence.IsMonoidal := inferInstance
  exact inferInstanceAs v.asEquivalence.counit.IsMonoidal

private theorem unit_monoidal (v : B ⥤ A) [v.Braided] (h : v.IsEquivalence) :
    (backUnit v h).hom.IsMonoidal := by
  apply (backUnit_monoidal_iff v h).mpr
  let : v.asEquivalence.functor.Braided := inferInstanceAs v.Braided
  let := v.asEquivalence.inverseMonoidal
  have : v.asEquivalence.IsMonoidal := inferInstance
  have : v.asEquivalence.unitIso.hom.IsMonoidal := inferInstanceAs v.asEquivalence.unit.IsMonoidal
  exact inferInstanceAs v.asEquivalence.unitIso.inv.IsMonoidal

theorem transportIdEq_monoidal (v : B ⥤ A) [v.Braided] (h : v.IsEquivalence)
    (l : B ⥤ B) [l.Braided] (hl : l = 𝟭 B) (hm : (eqToHom hl).IsMonoidal) :
    (transportIdEq (back v h) v (backCounit v h) hl).hom.IsMonoidal := by
  have := counit_monoidal v h
  let t : back v h ⋙ l ⋙ v ⟶ 𝟭 A :=
    Functor.whiskerLeft (back v h) (Functor.whiskerRight (eqToHom hl) v ≫ v.leftUnitor.hom) ≫
      (backCounit v h).hom
  have ht : t.IsMonoidal := by unfold t; infer_instance
  have w : (transportIdEq (back v h) v (backCounit v h) hl).hom = t := by
    subst l
    rw [transportIdEq_rfl]
    ext X
    simp only [t, Functor.whiskerLeft_app, Functor.whiskerRight_app, NatTrans.comp_app,
      eqToHom_refl, NatTrans.id_app, Functor.leftUnitor_hom_app]
    erw [v.map_id, Category.id_comp, Category.id_comp]
    rfl
  rw [w]
  rw [transportBraided_def v h l v]
  exact ht

private theorem collapse (v : C ⥤ D) (r : D ⥤ C) (w : C ⥤ F)
    [v.LaxMonoidal] [r.LaxMonoidal] [w.LaxMonoidal] (e : v ⋙ r ≅ 𝟭 C) [e.hom.IsMonoidal] :
    NatTrans.IsMonoidal (F₁ := v ⋙ r ⋙ w) (F₂ := w) (Functor.whiskerRight e.hom w) := by
  have eq : (Functor.whiskerRight e.hom w : v ⋙ r ⋙ w ⟶ w) =
      (Functor.associator v r w).inv ≫ Functor.whiskerRight e.hom w ≫ w.leftUnitor.hom := by
    ext
    simp
  rw [eq]
  infer_instance

theorem transportCompEq_monoidal (z : B ⥤ A) [z.Braided] (hz : z.IsEquivalence)
    (p : B ⥤ C) [p.Braided] (v : C ⥤ D) [v.Braided] (hv : v.IsEquivalence)
    (q : C ⥤ E) [q.Braided] (s : E ⥤ F) [s.Braided] (pq : B ⥤ E) [pq.Braided]
    (hpq : pq = p ⋙ q) (hm : (eqToHom hpq.symm).IsMonoidal) :
    (transportCompEq (back z hz) p v (back v hv) q s (backUnit v hv) hpq).hom.IsMonoidal := by
  let u := back z hz
  let r := back v hv
  let w := q ⋙ s
  let a : v ⋙ r ⋙ w ⟶ w := Functor.whiskerRight (backUnit v hv).hom w
  have := unit_monoidal v hv
  have ha : a.IsMonoidal := collapse v r w (backUnit v hv)
  let t : (u ⋙ p ⋙ v) ⋙ r ⋙ w ⟶ u ⋙ pq ⋙ s :=
    (Functor.associator u (p ⋙ v) (r ⋙ w)).hom ≫
    Functor.whiskerLeft u ((Functor.associator p v (r ⋙ w)).hom ≫
      Functor.whiskerLeft p a ≫ (Functor.associator p q s).inv ≫
      Functor.whiskerRight (eqToHom hpq.symm) s)
  have ht : t.IsMonoidal := by unfold t; infer_instance
  have he : (transportCompEq u p v r q s (backUnit v hv) hpq).hom = t := by
    subst pq
    rw [transportCompEq_rfl]
    ext X
    simp only [t, Functor.whiskerLeft_app, Functor.whiskerRight_app, NatTrans.comp_app,
      eqToHom_refl, NatTrans.id_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Category.id_comp]
    erw [s.map_id, Category.id_comp, Category.comp_id]
    rfl
  rw [he]
  rw [transportBraided_def z hz p v, transportBraided_def v hv q s,
    transportBraided_def z hz pq s]
  exact ht

end

end TestPull

theorem pullHatId_monoidal (X : SmSch) (hx : DescentAt X) :
    (pullHatId X hx).hom.IsMonoidal :=
  transportIdEq_monoidal (onCharts X) hx _ (TestPull.pull_id X) (pull_id_monoidal X)

theorem pullHatComp_monoidal {X Y Z : SmSch} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hy : DescentAt Y) (hz : DescentAt Z) : (pullHatComp f g hy hz).hom.IsMonoidal :=
  transportCompEq_monoidal (onCharts Z) hz (TestPull.pull g) (onCharts Y) hy (TestPull.pull f)
    (onCharts X) _ (TestPull.pull_comp f g) (pull_comp_monoidal f g)

end Masullo.Complete.Crystals
