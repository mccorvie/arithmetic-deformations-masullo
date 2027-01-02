module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Test
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Raise

/-!
# The unit on the Čech complex of strings

Pass back from the site universe with the natural comparison of the
two totalizations. The hypothesis is descent for the strict resolved
augmentation, with no hypothesis on its uncompleted counterpart.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits DerivedCategory DerivedCompletion CoherentChange
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {I : Type} [SmallCategory I] {R : Type} [CommRing R] {n : ℕ} (b : Fin n → R)
local notation "M" => (ModuleCat R : Type 1)

open Masullo.Complete.EInfinity Holim Holim.Detection
local notation "Ch" => CochainComplex M ℤ
local notation "N" => (ModuleCat R : Type 2)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "L" => CategoryTheory.Functor.mapDerivedCategory (U)
local notation "small" => (totalFunctor R I ⋙ Q)
local notation "big" => test I R

open CechLimit
local notation "F" => (Stacks.Injectives.kInjectiveResolutionFunctor M ⋙ cechHom R b)
local notation "Cn" => (Functor.const I : Ch ⥤ I ⥤ Ch)
local notation "C(" X ")" => Functor.obj (Cn) X
local notation "w(" a ")" => Functor.whiskerRight a (F)

section

private theorem fraction_square {C : Type*} [Category* C]
    {A B E G X Y Z T : C} (u : A ⟶ B) (l : E ⟶ B) (r : E ⟶ G)
    (v : X ⟶ Y) (s : Z ⟶ Y) (t : Z ⟶ T)
    (x : A ⟶ X) (y : B ⟶ Y) (z : E ⟶ Z) (d : G ⟶ T)
    [IsIso l] [IsIso s]
    (a : u ≫ y = x ≫ v) (m : l ≫ y = z ≫ s) (n : r ≫ d = z ≫ t) :
    (u ≫ inv l ≫ r) ≫ d = x ≫ v ≫ inv s ≫ t := by
  have p : inv l ≫ z = y ≫ inv s := by
    apply (cancel_epi l).mp
    rw [IsIso.hom_inv_id_assoc, ← Category.assoc, m, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, Category.assoc, n, ← Category.assoc (inv l), p, Category.assoc,
    ← Category.assoc u, a, Category.assoc]

end

variable {X : CochainComplex (ModuleCat.{0} R) ℤ}
variable {Y Z B : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

theorem total_completion {j : I} (h : IsTerminal j) (a : C(X) ⟶ Y) (l : Z ⟶ Y) (r : Z ⟶ B)
    (hl : ∀ i, QuasiIso (l.app i)) (hr : ∀ i, Presents b (Q.map (r.app i)))
    (hx : X.IsGE 0) (hy : ∀ i, (Y.obj i).IsGE 0) (hz : ∀ i, (Z.obj i).IsGE 0)
    (hb : ∀ i, (B.obj i).IsGE 0) (ha : IsIso ((big).map w(a))) :
    letI := strings_iso l hl
    Presents b ((small).map a ≫ inv ((small).map l) ≫ (small).map r) := by
  have hi := strings_iso l hl
  have hj := test_iso l hl
  have hc : ∀ i, (C(X).obj i).IsGE 0 := fun _ => hx
  obtain ⟨e, he⟩ := test_completion b h a l r hl hr ha
  let q := Masullo.ADIV.SmallModel.raiseFullyFaithful R
  let i := q.preimageIso ((constantIso (R := R) h).app X ≪≫ (limitMark C(X) hc).symm)
  let f := (small).map a ≫ inv ((small).map l) ≫ (small).map r
  have hh : (L).map f ≫ (limitMark B hb).hom =
      (limitMark C(X) hc).hom ≫ (big).map a ≫ inv ((big).map l) ≫ (big).map r := by
    dsimp only [f]
    rw [Functor.map_comp, Functor.map_comp, Functor.map_inv]
    exact fraction_square _ _ _ _ _ _ _ (limitMark Y hy).hom (limitMark Z hz).hom _
      (limitMark_natural a hc hy) (limitMark_natural l hz hy) (limitMark_natural r hz hb)
  have hp : Presents b (i.hom ≫ f) := by
    refine presents_up b (e ≪≫ (limitMark B hb).symm) ?_
    apply (cancel_mono (limitMark B hb).hom).mp
    erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, he, (L).map_comp, Category.assoc ((L).map i.hom), hh, q.map_preimage,
      Iso.trans_hom, Iso.symm_hom, Category.assoc _ (limitMark C(X) hc).inv, Iso.inv_hom_id_assoc]
  exact hp.change i.symm (Iso.refl _) (by
    erw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.inv_hom_id_assoc])

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
