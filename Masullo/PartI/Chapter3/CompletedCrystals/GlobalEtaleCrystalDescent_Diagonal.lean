module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Tower
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Nerves

/-! # Detecting effective extension on the common diagonal -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent.OpenNerve
open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine ClassicalCech
open Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting Presented
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
local notation "Sm" => smoothRings.FullSubcategory

open ListDescent

section
variable {I K : Type} [SmallCategory I] [SmallCategory K]
  {A B : Kᵒᵖ ⥤ CommRingCat.{0}} {f : A ⟶ B} (v : I ⥤ K)

private def exchangeDiag (P : Extension f) (Q : Extension (Functor.whiskerLeft v.op f)) :
    P.push ⋙ ListDescent.restrict v B ≅ ListDescent.restrict v A ⋙ Q.push :=
  compareFunctor (F := ListDescent.restrict v A) (f := Functor.whiskerLeft v.op f)
    (fun X => (Move.unit P X).pull v) (fun _ => Move.unit Q _)
    (fun l i => P.on_maps l (v.op.obj i))
    (fun l => Q.on_maps ((ListDescent.restrict v A).map l))

private theorem detectDiag {w : K ⥤ I} (adj : w ⊣ v)
    (h : Effective (Functor.whiskerLeft v.op f)) : Effective f := by
  intro P
  let Q := (exists_extension (Functor.whiskerLeft v.op f)).some
  have : (ListDescent.restrict v A).IsEquivalence := restrictFinite_equivalence v A adj
  have : (ListDescent.restrict v B).IsEquivalence := restrictFinite_equivalence v B adj
  have := h Q
  have := Functor.isEquivalence_of_iso (exchangeDiag v P Q).symm
  exact Functor.isEquivalence_of_comp_right P.push (ListDescent.restrict v B)

end

private def maxOrder : J × J ⥤ J where
  obj p := op (max p.1.unop p.2.unop)
  map f := (homOfLE (max_le_max (leOfHom f.1.unop) (leOfHom f.2.unop))).op

private def diagAdj : Functor.diag J ⊣ maxOrder where
  unit := { app := fun n => (homOfLE (max_le le_rfl le_rfl)).op }
  counit := { app := fun p => ((homOfLE (le_max_left _ _)).op, (homOfLE (le_max_right _ _)).op) }

private def prodAdj : (𝟭 Δ).prod (Functor.diag J) ⊣ (𝟭 Δ).prod maxOrder where
  unit := {
    app := fun p => (𝟙 p.1, diagAdj.unit.app p.2)
    naturality := fun _ _ f => CategoryTheory.Prod.hom_ext
      ((Category.comp_id f.1).trans (Category.id_comp f.1).symm) (Subsingleton.elim _ _) }
  counit := {
    app := fun p => (𝟙 p.1, diagAdj.counit.app p.2)
    naturality := fun _ _ f => CategoryTheory.Prod.hom_ext
      ((Category.comp_id f.1).trans (Category.id_comp f.1).symm) (diagAdj.counit.naturality f.2) }
  left_triangle_components p :=
    CategoryTheory.Prod.hom_ext (Category.id_comp _) (diagAdj.left_triangle_components p.2)
  right_triangle_components _ := CategoryTheory.Prod.hom_ext (Category.id_comp _) (Subsingleton.elim _ _)

section
private def diag := ((𝟭 Δ).prod (Functor.diag J)).op
variable {A B : Shapeᵒᵖᵒᵖ ⥤ CommRingCat.{0}}

@[expose] def equalTower (A : Shapeᵒᵖᵒᵖ ⥤ CommRingCat.{0}) :=
  Functor.diag J ⋙ (Functor.curry.obj ((opOpEquivalence Shape).inverse ⋙ A)).flip

@[expose] def equalMap (f : A ⟶ B) : equalTower A ⟶ equalTower B :=
  Functor.whiskerLeft (Functor.diag J) ((flipFunctor _ _ _).map (Functor.curry.map
    (Functor.whiskerLeft (opOpEquivalence Shape).inverse f)))

private def diagonalIso (A : Shapeᵒᵖᵒᵖ ⥤ CommRingCat.{0}) :
    (diag).op ⋙ A ≅ systemRings (equalTower A) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro a b f
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    let t := f.unop.unop
    let g := (CategoryTheory.Prod.mkHom t.1 (𝟙 (a.unop.unop.2,a.unop.unop.2))).op.op
    let l := (CategoryTheory.Prod.mkHom (𝟙 b.unop.unop.1)
      (CategoryTheory.Prod.mkHom t.2 t.2)).op.op
    have w : (diag).op.map f = g ≫ l := by
      apply Quiver.Hom.unop_inj
      apply Quiver.Hom.unop_inj
      exact CategoryTheory.Prod.hom_ext (Category.comp_id _).symm (Category.id_comp _).symm
    exact (congrArg A.map w).trans (A.map_comp g l))

private def diagChange (f : A ⟶ B) :
    systemRings (equalTower A) ⟶ systemRings (equalTower B) :=
  Functor.whiskerLeft (opOpEquivalence _).functor
    (Functor.uncurry.map ((flipFunctor _ _ _).map (equalMap f)))

private theorem byRestriction (f : A ⟶ B) (h : Effective (diagChange f)) :
    Effective f := by
  apply detectDiag (diag) prodAdj.op
  apply transfer (diagonalIso A) (diagonalIso B) _ h
  refine NatTrans.ext (funext fun i => ?_)
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem effective (f : A ⟶ B)
    (hs : SurjSteps (equalTower A)) (hn : NilKernels (equalTower A))
    (hs' : SurjSteps (equalTower B)) (hn' : NilKernels (equalTower B))
    (h : (bc (lim.map (equalMap f))).IsEquivalence) : Effective f := by
  apply byRestriction
  intro P
  have e := towerChange (lim.map (equalMap f)) hs hn hs' hn' P
    (fun a n => NatTrans.congr_app (limit.map_π (equalMap f) n) a)
  have := Functor.isEquivalence_of_iso e
  exact Functor.isEquivalence_of_comp_left (reduceTo _ hs hn).functor P.push

end

/-- Reindexing the source changes neither the localized map nor its effectivity. -/
theorem reindexEffective {A B C : Shapeᵒᵖᵒᵖ ⥤ CommRingCat.{0}} {R : Type} [CommRing R]
    (t : Thickening A R) (r : R) (e : C = A) (f : A ⟶ B)
    (g : (t.reindex e).openRings r ⟶ B)
    (h : (t.reindex e).localize r ≫ g = eqToHom e ≫ f)
    (k : ∀ z : t.openRings r ⟶ B, t.localize r ≫ z = f → Effective z) :
    Effective g := by
  subst C
  apply k
  exact h.trans (Category.id_comp _)

end Masullo.Complete.Crystals.EtaleDescent.OpenNerve
