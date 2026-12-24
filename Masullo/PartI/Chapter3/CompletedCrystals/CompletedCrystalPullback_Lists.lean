module

public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison
public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting

/-!
# Pullback of completed crystals

Complete, Proposition I.3.4.3.1, pp. 97–98. We keep the two orders separate.
A substitution is first evaluated in the small diagram consisting of its two
ends. Using three objects in the same way proves composition, including when
several labels coalesce.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite
open Masullo.ADII.Site (finiteCartesian)
local notation "Sm" => smoothRings.FullSubcategory
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J

/-- Paper: Complete (I.3.4.3.1), p. 97. A smooth affine with a generating list. -/
structure Presented where
  ring : Sm
  list : generatingSets ring.obj

namespace Presented

/-- The map on the underlying affine schemes, in ring order, carrying
the first list into the second. -/
@[ext] structure Hom (P Q : Presented) where
  base : P.ring ⟶ Q.ring
  labels : ∀ x ∈ P.list.val, base.hom x ∈ Q.list.val

instance instCategoryPresented : Category.{0} Presented where
  Hom := Hom
  id _ := ⟨𝟙 _, fun _ h => h⟩
  comp f g := ⟨f.base ≫ g.base, fun _ h => g.labels _ (f.labels _ h)⟩

variable {P Q T : Presented}

/-- The actual finite level rings, in the notation of the fixed-list comparison. -/
@[expose] def levels (P : Presented) : Shape ⥤ CommRingCat.{0} :=
  (chartLevels _).obj (listLabel P.ring P.list)

/-- Evaluate a pair of presentations in a small diagram. -/
@[expose] def two (P Q : Presented) : Bool → Sm
  | false => P.ring
  | true => Q.ring

@[expose] def arrow (f : P ⟶ Q) : (⟨false, P.list⟩ : Label (inducedFunctor (two P Q))) ⟶
    ⟨true, Q.list⟩ := ⟨InducedCategory.homMk f.base, f.labels⟩

/-- Paper: Complete (I.3.4.3.1), p. 97. Substitution on all simplices at all
quotient orders, using the whole charts of the two-object diagram. -/
@[expose] def substMod (f : P ⟶ Q) : P.levels ⟶ Q.levels :=
  { app := fun t => ((chartLevels _).map (arrow f)).app t
    naturality := by
      intro a b g
      exact ((chartLevels _).map (arrow f)).naturality g }

theorem substMod_id (P : Presented) : substMod (𝟙 P) = 𝟙 P.levels :=
  (chartLevels _).map_id (listLabel P.ring P.list)


section
private def three (P Q T : Presented) : Option Bool → Sm
  | none => P.ring
  | some false => Q.ring
  | some true => T.ring

theorem substMod_comp (f : P ⟶ Q) (g : Q ⟶ T) :
    substMod (f ≫ g) = substMod f ≫ substMod g := by
  let A := inducedFunctor (three P Q T)
  let a : Label A := ⟨none, P.list⟩
  let b : Label A := ⟨some false, Q.list⟩
  let c : Label A := ⟨some true, T.list⟩
  let i : a ⟶ b := ⟨InducedCategory.homMk f.base, f.labels⟩
  let j : b ⟶ c := ⟨InducedCategory.homMk g.base, g.labels⟩
  refine NatTrans.ext (funext fun t => ?_)
  exact NatTrans.congr_app ((chartLevels A).map_comp i j) t
end

/-- Paper: Complete (I.3.4.3.1), p. 97. The new variable has the image
as its label, even for nonlinear ring homomorphisms. -/
theorem substMod_symbol (f : P ⟶ Q) (t : Shape) (j : Fin (t.1.len + 1)) (v : P.list.val) :
    (substMod f).app t (chartPoint (listLabel P.ring P.list) t j v) =
      chartPoint (listLabel Q.ring Q.list) t j ⟨f.base.hom v.val, f.labels _ v.property⟩ :=
  chartPoint_change (R := inducedFunctor (two P Q))
    (L := ⟨false, P.list⟩) (M := ⟨true, Q.list⟩)
    ⟨InducedCategory.homMk f.base, f.labels⟩ t j v

/-- The two orders, followed by the simplex. -/
@[expose] def atOrders (f : P ⟶ Q) : atList P.ring P.list ⟶ atList Q.ring Q.list :=
  (flipFunctor _ _ _).map (Functor.curry.map (substMod f))

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Substitution on completed
nerves, using the common diagonal of the two orders. -/
def substLimit (f : P ⟶ Q) : forgetAlg (DV P.ring P.list) ⟶ forgetAlg (DV Q.ring Q.list) :=
  lim.map (Functor.whiskerLeft (Functor.diag J) (atOrders f))

private theorem project {D : Type*} [Category* D] {A B : J × J ⥤ D} {M N : D}
    (m : M ⟶ N) (p : (Functor.const (J × J)).obj M ⟶ A)
    (q : (Functor.const (J × J)).obj N ⟶ B) (f : A ⟶ B)
    (e : ∀ n : ℕ+, m ≫ q.app (op n, op n) = p.app (op n, op n) ≫ f.app (op n, op n))
    (s r : ℕ+) : m ≫ q.app (op s, op r) = p.app (op s, op r) ≫ f.app (op s, op r) := by
  let n := max s r
  let g : (op n, op n) ⟶ (op s, op r) :=
    ((homOfLE (le_max_left _ _)).op, (homOfLE (le_max_right _ _)).op)
  have qp := q.naturality g
  have pp := p.naturality g
  simp only [Functor.const_obj_map] at qp pp
  erw [Category.id_comp] at qp pp
  erw [qp, pp, ← Category.assoc, e, Category.assoc, Category.assoc, f.naturality]

private def projections (P : Presented) :
    (Functor.const (J × J)).obj (forgetAlg (DV P.ring P.list)) ⟶ atList P.ring P.list where
  app a := listProjection _ _ a.1.unop a.2.unop
  naturality _ _ g := (Category.id_comp _).trans (listProjection_map _ _ g).symm

theorem substLimit_proj (f : P ⟶ Q) (s r : ℕ+) :
    substLimit f ≫ listProjection Q.ring Q.list s r =
      listProjection P.ring P.list s r ≫ (atOrders f).app (op s, op r) := by
  refine project (substLimit f) (projections P) (projections Q) (atOrders f) ?_ s r
  intro n
  have e : substLimit f ≫ listProjection Q.ring Q.list n n =
      listProjection P.ring P.list n n ≫ (atOrders f).app (op n, op n) := by
    rw [listProjection_diag, listProjection_diag]
    exact limit.map_π (Functor.whiskerLeft (Functor.diag J) (atOrders f)) (op n)
  exact e

/-- The fixed-list functor extends the module, edge and intertwiners. -/
@[expose] def pullStrat (f : P ⟶ Q) :
    Strat (forgetAlg (DV P.ring P.list)) ⥤ Strat (forgetAlg (DV Q.ring Q.list)) :=
  bc (substLimit f)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. In the case of an
enlargement this is precisely the comparison used for lifting. -/
theorem substLimit_enlarge (A : Sm) {V W : generatingSets A.obj} (h : V ≤ W) :
    substLimit (show (⟨A, V⟩ : Presented) ⟶ ⟨A, W⟩ from ⟨𝟙 _, fun _ hx => h hx⟩) =
      u (enlargeMap A h) := by
  let f : (⟨A, V⟩ : Presented) ⟶ ⟨A, W⟩ := ⟨𝟙 _, fun _ hx => h hx⟩
  refine NatTrans.ext (funext fun a => ConcreteCategory.hom_ext _ _ fun x =>
    listProj_ext A W a fun n => ?_)
  exact (CategoryTheory.congr_fun (NatTrans.congr_app (substLimit_proj f n n) a) x).trans
    (enlargeMap_proj A h a n n x).symm

theorem pullStrat_enlarge (A : Sm) {V W : generatingSets A.obj} (h : V ≤ W) :
    (pullStrat (show (⟨A, V⟩ : Presented) ⟶ ⟨A, W⟩ from
      ⟨𝟙 _, fun _ hx => h hx⟩)).IsEquivalence := by
  obtain ⟨he, hh⟩ := reduced_bc (.enlarge A V W h)
  rw [pullStrat, substLimit_enlarge]
  exact lift_strat _ (DV_regular A V) (DV_regular A W) he hh

theorem substLimit_id (P : Presented) : substLimit (𝟙 P) = 𝟙 _ := by
  refine NatTrans.ext (funext fun a => ConcreteCategory.hom_ext _ _ fun x =>
    listProj_ext P.ring P.list a fun n => ?_)
  refine (CategoryTheory.congr_fun (NatTrans.congr_app (substLimit_proj (𝟙 P) n n) a) x).trans ?_
  exact CategoryTheory.congr_fun (NatTrans.congr_app (substMod_id P) (a, op n, op n))
    (listProj P.ring P.list a n n x)

theorem substLimit_comp (f : P ⟶ Q) (g : Q ⟶ T) :
    substLimit (f ≫ g) = substLimit f ≫ substLimit g := by
  have h : atOrders (f ≫ g) = atOrders f ≫ atOrders g := by
    refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
    exact NatTrans.congr_app (substMod_comp f g) (b, a)
  unfold substLimit
  rw [h, Functor.whiskerLeft_comp]
  exact lim.map_comp _ _

end Presented

namespace TestPull
open MonoidalCategory BraidedCategory
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

section
variable {I K : Type*} [Category.{0} I] [Category.{0} K]
  (v : K ⥤ I) (B : Iᵒᵖ ⥤ CommRingCat.{0})

/-- Reindex a cartesian system with the coefficient rings unchanged. -/
@[expose] def restrict : Cart B ⥤ Cart (v.op ⋙ B) :=
  (finiteCartesian (v.op ⋙ B)).lift ((finiteCartesian B).ι ⋙
    PresheafOfModules.pushforward₀OfCommRingCat v B)
    (fun M => ⟨fun _ _ f => M.property.1 (v.op.map f), fun i => M.property.2 (v.op.obj i)⟩)

/-- Restriction uses the identity tensor and unit comparisons. -/
@[expose] def restrictCore : (restrict v B).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity _ _ _ := by
    dsimp only [Iso.refl_hom]
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp]
  left_unitality _ := by
    dsimp only [Iso.refl_hom]
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
    rfl
  right_unitality _ := by
    dsimp only [Iso.refl_hom]
    erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
    rfl

instance restrictBraided : (restrict v B).Braided where
  __ := (restrictCore v B).toMonoidal
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

end

end TestPull

end Masullo.Complete.Crystals
