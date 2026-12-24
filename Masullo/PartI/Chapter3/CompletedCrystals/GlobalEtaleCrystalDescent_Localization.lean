module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Diagonal
import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Localization_Imports

/-! # Effective comparison of a principal open and an enlarged list

Complete I.3.4.2.1, pp. 95–97 and I.3.4.3.1, pp. 97–98. The forward
arrow throughout is the substitution on the actual list diagram. Recover
the inverse on the special fibre by choosing lifts at degree zero, compare
on the mixed prisms, and lift through the parameter powers.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent.OpenNerve
open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine ClassicalCech
open Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting Presented
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
local notation "Sm" => smoothRings.FullSubcategory

open Masullo.ADII.Scholze.RelativeNerve ListDescent

variable {P Q : Presented} (f : P ⟶ Q) (r : P.ring.obj)

structure Passage where
  map : (levelThickening P.ring P.list).openRings r ⟶
    (opOpEquivalence Shape).functor ⋙ Q.levels
  fac : (levelThickening P.ring P.list).localize r ≫ map =
    Functor.whiskerLeft (opOpEquivalence Shape).functor (substMod f)

namespace Passage
variable {f r} (m : Passage f r)

private theorem on_mk (a : Δ) (n : ℕ+) (x) :
    m.map.app (op (op (a, op n, op n))) (locAt P r a n x) =
      (substMod f).app (a,op n,op n) x :=
  CategoryTheory.congr_fun (NatTrans.congr_app m.fac (op (op (a, op n, op n)))) x

private theorem square (a : Δ) (n : ℕ+) (x : (completedOpen P r).obj a) :
    listProj Q.ring Q.list a n n ((lim.map (equalMap m.map)).app a x) =
      m.map.app (op (op (a,op n,op n))) (proj P r a n x) := by
  rw [listProj_diag]
  exact CategoryTheory.congr_fun (NatTrans.congr_app (limit.map_π (equalMap m.map) (op n)) a) x

private theorem scalar (a : Δ) (n : ℕ+) (x : Polynomial ℤ) :
    listProj Q.ring Q.list a n n ((lim.map (equalMap m.map)).app a
        (algebraMap _ ((completedOpen P r).obj a) x)) =
      chartScalar (listLabel Q.ring Q.list) (a, op n, op n) x := by
  erw [m.square, proj_scalar, m.on_mk]
  exact chartScalar_change (a,op n,op n) (arrow f) x

private def alg : completedOpen P r ⟶ DV Q.ring Q.list where
  app a := (CommAlgCat.homEquivCommRingCat _ _).symm
    ⟨(lim.map (equalMap m.map)).app a, RingHom.ext fun x => listProj_ext _ _ a fun n =>
      (m.scalar a n x).trans (listProj_scalar Q.ring Q.list a n n x).symm⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x =>
    CategoryTheory.congr_fun ((lim.map (equalMap m.map)).naturality g) x

variable (f) in
private def idx (i : Fin P.list.val.card) : Fin Q.list.val.card :=
  Q.list.val.equivFin ⟨f.base.hom (P.list.val.equivFin.symm i).val,
    f.labels _ (P.list.val.equivFin.symm i).property⟩

variable (f) in
private def inclusion (a : Δ) (n : ℕ+) :
    listIndex (R := inducedFunctor (two P Q)) ⟨true,Q.list⟩ (a,op n,op n) ⟶
      listIndex (R := inducedFunctor (two P Q)) ⟨false,P.list⟩ (a,op n,op n) :=
  ⟨⟨arrow f,le_rfl⟩,𝟙 a⟩

private theorem inc_labels (a : Δ) (n : ℕ+) (j : Fin (a.len+1)) (i : Fin P.list.val.card) :
    Index.Hom.labels (inclusion f a n) (finProdFinEquiv (j,i)) =
      finProdFinEquiv (j,idx f i) := by
  simp only [Index.Hom.labels, Equiv.symm_apply_apply]
  rfl

local notation "L" => listLabel P.ring P.list
local notation "M" => listLabel Q.ring Q.list

private theorem renamed (a : Δ) :
    ∃ t : stageRing P.ring P.list a.len ⟶ stageRing Q.ring Q.list a.len,
      ∀ j i, t (stageVariable P.ring P.list j i) =
        stageVariable Q.ring Q.list j (idx f i) := by
  obtain ⟨p,hp,_⟩ := Index.ringMap_spec (inclusion f a 1)
  obtain ⟨t,ht,_⟩ := specialize_natural (listPresentation L a) (listPresentation M a) p
  refine ⟨t,fun j i => (ht (MvPolynomial.X (finProdFinEquiv (j,i)))).trans ?_⟩
  have he : p.toRingHom (MvPolynomial.X (finProdFinEquiv (j,i))) =
      MvPolynomial.X (finProdFinEquiv (j, idx f i)) :=
    (RingHom.congr_fun hp _).trans ((MvPolynomial.rename_X _ _).trans
      (congrArg MvPolynomial.X (inc_labels a 1 j i)))
  erw [he]
  rfl

private theorem reduced (a : Δ)
    (t : stageRing P.ring P.list a.len ⟶ stageRing Q.ring Q.list a.len)
    (ht : ∀ j i, t (stageVariable P.ring P.list j i) =
        stageVariable Q.ring Q.list j (idx f i))
    (n : ℕ+) (x : (completedOpen P r).obj a)
    (z : (listPresentation L a).toAmbient.Bf (listPresentation L a).J)
    (hz : locAt P r a n (chartRes L (a, op n, op n) z) = proj P r a n x) :
    (listSpecialEquiv Q.ring Q.list a (modOne _ (m.alg.app a x))).val n.val =
      Ideal.Quotient.mk _ (t ((listPresentation L a).fractional.rho z)) := by
  obtain ⟨p,hp,he⟩ := Index.ringMap_spec (inclusion f a n)
  have hx : chartRes M (a,op n,op n) (ToricPresentation.fractionalMap p z) =
      listProj Q.ring Q.list a n n (m.alg.app a x) := by
    refine (congrArg (modRes (listIndex M (a,op n,op n)) n) (he z).symm).trans ?_
    exact (m.on_mk a n _).symm.trans
      ((congrArg (m.map.app (op (op (a,op n,op n)))) hz).trans (m.square a n x).symm)
  refine (listSpecial_residue Q.ring Q.list a _ n _ hx).trans ?_
  symm
  refine fractional_rename (listPresentation L a) (listPresentation M a) p _ hp t
    (fun k => ?_) z _
  obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective k
  erw [inc_labels]
  exact ht j l

private theorem reducedGood [Algebra P.ring.obj Q.ring.obj] [IsLocalization.Away r Q.ring.obj]
    (e : algebraMap P.ring.obj Q.ring.obj = f.base.hom.hom) (a : Δ) :
    ((openNerve P r Q.ring).model a).Good ((baseNerve Q).model a) ((red m.alg 1).app a) := by
  obtain ⟨t,ht⟩ := renamed (f := f) a
  let c := (choice P r a).some
  exact (c.compareMap Q.ring (baseModel Q a) (m.alg.app a)
    (fun i => (i.1,idx f i.2))
    (fun i => by
      rw [e]
      exact congrArg Subtype.val (Q.list.val.equivFin.symm_apply_apply _))
    t (fun i => ht i.1 i.2) (m.reduced a t ht)).1

theorem effective [Algebra P.ring.obj Q.ring.obj] [IsLocalization.Away r Q.ring.obj]
    (e : algebraMap P.ring.obj Q.ring.obj = f.base.hom.hom) :
    Effective m.map := by
  obtain ⟨he,hc⟩ := (openNerve P r Q.ring).compare (baseNerve Q) (red m.alg 1) (m.reducedGood e)
  exact OpenNerve.effective m.map (fun n a => (steps P r n a).1) (fun n a => (steps P r n a).2)
    (diagonalTower_surj Q.ring Q.list) (diagonalTower_nil Q.ring Q.list)
    (lift_strat m.alg (regular P r) (DV_regular Q.ring Q.list) he hc)

end Passage
end Masullo.Complete.Crystals.EtaleDescent.OpenNerve

namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite Presented ListDescent OpenNerve

/-- Paper: Complete Theorem I.3.4.2.1 and Proposition I.3.4.3.1, pp. 97–98.
When the underlying map exhibits the receiving affine as the principal open,
extension from the localized two-order diagram to any receiving list
containing the generator images is an equivalence. -/
theorem throughOpen_effective {P Q : Presented} (f : P ⟶ Q) (r : P.ring.obj)
    (h : IsUnit (f.base.hom r))
    (hl : letI := f.base.hom.hom.toAlgebra
          IsLocalization.Away r Q.ring.obj) :
    Effective (throughOpen f r h) := by
  let := f.base.hom.hom.toAlgebra
  have : IsLocalization.Away r Q.ring.obj := hl
  refine reindexEffective (levelThickening P.ring P.list) r (listRings_eq P.ring P.list)
    (Functor.whiskerLeft (opOpEquivalence _).functor (substMod f)) (throughOpen f r h)
    (throughOpen_eq f r h) ?_
  exact fun z hz => Passage.effective (⟨z,hz⟩ : Passage f r) rfl

end Masullo.Complete.Crystals.EtaleDescent
