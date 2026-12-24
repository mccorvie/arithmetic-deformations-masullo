module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Assemble
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Recovery

/-! # Essential surjectivity of restriction to affine étale charts -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

namespace Rows
variable {Y : SmSch} {U V W : Test Y} {A B : Cart (levelsAt U)}

local notation "Labels" Y:arg => Label (etaleRings Y)
local notation "overLabels" Y:arg => Equivalence.functor (opOpEquivalence _) ⋙ labelLevels Y
local notation "objAt" M:arg L:arg => Functor.obj (atRow (labelLevels _) L) M
variable {M : Cart (overLabels Y)} {L N J' : Labels Y}

open scoped CategoryTheory.Prod
local notation "pt" k:arg => op (op k)

section
local notation:max "over" A:arg => Equivalence.functor (opOpEquivalence _) ⋙ A
variable {I K : Type} [SmallCategory I] [SmallCategory K] {F : I × K ⥤ CommRingCat.{0}}
variable {i j l : I}

private theorem map_pair (X : Cart (over F)) (f : i ⟶ j) (g : j ⟶ l)
    {k m n : K} (u : k ⟶ m) (v : m ⟶ n) (x : X.obj.obj (pt (i,k))) :
    X.obj.map ((f ≫ g) ×ₘ (u ≫ v)).op.op x =
      X.obj.map (g ×ₘ v).op.op (X.obj.map (f ×ₘ u).op.op x) :=
  PresheafOfModules.map_comp_apply X.obj (f ×ₘ u).op.op (g ×ₘ v).op.op x

private theorem pair_step (X : Cart (over F)) (f : i ⟶ j) {k m : K} (g : k ⟶ m)
    (x : X.obj.obj (pt (i,k))) :
    X.obj.map (f ×ₘ g).op.op x =
      ((atRow F j).obj X).obj.map g.op.op ((step X f).app (pt k) x) := by
  refine Eq.trans ?_ (map_pair X f (𝟙 j) (𝟙 k) g x)
  rw [Category.comp_id, Category.id_comp]

end

private theorem pair_nat (P : ∀ U : Test Y, Profile M U)
    (e : ∀ L : Labels Y, Move (leg (𝟙 (chartTest L))) (objAt M L) (P (chartTest L)).X)
    (a : L ⟶ N)
    (he : ∀ i x,
      ((P (chartTest L)).transport (P (chartTest N)) (asTest a)).app i ((e L).app i x) =
        (e N).app i ((step M a).app i x))
    {i j : Shape} (g : i ⟶ j) (x : M.obj.obj (pt (L,i))) :
    (e N).app (pt j) (M.obj.map (a ×ₘ g).op.op x) =
      (assemble P).obj.map (asTest a ×ₘ g).op.op ((e L).app (pt i) x) := by
  refine (congrArg ((e N).app (pt j)) (pair_step M a g x)).trans ?_
  refine ((e N).nat g.op.op _).symm.trans ?_
  exact (congrArg (fun y => ((P (chartTest N)).X.obj.map g.op.op y :
    (P (chartTest N)).X.obj.obj (pt j))) (he (pt i) x).symm).trans
      (assemble_map P (asTest a) g _).symm

private theorem isomorphic {I : Type} [SmallCategory I] {R : Iᵒᵖ ⥤ CommRingCat.{0}}
    (A B : Cart R) (app : ∀ i, A.obj.obj i → B.obj.obj i)
    (e : ∀ i, HasIso (R := R.obj i) (A.obj.obj i) (B.obj.obj i) (app i))
    (nat : ∀ {i j} (g : i ⟶ j) x, app j (A.obj.map g x) = B.obj.map g (app i x)) :
    Nonempty (B ≅ A) := by
  choose t ht using e
  refine ⟨((finiteCartesian _).isoMk (PresheafOfModules.isoMk t ?_)).symm⟩
  intro i j g
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => (ht j _).trans ((nat g x).trans
    (congrArg (fun y => (B.obj.map g y : B.obj.obj j)) (ht i x).symm))

local notation "orig" Y:arg => Functor.op (charts Y) ⋙ rings Y

private theorem extend_obj (A : Cart (orig Y)) :
    ∃ X, Nonempty ((TestPull.restrict (charts Y) (rings Y)).obj X ≅ A) := by
  let M : Cart (overLabels Y) :=
    (TestPull.restrict (chartIndices (etaleRings Y)).leftOp (orig Y)).obj A
  let P := fun U => (profile_exists M U).some
  obtain ⟨e,he⟩ := chart_moves P
  refine ⟨assemble P,isomorphic A _ (fun i =>
    (e i.unop.1.chart.label).app (pt (i.unop.1.a,op i.unop.2,op i.unop.1.chart.r))) ?_ ?_⟩
  · exact fun i => chart_iso P (e i.unop.1.chart.label)
      (pt (i.unop.1.a,op i.unop.2,op i.unop.1.chart.r))
  · intro i j g x
    let a := g.unop.1.chart.arrow
    let v := g.unop.1.θ ×ₘ (g.unop.2.op ×ₘ (homOfLE g.unop.1.chart.precision).op)
    exact pair_nat P e a (he a) v x

private theorem essSurj_of_restrict {C I : Type*} [Category.{0} C] [Category.{0} I]
    (R : Cᵒᵖ ⥤ CommRingCat.{0}) (u : I ⥤ C) {A : Iᵒᵖ ⥤ CommRingCat.{0}}
    (ha : u.op ⋙ R = A) (h : (TestPull.restrict u R).EssSurj) :
    (along R u ha).EssSurj := by
  subst A
  exact h

theorem essential (Y : SmSch) : (onCharts Y).EssSurj :=
  essSurj_of_restrict (rings Y) (charts Y) (charts_rings Y) ⟨extend_obj⟩

end Rows
end Masullo.Complete.Crystals.EtaleDescent
