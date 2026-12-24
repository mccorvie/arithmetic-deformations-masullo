module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Extension

/-! # Reading morphisms on affine tests -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.GlobalBasis
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open ListDescent TestPull Presented
open Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open EtaleDescent EtaleDescent.Rows
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "K" => (SimplexCategory × J)
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

variable {Y : SmSch} {U V W : Test Y} {A B : Cart (levelsAt U)}

open scoped CategoryTheory.Prod
section
variable {X Z : Cart (rings Y)}
local notation "HomAt" U:arg => (Functor.obj (row U) X ⟶ Functor.obj (row U) Z)

private theorem joint (X : Cart (rings Y)) (f : U ⟶ V) {i j : Shape} (g : i ⟶ j)
    (x : X.obj.obj (op (op (U,i)))) :
    X.obj.map (f ×ₘ g).op.op x =
      ((row V).obj X).obj.map g.op.op ((transition X f).app (op (op i)) x) := by
  have he : f ×ₘ g = (f ×ₘ 𝟙 i) ≫ (𝟙 V ×ₘ g) :=
    CategoryTheory.Prod.hom_ext (Category.comp_id _).symm (Category.id_comp _).symm
  refine Eq.trans ?_ (PresheafOfModules.map_comp_apply X.obj
    (f ×ₘ 𝟙 i).op.op (𝟙 V ×ₘ g).op.op x)
  exact congrArg (fun p : (U,i) ⟶ (V,j) => (X.obj.map p.op.op x :
    X.obj.obj (op (op (V,j))))) he

private theorem along_pair {i j : Shape} (f : U ⟶ V) (g : i ⟶ j) (l : HomAt U) (m : HomAt V)
    (he : Move.Square (transition X f) (transition Z f) l m)
    (x : X.obj.obj (op (op (U,i)))) :
    m.hom.app (op (op j)) (X.obj.map (f ×ₘ g).op.op x) =
      Z.obj.map (f ×ₘ g).op.op (l.hom.app (op (op i)) x) := by
  refine (congrArg (m.hom.app (op (op j))) (joint X f g x)).trans ?_
  exact (PresheafOfModules.naturality_apply m.hom g.op.op _).trans
    ((congrArg (fun y => (Z.obj.map (𝟙 V ×ₘ g).op.op y : Z.obj.obj (op (op (V,j)))))
      (he (op (op i)) x)).trans (joint Z f g _).symm)

private def join (l : ∀ U : Test Y, HomAt U)
    (hl : ∀ {U V : Test Y} (f : U ⟶ V),
      Move.Square (transition X f) (transition Z f) (l U) (l V)) : X ⟶ Z :=
  ObjectProperty.homMk {
    app t := (l t.unop.unop.1).hom.app (op (op t.unop.unop.2))
    naturality := fun v => ModuleCat.hom_ext (LinearMap.ext
      (along_pair v.unop.unop.1 v.unop.unop.2 _ _ (hl _))) }

theorem rows_ext (l m : X ⟶ Z) (h : ∀ U, (row U).map l = (row U).map m) : l = m :=
  ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i =>
    congrArg (fun t => t.hom.app (op (op i.unop.unop.2))) (h i.unop.unop.1))

theorem joinRows (l : ∀ U : Test Y, HomAt U)
    (hl : ∀ {U V : Test Y} (f : U ⟶ V),
      Move.Square (transition X f) (transition Z f) (l U) (l V)) :
    ∃ m : X ⟶ Z, ∀ U, (row U).map m = l U :=
  ⟨join l hl,fun _ => ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext (fun _ => rfl))⟩

theorem joinIso (l : ∀ U : Test Y, (row U).obj X ≅ (row U).obj Z)
    (hl : ∀ {U V : Test Y} (f : U ⟶ V),
      Move.Square (transition X f) (transition Z f) (l U).hom (l V).hom) :
    ∃ m : X ≅ Z, ∀ U, (row U).mapIso m = l U := by
  obtain ⟨m,hm⟩ := joinRows (fun U => (l U).hom) hl
  have e {T : Test Y} (s x) : (l T).hom.hom.app s ((l T).inv.hom.app s x) = x :=
    CategoryTheory.congr_fun ((ev (levelsAt T) s).mapIso (l T)).inv_hom_id x
  have he {U V : Test Y} (f : U ⟶ V) :
      Move.Square (transition Z f) (transition X f) (l U).inv (l V).inv := by
    intro i x
    apply ((ev (levelsAt V) i).mapIso (l V)).toLinearEquiv.injective
    exact (e (T := V) i _).trans ((hl f i _).trans
      (congrArg ((transition Z f).app i) (e (T := U) i x))).symm
  obtain ⟨n,hn⟩ := joinRows (fun U => (l U).inv) he
  refine ⟨⟨m,n,rows_ext _ _ fun U => ?_,rows_ext _ _ fun U => ?_⟩,fun U => Iso.ext (hm U)⟩
  · rw [Functor.map_comp,hm,hn,Iso.hom_inv_id,CategoryTheory.Functor.map_id]
  · rw [Functor.map_comp,hm,hn,Iso.inv_hom_id,CategoryTheory.Functor.map_id]
end

/-- The canonical extension of an étale crystal to all tests. -/
@[expose] def allTests (Y : SmSch) : HatCrys Y ⥤ Cart (rings Y) :=
  back (onCharts Y) (descentAt Y)

def unit (Y : SmSch) : onCharts Y ⋙ allTests Y ≅ 𝟭 _ :=
  backUnit (onCharts Y) (descentAt Y)

theorem chartsEquiv (Y : SmSch) : (onCharts Y).IsEquivalence := descentAt Y

theorem testsEquiv (Y : SmSch) : (allTests Y).IsEquivalence := by
  have := chartsEquiv Y
  have := Functor.isEquivalence_of_iso (unit Y).symm
  exact Functor.isEquivalence_of_comp_left (onCharts Y) (allTests Y)

attribute [local instance] chartsEquiv testsEquiv

section
variable {Z : SmSch} (u : Z ⟶ Y) (M : HatCrys Y)

theorem pull_eq : GlobalPull.pullHat u = allTests Y ⋙ TestPull.pull u ⋙ onCharts Z := rfl

private def cancelUnit {C H G : Type*} [Category* C] [Category* H] [Category* G] (r : C ⥤ G) (p : G ⥤ H)
    {K' : Type*} [Category* K'] (a : H ⥤ K') (b : K' ⥤ H) (e : a ⋙ b ≅ 𝟭 H)
    (q : C ⥤ K') (w : q = r ⋙ p ⋙ a) : q ⋙ b ≅ r ⋙ p := by
  subst q
  exact Functor.isoWhiskerLeft r (Functor.isoWhiskerLeft p e)

def memberIso : GlobalPull.pullHat u ⋙ allTests Z ≅ allTests Y ⋙ TestPull.pull u :=
  cancelUnit (allTests Y) (TestPull.pull u) (onCharts Z) (allTests Z) (unit Z)
    (GlobalPull.pullHat u) (pull_eq u)

/-- Restricting the system on all tests computes geometric pullback. -/
@[expose] def onMember :
    (allTests Z).obj ((GlobalPull.pullHat u).obj M) ≅
      (TestPull.pull u).obj ((allTests Y).obj M) :=
  (memberIso u).app M

theorem member_natural {M N : HatCrys Y} (m : M ⟶ N) :
    (allTests Z).map ((GlobalPull.pullHat u).map m) ≫ (onMember u N).hom =
      (onMember u M).hom ≫ (TestPull.pull u).map ((allTests Y).map m) :=
  (memberIso u).hom.naturality m
end

/-- Equation of maps of systems can be checked on any affine étale
cover of each test. -/
theorem locally_ext {X Z : Cart (rings Y)} {U : Test Y}
    {I : Type*} {T : I → Test Y} {f : ∀ i, U ⟶ T i} (hc : Covers f)
    (l m : (row U).obj X ⟶ (row U).obj Z)
    (h : ∀ i, send (f i) l = send (f i) m) : l = m :=
  separated hc (fun i => transition Z (f i)) l m fun i s x =>
    (sends (f i) l s x).symm.trans ((congrArg
      (fun t => t.hom.app s ((transition X (f i)).app s x)) (h i)).trans (sends (f i) m s x))

end Masullo.Complete.Crystals.GlobalBasis
