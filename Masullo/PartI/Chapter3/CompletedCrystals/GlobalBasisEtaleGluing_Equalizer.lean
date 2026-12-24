module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Frames

/-! # Descent of maps and objects with specified generators -/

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

open FramedEtale FramedEtale.Products
namespace Affine
section
variable {S : Type} [SmallCategory S] {R T H : Sᵒᵖ ⥤ CommRingCat.{0}}
  {p : R ⟶ T} {a b : T ⟶ H} {X Y : Cart R} {M N : Cart T} {Z : Cart H}

private theorem realization (u : Move p X M) (hp : ∀ s, (p.app s).hom.FaithfullyFlat) :
    ∃ d : EtaleDescent.Compatible p M, (∀ s, Function.Injective (u.app s)) ∧
      ∀ s x, (∃ y, u.app s y = x) ↔ (d.coact s).Fixed x := by
  choose c hi hr using fun s => canonical (hp s) (M.property.2 s) (u.base s)
  refine ⟨⟨c,?_⟩,hi,hr⟩
  intro s t g x hx
  obtain ⟨y,rfl⟩ := (hr s _).mpr hx
  exact (hr t _).mp ⟨_,(u.nat g y).symm⟩

private theorem descend (hp : ∀ s, (p.app s).hom.FaithfullyFlat)
    (hd : ∀ s, IsPushout (p.app s) (p.app s) (a.app s) (b.app s))
    (u : Move p X M) (v : Move p Y N) (i : Move a N Z) (j : Move b N Z)
    (e : ∀ s y, i.app s (v.app s y) = j.app s (v.app s y)) (m : M ⟶ N)
    (h : ∀ s x, i.app s (m.hom.app s (u.app s x)) = j.app s (m.hom.app s (u.app s x))) :
    ∃! l : X ⟶ Y, Move.Square u v l m := by
  obtain ⟨d,hi,hr⟩ := realization u hp
  obtain ⟨c,hj,hs⟩ := realization v hp
  refine Realizes.descendMap (⟨u,hi,hr⟩ : Realizes d X) (⟨v,hj,hs⟩ : Realizes c Y) m ?_
  intro s x hx
  obtain ⟨y,rfl⟩ := (hr s x).mpr hx
  exact (fixed_iff (hd s) (i.base s) (j.base s) (v.base s) (e s) (c.coact s)
    (fun z => (hs s _).mp ⟨z,rfl⟩) _).mpr (h s y)
end

section
variable {I S : Type} [SmallCategory S]
  {R : Sᵒᵖ ⥤ CommRingCat.{0}} {B : I → Sᵒᵖ ⥤ CommRingCat.{0}}
  {D : I → I → Sᵒᵖ ⥤ CommRingCat.{0}} {p : ∀ i, R ⟶ B i}
  {X Y : Cart R} {M N : ∀ i, Cart (B i)}

private def componentMap [Finite I] (m : ∀ i, M i ⟶ N i) : bundle M ⟶ bundle N :=
  ObjectProperty.homMk {
    app := fun s => ModuleCat.ofHom {
      toFun := fun x i => (m i).hom.app s (x i)
      map_add' := fun x y => funext fun i => ((m i).hom.app s).hom.map_add (x i) (y i)
      map_smul' := fun r x => funext fun i => ((m i).hom.app s).hom.map_smul (r i) (x i) }
    naturality := by
      intro s t g
      exact ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i =>
        PresheafOfModules.naturality_apply (m i).hom g (x i)) }

theorem descendMaps [Finite I] (hp : ∀ s, ((tuple p).app s).hom.FaithfullyFlat)
    {a : ∀ i j, B i ⟶ D i j} {b : ∀ i j, B j ⟶ D i j}
    (hd : ∀ i j s, IsPushout ((p i).app s) ((p j).app s) ((a i j).app s) ((b i j).app s))
    (u : ∀ i, Move (p i) X (M i)) (v : ∀ i, Move (p i) Y (N i))
    (m : ∀ i, M i ⟶ N i)
    (h : ∀ i j, ∃ (Z : Cart (D i j)) (r : Move (a i j) (N i) Z) (t : Move (b i j) (N j) Z),
      (∀ s y, r.app s ((v i).app s y) = t.app s ((v j).app s y)) ∧
      ∀ s x, r.app s ((m i).hom.app s ((u i).app s x)) =
        t.app s ((m j).hom.app s ((u j).app s x))) :
    ∃ l : X ⟶ Y, ∀ i, Move.Square (u i) (v i) l (m i) := by
  choose Z r t e he using h
  let l := Products.assemble (fun i => bundle (Z i)) fun i => Products.assemble (Z i)
    fun j => (projection N i).comp (r i j) rfl
  let k := Products.assemble (fun i => bundle (Z i)) fun i => Products.assemble (Z i)
    fun j => (projection N j).comp (t i j) rfl
  obtain ⟨f,hf,_⟩ := descend (a := tuple fun i => tuple fun j => project B i ≫ a i j)
    (b := tuple fun i => tuple fun j => project B j ≫ b i j) hp
    (fun s => (pushout_pi fun i => (pushout_pi fun j => hd i j s).flip).flip)
    (Products.assemble M u) (Products.assemble N v) l k
    (fun s x => funext fun i => funext fun j => e i j s x) (componentMap m)
    (fun s x => funext fun i => funext fun j => he i j s x)
  exact ⟨f,fun i s x => _root_.congrFun (hf s x) i⟩

theorem detectMaps [Finite I] (hp : ∀ s, ((tuple p).app s).hom.FaithfullyFlat)
    (v : ∀ i, Move (p i) Y (N i)) (l m : X ⟶ Y)
    (h : ∀ i s x, (v i).app s (l.hom.app s x) = (v i).app s (m.hom.app s x)) : l = m := by
  obtain ⟨_,hi,_⟩ := realization (Products.assemble N v) hp
  exact ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun s =>
    ModuleCat.hom_ext (LinearMap.ext fun x => hi s (funext fun i => h i s x)))

end
end Affine

end Masullo.Complete.Crystals.GlobalBasis
