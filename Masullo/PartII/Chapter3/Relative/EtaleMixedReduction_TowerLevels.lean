module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Tower
public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Comparison

/-!
# The towers of the mixed diagonals and of the special diagonals

Complete, proof of Theorem II.3.5.2.2, p. 189. For a system of levels and a base chart `c` the
normalized cochains of the rings at the order `r` form a complex of diagrams over the fibre charts and
the orders. Its derived limit over the fibre charts is the tower of the system.

* `levelDiagram`: the complex of normalized cochains at all orders.
* `CechChange.levelCochains`, `CechChange.tower`: the maps for a change of Čech data.
* `LevelSystem.tower`, `LevelSystem.towerBaseChange`, `LevelSystem.Hom.towerMap`: the tower of a
  system, its maps for `c → c'`, and the map of towers of a map of systems.
* `relativeTower`, `specialTower`, `towerReduction`: the tower of the rings `F^{a,b}/G_r`, the tower of
  the divided power quotients of the special diagonal, and the map between them.

The tower of the rings `F^{a,b}/G_r` is not completed at `I`. At a fixed order `r` the map
`towerReduction` is not claimed to be a derived reduction modulo `I`: the theorem
`reductionComparison_isIso` concerns the limit over `r`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2 (Chart)
open Masullo.Foundations.ChartSite
open scoped CategoryTheory.Prod

universe u v

attribute [local instance] HasDerivedCategory.standard

section Levels

variable {R : Type u} [CommRing R] {K : Type v} [Category.{u} K]

variable (K) in
/-- The exchange of the simplicial degree and the order. -/
@[expose] def exchangeOrder : (K × ℕ+ᵒᵈ) × SimplexCategory ⥤ (K × SimplexCategory) × ℕ+ᵒᵈ where
  obj x := ((x.1.1, x.2), x.1.2)
  map s := (s.1.1 ×ₘ s.2) ×ₘ s.1.2

/-- The cosimplicial modules of a diagram of algebras, for every index and every order. -/
@[expose] def orderCosimplicial (D : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} R) :
    K × ℕ+ᵒᵈ ⥤ CosimplicialObject (ModuleCat.{u} R) :=
  Functor.curry.obj (exchangeOrder K ⋙ levelModules D)

/-- The normalized cochains of a diagram of algebras, for every index and every order, in
nonnegative degrees. -/
@[expose] def levelDiagram (D : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} R) :
    CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) :=
  ⟨(normalizedCochains (orderCosimplicial D)).extend ComplexShape.embeddingUpNat,
    0, inferInstance⟩

end Levels

section Change

variable {A : Type u} [CommRing A]
variable {K K' : Type v} [Category.{u} K] [Category.{u} K']
variable {B B' : CommAlgCat.{u} A}
variable {F : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {F' : (K' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {c : BaseCone B F} {c' : BaseCone B' F'} (s : CechChange c c')

namespace CechChange

/-- The maps of cosimplicial modules at all orders for a change of Čech data. -/
@[expose] def levelMap : Functor.prod s.index (𝟭 ℕ+ᵒᵈ) ⋙ orderCosimplicial (algebraOver c) ⟶
    orderCosimplicial (algebraOver c') ⋙ restrictCosimplicial s.ringHom where
  app i :=
    { app := fun a => s.levels.app ((i.1, a), i.2)
      naturality := fun a b t =>
        (congrArg (fun z => (levelModules (algebraOver c)).map z ≫ s.levels.app ((i.1, b), i.2))
          (Prod.ext (Prod.ext (s.index.map_id i.1) rfl) rfl :
            (Functor.prod (Functor.prod s.index (𝟭 _)) (𝟭 _)).map
              (((𝟙 i.1, t), 𝟙 i.2) : ((i.1, a), i.2) ⟶ ((i.1, b), i.2)) =
                ((𝟙 _, t), 𝟙 _))).symm.trans
            (s.levels.naturality (((𝟙 i.1 ×ₘ t) ×ₘ 𝟙 i.2) : ((i.1, a), i.2) ⟶ ((i.1, b), i.2))) }
  naturality _ _ t := NatTrans.ext (funext fun a => s.levels.naturality ((t.1 ×ₘ 𝟙 a) ×ₘ t.2))

/-- The maps of normalized cochains at all orders for a change of Čech data. -/
@[expose] def levelCochains :
    (pullDiagram (Functor.prod s.index (𝟭 ℕ+ᵒᵈ)) B).mapCochainComplexPlus.obj
        (levelDiagram (algebraOver c)) ⟶
      (restrictDiagram s.ringHom (K' × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj
        (levelDiagram (algebraOver c')) :=
  ObjectProperty.homMk
    ((HomologicalComplex.mapHomologicalComplexExtendIso
        (pullDiagram (Functor.prod s.index (𝟭 ℕ+ᵒᵈ)) B)
        (normalizedCochains (orderCosimplicial (algebraOver c))) ComplexShape.embeddingUpNat).inv ≫
      HomologicalComplex.extendMap (semilinearCochains s.levelMap) ComplexShape.embeddingUpNat ≫
      (HomologicalComplex.mapHomologicalComplexExtendIso
        (restrictDiagram s.ringHom (K' × ℕ+ᵒᵈ))
        (normalizedCochains (orderCosimplicial (algebraOver c')))
          ComplexShape.embeddingUpNat).hom)

variable [EssentiallySmall.{u} K] [EssentiallySmall.{u} K']

/-- The map of derived towers for a change of Čech data. -/
@[expose] def towerChange :
    (derivedTower K B).obj (DerivedCategory.Plus.Q.obj (levelDiagram (algebraOver c))) ⟶
      (restrictTower s.ringHom).mapDerivedCategoryPlus.obj
        ((derivedTower K' B').obj (DerivedCategory.Plus.Q.obj (levelDiagram (algebraOver c')))) :=
  derivedTowerChange s.levelCochains

end CechChange

end Change

section Systems

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}

namespace LevelSystem

variable (S : LevelSystem g f) (C : Chart g) (a : SimplexCategory)

/-- The tower `r ↦ Rlim_{(W,Q)} Tot_b` of the rings of a system at the order `r`, for the base chart
`c = (U, V, a)`, in the derived category of towers of modules over the ring of `c`. -/
@[expose] def tower : DerivedCategory.Plus (ℕ+ᵒᵈ ⥤ ModuleCat.{u} (S.ring C a)) :=
  (derivedTower (Chart (fibreStructure f C)) (S.ring C a)).obj
    (DerivedCategory.Plus.Q.obj (levelDiagram (algebraOver (S.cone C a))))

variable {C a} {D : Chart g} {a' : SimplexCategory}

/-- The map of the towers of a system for `c → c'`. -/
@[expose] def towerBaseChange (t : C ⟶ D) (θ : a ⟶ a') : S.tower C a ⟶
    (restrictTower (S.ringMap t θ).hom.toRingHom).mapDerivedCategoryPlus.obj (S.tower D a') :=
  (S.baseChangeData t θ).towerChange

variable {S} {S' : LevelSystem g f} (φ : Hom S S') (C a)

/-- The map of the towers of two systems. -/
@[expose] def Hom.towerMap : S.tower C a ⟶
    (restrictTower (φ.ring C a).hom.toRingHom).mapDerivedCategoryPlus.obj (S'.tower C a) :=
  (φ.change C a).towerChange

end LevelSystem

variable [Smooth g] (f) [Smooth f] (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
variable (C : Chart g) (a : SimplexCategory)

/-- The tower of the rings `F^{a,b}/G_r` of the mixed diagonals, over the ring `D_c`. It is not
completed at `I`. -/
@[expose] def relativeTower :
    DerivedCategory.Plus (ℕ+ᵒᵈ ⥤ ModuleCat.{u} ((mixedSystem g f N k).ring C a)) :=
  (mixedSystem g f N k).tower C a

/-- The tower of the divided power quotients of the special diagonals. -/
@[expose] def specialTower :
    DerivedCategory.Plus (ℕ+ᵒᵈ ⥤ ModuleCat.{u} ((specialSystem g f).ring C a)) :=
  (specialSystem g f).tower C a

/-- The reduction from the tower of the mixed diagonals to the tower of the special diagonals. -/
@[expose] def towerReduction : relativeTower f N k C a ⟶
    (restrictTower ((specialReduction g f N k).ring C a).hom.toRingHom).mapDerivedCategoryPlus.obj
      (specialTower f C a) :=
  (specialReduction g f N k).towerMap C a

end Systems

end Masullo.PartII.Chapter3.EtaleMixed
