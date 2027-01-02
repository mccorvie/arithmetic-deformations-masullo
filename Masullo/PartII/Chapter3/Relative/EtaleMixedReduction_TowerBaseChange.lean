module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_TowerComposition
public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_TowerLevels
public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_BaseChange

/-!
# The reduction of towers and the change of the base chart

Complete, Part II, Definition II.3.5.2.1, p. 187, and the proof of Theorem II.3.5.2.2, p. 189. The
map from the tower of the mixed diagonals to the tower of the special diagonals commutes with the maps
for `c → c'`. Together with `towerReduction` this is the natural map of towers in the derived category
of diagrams over the orders.

* `LevelSystem.Hom.towerMap_baseChange`: a map of systems of levels commutes with the base change maps
  of the towers.
* `towerReduction_baseChange`: the case of the reduction modulo `I`.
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

section Project

variable {R : Type u} [CommRing R] {K : Type v} [Category.{u} K]
variable (D : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} R)

/-- The normalized cochains at the order `r` as elements of the algebra at the order `r`. -/
@[expose] def projectLevel (i : K × ℕ+ᵒᵈ) (b : ℕ) :
    ((levelDiagram D).obj.X (b : ℤ)).obj i ⟶ (levelModules D).obj ((i.1, .mk b), i.2) :=
  ((normalizedCochains (orderCosimplicial D)).extendXIso
    ComplexShape.embeddingUpNat (i := b) rfl).hom.app i ≫ ModuleCat.ofHom (Submodule.subtype _)

/-- The map `projectLevel` is injective. -/
theorem projectLevel_injective (i : K × ℕ+ᵒᵈ) (b : ℕ) :
    Function.Injective (projectLevel D i b).hom := by
  let e := ((normalizedCochains (orderCosimplicial D)).extendXIso
    ComplexShape.embeddingUpNat (i := b) (i' := (b : ℤ)) rfl).app i
  intro x y h
  have h' : e.hom.hom x = e.hom.hom y := Subtype.ext h
  exact (ConcreteCategory.congr_hom e.hom_inv_id x).symm.trans
    ((congrArg e.inv.hom h').trans (ConcreteCategory.congr_hom e.hom_inv_id y))

/-- The normalized cochains vanish in negative degrees. -/
theorem levelDiagram_isZero (n : ℤ) (hn : n < 0) : IsZero ((levelDiagram D).obj.X n) :=
  (normalizedCochains (orderCosimplicial D)).isZero_extend_X ComplexShape.embeddingUpNat n
    fun a ha => by
      have : (a : ℤ) = n := ha
      omega

end Project

section Cochains

variable {A : Type u} [CommRing A]
variable {K K' : Type v} [Category.{u} K] [Category.{u} K']
variable {B B' D D' : CommAlgCat.{u} A}
variable {F : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {F' : (K' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {H : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {H' : (K' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {c : BaseCone B F} {c' : BaseCone B' F'} {d : BaseCone D H} {d' : BaseCone D' H'}

private theorem extend_f {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C]
    [Abelian D] [Abelian E] (L : C ⥤ E) (M : D ⥤ E) [L.Additive] [M.Additive]
    (P : CochainComplex C ℕ) (Q : CochainComplex D ℕ)
    (t : (L.mapHomologicalComplex (.up ℕ)).obj P ⟶ (M.mapHomologicalComplex (.up ℕ)).obj Q) (b : ℕ) :
    ((HomologicalComplex.mapHomologicalComplexExtendIso L P ComplexShape.embeddingUpNat).inv ≫
      HomologicalComplex.extendMap t ComplexShape.embeddingUpNat ≫
        (HomologicalComplex.mapHomologicalComplexExtendIso M Q ComplexShape.embeddingUpNat).hom).f
          (b : ℤ) =
      L.map (P.extendXIso ComplexShape.embeddingUpNat (i := b) rfl).hom ≫ t.f b ≫
        M.map (Q.extendXIso ComplexShape.embeddingUpNat (i := b) rfl).inv := by
  have h : ((HomologicalComplex.mapHomologicalComplexExtendIso L P
      ComplexShape.embeddingUpNat).inv).f (b : ℤ) =
        L.map (P.extendXIso ComplexShape.embeddingUpNat (i := b) rfl).hom ≫
          (((L.mapHomologicalComplex (.up ℕ)).obj P).extendXIso ComplexShape.embeddingUpNat
            (i := b) rfl).inv := by
    rw [← cancel_epi ((HomologicalComplex.mapHomologicalComplexExtendIso L P
      ComplexShape.embeddingUpNat).hom.f (b : ℤ)), ← HomologicalComplex.comp_f, Iso.hom_inv_id,
      HomologicalComplex.mapHomologicalComplexExtendIso_hom_f _ _ _ (i := b) (i' := (b : ℤ)) rfl, Category.assoc,
      ← Category.assoc (L.map _), ← L.map_comp, Iso.inv_hom_id, L.map_id, Category.id_comp,
      Iso.hom_inv_id, HomologicalComplex.id_f]
  rw [HomologicalComplex.comp_f, h,
    HomologicalComplex.extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ (i := b)
      (i' := (b : ℤ)) rfl,
    Category.assoc, Iso.inv_hom_id_assoc]

private theorem project_paste {E : Type*} [Category* E] {a b x y m z : E} (e : a ⟶ b)
    (d : b ⟶ x) (i : x ⟶ y) (j : y ⟶ x) (q : x ⟶ z) (p : b ⟶ m) (t : m ⟶ z)
    (h₁ : i ≫ j = 𝟙 x) (h₂ : d ≫ q = p ≫ t) : (e ≫ d ≫ i) ≫ j ≫ q = (e ≫ p) ≫ t := by
  rw [Category.assoc, Category.assoc, ← Category.assoc i, h₁, Category.id_comp, h₂, Category.assoc]

/-- In the simplicial degree `b` and at every order the map of normalized cochains is the given map of
algebras. -/
theorem CechChange.levelCochains_project (s : CechChange c c') (i : K' × ℕ+ᵒᵈ) (b : ℕ) :
    (s.levelCochains.hom.f (b : ℤ)).app i ≫ (ModuleCat.restrictScalars.{u} s.ringHom).map
        (projectLevel (algebraOver c') i b) =
      projectLevel (algebraOver c) (s.index.obj i.1, i.2) b ≫ s.levels.app ((i.1, .mk b), i.2) := by
  let U := ModuleCat.restrictScalars.{u} s.ringHom
  let X := (normalizedCochains (orderCosimplicial (algebraOver c'))).extendXIso
    ComplexShape.embeddingUpNat (i := b) (i' := (b : ℤ)) rfl
  have h := NatTrans.congr_app (extend_f (pullDiagram (Functor.prod s.index (𝟭 ℕ+ᵒᵈ)) B)
    (restrictDiagram s.ringHom (K' × ℕ+ᵒᵈ)) _ _ (semilinearCochains s.levelMap) b) i
  refine (congrArg (· ≫ _) h).trans ((congrArg (_ ≫ ·) (U.map_comp _ _)).trans ?_)
  refine project_paste _ _ _ _ _ _ _ ?_ ?_
  · exact (U.map_comp _ _).symm.trans ((congrArg U.map
      (NatTrans.congr_app X.inv_hom_id i)).trans (U.map_id _))
  · exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

/-- A commutative square of changes of Čech data gives a commutative square of normalized
cochains at all orders. The index category changes in one direction. -/
theorem levelCochains_exchange (w : K' ⥤ K) (σ : B ⟶ B') (φ : B ⟶ D) (ψ : B' ⟶ D') (τ : D ⟶ D')
    (e : ψ.hom.toRingHom.comp σ.hom.toRingHom = τ.hom.toRingHom.comp φ.hom.toRingHom)
    (m : Functor.prod (Functor.prod w (𝟭 _)) (𝟭 _) ⋙ F ⟶ F') (n : F' ⟶ H') (n₀ : F ⟶ H)
    (m₀ : Functor.prod (Functor.prod w (𝟭 _)) (𝟭 _) ⋙ H ⟶ H')
    (hm : ∀ i : (K' × SimplexCategory) × ℕ+ᵒᵈ,
      c.app ((w.obj i.1.1, i.1.2), i.2) ≫ m.app i = σ ≫ c'.app i)
    (hn : ∀ i, c'.app i ≫ n.app i = ψ ≫ d'.app i) (hn₀ : ∀ i, c.app i ≫ n₀.app i = φ ≫ d.app i)
    (hm₀ : ∀ i : (K' × SimplexCategory) × ℕ+ᵒᵈ,
      d.app ((w.obj i.1.1, i.1.2), i.2) ≫ m₀.app i = τ ≫ d'.app i)
    (h : ∀ i : (K' × SimplexCategory) × ℕ+ᵒᵈ,
      m.app i ≫ n.app i = n₀.app ((w.obj i.1.1, i.1.2), i.2) ≫ m₀.app i) :
    ((pullDiagram (Functor.prod (𝟭 K') (𝟭 ℕ+ᵒᵈ)) B).mapCochainComplexPlus.map
          (CechChange.mk (c := c) (c' := c') σ w m hm).levelCochains ≫
        (restrictDiagram σ.hom.toRingHom (K' × ℕ+ᵒᵈ)).mapCochainComplexPlus.map
          (CechChange.mk (c := c') (c' := d') ψ (𝟭 K') n hn).levelCochains) ≫
        diagramSquare _ _ _ _ e (levelDiagram (algebraOver d')) =
      (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) B).mapCochainComplexPlus.map
          (CechChange.mk (c := c) (c' := d) φ (𝟭 K) n₀ hn₀).levelCochains ≫
        (restrictDiagram φ.hom.toRingHom (K' × ℕ+ᵒᵈ)).mapCochainComplexPlus.map
          (CechChange.mk (c := d) (c' := d') τ w m₀ hm₀).levelCochains := by
  let s := CechChange.mk (c := c) (c' := c') σ w m hm
  let p := CechChange.mk (c := c') (c' := d') ψ (𝟭 K') n hn
  let q := CechChange.mk (c := c) (c' := d) φ (𝟭 K) n₀ hn₀
  let s' := CechChange.mk (c := d) (c' := d') τ w m₀ hm₀
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
  rcases lt_or_ge n 0 with hn' | hn'
  · exact ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) B).map_isZero
      (levelDiagram_isZero (algebraOver c) n hn')).eq_of_src _ _
  · obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hn'
    refine NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    refine projectLevel_injective (algebraOver d') i b ?_
    have h₁ := ConcreteCategory.congr_hom (p.levelCochains_project i b)
      ((s.levelCochains.hom.f (b : ℤ)).app i x)
    have h₂ := ConcreteCategory.congr_hom (s.levelCochains_project i b) x
    have h₃ := ConcreteCategory.congr_hom (s'.levelCochains_project i b)
      ((q.levelCochains.hom.f (b : ℤ)).app (w.obj i.1, i.2) x)
    have h₄ := ConcreteCategory.congr_hom (q.levelCochains_project (w.obj i.1, i.2) b) x
    have h₅ := ConcreteCategory.congr_hom (h ((i.1, .mk b), i.2))
      (projectLevel (algebraOver c) (w.obj i.1, i.2) b x)
    exact (h₁.trans (congrArg (p.map.app ((i.1, .mk b), i.2)).hom h₂)).trans
      (h₅.trans (h₃.trans (congrArg (s'.map.app ((i.1, .mk b), i.2)).hom h₄)).symm)

end Cochains

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}
variable {C D : Chart g} {a a' : SimplexCategory}

/-- The map of towers of a map of systems commutes with the change of the base chart, for all arrows
`t : (U, V) → (U', V')` and all maps `θ` of the simplicial degrees. -/
theorem LevelSystem.Hom.towerMap_baseChange {S S' : LevelSystem g f} (φ : Hom S S') (t : C ⟶ D)
    (θ : a ⟶ a') :
    S.towerBaseChange t θ ≫
        (restrictTower (S.ringMap t θ).hom.toRingHom).mapDerivedCategoryPlus.map
          (φ.towerMap D a') ≫
        squareTower _ _ _ _ (φ.ring_square t θ) (S'.tower D a') =
      φ.towerMap C a ≫
        (restrictTower (φ.ring C a).hom.toRingHom).mapDerivedCategoryPlus.map
          (S'.towerBaseChange t θ) :=
  derivedTowerChange_exchange _ _ _ _ (φ.ring_square t θ) (transport f t)
    (S.baseChangeData t θ).levelCochains (φ.change D a').levelCochains
    (φ.change C a).levelCochains (S'.baseChangeData t θ).levelCochains
    (levelCochains_exchange (transport f t) _ _ _ _ (φ.ring_square t θ) _ _ _ _
      (S.baseChangeData t θ).structure_map (φ.change D a').structure_map
      (φ.change C a).structure_map (S'.baseChangeData t θ).structure_map
      fun i => φ.total.naturality ((((transportLift f t).app i.1.1 ×ₘ θ) ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2))

/-- Paper: Complete Theorem II.3.5.2.2, p. 188, and Definition II.3.5.2.1, p. 187. The reduction from the
tower of the mixed diagonals to the tower of the special diagonals commutes with the maps for
`c → c'`. -/
theorem towerReduction_baseChange (f : X ⟶ Y) [Smooth g] [Smooth f]
    (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice) (t : C ⟶ D) (θ : a ⟶ a') :
    (mixedSystem g f N k).towerBaseChange t θ ≫
        (restrictTower ((mixedSystem g f N k).ringMap t θ).hom.toRingHom).mapDerivedCategoryPlus.map
          (towerReduction f N k D a') ≫
        squareTower _ _ _ _ ((specialReduction g f N k).ring_square t θ) (specialTower f D a') =
      towerReduction f N k C a ≫
        (restrictTower ((specialReduction g f N k).ring C a).hom.toRingHom).mapDerivedCategoryPlus.map
          ((specialSystem g f).towerBaseChange t θ) :=
  (specialReduction g f N k).towerMap_baseChange t θ

end Masullo.PartII.Chapter3.EtaleMixed
