module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialTower_Compare
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialTower_Laws

/-!
# Identity and composition for systems of levels

Complete, Part II, Definition II.3.5.2.1, p. 187, and Theorem II.3.5.2.2, p. 188. The complexes and the
towers of a system of levels are functorial in `c = (U, V, a)`, and in the system.

* `CechChange.derived_comp`, `CechChange.derived_id` and the same for towers: the laws for changes of
  Čech data. The index functors need only be compared by a natural transformation.
* `transportComp`, `transportId`: the transport of fibre charts for a composite and for the identity.
* `LevelSystem.baseChange_comp`, `LevelSystem.baseChange_id`, `LevelSystem.towerBaseChange_comp`,
  `LevelSystem.towerBaseChange_id`: the laws for the maps for `c → c'`.
* `LevelSystem.Hom.refl`, `LevelSystem.Hom.trans` and the laws for maps of systems.
* `LevelSystem.complexCompare`: the map from the complex of a system to the derived limit of its tower.
  It commutes with the maps for `c → c'` (`LevelSystem.baseChange_complexCompare`) and with the maps of
  systems (`LevelSystem.Hom.derived_complexCompare`).
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2 (Chart)
open Masullo.Foundations.ChartSite
open SpecialTower
open scoped CategoryTheory.Prod

universe u v

attribute [local instance] HasDerivedCategory.standard

section Project

variable {R : Type u} [CommRing R] {K : Type v} [Category.{u} K]
variable (D : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} R)

private theorem natural_paste {E : Type*} [Category* E] {a b c x y z p q : E} {m : a ⟶ x}
    {e : a ⟶ b} {e' : x ⟶ y} {n : b ⟶ y} {s : b ⟶ p} {s' : y ⟶ q} {l : p ⟶ q} {π : p ⟶ c}
    {π' : q ⟶ z} {k : c ⟶ z} (h₁ : m ≫ e' = e ≫ n) (h₂ : n ≫ s' = s ≫ l) (h₃ : l ≫ π' = π ≫ k) :
    m ≫ e' ≫ s' ≫ π' = (e ≫ s ≫ π) ≫ k := by
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc n, h₂, Category.assoc, h₃]
  simp only [Category.assoc]

private theorem natural_paste_two {E : Type*} [Category* E] {a b x y p q : E} {m : a ⟶ x}
    {e : a ⟶ b} {e' : x ⟶ y} {n : b ⟶ y} {s : b ⟶ p} {s' : y ⟶ q} {l : p ⟶ q}
    (h₁ : m ≫ e' = e ≫ n) (h₂ : n ≫ s' = s ≫ l) : m ≫ e' ≫ s' = (e ≫ s) ≫ l := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- The coordinates of the Čech diagram are natural in the chart. -/
theorem projectDegree_naturality {k k' : K} (t : k ⟶ k') (b : ℕ) (r : ℕ+ᵒᵈ) :
    ((cechDiagram D).obj.X (b : ℤ)).map t ≫ projectDegree D k' b r =
      projectDegree D k b r ≫ (levelModules D).map
        (((t ×ₘ 𝟙 (SimplexCategory.mk b)) ×ₘ 𝟙 r) :
          ((k, SimplexCategory.mk b), r) ⟶ ((k', SimplexCategory.mk b), r)) := by
  refine natural_paste (((normalizedCochains (completedLevels D)).extendXIso
    ComplexShape.embeddingUpNat (i := b) (i' := (b : ℤ)) rfl).hom.naturality t)
    (l := ((completedLevels D).map t).app (.mk b)) (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)) ?_
  exact (curry_projection (levelModules D)
    ((t, 𝟙 _) : (k, SimplexCategory.mk b) ⟶ (k', SimplexCategory.mk b)) (𝟙 r)).symm

/-- The coordinates of the normalized cochains at all orders are natural in the chart. -/
theorem projectLevel_naturality {i i' : K × ℕ+ᵒᵈ} (t : i ⟶ i') (b : ℕ) :
    ((levelDiagram D).obj.X (b : ℤ)).map t ≫ projectLevel D i' b =
      projectLevel D i b ≫ (levelModules D).map
        (((t.1 ×ₘ 𝟙 (SimplexCategory.mk b)) ×ₘ t.2) :
          ((i.1, SimplexCategory.mk b), i.2) ⟶ ((i'.1, SimplexCategory.mk b), i'.2)) :=
  natural_paste_two (((normalizedCochains (orderCosimplicial D)).extendXIso
    ComplexShape.embeddingUpNat (i := b) (i' := (b : ℤ)) rfl).hom.naturality t)
      (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

end Project

section Change

variable {A : Type u} [CommRing A]
variable {K K' K'' : Type v} [Category.{u} K] [Category.{u} K'] [Category.{u} K'']
variable {B B' B'' : CommAlgCat.{u} A}
variable {F : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {F' : (K' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {F'' : (K'' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {c : BaseCone B F} {c' : BaseCone B' F'} {c'' : BaseCone B'' F''}

namespace CechChange

section Comp

variable (s : CechChange c c') (s' : CechChange c' c'') (s'' : CechChange c c'')
variable (α : s'.index ⋙ s.index ⟶ s''.index)

/-- The ring homomorphisms of two changes compose. -/
theorem ringHom_comp (hσ : s.scalars ≫ s'.scalars = s''.scalars) :
    s'.ringHom.comp s.ringHom = s''.ringHom :=
  congrArg (fun t : B ⟶ B'' => t.hom.toRingHom) hσ

private theorem cochains_comp (hσ : s.scalars ≫ s'.scalars = s''.scalars)
    (hm : ∀ i : (K'' × SimplexCategory) × ℕ+ᵒᵈ,
      s.map.app ((s'.index.obj i.1.1, i.1.2), i.2) ≫ s'.map.app i =
        F.map ((α.app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2) ≫ s''.map.app i) :
    (pullDiagram s'.index B).mapCochainComplexPlus.map s.cochains ≫
        (restrictDiagram s.ringHom K'').mapCochainComplexPlus.map s'.cochains ≫
          (diagramTriangle s.ringHom s'.ringHom s''.ringHom K''
            (ringHom_comp s s' s'' hσ)).mapCochainComplexPlus.app (cechDiagram (algebraOver c'')) =
      (pullTriangle s.index s'.index s''.index B α).mapCochainComplexPlus.app
        (cechDiagram (algebraOver c)) ≫ s''.cochains := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
  rcases lt_or_ge n 0 with hn | hn
  · exact ((pullDiagram s'.index B).map_isZero ((pullDiagram s.index B).map_isZero
      (cechDiagram_isZero c n hn))).eq_of_src _ _
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  refine projectDegree_ext c'' k b fun r => ?_
  have h₁ := ConcreteCategory.congr_hom (s'.cochains_project k b r)
    ((s.cochains.hom.f (b : ℤ)).app (s'.index.obj k) x)
  have h₂ := ConcreteCategory.congr_hom (s.cochains_project (s'.index.obj k) b r) x
  have h₃ := ConcreteCategory.congr_hom (hm ((k, .mk b), r))
    (projectDegree (algebraOver c) (s.index.obj (s'.index.obj k)) b r x)
  have h₄ := ConcreteCategory.congr_hom (s''.cochains_project k b r)
    (((cechDiagram (algebraOver c)).obj.X (b : ℤ)).map (α.app k) x)
  have h₅ := ConcreteCategory.congr_hom (projectDegree_naturality (algebraOver c) (α.app k) b r) x
  exact (h₁.trans (congrArg (s'.map.app ((k, .mk b), r)).hom h₂)).trans
    (h₃.trans (h₄.trans (congrArg (s''.map.app ((k, .mk b), r)).hom h₅)).symm)

private theorem levelCochains_comp (hσ : s.scalars ≫ s'.scalars = s''.scalars)
    (hm : ∀ i : (K'' × SimplexCategory) × ℕ+ᵒᵈ,
      s.map.app ((s'.index.obj i.1.1, i.1.2), i.2) ≫ s'.map.app i =
        F.map ((α.app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2) ≫ s''.map.app i) :
    (pullDiagram (Functor.prod s'.index (𝟭 ℕ+ᵒᵈ)) B).mapCochainComplexPlus.map s.levelCochains ≫
        (restrictDiagram s.ringHom (K'' × ℕ+ᵒᵈ)).mapCochainComplexPlus.map s'.levelCochains ≫
          (diagramTriangle s.ringHom s'.ringHom s''.ringHom (K'' × ℕ+ᵒᵈ)
            (ringHom_comp s s' s'' hσ)).mapCochainComplexPlus.app (levelDiagram (algebraOver c'')) =
      (pullTriangle _ _ _ B (orderTriangle α)).mapCochainComplexPlus.app
        (levelDiagram (algebraOver c)) ≫ s''.levelCochains := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
  rcases lt_or_ge n 0 with hn | hn
  · exact ((pullDiagram (Functor.prod s'.index (𝟭 ℕ+ᵒᵈ)) B).map_isZero
      ((pullDiagram (Functor.prod s.index (𝟭 ℕ+ᵒᵈ)) B).map_isZero
        (levelDiagram_isZero (algebraOver c) n hn))).eq_of_src _ _
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  refine projectLevel_injective (algebraOver c'') k b ?_
  have h₁ := ConcreteCategory.congr_hom (s'.levelCochains_project k b)
    ((s.levelCochains.hom.f (b : ℤ)).app (s'.index.obj k.1, k.2) x)
  have h₂ := ConcreteCategory.congr_hom (s.levelCochains_project (s'.index.obj k.1, k.2) b) x
  have h₃ := ConcreteCategory.congr_hom (hm ((k.1, .mk b), k.2))
    (projectLevel (algebraOver c) (s.index.obj (s'.index.obj k.1), k.2) b x)
  have h₄ := ConcreteCategory.congr_hom (s''.levelCochains_project k b)
    (((levelDiagram (algebraOver c)).obj.X (b : ℤ)).map ((orderTriangle α).app k) x)
  have h₅ := ConcreteCategory.congr_hom
    (projectLevel_naturality (algebraOver c) ((orderTriangle α).app k) b) x
  exact (h₁.trans (congrArg (s'.map.app ((k.1, .mk b), k.2)).hom h₂)).trans
    (h₃.trans (h₄.trans (congrArg (s''.map.app ((k.1, .mk b), k.2)).hom h₅)).symm)

variable [EssentiallySmall.{u} K] [EssentiallySmall.{u} K'] [EssentiallySmall.{u} K'']

/-- Composition of changes of Čech data, on derived limits. The index functors are compared by the
natural transformation `α`. -/
theorem derived_comp (hσ : s.scalars ≫ s'.scalars = s''.scalars)
    (hm : ∀ i : (K'' × SimplexCategory) × ℕ+ᵒᵈ,
      s.map.app ((s'.index.obj i.1.1, i.1.2), i.2) ≫ s'.map.app i =
        F.map ((α.app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2) ≫ s''.map.app i) :
    s.derived ≫ (ModuleCat.restrictScalars.{u} s.ringHom).mapDerivedCategoryPlus.map s'.derived ≫
        (scalarTriangle s.ringHom s'.ringHom s''.ringHom (ringHom_comp s s' s'' hσ)).app
          ((Foundations.ChartSite.derivedLimit B'' K'').obj
            (DerivedCategory.Plus.Q.obj (cechDiagram (algebraOver c'')))) = s''.derived :=
  derivedChange_comp (ringHom_comp s s' s'' hσ) α s.cochains s'.cochains s''.cochains
    (cochains_comp s s' s'' α hσ hm)

/-- Composition of changes of Čech data, on derived towers. -/
theorem towerChange_comp (hσ : s.scalars ≫ s'.scalars = s''.scalars)
    (hm : ∀ i : (K'' × SimplexCategory) × ℕ+ᵒᵈ,
      s.map.app ((s'.index.obj i.1.1, i.1.2), i.2) ≫ s'.map.app i =
        F.map ((α.app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2) ≫ s''.map.app i) :
    s.towerChange ≫ (restrictTower s.ringHom).mapDerivedCategoryPlus.map s'.towerChange ≫
        (towerTriangle s.ringHom s'.ringHom s''.ringHom (ringHom_comp s s' s'' hσ)).app
          ((derivedTower K'' B'').obj
            (DerivedCategory.Plus.Q.obj (levelDiagram (algebraOver c'')))) = s''.towerChange :=
  derivedTowerChange_comp (ringHom_comp s s' s'' hσ) α s.levelCochains s'.levelCochains
    s''.levelCochains (levelCochains_comp s s' s'' α hσ hm)

end Comp

section Id

variable (s : CechChange c c) (ι : s.index ⟶ 𝟭 K)

/-- The ring homomorphism of a change with the identity on the base ring. -/
theorem ringHom_id (hσ : s.scalars = 𝟙 B) : s.ringHom = RingHom.id B :=
  congrArg (fun t : B ⟶ B => t.hom.toRingHom) hσ

private theorem cochains_id (hσ : s.scalars = 𝟙 B)
    (hm : ∀ i : (K × SimplexCategory) × ℕ+ᵒᵈ,
      s.map.app i = F.map ((ι.app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2)) :
    s.cochains ≫ (diagramCounit K s.ringHom (ringHom_id s hσ)).mapCochainComplexPlus.app
        (cechDiagram (algebraOver c)) =
      (pullCounit B ι).mapCochainComplexPlus.app (cechDiagram (algebraOver c)) := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
  rcases lt_or_ge n 0 with hn | hn
  · exact ((pullDiagram s.index B).map_isZero (cechDiagram_isZero c n hn)).eq_of_src _ _
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  refine projectDegree_ext c k b fun r => ?_
  have h₁ := ConcreteCategory.congr_hom (s.cochains_project k b r) x
  have h₂ := ConcreteCategory.congr_hom (hm ((k, .mk b), r))
    (projectDegree (algebraOver c) (s.index.obj k) b r x)
  have h₃ := ConcreteCategory.congr_hom (projectDegree_naturality (algebraOver c) (ι.app k) b r) x
  exact h₁.trans (h₂.trans h₃.symm)

private theorem levelCochains_id (hσ : s.scalars = 𝟙 B)
    (hm : ∀ i : (K × SimplexCategory) × ℕ+ᵒᵈ,
      s.map.app i = F.map ((ι.app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2)) :
    s.levelCochains ≫ (diagramCounit (K × ℕ+ᵒᵈ) s.ringHom
        (ringHom_id s hσ)).mapCochainComplexPlus.app (levelDiagram (algebraOver c)) =
      (pullCounit B (orderCounit ι)).mapCochainComplexPlus.app (levelDiagram (algebraOver c)) := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
  rcases lt_or_ge n 0 with hn | hn
  · exact ((pullDiagram (Functor.prod s.index (𝟭 ℕ+ᵒᵈ)) B).map_isZero
      (levelDiagram_isZero (algebraOver c) n hn)).eq_of_src _ _
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  refine projectLevel_injective (algebraOver c) k b ?_
  have h₁ := ConcreteCategory.congr_hom (s.levelCochains_project k b) x
  have h₂ := ConcreteCategory.congr_hom (hm ((k.1, .mk b), k.2))
    (projectLevel (algebraOver c) (s.index.obj k.1, k.2) b x)
  have h₃ := ConcreteCategory.congr_hom
    (projectLevel_naturality (algebraOver c) ((orderCounit ι).app k) b) x
  exact h₁.trans (h₂.trans h₃.symm)

variable [EssentiallySmall.{u} K]

/-- A change of Čech data which is the identity up to `ι` gives the identity of the derived limit. -/
theorem derived_id (hσ : s.scalars = 𝟙 B)
    (hm : ∀ i : (K × SimplexCategory) × ℕ+ᵒᵈ,
      s.map.app i = F.map ((ι.app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2)) :
    s.derived ≫ (scalarCounit s.ringHom (ringHom_id s hσ)).app
        ((Foundations.ChartSite.derivedLimit B K).obj
          (DerivedCategory.Plus.Q.obj (cechDiagram (algebraOver c)))) = 𝟙 _ :=
  derivedChange_id ι (ringHom_id s hσ) s.cochains (cochains_id s ι hσ hm)

/-- A change of Čech data which is the identity up to `ι` gives the identity of the derived tower. -/
theorem towerChange_id (hσ : s.scalars = 𝟙 B)
    (hm : ∀ i : (K × SimplexCategory) × ℕ+ᵒᵈ,
      s.map.app i = F.map ((ι.app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2)) :
    s.towerChange ≫ (towerCounit s.ringHom (ringHom_id s hσ)).app
        ((derivedTower K B).obj
          (DerivedCategory.Plus.Q.obj (levelDiagram (algebraOver c)))) = 𝟙 _ :=
  derivedTowerChange_id ι (ringHom_id s hσ) s.levelCochains (levelCochains_id s ι hσ hm)

end Id

end CechChange

end Change

section Transport

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) {C D E : Chart g}

/-- The maps of affine schemes in `transportComp` lie over `X_U`. -/
theorem transportComp_w (t : C ⟶ D) (t' : D ⟶ E) {R : CommRingCat.{u}}
    (w : Spec R ⟶ pullback f E.U.hom) :
    Spec.map (𝟙 R) ≫ (w ≫ fibreSourceMap f t') ≫ fibreSourceMap f t =
      w ≫ fibreSourceMap f (t ≫ t') := by
  rw [Spec.map_id, Category.id_comp, Category.assoc, fibreSourceMap_comp]

/-- The maps of affine schemes in `transportId` lie over `X_U`. -/
theorem transportId_w {R : CommRingCat.{u}} (w : Spec R ⟶ pullback f C.U.hom) :
    Spec.map (𝟙 R) ≫ w ≫ fibreSourceMap f (𝟙 C) = w := by
  rw [Spec.map_id, Category.id_comp, fibreSourceMap_id, Category.comp_id]

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The transport of fibre charts along `t` and `t'` is
the transport along the composite. On the rings of the fibre charts the comparison is the identity. -/
@[expose] def transportComp (t : C ⟶ D) (t' : D ⟶ E) :
    transport f t' ⋙ transport f t ⟶ transport f (t ≫ t') where
  app W :=
    { base := MorphismProperty.CostructuredArrow.homMk (𝟙 W.U.left.unop).op trivial
        (transportComp_w f t t' W.U.hom)
      labels := fun _ h => h }
  naturality _ _ h := Chart.Hom.ext (MorphismProperty.CostructuredArrow.Hom.ext
    ((Category.id_comp h.base.left).trans (Category.comp_id h.base.left).symm))

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The transport of fibre charts along the identity is
the identity. -/
@[expose] def transportId (C : Chart g) : transport f (𝟙 C) ⟶ 𝟭 _ where
  app W :=
    { base := MorphismProperty.CostructuredArrow.homMk (𝟙 W.U.left.unop).op trivial
        (transportId_w f W.U.hom)
      labels := fun _ h => h }
  naturality _ _ h := Chart.Hom.ext (MorphismProperty.CostructuredArrow.Hom.ext
    ((Category.id_comp h.base.left).trans (Category.comp_id h.base.left).symm))

private theorem transportComp_lift (t : C ⟶ D) (t' : D ⟶ E) (W : Chart (fibreStructure f E)) :
    (transportLift f t).app ((transport f t').obj W) ≫ (transportLift f t').app W =
      (fibreInclusion f C).map ((transportComp f t t').app W) ≫
        (transportLift f (t ≫ t')).app W :=
  MixedChart.hom_ext (Category.id_comp (t ≫ t')).symm rfl

private theorem transportId_lift (C : Chart g) (W : Chart (fibreStructure f C)) :
    (transportLift f (𝟙 C)).app W = (fibreInclusion f C).map ((transportId f C).app W) :=
  MixedChart.hom_ext rfl rfl

end Transport

section Systems

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}
variable {C D E : Chart g} {a a' a'' : SimplexCategory}

namespace LevelSystem

section BaseChange

variable (S : LevelSystem g f)

/-- The maps of the rings of the base charts compose. -/
theorem ringMap_comp (t : C ⟶ D) (t' : D ⟶ E) (θ : a ⟶ a') (θ' : a' ⟶ a'') :
    S.ringMap t θ ≫ S.ringMap t' θ' = S.ringMap (t ≫ t') (θ ≫ θ') :=
  (S.baseLimit.map_comp (t ×ₘ θ) (t' ×ₘ θ')).symm

/-- The map of the ring of a base chart for the identity. -/
theorem ringMap_id (C : Chart g) (a : SimplexCategory) : S.ringMap (𝟙 C) (𝟙 a) = 𝟙 (S.ring C a) :=
  S.baseLimit.map_id (C, a)

/-- The ring homomorphisms of the base charts compose. -/
theorem ringMap_ringHom_comp (t : C ⟶ D) (t' : D ⟶ E) (θ : a ⟶ a') (θ' : a' ⟶ a'') :
    (S.ringMap t' θ').hom.toRingHom.comp (S.ringMap t θ).hom.toRingHom =
      (S.ringMap (t ≫ t') (θ ≫ θ')).hom.toRingHom :=
  congrArg (fun z : S.ring C a ⟶ S.ring E a'' => z.hom.toRingHom) (S.ringMap_comp t t' θ θ')

/-- The ring homomorphism of a base chart for the identity. -/
theorem ringMap_ringHom_id (C : Chart g) (a : SimplexCategory) :
    (S.ringMap (𝟙 C) (𝟙 a)).hom.toRingHom = RingHom.id (S.ring C a) :=
  congrArg (fun z : S.ring C a ⟶ S.ring C a => z.hom.toRingHom) (S.ringMap_id C a)

private theorem baseChangeData_comp (t : C ⟶ D) (t' : D ⟶ E) (θ : a ⟶ a') (θ' : a' ⟶ a'')
    (i : (Chart (fibreStructure f E) × SimplexCategory) × ℕ+ᵒᵈ) :
    (S.baseChangeData t θ).map.app (((transport f t').obj i.1.1, i.1.2), i.2) ≫
        (S.baseChangeData t' θ').map.app i =
      (S.levels C a).map (((transportComp f t t').app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2) ≫
        (S.baseChangeData (t ≫ t') (θ ≫ θ')).map.app i := by
  refine (S.total.map_comp _ _).symm.trans (Eq.trans (congrArg S.total.map ?_)
    (S.total.map_comp _ _))
  exact Prod.ext (Prod.ext (Prod.ext (transportComp_lift f t t' i.1.1)
    (Category.id_comp (θ ≫ θ')).symm) rfl) rfl

private theorem baseChangeData_id (C : Chart g) (a : SimplexCategory)
    (i : (Chart (fibreStructure f C) × SimplexCategory) × ℕ+ᵒᵈ) :
    (S.baseChangeData (𝟙 C) (𝟙 a)).map.app i =
      (S.levels C a).map (((transportId f C).app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2) :=
  congrArg S.total.map (Prod.ext (Prod.ext (Prod.ext (transportId_lift f C i.1.1) rfl) rfl) rfl)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The maps of the complexes of a system for `c → c'` and
`c' → c''` compose to the map for `c → c''`. -/
theorem baseChange_comp (t : C ⟶ D) (t' : D ⟶ E) (θ : a ⟶ a') (θ' : a' ⟶ a'') :
    S.baseChange t θ ≫
        (ModuleCat.restrictScalars.{u} (S.ringMap t θ).hom.toRingHom).mapDerivedCategoryPlus.map
          (S.baseChange t' θ') ≫
        (scalarTriangle _ _ _ (S.ringMap_ringHom_comp t t' θ θ')).app (S.complex E a'') =
      S.baseChange (t ≫ t') (θ ≫ θ') :=
  (S.baseChangeData t θ).derived_comp (S.baseChangeData t' θ') (S.baseChangeData (t ≫ t') (θ ≫ θ'))
    (transportComp f t t') (S.ringMap_comp t t' θ θ') (S.baseChangeData_comp t t' θ θ')

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The map of the complexes of a system for the identity
of `c` is the identity. -/
theorem baseChange_id (C : Chart g) (a : SimplexCategory) :
    S.baseChange (𝟙 C) (𝟙 a) ≫
      (scalarCounit _ (S.ringMap_ringHom_id C a)).app (S.complex C a) = 𝟙 (S.complex C a) :=
  (S.baseChangeData (𝟙 C) (𝟙 a)).derived_id (transportId f C) (S.ringMap_id C a)
    (S.baseChangeData_id C a)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The maps of the towers of a system for `c → c'` and
`c' → c''` compose to the map for `c → c''`. -/
theorem towerBaseChange_comp (t : C ⟶ D) (t' : D ⟶ E) (θ : a ⟶ a') (θ' : a' ⟶ a'') :
    S.towerBaseChange t θ ≫
        (restrictTower (S.ringMap t θ).hom.toRingHom).mapDerivedCategoryPlus.map
          (S.towerBaseChange t' θ') ≫
        (towerTriangle _ _ _ (S.ringMap_ringHom_comp t t' θ θ')).app (S.tower E a'') =
      S.towerBaseChange (t ≫ t') (θ ≫ θ') :=
  (S.baseChangeData t θ).towerChange_comp (S.baseChangeData t' θ')
    (S.baseChangeData (t ≫ t') (θ ≫ θ')) (transportComp f t t') (S.ringMap_comp t t' θ θ')
      (S.baseChangeData_comp t t' θ θ')

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map of the towers of a system for the identity of `c`
is the identity. -/
theorem towerBaseChange_id (C : Chart g) (a : SimplexCategory) :
    S.towerBaseChange (𝟙 C) (𝟙 a) ≫
      (towerCounit _ (S.ringMap_ringHom_id C a)).app (S.tower C a) = 𝟙 (S.tower C a) :=
  (S.baseChangeData (𝟙 C) (𝟙 a)).towerChange_id (transportId f C) (S.ringMap_id C a)
    (S.baseChangeData_id C a)

end BaseChange

namespace Hom

variable {S S' S'' : LevelSystem g f}

/-- The identity of a system of levels. -/
@[expose] def refl (S : LevelSystem g f) : Hom S S where
  base := 𝟙 _
  total := 𝟙 _
  w _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- The composite of two maps of systems of levels. -/
@[expose] def trans (φ : Hom S S') (ψ : Hom S' S'') : Hom S S'' where
  base := φ.base ≫ ψ.base
  total := φ.total ≫ ψ.total
  w i := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ.total.app i) (φ.w i)).trans
    ((Category.assoc _ _ _).trans ((congrArg (φ.base.app _ ≫ ·) (ψ.w i)).trans
      (Category.assoc _ _ _).symm)))

/-- The maps of the rings of the base charts compose. -/
theorem ring_trans (φ : Hom S S') (ψ : Hom S' S'') (C : Chart g) (a : SimplexCategory) :
    φ.ring C a ≫ ψ.ring C a = (φ.trans ψ).ring C a := by
  refine limit.hom_ext fun r => ?_
  have h₁ := ψ.ring_proj C a r
  have h₂ := φ.ring_proj C a r
  have h₃ := (φ.trans ψ).ring_proj C a r
  exact (Category.assoc _ _ _).trans ((congrArg (φ.ring C a ≫ ·) h₁).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ.base.app ((C, a), r)) h₂).trans
      ((Category.assoc _ _ _).trans h₃.symm))))

/-- The map of the rings of the base charts for the identity. -/
theorem ring_refl (S : LevelSystem g f) (C : Chart g) (a : SimplexCategory) :
    (refl S).ring C a = 𝟙 (S.ring C a) := by
  refine limit.hom_ext fun r => ?_
  exact ((refl S).ring_proj C a r).trans ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The ring homomorphisms of two maps of systems compose. -/
theorem ringHom_trans (φ : Hom S S') (ψ : Hom S' S'') (C : Chart g) (a : SimplexCategory) :
    (ψ.ring C a).hom.toRingHom.comp (φ.ring C a).hom.toRingHom =
      ((φ.trans ψ).ring C a).hom.toRingHom :=
  congrArg (fun z : S.ring C a ⟶ S''.ring C a => z.hom.toRingHom) (φ.ring_trans ψ C a)

/-- The ring homomorphism of the identity of a system. -/
theorem ringHom_refl (S : LevelSystem g f) (C : Chart g) (a : SimplexCategory) :
    ((refl S).ring C a).hom.toRingHom = RingHom.id (S.ring C a) :=
  congrArg (fun z : S.ring C a ⟶ S.ring C a => z.hom.toRingHom) (ring_refl S C a)

private theorem change_trans (φ : Hom S S') (ψ : Hom S' S'') (C : Chart g) (a : SimplexCategory)
    (i : (Chart (fibreStructure f C) × SimplexCategory) × ℕ+ᵒᵈ) :
    (φ.change C a).map.app i ≫ (ψ.change C a).map.app i =
      (S.levels C a).map ((𝟙 i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2) ≫ ((φ.trans ψ).change C a).map.app i :=
  (Category.id_comp _).symm.trans
    (congrArg (· ≫ ((φ.trans ψ).change C a).map.app i) ((S.levels C a).map_id i).symm)

/-- The maps of the complexes of two maps of systems compose. -/
theorem derived_trans (φ : Hom S S') (ψ : Hom S' S'') (C : Chart g) (a : SimplexCategory) :
    φ.derived C a ≫
        (ModuleCat.restrictScalars.{u} (φ.ring C a).hom.toRingHom).mapDerivedCategoryPlus.map
          (ψ.derived C a) ≫
        (scalarTriangle _ _ _ (φ.ringHom_trans ψ C a)).app (S''.complex C a) =
      (φ.trans ψ).derived C a :=
  (φ.change C a).derived_comp (ψ.change C a) ((φ.trans ψ).change C a) (𝟙 (𝟭 _))
    (φ.ring_trans ψ C a) (change_trans φ ψ C a)

/-- The map of the complexes for the identity of a system is the identity. -/
theorem derived_refl (S : LevelSystem g f) (C : Chart g) (a : SimplexCategory) :
    (refl S).derived C a ≫ (scalarCounit _ (ringHom_refl S C a)).app (S.complex C a) =
      𝟙 (S.complex C a) :=
  ((refl S).change C a).derived_id (𝟙 (𝟭 _)) (ring_refl S C a)
    fun i => ((S.levels C a).map_id i).symm

/-- The maps of the towers of two maps of systems compose. -/
theorem towerMap_trans (φ : Hom S S') (ψ : Hom S' S'') (C : Chart g) (a : SimplexCategory) :
    φ.towerMap C a ≫
        (restrictTower (φ.ring C a).hom.toRingHom).mapDerivedCategoryPlus.map (ψ.towerMap C a) ≫
        (towerTriangle _ _ _ (φ.ringHom_trans ψ C a)).app (S''.tower C a) =
      (φ.trans ψ).towerMap C a :=
  (φ.change C a).towerChange_comp (ψ.change C a) ((φ.trans ψ).change C a) (𝟙 (𝟭 _))
    (φ.ring_trans ψ C a) (change_trans φ ψ C a)

/-- The map of the towers for the identity of a system is the identity. -/
theorem towerMap_refl (S : LevelSystem g f) (C : Chart g) (a : SimplexCategory) :
    (refl S).towerMap C a ≫ (towerCounit _ (ringHom_refl S C a)).app (S.tower C a) =
      𝟙 (S.tower C a) :=
  ((refl S).change C a).towerChange_id (𝟙 (𝟭 _)) (ring_refl S C a)
    fun i => ((S.levels C a).map_id i).symm

end Hom

section Compare

variable (S : LevelSystem g f)

/-- Paper: Complete Definition II.3.5.2.1, p. 187, and Theorem II.3.5.2.2, proof, p. 189. The map from the
complex of a system to the derived limit over the orders of its tower. -/
@[expose] def complexCompare (C : Chart g) (a : SimplexCategory) :
    S.complex C a ⟶ (derivedOrders (S.ring C a)).obj (S.tower C a) :=
  towerCompare (algebraOver (S.cone C a))

/-- For surjective transition maps the complex of a system is the derived limit of its tower. -/
theorem complexCompare_isIso (h : S.SurjectiveLevels) (C : Chart g) (a : SimplexCategory) :
    IsIso (S.complexCompare C a) := by
  refine towerCompare_isIso _ (levelDiagram_surjective _ fun i r => ?_)
  have h' := h ((fibreIndex f C a).obj i.1, i.2) r
  have e : ((𝟙 ((fibreIndex f C a).obj i.1, i.2), homOfLE (PNat.lt_add_right r 1).le) :
      (((fibreIndex f C a).obj i.1, i.2), OrderDual.toDual (r + 1)) ⟶
        (((fibreIndex f C a).obj i.1, i.2), OrderDual.toDual r)) =
      (Functor.prod (Functor.prod (fibreIndex f C a) (𝟭 _)) (𝟭 _)).map
        ((𝟙 i, homOfLE (PNat.lt_add_right r 1).le) :
          (i, OrderDual.toDual (r + 1)) ⟶ (i, OrderDual.toDual r)) :=
    Prod.ext (Prod.ext ((fibreIndex f C a).map_id i.1).symm rfl) rfl
  rw [e] at h'
  exact h'

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The comparison of the complex of a system with its tower
commutes with the maps for `c → c'`. -/
theorem baseChange_complexCompare (t : C ⟶ D) (θ : a ⟶ a') :
    S.baseChange t θ ≫
        (ModuleCat.restrictScalars.{u} (S.ringMap t θ).hom.toRingHom).mapDerivedCategoryPlus.map
          (S.complexCompare D a') =
      S.complexCompare C a ≫ (derivedOrders (S.ring C a)).map (S.towerBaseChange t θ) ≫
        (ordersRestrict (S.ringMap t θ).hom.toRingHom).app (S.tower D a') :=
  (S.baseChangeData t θ).derived_towerCompare

variable {S}

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The comparison of the complex of a system with its tower
commutes with the maps of systems. -/
theorem Hom.derived_complexCompare {S' : LevelSystem g f} (φ : Hom S S') (C : Chart g)
    (a : SimplexCategory) :
    φ.derived C a ≫
        (ModuleCat.restrictScalars.{u} (φ.ring C a).hom.toRingHom).mapDerivedCategoryPlus.map
          (S'.complexCompare C a) =
      S.complexCompare C a ≫ (derivedOrders (S.ring C a)).map (φ.towerMap C a) ≫
        (ordersRestrict (φ.ring C a).hom.toRingHom).app (S'.tower C a) :=
  (φ.change C a).derived_towerCompare

end Compare

end LevelSystem

end Systems

end Masullo.PartII.Chapter3.EtaleMixed
