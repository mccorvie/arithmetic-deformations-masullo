module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_TowerLimit
import Masullo.PartII.Chapter2.Globalisation.Restriction

/-!
# The tower of a system of levels determines its complex

Complete, Definition II.3.5.2.1, p. 187, and the proof of Theorem II.3.5.2.2, p. 189. The complex of
a system of levels is `Rlim_{(W,Q)} Tot_b lim_r`, with the limit over the orders inside. If the
transition maps of the rings of the mixed charts are surjective, it is also the derived limit over the
orders of the tower of the system.

* `cechLimit`: the normalized cochains of the limits over the orders are the limits over the orders of
  the normalized cochains.
* `levelDiagram_surjective`: surjective maps of algebras give surjective maps of normalized cochains.
* `LevelSystem.towerLimit`: the derived limit over the orders of the tower of a system is its complex.
* `relativeTowerLimit`, `specialTowerLimit`: the cases of the mixed and of the special diagonals.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2 (Chart normalizedMap)
open Masullo.Foundations.ChartSite
open scoped CategoryTheory.Prod

universe u v

attribute [local instance] HasDerivedCategory.standard

section Transpose

private theorem square_paste {D : Type*} [Category* D] {a b c d x y : D} {m : a ⟶ b} {f' : b ⟶ c}
    {f : a ⟶ x} {l : x ⟶ c} {π' : c ⟶ d} {p' : b ⟶ d} {π : x ⟶ y} {p : a ⟶ y} {e : y ⟶ d}
    (h₁ : f' ≫ π' = p') (h₂ : f ≫ π = p) (h₃ : l ≫ π' = π ≫ e) (h₄ : m ≫ p' = p ≫ e) :
    (m ≫ f') ≫ π' = (f ≫ l) ≫ π' := by
  rw [Category.assoc, h₁, h₄, Category.assoc, h₃, ← Category.assoc, h₂]

variable {K : Type v} [Category.{u} K] {R : Type u} [CommRing R]

/-- A map from a diagram over the charts to a diagram over the charts and the orders, as a map to the
limit over the orders. -/
@[expose] def toOrderLimit {M : K ⥤ ModuleCat.{u} R} {E : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R}
    (p : CategoryTheory.Prod.fst K ℕ+ᵒᵈ ⋙ M ⟶ E) : M ⟶ (orderLimit K R).obj E where
  app k := limit.lift ((Functor.curry.obj E).obj k)
    { pt := M.obj k
      π :=
        { app := fun r => p.app (k, r)
          naturality := fun r r' t => (congrArg (· ≫ p.app (k, r')) (M.map_id k)).symm.trans
            (p.naturality ((𝟙 k, t) : (k, r) ⟶ (k, r'))) } }
  naturality k k' s := limit.hom_ext fun r => by
    exact square_paste (limit.lift_π _ r) (limit.lift_π _ r) (limMap_π _ _)
      (p.naturality ((s, 𝟙 r) : (k, r) ⟶ (k', r)))

/-- At every order the map `toOrderLimit` is the given one. -/
theorem toOrderLimit_π {M : K ⥤ ModuleCat.{u} R} {E : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R}
    (p : CategoryTheory.Prod.fst K ℕ+ᵒᵈ ⋙ M ⟶ E) (k : K) (r : ℕ+ᵒᵈ) :
    (toOrderLimit p).app k ≫ limit.π ((Functor.curry.obj E).obj k) r = p.app (k, r) :=
  limit.lift_π _ _

variable (D : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} R)

/-- The projections from the limits over the orders to the modules at the order `r`. -/
@[expose] def projectOrders :
    CategoryTheory.Prod.fst K ℕ+ᵒᵈ ⋙ completedLevels D ⟶ orderCosimplicial D where
  app i :=
    { app := fun a => limit.π ((Functor.curry.obj (levelModules D)).obj (i.1, a)) i.2
      naturality := fun a b t =>
        (limMap_π ((Functor.curry.obj (levelModules D)).map ((𝟙 i.1, t) : (i.1, a) ⟶ (i.1, b))) i.2) }
  naturality i j s := NatTrans.ext (funext fun a => by
    exact (curry_projection (levelModules D) ((s.1, 𝟙 a) : (i.1, a) ⟶ (j.1, a)) s.2).symm)

private def cechDegree (a : ℕ) : (normalizedCochains (completedLevels D)).X a ⟶
    (orderLimit K R).obj ((normalizedCochains (orderCosimplicial D)).X a) :=
  toOrderLimit ((normalizedMap (projectOrders D)).f a)

private theorem limit_norm (a : ℕ) (k : K) (z : ((completedLevels D).obj k).obj (.mk a))
    (h : ∀ r : ℕ+ᵒᵈ, (((projectOrders D).app (k, r)).app (.mk a)).hom z ∈
      cosimplicialNormSubmodule ((orderCosimplicial D).obj (k, r)) a) :
    z ∈ cosimplicialNormSubmodule ((completedLevels D).obj k) a := by
  cases a with
  | zero => exact Submodule.mem_top
  | succ a =>
    refine (mem_cosimplicialNormSubmodule_succ _ a z).mpr fun i => ?_
    refine Concrete.limit_ext ((Functor.curry.obj (levelModules D)).obj (k, .mk a)) _ _ fun r => ?_
    have h₁ := ConcreteCategory.congr_hom
      (((projectOrders D).app (k, r)).naturality (SimplexCategory.σ i)) z
    exact h₁.trans (((mem_cosimplicialNormSubmodule_succ _ a _).mp (h r) i).trans
      (map_zero (limit.π ((Functor.curry.obj (levelModules D)).obj (k, .mk a)) r).hom).symm)

private theorem cechDegree_bijective (a : ℕ) (k : K) :
    Function.Bijective ((cechDegree D a).app k).hom := by
  let E := (normalizedCochains (orderCosimplicial D)).X a
  let P := (Functor.curry.obj (levelModules D)).obj (k, .mk a)
  have hπ (r : ℕ+ᵒᵈ) (x : cosimplicialNormSubmodule ((completedLevels D).obj k) a) :
      ((limit.π ((Functor.curry.obj E).obj k) r).hom (((cechDegree D a).app k).hom x)).val =
        (limit.π P r).hom x.val := by
    have h := ConcreteCategory.congr_hom
      (toOrderLimit_π (M := (normalizedCochains (completedLevels D)).X a)
        ((normalizedMap (projectOrders D)).f a) k r) x
    exact congrArg (fun z : cosimplicialNormSubmodule ((orderCosimplicial D).obj (k, r)) a =>
      z.val) h
  refine ⟨fun x y h => Subtype.ext (Concrete.limit_ext P _ _ fun r => ?_), fun y => ?_⟩
  · exact (hπ r x).symm.trans ((congrArg (fun z => ((limit.π ((Functor.curry.obj E).obj k) r).hom
      z).val) h).trans (hπ r y))
  · let t : (Functor.curry.obj E).obj k ⟶ P :=
      { app := fun r => ModuleCat.ofHom (cosimplicialNormSubmodule
          ((orderCosimplicial D).obj (k, r)) a).subtype
        naturality := fun _ _ _ => rfl }
    let z : ↑(limit P) := (limMap t).hom y
    have hz (r : ℕ+ᵒᵈ) : (limit.π P r).hom z =
        ((limit.π ((Functor.curry.obj E).obj k) r).hom y).val :=
      ConcreteCategory.congr_hom (limMap_π t r) y
    have hm : z ∈ cosimplicialNormSubmodule ((completedLevels D).obj k) a :=
      limit_norm D a k z fun r => by
        exact (congrArg (· ∈ cosimplicialNormSubmodule ((orderCosimplicial D).obj (k, r)) a)
          (hz r)).mpr ((limit.π ((Functor.curry.obj E).obj k) r).hom y).property
    exact ⟨⟨z, hm⟩, Concrete.limit_ext _ _ _ fun r => Subtype.ext ((hπ r ⟨z, hm⟩).trans (hz r))⟩

private theorem cechDegree_comm (a : ℕ) : cechDegree D a ≫
    (orderLimit K R).map ((normalizedCochains (orderCosimplicial D)).d a (a + 1)) =
      (normalizedCochains (completedLevels D)).d a (a + 1) ≫ cechDegree D (a + 1) := by
  refine NatTrans.ext (funext fun k => limit.hom_ext fun r => ?_)
  refine (square_paste (toOrderLimit_π _ k r) (toOrderLimit_π _ k r) (limMap_π _ _) ?_).symm
  have h := NatTrans.congr_app ((normalizedMap (projectOrders D)).comm a (a + 1)) (k, r)
  refine Eq.trans ?_ h.symm
  exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (congrArg (((projectOrders D).app
    (k, r)).app (.mk (a + 1))).hom ((Masullo.PartII.Chapter2.normalizedCochains_d
      (completedLevels D) k a x).trans (Masullo.PartII.Chapter2.normalizedCochains_d
        (CategoryTheory.Prod.fst K ℕ+ᵒᵈ ⋙ completedLevels D) (k, r) a x).symm)))

/-- The normalized cochains of the limits over the orders are the limits of the normalized
cochains. -/
def cechLimitNat : normalizedCochains (completedLevels D) ≅
    ((orderLimit K R).mapHomologicalComplex (.up ℕ)).obj
      (normalizedCochains (orderCosimplicial D)) :=
  haveI (a : ℕ) : IsIso (cechDegree D a) := by
    have (k : K) : IsIso ((cechDegree D a).app k) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (cechDegree_bijective D a k)
    exact NatIso.isIso_of_isIso_app _
  HomologicalComplex.Hom.isoOfComponents (fun a => asIso (cechDegree D a)) (by
    rintro a _ rfl
    exact cechDegree_comm D a)

private def extendIso {C : Type*} [Category* C] [Abelian C] {P Q : CochainComplex C ℕ} (e : P ≅ Q) :
    P.extend ComplexShape.embeddingUpNat ≅ Q.extend ComplexShape.embeddingUpNat where
  hom := HomologicalComplex.extendMap e.hom _
  inv := HomologicalComplex.extendMap e.inv _
  hom_inv_id := by
    rw [← HomologicalComplex.extendMap_comp, e.hom_inv_id, HomologicalComplex.extendMap_id]
  inv_hom_id := by
    rw [← HomologicalComplex.extendMap_comp, e.inv_hom_id, HomologicalComplex.extendMap_id]

/-- The complex of normalized cochains of the limits over the orders is the limit over the orders of
the complex of normalized cochains at all orders. -/
def cechLimit : cechDiagram D ≅ (orderLimit K R).mapCochainComplexPlus.obj (levelDiagram D) :=
  ObjectProperty.isoMk _
    (extendIso (cechLimitNat D) ≪≫
      (HomologicalComplex.mapHomologicalComplexExtendIso (orderLimit K R)
        (normalizedCochains (orderCosimplicial D)) ComplexShape.embeddingUpNat))

/-- In the degree `a` the isomorphism `cechLimitNat` is given by the projections. -/
theorem cechLimitNat_f (a : ℕ) :
    (cechLimitNat D).hom.f a = toOrderLimit ((normalizedMap (projectOrders D)).f a) := by
  rfl

/-- The isomorphism `cechLimit` is the extension by zero of `cechLimitNat`. -/
theorem cechLimit_hom : (cechLimit D).hom.hom =
    HomologicalComplex.extendMap (cechLimitNat D).hom ComplexShape.embeddingUpNat ≫
      (HomologicalComplex.mapHomologicalComplexExtendIso (orderLimit K R)
        (normalizedCochains (orderCosimplicial D)) ComplexShape.embeddingUpNat).hom := by
  rfl

/-- If the maps of algebras from the order `r + 1` to the order `r` are surjective, so are the maps of
normalized cochains. -/
theorem levelDiagram_surjective (h : ∀ (i : K × SimplexCategory) (r : ℕ+), Function.Surjective
    (D.map ((𝟙 i, homOfLE (PNat.lt_add_right r 1).le) :
      (i, OrderDual.toDual (r + 1)) ⟶ (i, OrderDual.toDual r))).hom) :
    SurjectiveOrders (levelDiagram D) := by
  intro n k r
  let t : (k, OrderDual.toDual (r + 1)) ⟶ (k, OrderDual.toDual r) :=
    (𝟙 k, homOfLE (PNat.lt_add_right r 1).le)
  change Function.Surjective (((levelDiagram D).obj.X n).map t).hom
  rw [← ModuleCat.epi_iff_surjective]
  obtain hn | ⟨a, rfl⟩ : n < 0 ∨ ∃ a : ℕ, n = a := by
    rcases lt_or_ge n 0 with hn | hn
    · exact Or.inl hn
    · exact Or.inr (Int.eq_ofNat_of_zero_le hn)
  · have hz : IsZero ((levelDiagram D).obj.X n) :=
      (normalizedCochains (orderCosimplicial D)).isZero_extend_X ComplexShape.embeddingUpNat n
        fun a ha => by
          have : (a : ℤ) = n := ha
          omega
    exact ((Functor.isZero_iff _).mp hz _).epi _
  · let e := (normalizedCochains (orderCosimplicial D)).extendXIso
      ComplexShape.embeddingUpNat (i := a) (i' := (a : ℤ)) rfl
    have h₁ : Epi (((normalizedCochains (orderCosimplicial D)).X a).map t) := by
      refine (ModuleCat.epi_iff_surjective _).mpr fun y => ?_
      obtain ⟨x, hx⟩ := normalized_surjective ((orderCosimplicial D).map t) a (h (k, .mk a) r) y
      exact ⟨x, Subtype.ext hx⟩
    have h₂ : ((levelDiagram D).obj.X (a : ℤ)).map t =
        e.hom.app _ ≫ ((normalizedCochains (orderCosimplicial D)).X a).map t ≫ e.inv.app _ := by
      rw [← Category.assoc, ← e.hom.naturality, Category.assoc, ← NatTrans.comp_app,
        e.hom_inv_id, NatTrans.id_app, Category.comp_id]
      rfl
    have h₃ : IsIso (e.hom.app (k, OrderDual.toDual (r + 1))) := NatIso.hom_app_isIso e _
    have h₄ : IsIso (e.inv.app (k, OrderDual.toDual r)) := NatIso.inv_app_isIso e _
    rw [h₂]
    exact epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ h₃) (epi_comp' h₁ (@IsIso.epi_of_iso _ _ _ _ _ h₄))

variable [EssentiallySmall.{u} K]

/-- For surjective transition maps, the derived limit over the orders of the tower of a diagram of
algebras is the derived limit over the charts of its Čech diagram. -/
def towerLimit (h : SurjectiveOrders (levelDiagram D)) :
    (derivedOrders R).obj ((derivedTower K R).obj
      (DerivedCategory.Plus.Q.obj (levelDiagram D))) ≅
        (derivedLimit R K).obj (DerivedCategory.Plus.Q.obj (cechDiagram D)) :=
  recoverLimit (levelDiagram D) h ≪≫
    (derivedLimit R K).mapIso (DerivedCategory.Plus.Q.mapIso (cechLimit D).symm)

/-- The inverse of `towerLimit`. -/
theorem towerLimit_inv (h : SurjectiveOrders (levelDiagram D)) : (towerLimit D h).inv =
    (derivedLimit R K).map (DerivedCategory.Plus.Q.map (cechLimit D).hom) ≫
      (recoverLimit (levelDiagram D) h).inv := by
  rfl

end Transpose

section Systems

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}

namespace LevelSystem

/-- The transition maps of the rings of the mixed charts are surjective. -/
@[expose] def SurjectiveLevels (S : LevelSystem g f) : Prop :=
  ∀ (i : (MixedChart g f × SimplexCategory) × SimplexCategory) (r : ℕ+), Function.Surjective
    (S.total.map ((𝟙 i, homOfLE (PNat.lt_add_right r 1).le) :
      (i, OrderDual.toDual (r + 1)) ⟶ (i, OrderDual.toDual r))).hom

/-- The derived limit over the orders of the tower of a system of levels with surjective transition
maps is the complex of the system. -/
def towerLimit (S : LevelSystem g f) (h : S.SurjectiveLevels) (C : Chart g) (a : SimplexCategory) :
    (derivedOrders (S.ring C a)).obj (S.tower C a) ≅ S.complex C a :=
  EtaleMixed.towerLimit (algebraOver (S.cone C a)) (levelDiagram_surjective _ fun i r => by
    have h' := h ((fibreIndex f C a).obj i.1, i.2) r
    have e : ((𝟙 ((fibreIndex f C a).obj i.1, i.2), homOfLE (PNat.lt_add_right r 1).le) :
        (((fibreIndex f C a).obj i.1, i.2), OrderDual.toDual (r + 1)) ⟶
          (((fibreIndex f C a).obj i.1, i.2), OrderDual.toDual r)) =
        (Functor.prod (Functor.prod (fibreIndex f C a) (𝟭 _)) (𝟭 _)).map
          ((𝟙 i, homOfLE (PNat.lt_add_right r 1).le) :
            (i, OrderDual.toDual (r + 1)) ⟶ (i, OrderDual.toDual r)) :=
      Prod.ext (Prod.ext ((fibreIndex f C a).map_id i.1).symm rfl) rfl
    rw [e] at h'
    exact h')

/-- The isomorphism `towerLimit` of a system is that of its diagram of algebras. -/
theorem towerLimit_eq (S : LevelSystem g f) (h : S.SurjectiveLevels) (C : Chart g)
    (a : SimplexCategory) (h' : SurjectiveOrders (levelDiagram (algebraOver (S.cone C a)))) :
    S.towerLimit h C a = EtaleMixed.towerLimit (algebraOver (S.cone C a)) h' := by
  rfl

end LevelSystem

variable [Smooth g] (f) [Smooth f] (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
variable (C : Chart g) (a : SimplexCategory)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The complex `C_{H_A,c}(X/Y)` is the derived limit
over the orders of the tower of the rings `F^{a,b}/G_r`. -/
def relativeTowerLimit : (derivedOrders ((mixedSystem g f N k).ring C a)).obj
    (relativeTower f N k C a) ≅ (mixedSystem g f N k).complex C a :=
  (mixedSystem g f N k).towerLimit (fun i _ => frameLevels_surjective (mixedSmooth g f) i N k _) C a

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The complex of the special diagonals is the derived
limit over the orders of the tower of their divided power quotients. -/
def specialTowerLimit : (derivedOrders ((specialSystem g f).ring C a)).obj
    (specialTower f C a) ≅ (specialSystem g f).complex C a :=
  (specialSystem g f).towerLimit (fun i _ => specialLevels_surjective (mixedSmooth g f) i _) C a

end Systems

end Masullo.PartII.Chapter3.EtaleMixed
