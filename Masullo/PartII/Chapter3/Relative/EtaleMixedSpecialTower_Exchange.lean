module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_TowerRecover
public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_TowerBaseChange
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialTower_Derived
import Masullo.PartII.Chapter2.Globalisation.Restriction
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# Limits over the orders and limits over the charts

Complete, Part II, Definition II.3.5.2.1, p. 187, and Theorem II.3.5.2.2, proof, p. 189. The two derived
limits over the charts and over the orders `r` are exchanged. This file gives the maps of the underived
limits and their formulas in coordinates.

* `cechOrders`: the map from the normalized cochains of the limits over the orders to the limits over the
  orders of the normalized cochains. It is determined by `cechOrders_project`, and it is an isomorphism.
* `orderPull`, `orderRestrict`: the limit over the orders commutes with a change of the charts and with
  restriction of scalars.
* `ordersRestrict`: the derived limit over the orders commutes with restriction of scalars.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SpecialTower

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.PartII.Chapter2 (normalizedMap limitRestriction)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open scoped CategoryTheory.Prod

universe u v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule
attribute [local instance] orders_enoughInjectives

section Cochains

private theorem square_paste {D : Type*} [Category* D] {a b c d x y : D} {m : a ⟶ b} {f' : b ⟶ c}
    {f : a ⟶ x} {l : x ⟶ c} {π' : c ⟶ d} {p' : b ⟶ d} {π : x ⟶ y} {p : a ⟶ y} {e : y ⟶ d}
    (h₁ : f' ≫ π' = p') (h₂ : f ≫ π = p) (h₃ : l ≫ π' = π ≫ e) (h₄ : m ≫ p' = p ≫ e) :
    (m ≫ f') ≫ π' = (f ≫ l) ≫ π' := by
  rw [Category.assoc, h₁, h₄, Category.assoc, h₃, ← Category.assoc, h₂]

variable {K : Type v} [Category.{u} K] {R : Type u} [CommRing R]
variable (D : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} R)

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

private def cechOrdersNat : normalizedCochains (completedLevels D) ⟶
    ((orderLimit K R).mapHomologicalComplex (.up ℕ)).obj
      (normalizedCochains (orderCosimplicial D)) where
  f a := cechDegree D a
  comm' := by
    rintro a _ rfl
    exact cechDegree_comm D a

private theorem cechOrdersNat_isIso : IsIso (cechOrdersNat D) := by
  have (a : ℕ) : IsIso ((cechOrdersNat D).f a) := by
    have (k : K) : IsIso ((cechDegree D a).app k) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (cechDegree_bijective D a k)
    exact NatIso.isIso_of_isIso_app (cechDegree D a)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The map from the normalized cochains of the limits over the orders to the limits over the orders of
the normalized cochains. It is determined by `cechOrders_project`. -/
def cechOrders : cechDiagram D ⟶ (orderLimit K R).mapCochainComplexPlus.obj (levelDiagram D) :=
  ObjectProperty.homMk
    (HomologicalComplex.extendMap (cechOrdersNat D) ComplexShape.embeddingUpNat ≫
      (HomologicalComplex.mapHomologicalComplexExtendIso (orderLimit K R)
        (normalizedCochains (orderCosimplicial D)) ComplexShape.embeddingUpNat).hom)

/-- The map `cechOrders` is the extension by zero of any map of complexes which is, in every degree, the
map to the limit over the orders given by the projections. -/
theorem cechOrders_eq (t : normalizedCochains (completedLevels D) ⟶
      ((orderLimit K R).mapHomologicalComplex (.up ℕ)).obj (normalizedCochains (orderCosimplicial D)))
    (h : ∀ a, t.f a = toOrderLimit ((normalizedMap (projectOrders D)).f a)) :
    (cechOrders D).hom = HomologicalComplex.extendMap t ComplexShape.embeddingUpNat ≫
      (HomologicalComplex.mapHomologicalComplexExtendIso (orderLimit K R)
        (normalizedCochains (orderCosimplicial D)) ComplexShape.embeddingUpNat).hom := by
  have e : t = cechOrdersNat D := HomologicalComplex.hom_ext _ _ h
  rw [e]
  rfl

private theorem extend_isIso {C : Type*} [Category* C] [Abelian C] {P Q : CochainComplex C ℕ}
    (e : P ⟶ Q) (h : IsIso e) : IsIso (HomologicalComplex.extendMap e ComplexShape.embeddingUpNat) :=
  ⟨HomologicalComplex.extendMap (inv e) _,
    by rw [← HomologicalComplex.extendMap_comp, IsIso.hom_inv_id, HomologicalComplex.extendMap_id],
    by rw [← HomologicalComplex.extendMap_comp, IsIso.inv_hom_id, HomologicalComplex.extendMap_id]⟩

/-- The normalized cochains of the limits over the orders are the limits over the orders of the
normalized cochains. -/
theorem cechOrders_isIso : IsIso (cechOrders D) := by
  have h := extend_isIso (cechOrdersNat D) (cechOrdersNat_isIso D)
  have : IsIso (cechOrders D).hom := IsIso.comp_isIso' h
    (HomologicalComplex.mapHomologicalComplexExtendIso (orderLimit K R)
      (normalizedCochains (orderCosimplicial D)) ComplexShape.embeddingUpNat).isIso_hom
  exact (ObjectProperty.isIso_hom_iff _).mp this

private theorem extend_target {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]
    (M : C ⥤ E) [M.Additive] (P : CochainComplex E ℕ) (Q : CochainComplex C ℕ)
    (t : P ⟶ (M.mapHomologicalComplex (.up ℕ)).obj Q) (b : ℕ) :
    (HomologicalComplex.extendMap t ComplexShape.embeddingUpNat ≫
        (HomologicalComplex.mapHomologicalComplexExtendIso M Q ComplexShape.embeddingUpNat).hom).f
          (b : ℤ) =
      (P.extendXIso ComplexShape.embeddingUpNat (i := b) rfl).hom ≫ t.f b ≫
        M.map (Q.extendXIso ComplexShape.embeddingUpNat (i := b) rfl).inv := by
  rw [HomologicalComplex.extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ (i := b)
    (i' := (b : ℤ)) rfl]

private theorem project_paste {E : Type*} [Category* E] {a b c d x y z m : E} {e : a ⟶ b}
    {f : b ⟶ c} {i : c ⟶ d} {π : d ⟶ x} {π' : c ⟶ y} {i' : y ⟶ x} {j : x ⟶ y} {s : y ⟶ z}
    {g : b ⟶ y} {q : b ⟶ m} {t : m ⟶ z}
    (h₁ : i ≫ π = π' ≫ i') (h₂ : f ≫ π' = g) (h₃ : i' ≫ j = 𝟙 y) (h₄ : g ≫ s = q ≫ t) :
    (e ≫ f ≫ i) ≫ π ≫ j ≫ s = e ≫ q ≫ t := by
  have e₁ : (e ≫ f ≫ i) ≫ π ≫ j ≫ s = e ≫ f ≫ (i ≫ π) ≫ j ≫ s := by simp only [Category.assoc]
  have e₂ : e ≫ f ≫ (π' ≫ i') ≫ j ≫ s = e ≫ (f ≫ π') ≫ (i' ≫ j) ≫ s := by
    simp only [Category.assoc]
  rw [e₁, h₁, e₂, h₂, h₃, Category.id_comp, h₄]

/-- In the simplicial degree `b` and at the order `r` the map `cechOrders` is the projection from the
limit over the orders. -/
theorem cechOrders_project (k : K) (b : ℕ) (r : ℕ+ᵒᵈ) :
    ((cechOrders D).hom.f (b : ℤ)).app k ≫
        limit.π ((Functor.curry.obj ((levelDiagram D).obj.X (b : ℤ))).obj k) r ≫
          projectLevel D (k, r) b = projectDegree D k b r := by
  let X := (normalizedCochains (orderCosimplicial D)).extendXIso
    ComplexShape.embeddingUpNat (i := b) (i' := (b : ℤ)) rfl
  have h := NatTrans.congr_app (extend_target (orderLimit K R) _ _ (cechOrdersNat D) b) k
  have h₁ : ((orderLimit K R).map X.inv).app k ≫
      limit.π ((Functor.curry.obj ((levelDiagram D).obj.X (b : ℤ))).obj k) r =
        limit.π ((Functor.curry.obj ((normalizedCochains (orderCosimplicial D)).X b)).obj k) r ≫
          X.inv.app (k, r) := limMap_π ((Functor.curry.map X.inv).app k) r
  have h₂ : ((cechOrdersNat D).f b).app k ≫
      limit.π ((Functor.curry.obj ((normalizedCochains (orderCosimplicial D)).X b)).obj k) r =
        ((normalizedMap (projectOrders D)).f b).app (k, r) :=
    toOrderLimit_π (M := (normalizedCochains (completedLevels D)).X b)
      ((normalizedMap (projectOrders D)).f b) k r
  have h₃ : X.inv.app (k, r) ≫ X.hom.app (k, r) = 𝟙 _ := NatTrans.congr_app X.inv_hom_id (k, r)
  refine (congrArg (· ≫ _) h).trans ?_
  exact project_paste h₁ h₂ h₃ (ModuleCat.hom_ext (LinearMap.ext fun x => rfl))

end Cochains

section Coordinates

variable {D : Type*} [Category* D]

private theorem pull_left {a b c d x : D} {i : a ⟶ b} {j : b ⟶ c} {π : c ⟶ d} {p : b ⟶ d}
    {p' : a ⟶ x} {q : x ⟶ d} (h₁ : j ≫ π = p) (h₂ : i ≫ p = p' ≫ q) : (i ≫ j) ≫ π = p' ≫ q := by
  rw [Category.assoc, h₁, h₂]

private theorem pull_right {a b c d x : D} {i : a ⟶ b} {j : b ⟶ c} {π : c ⟶ d} {p : b ⟶ x}
    {p' : a ⟶ x} {q : x ⟶ d} (h₁ : j ≫ π = p ≫ q) (h₂ : i ≫ p = p') : (i ≫ j) ≫ π = p' ≫ q := by
  rw [Category.assoc, h₁, ← Category.assoc, h₂]

variable {K K' : Type v} [Category.{u} K] [Category.{u} K']

/-- The projections of the limits over the orders, after restriction along a functor. -/
@[expose] def pullProjection (w : K' ⥤ K) (R : Type u) [CommRing R]
    (M : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) : CategoryTheory.Prod.fst K' ℕ+ᵒᵈ ⋙ w ⋙ (orderLimit K R).obj M ⟶
      Functor.prod w (𝟭 ℕ+ᵒᵈ) ⋙ M where
  app i := limit.π ((Functor.curry.obj M).obj (w.obj i.1)) i.2
  naturality _ _ t := (curry_projection M (w.map t.1) t.2).symm

/-- The limit over the orders commutes with the restriction along a functor of index categories. -/
@[expose] def orderPull (w : K' ⥤ K) (R : Type u) [CommRing R] :
    orderLimit K R ⋙ pullDiagram w R ⟶
      pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R ⋙ orderLimit K' R where
  app M := toOrderLimit (pullProjection w R M)
  naturality M M' t := by
    refine NatTrans.ext (funext fun k => limit.hom_ext fun r => ?_)
    refine (pull_left (toOrderLimit_π (pullProjection w R M') k r)
      (limMap_π ((Functor.curry.map t).app (w.obj k)) r)).trans ?_
    exact (pull_right (limMap_π ((Functor.curry.map (Functor.whiskerLeft
      (Functor.prod w (𝟭 ℕ+ᵒᵈ)) t)).app k) r) (toOrderLimit_π (pullProjection w R M) k r)).symm

/-- At every order the map `orderPull` is the identity. -/
theorem orderPull_π (w : K' ⥤ K) (R : Type u) [CommRing R] (M : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) (k : K')
    (r : ℕ+ᵒᵈ) : ((orderPull w R).app M).app k ≫
        limit.π ((Functor.curry.obj (Functor.prod w (𝟭 ℕ+ᵒᵈ) ⋙ M)).obj k) r =
      limit.π ((Functor.curry.obj M).obj (w.obj k)) r :=
  toOrderLimit_π (pullProjection w R M) k r

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)

/-- Restriction of scalars commutes with limits of towers. -/
@[expose] def restrictOrders : (lim : (ℕ+ᵒᵈ ⥤ ModuleCat.{u} S) ⥤ ModuleCat.{u} S) ⋙
      ModuleCat.restrictScalars.{u} σ ≅
    restrictTower σ ⋙ (lim : (ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R) :=
  haveI := CechChange.restrict_preservesOrders σ
  preservesLimitNatIso (ModuleCat.restrictScalars.{u} σ)

/-- The coordinates of `restrictOrders`. -/
theorem restrictOrders_π (P : ℕ+ᵒᵈ ⥤ ModuleCat.{u} S) (r : ℕ+ᵒᵈ) :
    (restrictOrders σ).hom.app P ≫ limit.π (P ⋙ ModuleCat.restrictScalars.{u} σ) r =
      (ModuleCat.restrictScalars.{u} σ).map (limit.π P r) := by
  have := CechChange.restrict_preservesOrders σ
  exact preservesLimitIso_hom_π (ModuleCat.restrictScalars.{u} σ) P r

variable (K) in
/-- Restriction of scalars commutes with the limit over the orders of a diagram. -/
@[expose] def orderRestrict : orderLimit K S ⋙ restrictDiagram σ K ⟶
    restrictDiagram σ (K × ℕ+ᵒᵈ) ⋙ orderLimit K R where
  app M :=
    { app := fun k => (restrictOrders σ).hom.app ((Functor.curry.obj M).obj k)
      naturality := fun _ _ t => (restrictOrders σ).hom.naturality ((Functor.curry.obj M).map t) }
  naturality _ _ t := NatTrans.ext (funext fun k =>
    (restrictOrders σ).hom.naturality ((Functor.curry.map t).app k))

/-- The coordinates of `orderRestrict`. -/
theorem orderRestrict_π (M : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S) (k : K) (r : ℕ+ᵒᵈ) :
    ((orderRestrict K σ).app M).app k ≫
        limit.π ((Functor.curry.obj ((restrictDiagram σ (K × ℕ+ᵒᵈ)).obj M)).obj k) r =
      (ModuleCat.restrictScalars.{u} σ).map (limit.π ((Functor.curry.obj M).obj k) r) :=
  restrictOrders_π σ _ r

end Coordinates

section Acyclic

private theorem acyclic_of_equiv {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D] (T : C ⥤ D)
    [T.IsEquivalence] [T.Additive] (F : C ⥤ E) (G : D ⥤ E) [F.Additive] [G.Additive]
    [PreservesFiniteLimits G] (i : T ⋙ G ≅ F) (M : C) (h : G.rightAcyclic (T.obj M)) :
    F.rightAcyclic M := by
  refine F.le_rightAcyclic (fun M => G.rightAcyclic (T.obj M))
    (fun M => ⟨Injective.under M, ?_, Injective.ι M, inferInstance⟩) ?_ _ h
  · have : Injective (T.obj (Injective.under M)) :=
      T.asEquivalence.symm.toAdjunction.map_injective _ inferInstance
    exact G.rightAcyclic_of_injective _
  · intro L hL h₁ h₂
    obtain ⟨h₃, hm⟩ := (G.rightAcyclic_and_shortExact_map_of_shortExact
      (L.map T) (hL.map_of_exact _)).2.1 h₁ h₂
    exact ⟨h₃, ShortComplex.shortExact_of_iso (L.mapNatIso i) hm⟩

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)

/-- Restriction of scalars carries injective towers to towers which are acyclic for the limit. -/
theorem restrictTower_acyclic (I : ℕ+ᵒᵈ ⥤ ModuleCat.{u} S) (hI : Injective I) :
    (lim : (ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic ((restrictTower σ).obj I) := by
  let d : ULiftHom.{u} ℕ+ᵒᵈ ⥤ ℕ+ᵒᵈ := ULiftHom.down
  have hd : d.IsEquivalence := (ULiftHom.equiv (C := ℕ+ᵒᵈ)).symm.isEquivalence_functor
  let T (R : Type u) [CommRing R] := (Functor.whiskeringLeft _ _ (ModuleCat.{u} R)).obj d
  have hT : Injective ((T S).obj I) :=
    (T S).asEquivalence.symm.toAdjunction.map_injective I hI
  exact acyclic_of_equiv (T R) lim lim (Functor.Initial.limIso d) _
    (limit_restrict_acyclic R S σ (ULiftHom.{u} ℕ+ᵒᵈ) ((T S).obj I) hT)

/-- Restriction of scalars commutes with the derived limit over the orders. On complexes the map is
fixed by the derived units, see `ordersRestrict_Q` and `restrictDerived_unit`. -/
@[expose] def ordersRestrict :
    (restrictTower σ).mapDerivedCategoryPlus ⋙ derivedOrders R ⟶
      derivedOrders S ⋙ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus :=
  restrictPlus (lim : (ℕ+ᵒᵈ ⥤ ModuleCat.{u} S) ⥤ ModuleCat.{u} S)
    (lim : (ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R) (restrictTower σ)
    (ModuleCat.restrictScalars.{u} σ) (restrictOrders σ) (restrictTower_acyclic σ)

end Acyclic

section Exchange

variable (K : Type v) [Category.{u} K] (R : Type u) [CommRing R]

/-- The limit over the orders carries injective diagrams to injective diagrams. -/
theorem orderLimit_injective (M : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) (hM : Injective M) :
    Injective ((orderLimit K R).obj M) :=
  ((constLimAdj (J := ℕ+ᵒᵈ) (C := ModuleCat.{u} R)).whiskerRight K).map_injective _
    (Functor.currying.symm.functor.injective_obj M)

variable [EssentiallySmall.{u} K]

/-- The limit over the charts carries injective diagrams to injective towers. -/
theorem chartLimit_injective (M : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) (hM : Injective M) :
    Injective ((chartLimit K R).obj M) := by
  have := towerRows_injectives K R
  exact ((constLimAdj (J := K) (C := ModuleCat.{u} R)).whiskerRight ℕ+ᵒᵈ).map_injective _
    ((towerRows K R).injective_obj M)

private theorem order_acyclic (M : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) (hM : Injective M) :
    (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic ((orderLimit K R).obj M) := by
  have := orderLimit_injective K R M hM
  exact Functor.rightAcyclic_of_injective lim _

private theorem chart_acyclic (M : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) (hM : Injective M) :
    (lim : (ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic ((chartLimit K R).obj M) := by
  have := chartLimit_injective K R M hM
  exact Functor.rightAcyclic_of_injective lim _

/-- The map from the derived limit over the charts of a limit over the orders to the derived limit over
the orders of the derived tower. -/
@[expose] def exchangeTower : (orderLimit K R).mapCochainComplexPlus ⋙ Plus.Q ⋙ derivedLimit R K ⟶
    Plus.Q ⋙ derivedTower K R ⋙ derivedOrders R :=
  exchangeUnit (orderLimit K R) lim (chartLimit K R) lim (exchangeLimits R K).symm
    (fun M hM => by
      have := orderLimit_injective K R M hM
      exact Functor.rightAcyclic_of_injective lim _)

/-- The map `exchangeTower` is an isomorphism if the transition maps in the orders are surjective. -/
theorem exchangeTower_isIso (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R))
    (h : SurjectiveOrders L) : IsIso ((exchangeTower K R).app L) :=
  exchangeUnit_isIso (orderLimit K R) lim (chartLimit K R) lim (exchangeLimits R K).symm
    (order_acyclic K R) (chart_acyclic K R) L (orderLimit_unit_isIso L h)

end Exchange

end Masullo.PartII.Chapter3.EtaleMixed.SpecialTower
