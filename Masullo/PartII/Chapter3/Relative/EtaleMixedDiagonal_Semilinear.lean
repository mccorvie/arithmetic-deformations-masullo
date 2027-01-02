module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_RestrictLimit
import Masullo.PartII.Chapter2.Globalisation.CupProducts
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# Čech diagrams over a changing base ring

The totalizations of Complete, Part II, Definition II.3.5.2.1, p. 187 are complexes over the ring
`D_c`, which changes with the base chart `c`. This file contains the general constructions.

* `algebraOver`: a diagram of `A`-algebras with compatible maps from `B` is a diagram of `B`-algebras.
* `CechChange`: a change of base ring, of the index category and of the diagram.
* `CechChange.cochains`: the map of Čech diagrams given by a `CechChange`. In every degree it is the
  limit of the given ring maps (`CechChange.completed_π`).
* `CechChange.derived`: the map of derived limits of totalizations.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open CategoryTheory CategoryTheory.Limits
open Masullo.Foundations.ChartSite

universe u v

variable {A : Type u} [CommRing A]

section Over

variable {I : Type*} [Category* I]

/-- Compatible maps from an algebra `B` to the values of a diagram of algebras. -/
structure BaseCone (B : CommAlgCat.{u} A) (F : I ⥤ CommAlgCat.{u} A) where
  /-- The map to the value at `i`. -/
  app (i : I) : B ⟶ F.obj i
  /-- The maps are compatible. -/
  w {i j : I} (s : i ⟶ j) : app i ≫ F.map s = app j

variable {B : CommAlgCat.{u} A} {F : I ⥤ CommAlgCat.{u} A}

/-- The algebra structure over `B` of the value at `i`. -/
@[expose] def BaseCone.algebra (c : BaseCone B F) (i : I) : CommAlgCat.{u} B :=
  letI := (c.app i).hom.toRingHom.toAlgebra
  CommAlgCat.of B (F.obj i)

/-- A diagram of `A`-algebras with compatible maps from an `A`-algebra `B` is a diagram of
`B`-algebras. -/
@[expose] def algebraOver (c : BaseCone B F) : I ⥤ CommAlgCat.{u} B where
  obj i := c.algebra i
  map {i j} s :=
    letI := (c.app i).hom.toRingHom.toAlgebra
    letI := (c.app j).hom.toRingHom.toAlgebra
    CommAlgCat.ofHom (R := B) (X := F.obj i) (Y := F.obj j)
      { toRingHom := (F.map s).hom.toRingHom
        commutes' := fun b => ConcreteCategory.congr_hom (c.w s) b }
  map_id i := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom (F.map_id i) x)
  map_comp s t := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom (F.map_comp s t) x)

/-- The maps of `algebraOver` are the given ones. -/
theorem algebraOver_map_apply (c : BaseCone B F) {i j : I} (s : i ⟶ j) (x : F.obj i) :
    (show F.obj j from ((algebraOver c).map s).hom (show (algebraOver c).obj i from x)) =
      (F.map s).hom x := by rfl

/-- The structure map of `algebraOver` is the given one. -/
theorem algebraOver_algebraMap (c : BaseCone B F) (i : I) (b : B) :
    (show F.obj i from algebraMap B ((algebraOver c).obj i) b) = (c.app i).hom b := by rfl

end Over

section Limit

variable {J : Type} [Category.{0} J] {B : CommAlgCat.{u} A} {P : J ⥤ CommAlgCat.{u} A}

/-- The `B`-algebra `lim P` for a map `B → lim P`. -/
@[expose] def limitAlgebra (β : B ⟶ limit P) : CommAlgCat.{u} B :=
  letI := β.hom.toRingHom.toAlgebra
  CommAlgCat.of B ↑(limit P)

/-- The diagram of `B`-modules underlying a diagram of algebras with compatible maps from `B`. -/
@[expose] def baseModules (c : BaseCone B P) : J ⥤ ModuleCat.{u} B :=
  algebraOver c ⋙ forget₂ (CommAlgCat.{u} B) (AlgCat.{u} B) ⋙ forget₂ _ (ModuleCat.{u} B)

/-- The projections of the limit of algebras as maps of `B`-modules. -/
@[expose] def limitModuleCone (c : BaseCone B P) (β : B ⟶ limit P)
    (h : ∀ j, β ≫ limit.π P j = c.app j) : Cone (baseModules c) where
  pt := ModuleCat.of B (limitAlgebra β)
  π :=
    { app := fun j => ModuleCat.ofHom (X := ModuleCat.of B (limitAlgebra β))
        (Y := (baseModules c).obj j)
        { toFun := fun x => (limit.π P j).hom (show ↑(limit P) from x)
          map_add' := fun x y => map_add (limit.π P j).hom (show ↑(limit P) from x) y
          map_smul' := fun b x => (map_mul (limit.π P j).hom (β.hom b) x).trans
            (congrArg (· * (limit.π P j).hom (show ↑(limit P) from x))
              (ConcreteCategory.congr_hom (h j) b)) }
      naturality := fun _ _ s => ModuleCat.hom_ext (LinearMap.ext fun x =>
        (ConcreteCategory.congr_hom (limit.w P s) (show ↑(limit P) from x)).symm) }

/-- The comparison of the limit of algebras, as a `B`-module, with the limit of the underlying
`B`-modules. -/
@[expose] def limitModuleMap (c : BaseCone B P) (β : B ⟶ limit P)
    (h : ∀ j, β ≫ limit.π P j = c.app j) :
    ModuleCat.of B (limitAlgebra β) ⟶ limit (baseModules c) :=
  limit.lift (baseModules c) (limitModuleCone c β h)

/-- The coordinates of `limitModuleMap`. -/
theorem limitModuleMap_π (c : BaseCone B P) (β : B ⟶ limit P)
    (h : ∀ j, β ≫ limit.π P j = c.app j) (j : J) (x : limitAlgebra β) :
    (limit.π (baseModules c) j).hom ((limitModuleMap c β h).hom x) =
      ((limitModuleCone c β h).π.app j).hom x :=
  ConcreteCategory.congr_hom (limit.lift_π (limitModuleCone c β h) j) x

private theorem preserve : PreservesLimitsOfShape J (forget (CommAlgCat.{u} A)) :=
  inferInstanceAs (PreservesLimitsOfShape J
    ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙ Under.forget _ ⋙ forget CommRingCat.{u}))

/-- The limit of algebras is the limit of the underlying modules. -/
theorem limitModuleMap_bijective (c : BaseCone B P) (β : B ⟶ limit P)
    (h : ∀ j, β ≫ limit.π P j = c.app j) : Function.Bijective (limitModuleMap c β h).hom := by
  have := preserve (A := A) (J := J)
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · refine Concrete.limit_ext P (show ↑(limit P) from x) (show ↑(limit P) from y) fun j => ?_
    exact (limitModuleMap_π c β h j x).symm.trans
      ((congrArg (limit.π (baseModules c) j).hom hxy).trans (limitModuleMap_π c β h j y))
  · let e := Types.isLimitEquivSections
      (isLimitOfPreserves (forget (CommAlgCat.{u} A)) (limit.isLimit P))
    let t : (P ⋙ forget (CommAlgCat.{u} A)).sections :=
      ⟨fun j => (show ↑(P.obj j) from (limit.π (baseModules c) j).hom y), fun {i j} s =>
        ConcreteCategory.congr_hom (limit.w (baseModules c) s) y⟩
    let x : ↑(limit P) := e.symm t
    have hx (j : J) : (limit.π P j).hom x = t.val j := Types.isLimitEquivSections_symm_apply
      (isLimitOfPreserves (forget (CommAlgCat.{u} A)) (limit.isLimit P)) t j
    exact ⟨x, Concrete.limit_ext (baseModules c) _ _ fun j =>
      (limitModuleMap_π c β h j x).trans (hx j)⟩

end Limit

section Cochains

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
variable {K K' : Type*} [Category* K] [Category* K'] {w : K' ⥤ K}
variable {F : K ⥤ CosimplicialObject (ModuleCat.{u} R)}
variable {F' : K' ⥤ CosimplicialObject (ModuleCat.{u} S)}

/-- Restriction of scalars of cosimplicial modules. -/
@[expose] def restrictCosimplicial :
    CosimplicialObject (ModuleCat.{u} S) ⥤ CosimplicialObject (ModuleCat.{u} R) :=
  (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars.{u} σ)

/-- Restriction of scalars does not change the normalized cochains. -/
theorem restrict_norm (M : CosimplicialObject (ModuleCat.{u} S)) (a : ℕ)
    (x : M.obj (.mk a))
    (h : x ∈ cosimplicialNormSubmodule ((restrictCosimplicial σ).obj M) a) :
    x ∈ cosimplicialNormSubmodule M a := by
  cases a with
  | zero => exact Submodule.mem_top
  | succ a =>
    exact (mem_cosimplicialNormSubmodule_succ M a x).2
      ((mem_cosimplicialNormSubmodule_succ ((restrictCosimplicial σ).obj M) a x).1 h)

private theorem coface_apply {T : Type u} [CommRing T] (M : CosimplicialObject (ModuleCat.{u} T))
    (a : ℕ) (x : M.obj (.mk a)) : cosimplicialCofaceSum M a x =
      ∑ i : Fin (a + 2), ((-1 : ℤ) ^ i.val) • (M.map (SimplexCategory.δ i)).hom x := by
  simp only [cosimplicialCofaceSum, LinearMap.sum_apply, LinearMap.smul_apply]

private theorem restrict_coface (M : CosimplicialObject (ModuleCat.{u} S)) (a : ℕ)
    (x : M.obj (.mk a)) :
    (show M.obj (.mk (a + 1)) from cosimplicialCofaceSum ((restrictCosimplicial σ).obj M) a x) =
      cosimplicialCofaceSum M a x :=
  (coface_apply ((restrictCosimplicial σ).obj M) a x).trans (coface_apply M a x).symm

variable {σ}

/-- A map of normalized cochains over a change of scalars, in one degree. -/
@[expose] def semilinearDegree {M : CosimplicialObject (ModuleCat.{u} R)}
    {M' : CosimplicialObject (ModuleCat.{u} S)} (t : M ⟶ (restrictCosimplicial σ).obj M') (a : ℕ) :
    ModuleCat.of R (cosimplicialNormSubmodule M a) ⟶
      (ModuleCat.restrictScalars.{u} σ).obj (ModuleCat.of S (cosimplicialNormSubmodule M' a)) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars.{u} σ).obj
      (ModuleCat.of S (cosimplicialNormSubmodule M' a)))
    { toFun := fun x => (⟨(t.app (.mk a)).hom x.val,
        restrict_norm σ M' a _ (normMap_mem t a x.val x.property)⟩ :
          cosimplicialNormSubmodule M' a)
      map_add' := fun x y => Subtype.ext ((t.app (.mk a)).hom.map_add x.val y.val)
      map_smul' := fun r x => Subtype.ext ((t.app (.mk a)).hom.map_smul r x.val) }

/-- A map of normalized cochains over a change of scalars and of the index category. -/
@[expose] def semilinearCochains (t : w ⋙ F ⟶ F' ⋙ restrictCosimplicial σ) :
    (((Functor.whiskeringLeft _ _ _).obj w).mapHomologicalComplex (.up ℕ)).obj
        (normalizedCochains F) ⟶
      (((Functor.whiskeringRight _ _ _).obj
        (ModuleCat.restrictScalars.{u} σ)).mapHomologicalComplex (.up ℕ)).obj
          (normalizedCochains F') where
  f a :=
    { app := fun c => semilinearDegree (t.app c) a
      naturality := fun _ _ s => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (NatTrans.congr_app (t.naturality s) (.mk a)) x.val)) }
  comm' a b h := by
    obtain rfl : a + 1 = b := h
    refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_))
    let x' : cosimplicialNormSubmodule (F.obj (w.obj c)) a := x
    let y : cosimplicialNormSubmodule (F'.obj c) a := (semilinearDegree (t.app c) a).hom x'
    exact (Masullo.PartII.Chapter2.normalizedCochains_d F' c a y).trans
      ((restrict_coface σ (F'.obj c) a y.val).symm.trans
        ((normMap_cofaceSum (t.app c) a x'.val).symm.trans
          (congrArg ((t.app c).app (.mk (a + 1))).hom
            (Masullo.PartII.Chapter2.normalizedCochains_d F (w.obj c) a x').symm)))

end Cochains

section Change

variable {K K' : Type v} [Category.{u} K] [Category.{u} K']
variable {B B' : CommAlgCat.{u} A}
variable {F : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {F' : (K' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}

/-- A change of the base ring `B → B'`, of the index category `K' ⥤ K`, and of the diagram of
algebras, which respects the structure maps. -/
structure CechChange (c : BaseCone B F) (c' : BaseCone B' F') where
  /-- The map of base rings. -/
  scalars : B ⟶ B'
  /-- The functor of index categories. -/
  index : K' ⥤ K
  /-- The maps of algebras. -/
  map : Functor.prod (Functor.prod index (𝟭 _)) (𝟭 _) ⋙ F ⟶ F'
  /-- The maps of algebras respect the structure maps. -/
  structure_map : ∀ i : (K' × SimplexCategory) × ℕ+ᵒᵈ, c.app ((index.obj i.1.1, i.1.2), i.2) ≫ map.app i = scalars ≫ c'.app i

namespace CechChange

variable {c : BaseCone B F} {c' : BaseCone B' F'}
variable (s : CechChange c c')

/-- The ring homomorphism of base rings. -/
@[expose] def ringHom : B →+* B' := s.scalars.hom.toRingHom

/-- The maps of algebras as maps of modules over the base ring `B`. -/
@[expose] def levels : Functor.prod (Functor.prod s.index (𝟭 _)) (𝟭 _) ⋙
    levelModules (algebraOver c) ⟶
      levelModules (algebraOver c') ⋙ ModuleCat.restrictScalars.{u} s.ringHom where
  app i := ModuleCat.ofHom
    (X := (levelModules (algebraOver c)).obj ((s.index.obj i.1.1, i.1.2), i.2))
    (Y := (ModuleCat.restrictScalars.{u} s.ringHom).obj ((levelModules (algebraOver c')).obj i))
    { toFun := fun x => (s.map.app i).hom x
      map_add' := fun x y => map_add (s.map.app i).hom x y
      map_smul' := fun b x => (map_mul (s.map.app i).hom _ _).trans
        (congrArg (· * (s.map.app i).hom x) (ConcreteCategory.congr_hom (s.structure_map i) b)) }
  naturality _ _ t := ModuleCat.hom_ext (LinearMap.ext fun x =>
    ConcreteCategory.congr_hom (s.map.naturality t) x)

/-- Restriction of scalars preserves limits over the orders `r`. -/
theorem restrict_preservesOrders {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S) :
    PreservesLimitsOfShape ℕ+ᵒᵈ (ModuleCat.restrictScalars.{u} σ) := by
  have : PreservesLimitsOfSize.{u, u} (ModuleCat.restrictScalars.{u} σ) :=
    (ModuleCat.extendRestrictScalarsAdj.{u} σ).rightAdjoint_preservesLimits
  have := preservesSmallestLimits_of_preservesLimits (ModuleCat.restrictScalars.{u} σ)
  infer_instance

/-- The maps of algebras for a fixed chart and a fixed simplicial degree. -/
@[expose] def orders (i : K' × SimplexCategory) :
    (Functor.curry.obj (levelModules (algebraOver c))).obj (s.index.obj i.1, i.2) ⟶
      (Functor.curry.obj (levelModules (algebraOver c'))).obj i ⋙
        ModuleCat.restrictScalars.{u} s.ringHom where
  app r := s.levels.app (i, r)
  naturality r r' t :=
    (congrArg (fun z => (levelModules (algebraOver c)).map z ≫ s.levels.app (i, r'))
      (Prod.ext (Prod.ext (s.index.map_id i.1) rfl) rfl :
        (Functor.prod (Functor.prod s.index (𝟭 _)) (𝟭 _)).map ((𝟙 i, t) : (i, r) ⟶ (i, r')) =
          (𝟙 _, t))).symm.trans (s.levels.naturality ((𝟙 i, t) : (i, r) ⟶ (i, r')))

/-- The map of the limits over `r` for a fixed chart and a fixed simplicial degree. -/
@[expose] def limitApp (i : K' × SimplexCategory) :
    limit ((Functor.curry.obj (levelModules (algebraOver c))).obj (s.index.obj i.1, i.2)) ⟶
      (ModuleCat.restrictScalars.{u} s.ringHom).obj
        (limit ((Functor.curry.obj (levelModules (algebraOver c'))).obj i)) :=
  haveI := restrict_preservesOrders s.ringHom
  limMap (s.orders i) ≫ (preservesLimitIso (ModuleCat.restrictScalars.{u} s.ringHom) _).inv

/-- At every order `r` the map `limitApp` is the given one. -/
theorem limitApp_π (i : K' × SimplexCategory) (r : ℕ+ᵒᵈ) :
    s.limitApp i ≫ (ModuleCat.restrictScalars.{u} s.ringHom).map
        (limit.π ((Functor.curry.obj (levelModules (algebraOver c'))).obj i) r) =
      limit.π ((Functor.curry.obj (levelModules (algebraOver c))).obj (s.index.obj i.1, i.2)) r ≫
        s.levels.app (i, r) := by
  have := restrict_preservesOrders s.ringHom
  refine (Category.assoc _ _ _).trans ((congrArg (limMap (s.orders i) ≫ ·)
    (preservesLimitIso_inv_π (ModuleCat.restrictScalars.{u} s.ringHom) _ r)).trans ?_)
  exact limMap_π _ _

private theorem restrict_limit_ext {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    (P : ℕ+ᵒᵈ ⥤ ModuleCat.{u} S) {M : ModuleCat.{u} R}
    {a b : M ⟶ (ModuleCat.restrictScalars.{u} σ).obj (limit P)}
    (h : ∀ r, a ≫ (ModuleCat.restrictScalars.{u} σ).map (limit.π P r) =
      b ≫ (ModuleCat.restrictScalars.{u} σ).map (limit.π P r)) : a = b := by
  have := restrict_preservesOrders σ
  exact (isLimitOfPreserves (ModuleCat.restrictScalars.{u} σ) (limit.isLimit P)).hom_ext h

private theorem square_paste {D : Type*} [Category* D] {a b x y p q m n : D} (g : a ⟶ b)
    (f : b ⟶ y) (f' : a ⟶ x) (g' : x ⟶ y) (π₁ : y ⟶ n) (π₂ : b ⟶ q) (l : q ⟶ n) (π₃ : a ⟶ p)
    (k : p ⟶ q) (π₄ : x ⟶ m) (l' : p ⟶ m) (k' : m ⟶ n) (h₁ : f ≫ π₁ = π₂ ≫ l)
    (h₂ : g ≫ π₂ = π₃ ≫ k) (h₃ : f' ≫ π₄ = π₃ ≫ l') (h₄ : g' ≫ π₁ = π₄ ≫ k')
    (h₅ : k ≫ l = l' ≫ k') : (g ≫ f) ≫ π₁ = (f' ≫ g') ≫ π₁ := by
  rw [Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc, h₅, Category.assoc, h₄,
    ← Category.assoc f', h₃, Category.assoc]

/-- The map of the limits over `r`, for all charts and all simplicial degrees. -/
@[expose] def limitMap : Functor.prod s.index (𝟭 _) ⋙
    (Functor.curry.obj (levelModules (algebraOver c)) ⋙ lim) ⟶
      (Functor.curry.obj (levelModules (algebraOver c')) ⋙ lim) ⋙
        ModuleCat.restrictScalars.{u} s.ringHom where
  app i := s.limitApp i
  naturality i j t := by
    refine restrict_limit_ext _ _ fun r => ?_
    refine square_paste _ _ _ _ _ _ _ _ _ _ _ _ (s.limitApp_π j r) (limMap_π _ _)
      (s.limitApp_π i r) ?_ (s.levels.naturality ((t, 𝟙 r) : (i, r) ⟶ (j, r)))
    exact ((ModuleCat.restrictScalars.{u} s.ringHom).map_comp _ _).symm.trans
      ((congrArg (ModuleCat.restrictScalars.{u} s.ringHom).map (limMap_π _ _)).trans
        ((ModuleCat.restrictScalars.{u} s.ringHom).map_comp _ _))

/-- The map of the completed cosimplicial modules. -/
@[expose] def completed : s.index ⋙ completedLevels (algebraOver c) ⟶
    completedLevels (algebraOver c') ⋙ restrictCosimplicial s.ringHom where
  app i :=
    { app := fun b => s.limitApp (i, b)
      naturality := fun b b' t =>
        (congrArg (fun z => (Functor.curry.obj (levelModules (algebraOver c)) ⋙ lim).map z ≫
          s.limitApp (i, b')) (Prod.ext (s.index.map_id i) rfl :
            (Functor.prod s.index (𝟭 _)).map ((𝟙 i, t) : (i, b) ⟶ (i, b')) = (𝟙 _, t))).symm.trans
          (s.limitMap.naturality ((𝟙 i, t) : (i, b) ⟶ (i, b'))) }
  naturality i i' t := by
    refine NatTrans.ext (funext fun b => ?_)
    exact s.limitMap.naturality ((t, 𝟙 b) : (i, b) ⟶ (i', b))

/-- At every order `r` the map `completed` is the given map of algebras. -/
theorem completed_π (i : K') (b : SimplexCategory) (r : ℕ+ᵒᵈ) :
    (s.completed.app i).app b ≫ (ModuleCat.restrictScalars.{u} s.ringHom).map
        (limit.π ((Functor.curry.obj (levelModules (algebraOver c'))).obj (i, b)) r) =
      limit.π ((Functor.curry.obj (levelModules (algebraOver c))).obj (s.index.obj i, b)) r ≫
        s.levels.app ((i, b), r) :=
  s.limitApp_π (i, b) r

/-- The map of Čech diagrams of totalizations. -/
@[expose] def cochains :
    (pullDiagram s.index B).mapCochainComplexPlus.obj (cechDiagram (algebraOver c)) ⟶
    (restrictDiagram s.ringHom K').mapCochainComplexPlus.obj (cechDiagram (algebraOver c')) :=
  ObjectProperty.homMk
    ((HomologicalComplex.mapHomologicalComplexExtendIso (pullDiagram s.index B)
        (normalizedCochains (completedLevels (algebraOver c))) ComplexShape.embeddingUpNat).inv ≫
      HomologicalComplex.extendMap (semilinearCochains s.completed) ComplexShape.embeddingUpNat ≫
      (HomologicalComplex.mapHomologicalComplexExtendIso (restrictDiagram s.ringHom K')
        (normalizedCochains (completedLevels (algebraOver c'))) ComplexShape.embeddingUpNat).hom)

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

private theorem project_paste {E : Type*} [Category* E] {a b x y z w m n : E} (e : a ⟶ b)
    (d : b ⟶ x) (i : x ⟶ y) (j : y ⟶ x) (q : x ⟶ z) (π₁ : z ⟶ w) (p : b ⟶ m) (t : m ⟶ z)
    (π₂ : m ⟶ n) (l : n ⟶ w) (h₁ : i ≫ j = 𝟙 x) (h₂ : d ≫ q = p ≫ t) (h₃ : t ≫ π₁ = π₂ ≫ l) :
    (e ≫ d ≫ i) ≫ j ≫ q ≫ π₁ = (e ≫ p ≫ π₂) ≫ l := by
  rw [Category.assoc, Category.assoc, ← Category.assoc i, h₁, Category.id_comp,
    ← Category.assoc d, h₂, Category.assoc, h₃, Category.assoc, Category.assoc]

/-- In the simplicial degree `b` and at the order `r` the map of Čech diagrams is the given map of
algebras. -/
theorem cochains_project (i : K') (b : ℕ) (r : ℕ+ᵒᵈ) :
    (s.cochains.hom.f (b : ℤ)).app i ≫ (ModuleCat.restrictScalars.{u} s.ringHom).map
        (projectDegree (algebraOver c') i b r) =
      projectDegree (algebraOver c) (s.index.obj i) b r ≫ s.levels.app ((i, .mk b), r) := by
  let U := ModuleCat.restrictScalars.{u} s.ringHom
  let X := (normalizedCochains (completedLevels (algebraOver c'))).extendXIso
    ComplexShape.embeddingUpNat (i := b) (i' := (b : ℤ)) rfl
  have h := NatTrans.congr_app (extend_f (pullDiagram s.index B) (restrictDiagram s.ringHom K') _ _
    (semilinearCochains s.completed) b) i
  refine (congrArg (· ≫ _) h).trans ((congrArg (_ ≫ ·) ((U.map_comp _ _).trans
    (congrArg (_ ≫ ·) (U.map_comp _ _)))).trans ?_)
  refine project_paste _ _ _ _ _ _ _ _ _ _ ?_ ?_ (s.completed_π i (.mk b) r)
  · exact (U.map_comp _ _).symm.trans ((congrArg U.map
      (NatTrans.congr_app X.inv_hom_id i)).trans (U.map_id _))
  · exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

variable [EssentiallySmall.{u} K] [EssentiallySmall.{u} K']

attribute [local instance] HasDerivedCategory.standard

/-- The map of derived limits of totalizations over the change of base ring. -/
@[expose] def derived :
    (derivedLimit B K).obj (DerivedCategory.Plus.Q.obj (cechDiagram (algebraOver c))) ⟶
      (ModuleCat.restrictScalars.{u} s.ringHom).mapDerivedCategoryPlus.obj
        ((derivedLimit B' K').obj (DerivedCategory.Plus.Q.obj (cechDiagram (algebraOver c')))) :=
  derivedChange s.cochains

/-- On complexes of limits the map `derived` is the restriction of compatible families along the
functor of index categories, followed by the map `cochains`. This determines its direction. -/
theorem derived_unit :
    (lim : (K ⥤ ModuleCat.{u} B) ⥤ _).rightDerivedFunctorPlusUnit.app
        (cechDiagram (algebraOver c)) ≫ s.derived =
      DerivedCategory.Plus.Q.map
          ((Masullo.PartII.Chapter2.limitRestriction s.index).mapCochainComplexPlus.app
              (cechDiagram (algebraOver c)) ≫
            (lim : (K' ⥤ ModuleCat.{u} B) ⥤ _).mapCochainComplexPlus.map s.cochains ≫
              (restrictLim s.ringHom K').inv.mapCochainComplexPlus.app
                (cechDiagram (algebraOver c'))) ≫
        (Masullo.Foundations.PrismaticSite.plusFactors
            (ModuleCat.restrictScalars.{u} s.ringHom)).inv.app
              ((lim : (K' ⥤ ModuleCat.{u} B') ⥤ _).mapCochainComplexPlus.obj
                (cechDiagram (algebraOver c'))) ≫
          (ModuleCat.restrictScalars.{u} s.ringHom).mapDerivedCategoryPlus.map
            ((lim : (K' ⥤ ModuleCat.{u} B') ⥤ _).rightDerivedFunctorPlusUnit.app
              (cechDiagram (algebraOver c'))) :=
  derivedChange_unit s.cochains

end CechChange

end Change

end Masullo.PartII.Chapter3.EtaleMixed
