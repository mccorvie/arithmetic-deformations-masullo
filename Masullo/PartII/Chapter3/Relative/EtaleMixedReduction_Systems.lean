module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_Totalization

/-!
# Systems of levels on the mixed diagonal

Complete, Part II, Definition II.3.5.2.1, p. 187, and the proof of Theorem II.3.5.2.2, p. 189. The
complex of the mixed diagonals and its special fibre are formed in the same way from two functors:
the rings of the base charts and the rings of the mixed charts, at all orders. A `LevelSystem`
consists of two such functors and the structure map between them.

* `LevelSystem.complex`: the complex `Rlim_{(W,Q)} Tot_b lim_r` of a system over the ring
  `LevelSystem.ring` of the base chart.
* `LevelSystem.baseChange`: the map for `c → c'`, for all substitutions of the base chart.
* `LevelSystem.Hom`, `LevelSystem.Hom.derived`: a map of systems gives maps of the complexes for
  all `c`. On every ring it is the limit of the given maps.
* `mixedSystem`: the system of Definition II.3.5.2.1. Its complexes and base change maps are
  `relativeComplex` and `relativeBaseChange`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2 Masullo.Foundations.ChartSite
open scoped CategoryTheory.Prod

universe u

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}

/-- Rings for the base charts and for the mixed charts at all orders, with the structure map between
them, functorially in all data. -/
structure LevelSystem (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (f : X ⟶ Y) where
  /-- The rings of the base charts. -/
  base : (Chart g × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A
  /-- The rings of the mixed charts. -/
  total : ((MixedChart g f × SimplexCategory) × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A
  /-- The structure map. -/
  str : Functor.prod (baseIndex g f) (𝟭 _) ⋙ base ⟶ total

variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}

namespace LevelSystem

variable (S : LevelSystem g f)

/-- The limits over the orders of the rings of the base charts. -/
@[expose] def baseLimit : Chart g × SimplexCategory ⥤ CommAlgCat.{u} A :=
  Functor.curry.obj S.base ⋙ lim

/-- The limits over the orders of the rings of the mixed charts. -/
@[expose] def totalLimit : (MixedChart g f × SimplexCategory) × SimplexCategory ⥤ CommAlgCat.{u} A :=
  Functor.curry.obj S.total ⋙ lim

/-- The structure map on the limits. -/
@[expose] def strLimit : baseIndex g f ⋙ S.baseLimit ⟶ S.totalLimit :=
  Functor.whiskerRight (Functor.curry.map S.str) lim

/-- The ring of the base chart `c = (U, V, a)`. -/
@[expose] def ring (C : Chart g) (a : SimplexCategory) : CommAlgCat.{u} A := S.baseLimit.obj (C, a)

/-- The ring of the mixed chart `(U, V; W, Q)` in the degrees `a`, `b`. -/
@[expose] def mixed (M : MixedChart g f) (a b : SimplexCategory) : CommAlgCat.{u} A :=
  S.totalLimit.obj ((M, a), b)

/-- The structure map from the ring of the base chart to the ring of the mixed chart. -/
@[expose] def strMap (M : MixedChart g f) (a b : SimplexCategory) : S.ring M.base a ⟶ S.mixed M a b :=
  S.strLimit.app ((M, a), b)

/-- The projection to the order `r`. -/
@[expose] def proj (M : MixedChart g f) (a b : SimplexCategory) (r : ℕ+ᵒᵈ) :
    S.mixed M a b ⟶ S.total.obj (((M, a), b), r) :=
  limit.π ((Functor.curry.obj S.total).obj ((M, a), b)) r

/-- The projection of the ring of the base chart to the order `r`. -/
@[expose] def baseProj (C : Chart g) (a : SimplexCategory) (r : ℕ+ᵒᵈ) :
    S.ring C a ⟶ S.base.obj ((C, a), r) :=
  limit.π ((Functor.curry.obj S.base).obj (C, a)) r

/-- At every order the structure map is the given one. -/
theorem strMap_proj (M : MixedChart g f) (a b : SimplexCategory) (r : ℕ+ᵒᵈ) :
    S.strMap M a b ≫ S.proj M a b r = S.baseProj M.base a r ≫ S.str.app (((M, a), b), r) :=
  limMap_π ((Functor.curry.map S.str).app ((M, a), b)) r

variable {C D : Chart g} {a a' b b' : SimplexCategory}

/-- The map of the rings of the base charts for `c → c'`. -/
@[expose] def ringMap (t : C ⟶ D) (θ : a ⟶ a') : S.ring C a ⟶ S.ring D a' :=
  S.baseLimit.map (t ×ₘ θ)

/-- The structure map is natural in all substitutions. -/
theorem strMap_naturality {M M' : MixedChart g f} (s : M ⟶ M') (θ : a ⟶ a') (η : b ⟶ b') :
    S.ringMap s.base θ ≫ S.strMap M' a' b' =
      S.strMap M a b ≫ S.totalLimit.map ((s ×ₘ θ) ×ₘ η) :=
  S.strLimit.naturality ((s ×ₘ θ) ×ₘ η)

/-- The structure map is invariant under the restriction of fibre charts over a fixed base chart. -/
theorem strMap_restrict (a : SimplexCategory) {W W' : Chart (fibreStructure f C)} (h : W ⟶ W')
    (η : b ⟶ b') : S.strMap ⟨C, W⟩ a b ≫ S.totalLimit.map ((fibreIndex f C a).map h ×ₘ η) =
      S.strMap ⟨C, W'⟩ a b' :=
  (S.strMap_naturality ((fibreInclusion f C).map h) (𝟙 a) η).symm.trans
    ((congrArg (· ≫ S.strMap ⟨C, W'⟩ a b') (S.baseLimit.map_id (C, a))).trans (Category.id_comp _))

variable (C a)

/-- The rings of the mixed charts over a fixed base chart. -/
@[expose] def levels : (Chart (fibreStructure f C) × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A :=
  Functor.prod (Functor.prod (fibreIndex f C a) (𝟭 _)) (𝟭 _) ⋙ S.total

/-- The structure maps from the ring of the base chart, at all orders. -/
@[expose] def cone : BaseCone (S.ring C a) (S.levels C a) where
  app i := S.strMap ⟨C, i.1.1⟩ a i.1.2 ≫ S.proj ⟨C, i.1.1⟩ a i.1.2 i.2
  w {i j} s := (Category.assoc _ _ _).trans ((congrArg (S.strMap ⟨C, i.1.1⟩ a i.1.2 ≫ ·)
    (curry_projection S.total ((fibreIndex f C a).map s.1.1 ×ₘ s.1.2) s.2)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.proj ⟨C, j.1.1⟩ a j.1.2 j.2)
        (S.strMap_restrict a s.1.1 s.1.2))))

/-- The diagram of totalizations `(W, Q) ↦ Tot_b lim_r`. -/
@[expose] def totalization :
    CochainComplex.Plus (Chart (fibreStructure f C) ⥤ ModuleCat.{u} (S.ring C a)) :=
  cechDiagram (algebraOver (S.cone C a))

/-- The complex `Rlim_{(W,Q)} Tot_b lim_r` of a system for the base chart `c = (U, V, a)`. -/
@[expose] def complex : DerivedCategory.Plus (ModuleCat.{u} (S.ring C a)) :=
  (Foundations.ChartSite.derivedLimit (S.ring C a) (Chart (fibreStructure f C))).obj
    (DerivedCategory.Plus.Q.obj (S.totalization C a))

variable {C a}

/-- The change of Čech data for `c → c'`. A chart of `X_{U'}` is regarded as a chart of `X_U` with the
same list of generators. -/
@[expose] def baseChangeData (t : C ⟶ D) (θ : a ⟶ a') : CechChange (S.cone C a) (S.cone D a') where
  scalars := S.ringMap t θ
  index := transport f t
  map :=
    { app := fun i => S.total.map ((((transportLift f t).app i.1.1 ×ₘ θ) ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2)
      naturality := fun _ _ s => (S.total.map_comp _ _).symm.trans
        ((congrArg S.total.map (Prod.ext (Prod.ext (Prod.ext
          ((transportLift f t).naturality s.1.1)
          ((Category.id_comp θ).trans (Category.comp_id θ).symm))
          ((Category.comp_id s.1.2).trans (Category.id_comp s.1.2).symm))
          ((Category.comp_id s.2).trans (Category.id_comp s.2).symm))).trans
            (S.total.map_comp _ _)) }
  structure_map i := (Category.assoc _ _ _).trans ((congrArg
    (S.strMap ⟨C, transportChart f t i.1.1⟩ a i.1.2 ≫ ·)
      (curry_projection S.total (((transportLift f t).app i.1.1 ×ₘ θ) ×ₘ 𝟙 i.1.2)
        (𝟙 i.2))).trans ((Category.assoc _ _ _).symm.trans ((congrArg
          (· ≫ S.proj ⟨D, i.1.1⟩ a' i.1.2 i.2)
            (S.strMap_naturality ((transportLift f t).app i.1.1) θ (𝟙 i.1.2)).symm).trans
              (Category.assoc _ _ _))))

/-- The map of the complexes of a system for `c → c'`. -/
@[expose] def baseChange (t : C ⟶ D) (θ : a ⟶ a') : S.complex C a ⟶
    (ModuleCat.restrictScalars.{u} (S.ringMap t θ).hom.toRingHom).mapDerivedCategoryPlus.obj
      (S.complex D a') :=
  (S.baseChangeData t θ).derived

/-- A map of systems: maps of the rings of the base charts and of the mixed charts which respect the
structure maps. -/
structure Hom (S S' : LevelSystem g f) where
  /-- The maps of the rings of the base charts. -/
  base : S.base ⟶ S'.base
  /-- The maps of the rings of the mixed charts. -/
  total : S.total ⟶ S'.total
  /-- The maps respect the structure maps. -/
  w : ∀ i, S.str.app i ≫ total.app i = base.app ((baseIndex g f).obj i.1, i.2) ≫ S'.str.app i

namespace Hom

variable {S} {S' : LevelSystem g f} (φ : Hom S S')

/-- The map of the rings of the base charts. -/
@[expose] def ring (C : Chart g) (a : SimplexCategory) : S.ring C a ⟶ S'.ring C a :=
  (Functor.whiskerRight (Functor.curry.map φ.base) lim).app (C, a)

/-- At every order the map `ring` is the given one. -/
theorem ring_proj (C : Chart g) (a : SimplexCategory) (r : ℕ+ᵒᵈ) :
    φ.ring C a ≫ S'.baseProj C a r = S.baseProj C a r ≫ φ.base.app ((C, a), r) :=
  limMap_π ((Functor.curry.map φ.base).app (C, a)) r

/-- The map of the rings of the base charts is natural. -/
theorem ring_naturality (t : C ⟶ D) (θ : a ⟶ a') :
    S.ringMap t θ ≫ φ.ring D a' = φ.ring C a ≫ S'.ringMap t θ :=
  (Functor.whiskerRight (Functor.curry.map φ.base) lim).naturality (t ×ₘ θ)

variable (C a)

/-- A map of systems as a change of Čech data for every base chart. The charts `(W, Q)` do not
change. -/
@[expose] def change : CechChange (S.cone C a) (S'.cone C a) where
  scalars := φ.ring C a
  index := 𝟭 _
  map :=
    { app := fun i => φ.total.app (((fibreIndex f C a).obj i.1.1, i.1.2), i.2)
      naturality := fun _ _ s => φ.total.naturality
        (((fibreIndex f C a).map s.1.1 ×ₘ s.1.2) ×ₘ s.2) }
  structure_map i := by
    have h₁ := S.strMap_proj ⟨C, i.1.1⟩ a i.1.2 i.2
    have h₂ := S'.strMap_proj ⟨C, i.1.1⟩ a i.1.2 i.2
    have h₃ := φ.ring_proj C a i.2
    have h₄ := φ.w (((⟨C, i.1.1⟩, a), i.1.2), i.2)
    refine (congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₄).trans ?_))
    refine Eq.trans ?_ (congrArg (φ.ring C a ≫ ·) h₂).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃.symm).trans (Category.assoc _ _ _))

/-- The map of the complexes of two systems. -/
@[expose] def derived : S.complex C a ⟶
    (ModuleCat.restrictScalars.{u} (φ.ring C a).hom.toRingHom).mapDerivedCategoryPlus.obj
      (S'.complex C a) :=
  (φ.change C a).derived

end Hom

end LevelSystem

section Mixed

variable (g f) (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The rings `B^a_{U,V,r}` and `F^{a,b}/G_r` of the mixed
diagonal. -/
@[expose] def mixedSystem : LevelSystem g f where
  base := levelFunctor g N k
  total := mixedLevels g f N k
  str := structureLevel g f N k

variable {g} (C : Chart g) (a : SimplexCategory)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The ring of the system for `c` is `D_c`. -/
theorem mixedSystem_ring : (mixedSystem g f N k).ring C a = baseRing N k C a := by rfl

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The complex of the system of the mixed diagonals is
`C_{H_A,c}(X/Y)`. -/
theorem mixedSystem_complex :
    (mixedSystem g f N k).complex C a = relativeComplex f N k C a := by rfl

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The maps of the system of the mixed diagonals for
`c → c'` are those of `C_{H_A,c}(X/Y)`. -/
theorem mixedSystem_baseChange {C D : Chart g} {a a' : SimplexCategory} (t : C ⟶ D) (θ : a ⟶ a') :
    (mixedSystem g f N k).baseChange t θ = relativeBaseChange f N k t θ := by rfl

end Mixed

end Masullo.PartII.Chapter3.EtaleMixed
