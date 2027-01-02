module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_Squares
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_Semilinear
public import Masullo.PartII.Chapter3.PrimeBase.PrimePrism

/-!
# The derived limit of the mixed totalizations

Complete, Part II, Definition II.3.5.2.1, p. 187 (TeX 15536–15573). Fix `c = (U, V, a)`. The rings
`D^{a,b}_{U,V;W,Q}` for all `(W, Q)` and `b` are algebras over `D_c`. Put
`C_{H_A,c}(X/Y) = Rlim_{(W,Q)} Tot_b D^{a,b}_{U,V;W,Q}` in the derived category of `D_c`-modules
(`relativeComplex`).

* `relativeBaseChange`: the map over `D_c → D_{c'}` for `c → c'`, which regards a chart `(W', Q')`
  of `X_{U'}` as a chart of `X_U`.
* `relativeComplexAt`: the same construction with the base chart at a finite order `q`, and all
  orders `r` on the mixed diagonal. `relativeReduction` is the reduction map from `relativeComplex`.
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
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y)
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- The projections from the limits of the rows of a diagram are natural in both variables. -/
theorem curry_projection {J K E : Type*} [Category* J] [Category* K] [Category* E]
    [HasLimitsOfShape K E] (P : J × K ⥤ E) {i j : J} {r r' : K} (s : i ⟶ j) (t : r ⟶ r') :
    limit.π ((Functor.curry.obj P).obj i) r ≫ P.map ((s, t) : (i, r) ⟶ (j, r')) =
      (Functor.curry.obj P ⋙ lim).map s ≫ limit.π ((Functor.curry.obj P).obj j) r' := by
  have e : ((s, t) : (i, r) ⟶ (j, r')) = (𝟙 i ×ₘ t) ≫ (s ×ₘ 𝟙 r') := by
    rw [prod_comp, Category.id_comp, Category.comp_id]
  refine (congrArg (_ ≫ ·) ((congrArg P.map e).trans (P.map_comp _ _))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.map _)
    (limit.w ((Functor.curry.obj P).obj i) t)).trans ?_)
  exact (limMap_π ((Functor.curry.obj P).map s) r').symm

section Diagram

variable (C : Chart g) (a : SimplexCategory)

/-- The fibre charts over a fixed base chart, with the fixed base degree `a`. -/
@[expose] def fibreIndex : Chart (fibreStructure f C) ⥤ MixedChart g f × SimplexCategory where
  obj W := (⟨C, W⟩, a)
  map h := (fibreInclusion f C).map h ×ₘ 𝟙 a
  map_id W := Prod.ext ((fibreInclusion f C).map_id W) rfl
  map_comp h h' := Prod.ext ((fibreInclusion f C).map_comp h h') (Category.id_comp _).symm

/-- Paper: Complete Definition II.3.5.2.1, p. 187. For fixed `c = (U, V, a)` the rings `F^{a,b}/G_r` as
a functor of the fibre chart `(W, Q)`, the fibre degree `b` and the order `r`. -/
@[expose] def relativeLevels :
    (Chart (fibreStructure f C) × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A :=
  Functor.prod (Functor.prod (fibreIndex f C a) (𝟭 _)) (𝟭 _) ⋙ mixedLevels g f N k

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The maps `D_c → F^{a,b}/G_r`, compatible in
`(W, Q)`, `b` and `r`. -/
@[expose] def relativeBase : BaseCone (baseRing N k C a) (relativeLevels f N k C a) where
  app i := structureMap N k ⟨C, i.1.1⟩ a i.1.2 ≫
    mixedProjection N k ⟨C, i.1.1⟩ a i.1.2 (OrderDual.ofDual i.2)
  w {i j} s := (Category.assoc _ _ _).trans ((congrArg (structureMap N k ⟨C, i.1.1⟩ a i.1.2 ≫ ·)
    (curry_projection (mixedLevels g f N k) ((fibreIndex f C a).map s.1.1 ×ₘ s.1.2) s.2)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ mixedProjection N k ⟨C, j.1.1⟩ a j.1.2
        (OrderDual.ofDual j.2)) (restriction_structure N k a s.1.1 s.1.2))))

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The diagram of complexes of `D_c`-modules
`(W, Q) ↦ Tot_b D^{a,b}_{U,V;W,Q}`. -/
@[expose] def relativeTotalization :
    CochainComplex.Plus (Chart (fibreStructure f C) ⥤ ModuleCat.{u} (baseRing N k C a)) :=
  cechDiagram (algebraOver (relativeBase f N k C a))

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The complex
`C_{H_A,c}(X/Y) = Rlim_{(W,Q)} Tot_b D^{a,b}_{U,V;W,Q}` in the derived category of `D_c`-modules, for
`c = (U, V, a)`. The derived limit is taken over all étale charts of `X_U`. -/
@[expose] def relativeComplex :
    DerivedCategory.Plus (ModuleCat.{u} (baseRing N k C a)) :=
  (Foundations.ChartSite.derivedLimit (baseRing N k C a) (Chart (fibreStructure f C))).obj
    (DerivedCategory.Plus.Q.obj (relativeTotalization f N k C a))

section Term

variable {C} (W : Chart (fibreStructure f C)) (b : SimplexCategory)

/-- The rings `F^{a,b}/G_r` for a fixed chart and fixed degrees, as a functor of `r`. -/
@[expose] def termLevels : ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A :=
  (Functor.curry.obj (mixedLevels g f N k)).obj ((⟨C, W⟩, a), b)

/-- The maps `D_c → F^{a,b}/G_r` for a fixed chart and fixed degrees. -/
@[expose] def termBase : BaseCone (baseRing N k C a) (termLevels f N k a W b) where
  app r := structureMap N k ⟨C, W⟩ a b ≫ limit.π (termLevels f N k a W b) r
  w s := (Category.assoc _ _ _).trans
    (congrArg (structureMap N k ⟨C, W⟩ a b ≫ ·) (limit.w (termLevels f N k a W b) s))

/-- The reductions for a fixed chart are the maps of `relativeLevels` over the identity. -/
theorem relativeLevels_map {r r' : ℕ+ᵒᵈ} (s : r ⟶ r') :
    (relativeLevels f N k C a).map ((𝟙 (W, b), s) : ((W, b), r) ⟶ ((W, b), r')) =
      (termLevels f N k a W b).map s := by
  have e : ((fibreIndex f C a).map (𝟙 W) ×ₘ 𝟙 b) ×ₘ s =
      (𝟙 (((⟨C, W⟩ : MixedChart g f), a), b) ×ₘ s :) :=
    Prod.ext (Prod.ext ((fibreIndex f C a).map_id W) rfl) rfl
  exact congrArg (mixedLevels g f N k).map e

/-- The module `D^{a,b}` at every order `r`, in the cosimplicial module of `(W, Q)`. -/
@[expose] def termIso : baseModules (termBase f N k a W b) ⟶
    (Functor.curry.obj (levelModules (algebraOver (relativeBase f N k C a)))).obj (W, b) where
  app r := ModuleCat.ofHom (X := (baseModules (termBase f N k a W b)).obj r)
    (Y := (levelModules (algebraOver (relativeBase f N k C a))).obj ((W, b), r))
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ s := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (ConcreteCategory.congr_hom (relativeLevels_map f N k a W b s) x).symm)

/-- The comparison `termIso` is an isomorphism. -/
theorem termIso_isIso : IsIso (termIso f N k a W b) := by
  have (r : ℕ+ᵒᵈ) : IsIso ((termIso f N k a W b).app r) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr Function.bijective_id
  exact NatIso.isIso_of_isIso_app _

/-- The ring `D^{a,b}_{U,V;W,Q}` as a module over `D_c` maps to the term of the cosimplicial module of
`(W, Q)` in the degree `b`. On the coordinates at all orders `r` the map is the identity. -/
@[expose] def relativeTerm :
    ModuleCat.of (baseRing N k C a) (limitAlgebra (P := termLevels f N k a W b)
        (structureMap N k ⟨C, W⟩ a b)) ⟶
      ((completedLevels (algebraOver (relativeBase f N k C a))).obj W).obj b :=
  limitModuleMap (termBase f N k a W b) (structureMap N k ⟨C, W⟩ a b) (fun _ => rfl) ≫
    limMap (termIso f N k a W b)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. In the degree `b` the totalization is formed from
the ring `D^{a,b}_{U,V;W,Q}` as a module over `D_c`. -/
theorem relativeTerm_bijective : Function.Bijective (relativeTerm f N k a W b).hom := by
  have := termIso_isIso f N k a W b
  have h : IsIso (limMap (termIso f N k a W b)) :=
    inferInstanceAs (IsIso (lim.map (termIso f N k a W b)))
  exact ((ConcreteCategory.isIso_iff_bijective _).mp h).comp
    (limitModuleMap_bijective (termBase f N k a W b) (structureMap N k ⟨C, W⟩ a b) fun _ => rfl)

end Term

/-- The ideal `I D_c`. -/
@[expose] def baseIdeal : Ideal (baseRing N k C a) := G.I.map (algebraMap A (baseRing N k C a))

/-- The ideal `I D_c` is finitely generated. -/
theorem baseIdeal_fg : (baseIdeal N k C a).FG := G.locallyPrincipal.fg.map _

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The completed complex `K_c = LΛ_I C_{H_A,c}(X/Y)`, as
an object of the derived category of `D_c`-modules. -/
@[expose] def completedRelativeComplex :
    DerivedCategory (ModuleCat.{u} (baseRing N k C a)) :=
  (ADIV.completionFunctor (baseIdeal N k C a) (baseIdeal_fg N k C a)).obj
    (DerivedCategory.Plus.ι.obj (relativeComplex f N k C a))

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The completion map `C_{H_A,c}(X/Y) → K_c`. -/
@[expose] def relativeCompletion :
    DerivedCategory.Plus.ι.obj (relativeComplex f N k C a) ⟶ completedRelativeComplex f N k C a :=
  (ADIV.completionUnit (baseIdeal N k C a) (baseIdeal_fg N k C a)).app _

end Diagram

section BaseChange

variable {C D : Chart g} {a a' : SimplexCategory}

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The change of base chart `c → c'`, with the charts
`(W', Q')` of `X_{U'}` regarded as charts of `X_U` and with the same list `Q'`. -/
@[expose] def baseChangeData (t : C ⟶ D) (θ : a ⟶ a') :
    CechChange (relativeBase f N k C a) (relativeBase f N k D a') where
  scalars := baseMap N k t θ
  index := transport f t
  map :=
    { app := fun i => (mixedLevels g f N k).map
        ((((transportLift f t).app i.1.1 ×ₘ θ) ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2)
      naturality := fun _ _ s => ((mixedLevels g f N k).map_comp _ _).symm.trans
        ((congrArg (mixedLevels g f N k).map (Prod.ext (Prod.ext (Prod.ext
          ((transportLift f t).naturality s.1.1)
          ((Category.id_comp θ).trans (Category.comp_id θ).symm))
          ((Category.comp_id s.1.2).trans (Category.id_comp s.1.2).symm))
          ((Category.comp_id s.2).trans (Category.id_comp s.2).symm))).trans
            ((mixedLevels g f N k).map_comp _ _)) }
  structure_map i := (Category.assoc _ _ _).trans ((congrArg
    (structureMap N k ⟨C, transportChart f t i.1.1⟩ a i.1.2 ≫ ·)
      (curry_projection (mixedLevels g f N k) (((transportLift f t).app i.1.1 ×ₘ θ) ×ₘ 𝟙 i.1.2)
        (𝟙 i.2))).trans ((Category.assoc _ _ _).symm.trans ((congrArg
          (· ≫ mixedProjection N k ⟨D, i.1.1⟩ a' i.1.2 (OrderDual.ofDual i.2))
            (baseChange_structure_square N k t θ i.1.1 i.1.2).symm).trans (Category.assoc _ _ _))))

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The map of diagrams of totalizations for
`c → c'`. -/
@[expose] def totalizationBaseChange (t : C ⟶ D) (θ : a ⟶ a') :
    (pullDiagram (transport f t) (baseRing N k C a)).mapCochainComplexPlus.obj
        (relativeTotalization f N k C a) ⟶
      (restrictDiagram (baseMap N k t θ).hom.toRingHom
        (Chart (fibreStructure f D))).mapCochainComplexPlus.obj (relativeTotalization f N k D a') :=
  (baseChangeData f N k t θ).cochains

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The map
`C_{H_A,c}(X/Y) → C_{H_A,c'}(X/Y)` over `D_c → D_{c'}`. -/
@[expose] def relativeBaseChange (t : C ⟶ D) (θ : a ⟶ a') :
    relativeComplex f N k C a ⟶
      (ModuleCat.restrictScalars.{u} (baseMap N k t θ).hom.toRingHom).mapDerivedCategoryPlus.obj
        (relativeComplex f N k D a') :=
  (baseChangeData f N k t θ).derived

end BaseChange

section FiniteOrder

variable (C : Chart g) (a : SimplexCategory) (q : ℕ+)

/-- Paper: Complete Definition II.3.5.2.1, p. 187, and the preceding example. For fixed `(U, V, a)` and a
fixed order `q` on the base chart, the rings `F^{a,b}/(G_r + G_q(c) F^{a,b})` as a functor of
`(W, Q)`, `b` and `r`. The order `r` is independent of `q`. -/
@[expose] def relativeLevelsAt :
    (Chart (fibreStructure f C) × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A :=
  Functor.prod (Functor.prod (fibreIndex f C a) (𝟭 _) ⋙
    Functor.prod' (𝟭 _) ((Functor.const _).obj (OrderDual.toDual q))) (𝟭 _) ⋙ mixedTwoOrder g f N k

/-- The structure maps `B^a_{U,V,q} → F^{a,b}/(G_r + G_q(c) F^{a,b})`. -/
@[expose] def relativeBaseAt : BaseCone (C.Level N k a.len q) (relativeLevelsAt f N k C a q) where
  app i := (structureTwoOrder g f N k).app ((((⟨C, i.1.1⟩, a), i.1.2), OrderDual.toDual q), i.2)
  w {i j} s := by
    refine ((structureTwoOrder g f N k).naturality
      ((((fibreIndex f C a).map s.1.1 ×ₘ s.1.2) ×ₘ 𝟙 (OrderDual.toDual q)) ×ₘ s.2)).symm.trans ?_
    exact (congrArg (· ≫ _) ((levelFunctor g N k).map_id ((C, a), OrderDual.toDual q))).trans
      (Category.id_comp _)

/-- Paper: Complete Definition II.3.5.2.1, p. 187, and the preceding example. The derived limit of the
totalizations with the base chart at the order `q`, over the ring `B^a_{U,V,q}`. All orders `r` on
the mixed diagonal occur, also for `q = 1`. -/
@[expose] def relativeComplexAt :
    DerivedCategory.Plus (ModuleCat.{u} (C.Level N k a.len q)) :=
  (Foundations.ChartSite.derivedLimit (C.Level N k a.len q) (Chart (fibreStructure f C))).obj
    (DerivedCategory.Plus.Q.obj (cechDiagram (algebraOver (relativeBaseAt f N k C a q))))

private theorem reduction_paste {E : Type*} [Category* E] {a b c d e u v : E} (t : a ⟶ b)
    (p : b ⟶ c) (z : c ⟶ d) (x : d ⟶ e) (p' : b ⟶ d) (l : a ⟶ u) (m : u ⟶ c) (y : u ⟶ v)
    (n : v ⟶ e) (l' : a ⟶ v) (h₁ : p ≫ z = p') (h₂ : l ≫ y = l') (h₃ : m ≫ z ≫ x = y ≫ n)
    (h₄ : t ≫ p = l ≫ m) : (t ≫ p') ≫ x = l' ≫ n := by
  rw [← h₁, ← h₂, Category.assoc, Category.assoc, Category.assoc, ← h₃, ← Category.assoc, h₄,
    Category.assoc]

variable {f C a} in
/-- The two structure maps from `D_c` to `F^{a,b}/(G_r + G_q(c) F^{a,b})` agree, for all `q` and
`r`. -/
theorem reduction_structure (M : MixedChart g f) (a b : SimplexCategory) (q r : ℕ+) :
    (structureMap N k M a b ≫ mixedProjection N k M a b r) ≫
        toTwoOrder N k ((baseToMixed g f).app ((M, a), b)) q r =
      baseProjectionLevel N k M.base a q ≫
        twoOrderBase N k ((baseToMixed g f).app ((M, a), b)) q r :=
  reduction_paste _ _ _ _ _ _ _ _ _ _
    (mixedProjection_transition N k M a b (le_max_right q r))
    (baseProjectionLevel_transition N k M.base a (le_max_left q r))
    (frameLevelMap_twoOrderBase N k ((baseToMixed g f).app ((M, a), b)) (le_max_left q r)
      (le_max_right q r)) (structureMap_projection N k M a b (max q r))

/-- Reduction of the base chart to the order `q`. -/
@[expose] def reductionData : CechChange (relativeBase f N k C a) (relativeBaseAt f N k C a q) where
  scalars := baseProjectionLevel N k C a q
  index := 𝟭 _
  map :=
    { app := fun i => toTwoOrder N k ((baseToMixed g f).app (((⟨C, i.1.1⟩, a), i.1.2))) q
        (OrderDual.ofDual i.2)
      naturality := fun i j s => CommAlgCat.hom_ext (AlgHom.ext fun x => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl) }
  structure_map i := reduction_structure N k ⟨C, i.1.1⟩ a i.1.2 q (OrderDual.ofDual i.2)

/-- Paper: Complete Definition II.3.5.2.1, p. 187, and the preceding example. The reduction map from
`C_{H_A,c}(X/Y)` to the complex over the base chart at the order `q`. -/
@[expose] def relativeReduction :
    relativeComplex f N k C a ⟶
      (ModuleCat.restrictScalars.{u} (baseProjectionLevel N k C a q).hom.toRingHom
        ).mapDerivedCategoryPlus.obj (relativeComplexAt f N k C a q) :=
  (reductionData f N k C a q).derived

end FiniteOrder

end Masullo.PartII.Chapter3.EtaleMixed
