module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_RestrictLimit
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Derived limits in the orders, over a category of charts

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15655–15670).

Let `K` be a category of charts and `P` a category of orders. The functor `orderLimit R K P` takes a
diagram of `R`-modules on `K × P` to the diagram of its limits over `P` on `K`. Its right derived
functor `derivedOrders` has values in the derived category of diagrams on `K`. So all maps below are
natural in the charts before any cohomology is taken.

* `derivedToOrders`: the map `M → Rlim_P E` of a compatible family of maps `M → E(-, p)`.
* `derivedProjection`: the projection `Rlim_P E → E(-, p)`, and `derivedToOrders_projection`, the
  value of the composite.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DoubleLimit

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

/-- The product of an essentially small category with a small category of orders is essentially
small. -/
theorem essentiallySmall_orders (K : Type (u + 1)) [Category.{u} K] [EssentiallySmall.{u} K]
    (P : Type) [SmallCategory P] : EssentiallySmall.{u} (K × P) := by
  let e := equivSmallModel.{u} K
  rw [essentiallySmall_iff]
  let s (x : SmallModel.{u} K × P) : K × P := (e.inverse.obj x.1, x.2)
  refine ⟨small_of_surjective (f := fun x => toSkeleton (s x)) fun y => ?_, inferInstance⟩
  let i := (fromSkeleton (K × P)).obj y
  refine ⟨(e.functor.obj i.1, i.2), toSkeleton_eq_iff.mpr ⟨?_⟩⟩
  exact (Iso.prod (e.unitIso.app i.1) (Iso.refl _)).symm

attribute [local instance] essentiallySmall_orders

section Strict

variable {R : Type u} [CommRing R] {K : Type (u + 1)} [Category.{u} K] {P : Type} [SmallCategory P]

variable (R K P) in
/-- A diagram on `K`, regarded as a diagram on `K × P` which is constant in the order. -/
@[expose] def constantOrders : (K ⥤ ModuleCat.{u} R) ⥤ (K × P ⥤ ModuleCat.{u} R) :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.fst K P)

variable (R K) in
/-- The value of a diagram on `K × P` at one order, as a diagram on `K`. -/
@[expose] def atOrder (p : P) : (K × P ⥤ ModuleCat.{u} R) ⥤ (K ⥤ ModuleCat.{u} R) :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.sectL K p)

variable (R K P) in
/-- The diagram on `K` of the limits over the orders `P` of a diagram on `K × P`. -/
@[expose] def orderLimit : (K × P ⥤ ModuleCat.{u} R) ⥤ (K ⥤ ModuleCat.{u} R) :=
  Functor.curry ⋙ (Functor.whiskeringRight K _ _).obj lim

/-- The inclusion of the constant diagrams is additive. -/
instance instConstantOrdersAdditive : (constantOrders R K P).Additive where
  map_add := by intros; rfl

/-- The inclusion of the constant diagrams preserves monomorphisms. -/
instance instConstantOrdersMono : (constantOrders R K P).PreservesMonomorphisms := by
  unfold constantOrders
  infer_instance

variable (R K P) in
/-- The limit over the orders is right adjoint to the inclusion of the constant diagrams. -/
def orderAdjunction : constantOrders R K P ⊣ orderLimit R K P := by
  let a := (constLimAdj (J := P) (C := ModuleCat.{u} R)).whiskerRight K
  let b : (Functor.uncurry : (K ⥤ P ⥤ ModuleCat.{u} R) ⥤ _) ⊣ Functor.curry :=
    Functor.currying.toAdjunction
  refine (a.comp b).ofNatIsoLeft (NatIso.ofComponents (fun M =>
    NatIso.ofComponents (fun i => Iso.refl (M.obj i.1)) ?_) ?_)
  · intro i j g
    exact (Category.comp_id _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · intro M M' g
    ext i : 2
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The limit over the orders is additive. -/
instance instOrderLimitAdditive : (orderLimit R K P).Additive :=
  (orderAdjunction R K P).right_adjoint_additive

/-- The limit over the orders preserves finite limits. -/
instance instOrderLimitLimits : PreservesFiniteLimits (orderLimit R K P) :=
  have : (orderLimit R K P).IsRightAdjoint := (orderAdjunction R K P).isRightAdjoint
  inferInstance

/-- The limit over the orders preserves injective diagrams. -/
theorem orderLimit_injectives : (orderLimit R K P).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (orderAdjunction R K P)

/-- The value at one order is additive. -/
instance instAtOrderAdditive (p : P) : (atOrder R K p).Additive where
  map_add := by intros; rfl

/-- The value at one order preserves finite limits. -/
instance instAtOrderLimits (p : P) : PreservesFiniteLimits (atOrder R K p) := by
  unfold atOrder
  infer_instance

/-- The value at one order preserves finite colimits. -/
instance instAtOrderColimits (p : P) : PreservesFiniteColimits (atOrder R K p) := by
  unfold atOrder
  infer_instance

variable {M M' : K ⥤ ModuleCat.{u} R} {E E' : K × P ⥤ ModuleCat.{u} R}

/-- The cone at one chart of a compatible family of maps. -/
@[expose] def orderCone (t : (constantOrders R K P).obj M ⟶ E) (c : K) :
    Cone ((Functor.curry.obj E).obj c) where
  pt := M.obj c
  π :=
    { app := fun p => t.app (c, p)
      naturality := fun p q s => (congrArg (· ≫ t.app (c, q)) (M.map_id c)).symm.trans
        (t.naturality ((𝟙 c, s) : (c, p) ⟶ (c, q))) }

/-- A compatible family of maps `M → E(-, p)` gives a map from `M` to the diagram of limits. -/
@[expose] def toOrderLimit (t : (constantOrders R K P).obj M ⟶ E) :
    M ⟶ (orderLimit R K P).obj E where
  app c := limit.lift ((Functor.curry.obj E).obj c) (orderCone t c)
  naturality c d f := by
    refine limit.hom_ext fun p => ?_
    have h₁ := (Category.assoc (M.map f) (limit.lift _ (orderCone t d)) (limit.π _ p)).trans
      (congrArg (M.map f ≫ ·) (limit.lift_π (orderCone t d) p))
    have h₂ : ((orderLimit R K P).obj E).map f ≫ limit.π ((Functor.curry.obj E).obj d) p =
        limit.π ((Functor.curry.obj E).obj c) p ≫ E.map ((f, 𝟙 p) : (c, p) ⟶ (d, p)) := limMap_π _ _
    have h₃ := (Category.assoc (limit.lift _ (orderCone t c)) _ (limit.π _ p)).trans
      (congrArg (limit.lift _ (orderCone t c) ≫ ·) h₂)
    have h₄ := (Category.assoc (limit.lift _ (orderCone t c)) (limit.π _ p) _).symm.trans
      (congrArg (· ≫ E.map ((f, 𝟙 p) : (c, p) ⟶ (d, p))) (limit.lift_π (orderCone t c) p))
    exact h₁.trans ((t.naturality ((f, 𝟙 p) : (c, p) ⟶ (d, p))).trans (h₃.trans h₄).symm)

variable (R K) in
/-- The projection from the diagram of limits to the value at one order. -/
@[expose] def orderProjection (p : P) : orderLimit R K P ⟶ atOrder R K p where
  app E :=
    { app := fun c => limit.π ((Functor.curry.obj E).obj c) p
      naturality := fun _ _ _ => limMap_π _ _ }
  naturality _ _ _ := NatTrans.ext (funext fun _ => limMap_π _ _)

/-- The component at one order of a compatible family of maps. -/
@[expose] def orderComponent (t : (constantOrders R K P).obj M ⟶ E) (p : P) :
    M ⟶ (atOrder R K p).obj E where
  app c := t.app (c, p)
  naturality c d f := t.naturality ((f, 𝟙 p) : (c, p) ⟶ (d, p))

/-- The projections of `toOrderLimit` are the given maps. -/
theorem toOrderLimit_projection (t : (constantOrders R K P).obj M ⟶ E) (p : P) :
    toOrderLimit t ≫ (orderProjection R K p).app E = orderComponent t p :=
  NatTrans.ext (funext fun c => limit.lift_π (orderCone t c) p)

/-- Maps into the diagram of limits agree if all their projections agree. -/
theorem orderLimit_ext {s t : M ⟶ (orderLimit R K P).obj E}
    (h : ∀ p, s ≫ (orderProjection R K p).app E = t ≫ (orderProjection R K p).app E) : s = t :=
  NatTrans.ext (funext fun c => limit.hom_ext fun p => NatTrans.congr_app (h p) c)

/-- The map to the limits is natural in the family. -/
theorem toOrderLimit_naturality (t : (constantOrders R K P).obj M ⟶ E)
    (t' : (constantOrders R K P).obj M' ⟶ E') (m : M ⟶ M') (e : E ⟶ E')
    (h : t ≫ e = (constantOrders R K P).map m ≫ t') :
    toOrderLimit t ≫ (orderLimit R K P).map e = m ≫ toOrderLimit t' := by
  refine orderLimit_ext fun p => ?_
  have h₁ := (orderProjection R K p).naturality e
  refine (Category.assoc _ _ _).trans ((congrArg (toOrderLimit t ≫ ·) h₁).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (atOrder R K p).map e) (toOrderLimit_projection t p)).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (m ≫ ·) (toOrderLimit_projection t' p))).symm
  exact NatTrans.ext (funext fun c => NatTrans.congr_app h (c, p))

/-- The maps `M → E(-, p)` present `M` as the limit over the orders: at every chart each compatible
family of elements comes from a unique element. -/
@[expose] def PresentsLimit (t : (constantOrders R K P).obj M ⟶ E) : Prop :=
  ∀ c : K, (∀ x y : M.obj c, (∀ p, (t.app (c, p)).hom x = (t.app (c, p)).hom y) → x = y) ∧
    ∀ z : ∀ p, E.obj (c, p), (∀ {p q : P} (s : p ⟶ q),
      (E.map ((𝟙 c, s) : (c, p) ⟶ (c, q))).hom (z p) = z q) →
        ∃ x : M.obj c, ∀ p, (t.app (c, p)).hom x = z p

/-- If `M` is presented as the limit over the orders, then `toOrderLimit` is an isomorphism. -/
theorem PresentsLimit.isIso {t : (constantOrders R K P).obj M ⟶ E} (h : PresentsLimit t) :
    IsIso (toOrderLimit t) := by
  have (c : K) : IsIso ((toOrderLimit t).app c) := by
    have hπ (x : M.obj c) (p : P) : (limit.π ((Functor.curry.obj E).obj c) p).hom
        (((toOrderLimit t).app c).hom x) = (t.app (c, p)).hom x :=
      ConcreteCategory.congr_hom (limit.lift_π (orderCone t c) p) x
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun x y hxy => ?_, fun y => ?_⟩
    · exact (h c).1 x y fun p => (hπ x p).symm.trans
        ((congrArg (limit.π ((Functor.curry.obj E).obj c) p).hom hxy).trans (hπ y p))
    · obtain ⟨x, hx⟩ := (h c).2 (fun p => (limit.π ((Functor.curry.obj E).obj c) p).hom y)
        fun {p q} s => ConcreteCategory.congr_hom (limit.w ((Functor.curry.obj E).obj c) s) y
      exact ⟨x, Concrete.limit_ext _ _ _ fun p => (hπ x p).trans (hx p)⟩
  exact NatIso.isIso_of_isIso_app _

end Strict

/-! ### Complexes of diagrams -/

section Complexes

variable {R : Type u} [CommRing R] {K : Type (u + 1)} [Category.{u} K] {P : Type} [SmallCategory P]
variable {M M' : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
variable {E E' : CochainComplex.Plus (K × P ⥤ ModuleCat.{u} R)}

/-- A compatible family of maps of complexes gives a map to the complex of limits. -/
@[expose] def toOrderLimitPlus (t : (constantOrders R K P).mapCochainComplexPlus.obj M ⟶ E) :
    M ⟶ (orderLimit R K P).mapCochainComplexPlus.obj E :=
  ObjectProperty.homMk
    { f := fun q => toOrderLimit (t.hom.f q)
      comm' := fun i j _ => toOrderLimit_naturality _ _ _ _ (t.hom.comm i j) }

/-- The component at one order of a compatible family of maps of complexes. -/
@[expose] def orderComponentPlus (t : (constantOrders R K P).mapCochainComplexPlus.obj M ⟶ E)
    (p : P) : M ⟶ (atOrder R K p).mapCochainComplexPlus.obj E :=
  ObjectProperty.homMk
    { f := fun q => orderComponent (t.hom.f q) p
      comm' := fun i j _ => NatTrans.ext (funext fun c =>
        NatTrans.congr_app (t.hom.comm i j) (c, p)) }

/-- The projections of `toOrderLimitPlus` are the given maps. -/
theorem toOrderLimitPlus_projection (t : (constantOrders R K P).mapCochainComplexPlus.obj M ⟶ E)
    (p : P) : toOrderLimitPlus t ≫ (orderProjection R K p).mapCochainComplexPlus.app E =
      orderComponentPlus t p :=
  ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun q =>
    toOrderLimit_projection (t.hom.f q) p)

/-- The map to the complex of limits is natural in the family. -/
theorem toOrderLimitPlus_naturality (t : (constantOrders R K P).mapCochainComplexPlus.obj M ⟶ E)
    (t' : (constantOrders R K P).mapCochainComplexPlus.obj M' ⟶ E') (m : M ⟶ M') (e : E ⟶ E')
    (h : t ≫ e = (constantOrders R K P).mapCochainComplexPlus.map m ≫ t') :
    toOrderLimitPlus t ≫ (orderLimit R K P).mapCochainComplexPlus.map e =
      m ≫ toOrderLimitPlus t' :=
  ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun q =>
    toOrderLimit_naturality _ _ _ _ (congrArg (fun r => r.hom.f q) h))

/-- If every term of `M` is presented as the limit over the orders, then `toOrderLimitPlus` is an
isomorphism. -/
theorem toOrderLimitPlus_isIso (t : (constantOrders R K P).mapCochainComplexPlus.obj M ⟶ E)
    (h : ∀ q, IsIso (toOrderLimit (t.hom.f q))) : IsIso (toOrderLimitPlus t) := by
  have : IsIso (toOrderLimitPlus t).hom :=
    @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ (toOrderLimitPlus t).hom h
  exact (ObjectProperty.isoMk _ (asIso (toOrderLimitPlus t).hom)).isIso_hom

end Complexes

/-! ### The derived limit in the orders -/

section Derived

variable (R : Type u) [CommRing R] (K : Type (u + 1)) [Category.{u} K] [EssentiallySmall.{u} K]
variable (P : Type) [SmallCategory P]

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The derived limit over the orders `P`, for
bounded below complexes of diagrams of modules on `K × P`. The values are complexes of diagrams on the
charts `K`. -/
@[expose] def derivedOrders : DerivedCategory.Plus (K × P ⥤ ModuleCat.{u} R) ⥤
    DerivedCategory.Plus (K ⥤ ModuleCat.{u} R) :=
  (orderLimit R K P).rightDerivedFunctorPlus

/-- The map from the complex of ordinary limits to the derived limit. -/
@[expose] def derivedOrdersUnit : (orderLimit R K P).mapCochainComplexPlus ⋙ Plus.Q ⟶
    Plus.Q ⋙ derivedOrders R K P :=
  (orderLimit R K P).rightDerivedFunctorPlusUnit

variable {P} in
/-- The projection from the derived limit to the value at one order, as a natural transformation of
functors on the derived category of diagrams on `K × P`. -/
@[expose] def derivedProjection (p : P) :
    derivedOrders R K P ⟶ (atOrder R K p).mapDerivedCategoryPlus :=
  (orderLimit R K P).rightDerivedFunctorPlus.rightDerivedDesc
    (orderLimit R K P).rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso _) _
    (Functor.whiskerRight (orderProjection R K p).mapCochainComplexPlus Plus.Q ≫
      (plusFactors (atOrder R K p)).inv)

variable {P} in
/-- On complexes of limits the derived projection is the projection. -/
theorem derivedProjection_unit (p : P) (E : CochainComplex.Plus (K × P ⥤ ModuleCat.{u} R)) :
    (derivedOrdersUnit R K P).app E ≫ (derivedProjection R K p).app (Plus.Q.obj E) =
      Plus.Q.map ((orderProjection R K p).mapCochainComplexPlus.app E) ≫
        (plusFactors (atOrder R K p)).inv.app E :=
  (orderLimit R K P).rightDerivedFunctorPlus.rightDerived_fac_app
    (orderLimit R K P).rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso _) _
    (Functor.whiskerRight (orderProjection R K p).mapCochainComplexPlus Plus.Q ≫
      (plusFactors (atOrder R K p)).inv) E

variable {R K P}
variable {M M' : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
variable {E E' : CochainComplex.Plus (K × P ⥤ ModuleCat.{u} R)}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. A compatible family of maps `M → E(-, p)` of
complexes of diagrams gives a map from `M` to the derived limit of `E` over the orders. It is a map in
the derived category of diagrams on the charts. -/
@[expose] def derivedToOrders (t : (constantOrders R K P).mapCochainComplexPlus.obj M ⟶ E) :
    Plus.Q.obj M ⟶ (derivedOrders R K P).obj (Plus.Q.obj E) :=
  Plus.Q.map (toOrderLimitPlus t) ≫ (derivedOrdersUnit R K P).app E

private theorem paste_projection {D : Type*} [Category* D] {a b c d e : D} (f : a ⟶ b) (u : b ⟶ c)
    (π : c ⟶ d) (q : b ⟶ e) (i : e ⟶ d) (j : d ⟶ e) (r : a ⟶ e) (h : u ≫ π = q ≫ i)
    (hi : i ≫ j = 𝟙 e) (hr : f ≫ q = r) : (f ≫ u) ≫ π ≫ j = r := by
  rw [Category.assoc, ← Category.assoc u, h, Category.assoc, hi, Category.comp_id, hr]

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The projection of `derivedToOrders` to the order
`p` is the given map `M → E(-, p)`. -/
theorem derivedToOrders_projection
    (t : (constantOrders R K P).mapCochainComplexPlus.obj M ⟶ E) (p : P) :
    derivedToOrders t ≫ (derivedProjection R K p).app (Plus.Q.obj E) ≫
      (plusFactors (atOrder R K p)).hom.app E = Plus.Q.map (orderComponentPlus t p) :=
  paste_projection _ _ _ _ _ _ _ (derivedProjection_unit R K p E)
    ((plusFactors (atOrder R K p)).inv_hom_id_app E)
    ((Plus.Q.map_comp _ _).symm.trans (congrArg Plus.Q.map (toOrderLimitPlus_projection t p)))

private theorem paste_naturality {D : Type*} [Category* D] {a b c a' b' c' : D} (f : a ⟶ b)
    (u : b ⟶ c) (e₁ : b ⟶ b') (e₂ : c ⟶ c') (m : a ⟶ a') (f' : a' ⟶ b') (u' : b' ⟶ c')
    (h : e₁ ≫ u' = u ≫ e₂) (h' : f ≫ e₁ = m ≫ f') : (f ≫ u) ≫ e₂ = m ≫ f' ≫ u' := by
  rw [Category.assoc, ← h, ← Category.assoc, h', Category.assoc]

/-- The map `derivedToOrders` is natural in the compatible family. -/
theorem derivedToOrders_naturality (t : (constantOrders R K P).mapCochainComplexPlus.obj M ⟶ E)
    (t' : (constantOrders R K P).mapCochainComplexPlus.obj M' ⟶ E') (m : M ⟶ M') (e : E ⟶ E')
    (h : t ≫ e = (constantOrders R K P).mapCochainComplexPlus.map m ≫ t') :
    derivedToOrders t ≫ (derivedOrders R K P).map (Plus.Q.map e) =
      Plus.Q.map m ≫ derivedToOrders t' :=
  paste_naturality _ _ _ _ _ _ _ ((derivedOrdersUnit R K P).naturality e)
    ((Plus.Q.map_comp _ _).symm.trans ((congrArg Plus.Q.map
      (toOrderLimitPlus_naturality t t' m e h)).trans (Plus.Q.map_comp _ _)))

end Derived

end Masullo.PartII.Chapter3.EtaleMixed.DoubleLimit
