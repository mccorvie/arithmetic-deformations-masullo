module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_RestrictLimit
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# Derived limits over the charts as towers in the orders

Complete, proof of Theorem II.3.5.2.2, p. 189. The levels of the mixed diagonals depend on a fibre
chart and on an order `r`. Here the limit is taken over the charts only. The result is a tower in `r`,
that is an object of the derived category of diagrams over the orders, and not only a system of
objects of the derived category of modules.

* `chartLimit`: the limit over the charts, as a functor to towers of modules.
* `derivedTower`: its derived functor.
* `derivedTowerChange`: the map of towers for a change of the index category and of scalars.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule

section Orders

variable (R : Type u) [CommRing R]

/-- There are enough injective towers of modules. -/
theorem orders_enoughInjectives : EnoughInjectives (ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) := by
  let : AB5OfSize.{u, u} (ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) := ⟨fun _ _ _ => inferInstance⟩
  let : HasSeparator (ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) := HasSeparator.of_equivalence
    ((opOpEquivalence ℕ+ᵒᵈ).congrLeft (E := ModuleCat.{u} R))
  let : IsGrothendieckAbelian.{u} (ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) := {}
  exact IsGrothendieckAbelian.enoughInjectives.{u}

end Orders

section Functors

variable (K : Type v) [Category.{u} K] (R : Type u) [CommRing R]

/-- Diagrams over `K × ℕ+` as towers of diagrams over `K`. -/
@[expose] def towerRows : (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) ⥤ ℕ+ᵒᵈ ⥤ K ⥤ ModuleCat.{u} R :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.swap ℕ+ᵒᵈ K) ⋙ Functor.curry

/-- The passage to towers of diagrams preserves injectives. -/
theorem towerRows_injectives : (towerRows K R).PreservesInjectiveObjects := by
  have h₁ : ((Functor.whiskeringLeft _ _ (ModuleCat.{u} R)).obj
      (CategoryTheory.Prod.swap ℕ+ᵒᵈ K)).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      ((CategoryTheory.Prod.braiding ℕ+ᵒᵈ K).congrLeft (E := ModuleCat.{u} R)).toAdjunction
  have h₂ : (Functor.curry : (ℕ+ᵒᵈ × K ⥤ ModuleCat.{u} R) ⥤ _).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      Functor.currying.toAdjunction
  exact inferInstanceAs ((_ ⋙ _ : (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) ⥤ _).PreservesInjectiveObjects)

private theorem evaluate_injectives (r : ℕ+ᵒᵈ) :
    ((evaluation ℕ+ᵒᵈ (K ⥤ ModuleCat.{u} R)).obj r).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint (K ⥤ ModuleCat.{u} R) r).PreservesMonomorphisms := by
    constructor
    intro M M' t ht
    have (j : ℕ+ᵒᵈ) :
        Mono (((evaluationLeftAdjoint (K ⥤ ModuleCat.{u} R) r).map t).app j) := by
      let D := Discrete (r ⟶ j)
      let z := (Functor.const D).map t
      have : Mono z := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := K ⥤ ModuleCat.{u} R)).map z))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight _ r)

/-- An injective diagram over `K × ℕ+` is injective at every order. -/
theorem towerRows_injective (I : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) [Injective I] (r : ℕ+ᵒᵈ) :
    Injective (((towerRows K R).obj I).obj r) := by
  have := towerRows_injectives K R
  have := evaluate_injectives K R r
  have h : Injective ((towerRows K R).obj I) := (towerRows K R).injective_obj I
  exact ((evaluation ℕ+ᵒᵈ (K ⥤ ModuleCat.{u} R)).obj r).injective_obj
    ((towerRows K R).obj I)

/-- The diagram over `K` at a fixed order `r`. -/
@[expose] def towerRow (r : ℕ+ᵒᵈ) : (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) ⥤ K ⥤ ModuleCat.{u} R :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.sectL K r)

/-- Passage to a fixed order is additive. -/
instance instTowerRowAdditive (r : ℕ+ᵒᵈ) : (towerRow K R r).Additive where
  map_add := by intros; rfl

/-- Passage to a fixed order preserves finite limits. -/
instance instTowerRowLimits (r : ℕ+ᵒᵈ) : PreservesFiniteLimits (towerRow K R r) := by
  unfold towerRow
  infer_instance

/-- Passage to a fixed order preserves finite colimits. -/
instance instTowerRowColimits (r : ℕ+ᵒᵈ) : PreservesFiniteColimits (towerRow K R r) := by
  unfold towerRow
  infer_instance

private theorem shortExact_of_eval {C D : Type*} [Category* C] [Category* D] [Abelian D]
    (S : ShortComplex (C ⥤ D)) (h : ∀ X, (S.map ((evaluation C D).obj X)).ShortExact) :
    S.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ((NatTrans.mono_iff_mono_app _).mpr
    (fun X => (h X).mono_f)) ((NatTrans.epi_iff_epi_app _).mpr (fun X => (h X).epi_g))
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  refine NatTrans.ext (funext fun X => ?_)
  have hz := (ShortComplex.exact_iff_isZero_homology _).mp (h X).exact
  exact (hz.of_iso (S.mapHomologyIso ((evaluation C D).obj X)).symm).eq_of_src _ _

variable [EssentiallySmall.{u} K]

/-- The limit over the charts, as a tower in the orders. -/
@[expose] def chartLimit : (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) ⥤ ℕ+ᵒᵈ ⥤ ModuleCat.{u} R :=
  towerRows K R ⋙ (Functor.whiskeringRight ℕ+ᵒᵈ _ _).obj lim

/-- The limit over the charts is additive. -/
instance instChartLimitAdditive : (chartLimit K R).Additive where
  map_add {F H s t} := NatTrans.ext (funext fun r => limit.hom_ext fun k => by
    change limMap (((towerRows K R).map (s + t)).app r) ≫ _ =
      (limMap (((towerRows K R).map s).app r) + limMap (((towerRows K R).map t).app r)) ≫ _
    rw [limMap_π, Preadditive.add_comp, limMap_π, limMap_π, ← Preadditive.comp_add]
    rfl)

/-- The indices `(k, r)` form an essentially small category. -/
instance instEssentiallySmallOrders : EssentiallySmall.{u} (K × ℕ+ᵒᵈ) := by
  let e := equivSmallModel.{u} K
  rw [essentiallySmall_iff]
  let s (x : SmallModel.{u} K × ℕ+ᵒᵈ) : K × ℕ+ᵒᵈ := (e.inverse.obj x.1, x.2)
  refine ⟨small_of_surjective (f := fun x => toSkeleton (s x)) fun y => ?_, inferInstance⟩
  let i := (fromSkeleton (K × ℕ+ᵒᵈ)).obj y
  refine ⟨(e.functor.obj i.1, i.2), toSkeleton_eq_iff.mpr ⟨?_⟩⟩
  exact (Iso.prod (e.unitIso.app i.1) (Iso.refl _)).symm

/-- A diagram which is acyclic for the limit at every order is acyclic for `chartLimit`. -/
theorem chartLimit_acyclic (M : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)
    (h : ∀ r, (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic
      (((towerRows K R).obj M).obj r)) : (chartLimit K R).rightAcyclic M := by
  refine (chartLimit K R).le_rightAcyclic
    (fun M => ∀ r, (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic
      (((towerRows K R).obj M).obj r))
    (fun M => ⟨Injective.under M, fun r => ?_, Injective.ι M, inferInstance⟩) ?_ _ h
  · have := towerRows_injective K R (Injective.under M) r
    exact Functor.rightAcyclic_of_injective lim (((towerRows K R).obj (Injective.under M)).obj r)
  · intro L hL h₁ h₂
    have key (r : ℕ+ᵒᵈ) := (Functor.rightAcyclic_and_shortExact_map_of_shortExact
      (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R) (L.map (towerRow K R r))
        (hL.map_of_exact _)).2.1 (h₁ r) (h₂ r)
    exact ⟨fun r => (key r).1, shortExact_of_eval _ fun r => (key r).2⟩

/-- The derived limit over the charts, as a tower in the orders. -/
@[expose] def derivedTower : DerivedCategory.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) ⥤
    DerivedCategory.Plus (ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) :=
  (chartLimit K R).rightDerivedFunctorPlus

end Functors

section Change

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
variable {K K' : Type v} [Category.{u} K] [EssentiallySmall.{u} K]
variable [Category.{u} K'] [EssentiallySmall.{u} K']

/-- Restriction of scalars of towers. -/
@[expose] def restrictTower : (ℕ+ᵒᵈ ⥤ ModuleCat.{u} S) ⥤ (ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) :=
  (Functor.whiskeringRight ℕ+ᵒᵈ _ _).obj (ModuleCat.restrictScalars.{u} σ)

/-- Restriction of scalars of towers is additive. -/
instance instRestrictTowerAdditive : (restrictTower σ).Additive where
  map_add := by intros; rfl

/-- Restriction of scalars of towers preserves finite limits. -/
instance instRestrictTowerLimits : PreservesFiniteLimits (restrictTower σ) where
  preservesFiniteLimits J _ _ := by
    exact whiskeringRight_preservesLimitsOfShape (ModuleCat.restrictScalars.{u} σ)

/-- Restriction of scalars of towers preserves finite colimits. -/
instance instRestrictTowerColimits : PreservesFiniteColimits (restrictTower σ) := by
  unfold restrictTower
  infer_instance

variable (K') in
/-- Restriction of scalars commutes with the limit over the charts. -/
@[expose] def restrictChartLimit :
    chartLimit K' S ⋙ restrictTower σ ≅ restrictDiagram σ (K' × ℕ+ᵒᵈ) ⋙ chartLimit K' R :=
  NatIso.ofComponents (fun M => NatIso.ofComponents
      (fun r => (restrictLim σ K').app (((towerRows K' S).obj M).obj r))
      (fun t => (restrictLim σ K').hom.naturality (((towerRows K' S).obj M).map t)))
    (fun t => NatTrans.ext (funext fun r =>
      (restrictLim σ K').hom.naturality (((towerRows K' S).map t).app r)))

/-- Restriction of scalars carries injective diagrams to diagrams which are acyclic for
`chartLimit`. -/
theorem chartLimit_restrict_acyclic (I : K' × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S) (hI : Injective I) :
    (chartLimit K' R).rightAcyclic ((restrictDiagram σ (K' × ℕ+ᵒᵈ)).obj I) :=
  chartLimit_acyclic K' R _ fun r =>
    limit_restrict_acyclic R S σ K' (((towerRows K' S).obj I).obj r) (towerRows_injective K' S I r)

/-- The comparison of the derived functor of restricted limits with the derived tower of restricted
diagrams. -/
@[expose] def towerTransfer (L : CochainComplex.Plus (K' × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S)) :
    (chartLimit K' S ⋙ restrictTower σ).rightDerivedFunctorPlus.obj (Plus.Q.obj L) ⟶
      (derivedTower K' R).obj
        (Plus.Q.obj ((restrictDiagram σ (K' × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj L)) :=
  (transfer _ _ (restrictDiagram σ (K' × ℕ+ᵒᵈ)) (restrictChartLimit σ K').hom).app L

/-- The comparison `towerTransfer` is an isomorphism. -/
theorem towerTransfer_isIso (L : CochainComplex.Plus (K' × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S)) :
    IsIso (towerTransfer σ L) :=
  transfer_iso _ _ _ (restrictChartLimit σ K') (chartLimit_restrict_acyclic σ) L

/-- Derived towers commute with restriction of scalars. -/
@[expose] def derivedTowerRestrict (L : CochainComplex.Plus (K' × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S)) :
    (derivedTower K' R).obj
        (Plus.Q.obj ((restrictDiagram σ (K' × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj L)) ⟶
      (restrictTower σ).mapDerivedCategoryPlus.obj ((derivedTower K' S).obj (Plus.Q.obj L)) :=
  haveI := towerTransfer_isIso σ L
  inv (towerTransfer σ L) ≫ (postDerived (chartLimit K' S) (restrictTower σ)).app (Plus.Q.obj L)

variable (R) in
private theorem towerRows_pull (w : K' ⥤ K) (M : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) {r r' : ℕ+ᵒᵈ}
    (t : r ⟶ r') : Functor.whiskerLeft w (((towerRows K R).obj M).map t) =
      ((towerRows K' R).obj (Functor.prod w (𝟭 ℕ+ᵒᵈ) ⋙ M)).map t :=
  NatTrans.ext (funext fun k => congrArg M.map (Prod.ext (w.map_id k).symm rfl))

variable (R) in
/-- Restriction of the limits over the charts along a functor of index categories. -/
@[expose] def chartRestriction (w : K' ⥤ K) :
    chartLimit K R ⟶ pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R ⋙ chartLimit K' R where
  app M :=
    { app := fun r => (Masullo.PartII.Chapter2.limitRestriction w).app
        (((towerRows K R).obj M).obj r)
      naturality := fun r r' t => by
        exact ((Masullo.PartII.Chapter2.limitRestriction w).naturality
          (((towerRows K R).obj M).map t)).trans
            (congrArg (fun z => (Masullo.PartII.Chapter2.limitRestriction w).app
              (((towerRows K R).obj M).obj r) ≫ lim.map z) (towerRows_pull R w M t)) }
  naturality _ _ t := NatTrans.ext (funext fun r =>
    (Masullo.PartII.Chapter2.limitRestriction w).naturality (((towerRows K R).map t).app r))

variable {σ} {w : K' ⥤ K}
variable {L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)}
variable {L' : CochainComplex.Plus (K' × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S)}

/-- Let `w : K' ⥤ K` and `σ : R → S`. A map of complexes of diagrams from the restriction of `L`
along `w` to the restriction of scalars of `L'`, at all orders, induces a map of derived towers over
`σ`. -/
@[expose] def derivedTowerChange
    (s : (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram σ (K' × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj L') :
    (derivedTower K R).obj (Plus.Q.obj L) ⟶
      (restrictTower σ).mapDerivedCategoryPlus.obj ((derivedTower K' S).obj (Plus.Q.obj L')) :=
  (transfer (chartLimit K R) (chartLimit K' R) (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R)
      (chartRestriction R w)).app L ≫
    (derivedTower K' R).map (Plus.Q.map s) ≫ derivedTowerRestrict σ L'

end Change

end Masullo.PartII.Chapter3.EtaleMixed
