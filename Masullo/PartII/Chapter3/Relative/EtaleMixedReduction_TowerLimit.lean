module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_TowerLevels
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusComparisons
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Homology.DerivedCategory.InverseSystem.MittagLefflerDerivedVanishing

/-!
# The derived limit of a tower over the orders

Complete, proof of Theorem II.3.5.2.2, p. 189. Let `L` be a complex of diagrams over the charts and the
orders, with surjective transition maps in the direction of the orders. The derived limit over the
orders of the tower of `L` is the derived limit over the charts of the complex `lim_r L`
(`recoverLimit`). The isomorphism is composed of the comparison maps of derived functors of composite
functors, the exchange of the two limits, and the derived unit.

For a system of levels with surjective transition maps this recovers the complex of the system from
its tower (`LevelSystem.towerLimit`), and in particular `C_{H_A,c}(X/Y)` from `relativeTower`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory Opposite
open Masullo.PartII.Chapter2 (Chart injectiveModel toInjectiveModel injectiveModel_injective
  isIso_Q_toInjectiveModel isIso_unit_injectiveModel)
open Masullo.Foundations.ChartSite

universe u v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule
attribute [local instance] orders_enoughInjectives

variable {A : Type u} [CommRing A]

section Surjective

private theorem split_transition {A : Type*} [Category* A] [Abelian A]
    {I : Type v} [Category.{u} I] [HasCoproducts.{u} A] (T : I ⥤ A) [Injective T]
    {a b : I} (f : b ⟶ a) [Epi f] : IsSplitEpi (T.map f) := by
  let M := T.obj a
  let E := fun x : I ↦ (evaluationLeftAdjoint A x).obj M
  let i : E a ⟶ E b :=
    { app x := Sigma.map' (fun g : a ⟶ x ↦ f ≫ g) (fun _ ↦ 𝟙 M)
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint, Category.assoc] }
  have (x : I) : Mono (i.app x) :=
    MonoCoprod.mono_map'_of_injective (fun _ ↦ M) (fun g : a ⟶ x ↦ f ≫ g)
      (fun _ _ h ↦ (cancel_epi f).mp h)
  have : Mono i := NatTrans.mono_of_mono_app _
  let j : E a ⟶ T :=
    { app x := Sigma.desc fun g ↦ T.map g
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint] }
  let r := Injective.factorThru j i
  let t := Sigma.ι (fun _ : b ⟶ b ↦ M) (𝟙 _)
  refine ⟨⟨t ≫ r.app _, (Category.assoc _ _ _).trans
    ((t ≫= (r.naturality f).symm).trans ?_)⟩⟩
  let rn : (∐ fun _ : b ⟶ a ↦ M) ⟶ M := r.app a
  have h := Sigma.ι (fun _ : a ⟶ a ↦ M) (𝟙 _) ≫=
    congr_app (Injective.comp_factorThru j i) a
  change Sigma.ι _ (𝟙 a) ≫ Sigma.map' (fun g : a ⟶ a ↦ f ≫ g) (fun _ ↦ 𝟙 M) ≫ rn =
    Sigma.ι _ (𝟙 a) ≫ Sigma.desc (fun g : a ⟶ a ↦ T.map g) at h
  simp only [Sigma.ι_comp_map'_assoc, Category.comp_id, Category.id_comp, Sigma.ι_comp_desc] at h
  change Sigma.ι _ (𝟙 b) ≫ Sigma.desc (fun g : b ⟶ b ↦ Sigma.ι _ (g ≫ f)) ≫ rn = _
  rw [Sigma.ι_comp_desc_assoc, Category.id_comp]
  exact h.trans (T.map_id _)

private theorem naturals_acyclic (T : ℕᵒᵖ ⥤ Ab.{u})
    (h : ∀ n : ℕ, Function.Surjective (T.map (homOfLE (Nat.le_succ n)).op)) :
    (lim : (ℕᵒᵖ ⥤ Ab.{u}) ⥤ _).rightAcyclic T := by
  apply Rlim.rightAcyclic_lim_of_isMittagLeffler
  apply Functor.isMittagLeffler_of_surjective
  suffices ∀ (n m : ℕ) (g : op m ⟶ op n), Function.Surjective (T.map g) from
    fun {i j} f => this j.unop i.unop f
  intro n m g
  have le : n ≤ m := leOfHom g.unop
  induction m, le using Nat.le_induction with
  | base =>
    rw [Subsingleton.elim g (𝟙 _), T.map_id]
    exact Function.surjective_id
  | succ m hnm ih =>
    let f := (homOfLE hnm).op
    rw [Subsingleton.elim g ((homOfLE (Nat.le_succ m)).op ≫ f), T.map_comp]
    exact (ih f).comp (h m)

private theorem orders_cofinal :
    ∃ (d : ℕᵒᵖ ⥤ ℕ+ᵒᵈ) (m : ℕ+ᵒᵈ ⥤ ℕᵒᵖ), Nonempty (d ⊣ m) ∧
      ∀ k, d.obj k = k.unop.succPNat := by
  let l (n : ℕᵒᵈ) : ℕ+ᵒᵈ := (OrderDual.ofDual n).succPNat
  let r (p : ℕ+ᵒᵈ) : ℕᵒᵈ := OrderDual.toDual (OrderDual.ofDual p).natPred
  have h : GaloisConnection l r := by
    intro n p
    change (OrderDual.ofDual p).val ≤ OrderDual.ofDual n + 1 ↔
      (OrderDual.ofDual p).natPred ≤ OrderDual.ofDual n
    dsimp only [PNat.natPred]
    omega
  exact ⟨_, _, ⟨(orderDualEquivalence ℕ).symm.toAdjunction.comp h.adjunction⟩, fun _ => rfl⟩

private theorem cofinal_surjective (T : ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)
    (hT : ∀ r : ℕ+, Function.Surjective (T.map (homOfLE (PNat.lt_add_right r 1).le)))
    (d : ℕᵒᵖ ⥤ ℕ+ᵒᵈ) (hd : ∀ k, d.obj k = k.unop.succPNat) (n : ℕ) :
    Function.Surjective (T.map (d.map (homOfLE (Nat.le_succ n)).op)) := by
  generalize d.map (homOfLE (Nat.le_succ n)).op = f
  revert f
  rw [hd, hd]
  intro f
  exact hT n.succPNat

private theorem surjective_tower {K L : CochainComplex.Plus (ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)}
    (i : K ⟶ L) (hi : QuasiIso i.hom)
    (hk : ∀ (n : ℤ) (r : ℕ+), Function.Surjective
      ((K.obj.X n).map (homOfLE (PNat.lt_add_right r 1).le)))
    (hl : ∀ (n : ℤ) (r : ℕ+), Function.Surjective
      ((L.obj.X n).map (homOfLE (PNat.lt_add_right r 1).le))) :
    QuasiIso ((lim.mapHomologicalComplex _).map i.hom) := by
  obtain ⟨d, m, ⟨adj⟩, hd⟩ := orders_cofinal
  have : d.Initial := Functor.initial_of_adjunction adj
  let F := forget₂ (ModuleCat.{u} A) Ab.{u}
  let W := (Functor.whiskeringLeft ℕᵒᵖ ℕ+ᵒᵈ (ModuleCat.{u} A)).obj d
  let U := (Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{u} A) Ab.{u}).obj F
  let G := W ⋙ U
  let LA := lim (J := ℕᵒᵖ) (C := Ab.{u})
  let T := lim (J := ℕ+ᵒᵈ) (C := ModuleCat.{u} A)
  have : T.Additive := Functor.additive_of_preserves_binary_products _
  have : G.Additive := Functor.additive_of_preserves_binary_products _
  let k : W ⋙ (lim (J := ℕᵒᵖ) (C := ModuleCat.{u} A)) ≅ T := Functor.Initial.limIso d
  let α : G ⋙ LA ≅ T ⋙ F :=
    (Functor.associator _ _ _)
      ≪≫ Functor.isoWhiskerLeft W (preservesLimitNatIso F).symm
      ≪≫ (Functor.associator _ _ _).symm
      ≪≫ Functor.isoWhiskerRight k F
  let g := G.mapCochainComplexPlus.map i
  have hg : QuasiIso g.hom := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro j
    have := (HomologicalComplex.quasiIso_iff_evaluation _).mp hi (d.obj j)
    exact HomologicalComplex.quasiIso_map_of_preservesHomology
      (((evaluation _ _).obj (d.obj j)).mapHomologicalComplex _ |>.map i.hom) F
  have hq : QuasiIso (((G ⋙ LA).mapHomologicalComplex _).map i.hom) :=
    LA.quasiIso_mapHomologicalComplex_of_rightAcyclic g.hom
      (G.mapCochainComplexPlus.obj K).property (G.mapCochainComplexPlus.obj L).property
      (fun n => naturals_acyclic _ (cofinal_surjective _ (hk n) d hd))
      (fun n => naturals_acyclic _ (cofinal_surjective _ (hl n) d hd))
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F).mp
  let a := NatIso.mapHomologicalComplex α (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso
    (((G ⋙ LA).mapHomologicalComplex _).map i.hom)
    (((T ⋙ F).mapHomologicalComplex _).map i.hom)
    (Arrow.isoMk (a.app K.obj) (a.app L.obj) (a.hom.naturality i.hom).symm)).mp hq

end Surjective

section Orders

variable (K : Type v) [Category.{u} K] (R : Type u) [CommRing R]

/-- The limit over the orders, as a functor to diagrams over the charts. -/
@[expose] def orderLimit : (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) ⥤ K ⥤ ModuleCat.{u} R :=
  Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj lim

/-- The limit over the orders is additive. -/
instance instOrderLimitAdditive : (orderLimit K R).Additive where
  map_add {F G s t} := by
    refine NatTrans.ext (funext fun j => ?_)
    suffices lim.map (((Functor.curry.map s).app j) + ((Functor.curry.map t).app j)) =
        lim.map ((Functor.curry.map s).app j) + lim.map ((Functor.curry.map t).app j) from this
    refine limit.hom_ext fun r => ?_
    simp only [limit.map_π, Preadditive.add_comp, Preadditive.comp_add, NatTrans.app_add]

/-- The limit of towers of modules is additive. -/
instance instTowerLimAdditive :
    (lim : (ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).Additive where
  map_add {F H s t} := by
    refine limit.hom_ext fun j => ?_
    simp only [lim_map, limMap_π, Preadditive.add_comp, Preadditive.comp_add, NatTrans.app_add]

/-- A complex of diagrams has surjective transition maps if at every chart the maps from the order
`r + 1` to the order `r` are surjective. -/
@[expose] def SurjectiveOrders {K : Type v} [Category.{u} K] {R : Type u} [CommRing R]
    (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)) : Prop :=
  ∀ (n : ℤ) (k : K) (r : ℕ+), Function.Surjective
    (((Functor.curry.obj (L.obj.X n)).obj k).map (homOfLE (PNat.lt_add_right r 1).le))

end Orders

section Push

variable {I : Type v} [Category.{u} I]

private theorem orderLimit_injective (X : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) (hX : Injective X) :
    Injective ((orderLimit I A).obj X) :=
  ((constLimAdj (J := ℕ+ᵒᵈ) (C := ModuleCat.{u} A)).whiskerRight I).map_injective _
    (Functor.currying.symm.functor.injective_obj X)

private theorem injective_transition (X : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) (hX : Injective X)
    (j : I) (r : ℕ+) : Function.Surjective
      (((Functor.curry.obj X).obj j).map (homOfLE (PNat.lt_add_right r 1).le)) := by
  let f : (j, OrderDual.toDual (r + 1)) ⟶ (j, OrderDual.toDual r) :=
    (𝟙 j, homOfLE (PNat.lt_add_right r 1).le)
  have : Epi f := by
    constructor
    intro Z p q hpq
    have e : 𝟙 j ≫ p.1 = 𝟙 j ≫ q.1 := congrArg Prod.fst hpq
    exact Prod.ext ((cancel_epi (𝟙 j)).mp e) (Subsingleton.elim _ _)
  have := split_transition X f
  exact (ModuleCat.epi_iff_surjective (X.map f)).mp inferInstance

private theorem orderLimit_quasiIso
    {K L : CochainComplex.Plus (I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)}
    (i : K ⟶ L) (hi : QuasiIso i.hom)
    (hk : ∀ (n : ℤ) (j : I) (r : ℕ+), Function.Surjective
      (((Functor.curry.obj (K.obj.X n)).obj j).map (homOfLE (PNat.lt_add_right r 1).le)))
    (hl : ∀ n, Injective (L.obj.X n)) :
    QuasiIso ((orderLimit I A).mapCochainComplexPlus.map i).hom := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun j => ?_
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (Prod.sectR j ℕ+ᵒᵈ)
  let k := W.mapCochainComplexPlus.map i
  have h : QuasiIso k.hom := (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    fun r => (HomologicalComplex.quasiIso_iff_evaluation _).mp hi (j,r)
  exact surjective_tower k h (fun n => hk n j) (fun n => injective_transition _ (hl n) j)


variable [EssentiallySmall.{u} I]

/-- For surjective transition maps the limit over the orders is the derived limit. -/
theorem orderLimit_unit_isIso (L : CochainComplex.Plus (I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A))
    (h : SurjectiveOrders L) : IsIso ((orderLimit I A).rightDerivedFunctorPlusUnit.app L) := by
  have h₁ : QuasiIso (toInjectiveModel L).hom := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact (ObjectProperty.isIso_hom_iff _).mpr (isIso_Q_toInjectiveModel L)
  have h₂ := orderLimit_quasiIso (toInjectiveModel L) h₁ h (injectiveModel_injective L)
  have h₃ : IsIso (Plus.Q.map ((orderLimit I A).mapCochainComplexPlus.map (toInjectiveModel L))) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _ h₂
  have h₄ := isIso_unit_injectiveModel (orderLimit I A) L
  have h₅ := isIso_Q_toInjectiveModel L
  have n := (orderLimit I A).rightDerivedFunctorPlusUnit.naturality (toInjectiveModel L)
  have h₆ : IsIso ((orderLimit I A).rightDerivedFunctorPlusUnit.app L ≫
      (orderLimit I A).rightDerivedFunctorPlus.map (Plus.Q.map (toInjectiveModel L))) := by
    refine (congrArg (fun z => IsIso z) n).mp ?_
    exact IsIso.comp_isIso' h₃ h₄
  exact IsIso.of_isIso_comp_right _
    ((orderLimit I A).rightDerivedFunctorPlus.map (Plus.Q.map (toInjectiveModel L)))

private theorem chartLimit_injective (X : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) (hX : Injective X) :
    Injective ((chartLimit I A).obj X) := by
  have := towerRows_injectives I A
  exact ((constLimAdj (J := I) (C := ModuleCat.{u} A)).whiskerRight ℕ+ᵒᵈ).map_injective _
    ((towerRows I A).injective_obj X)

private theorem exchange_paste {D : Type*} [Category* D] {a b c d e m n p q x : D} (t : a ⟶ b)
    (e₁ : b ⟶ c) (π₁ : c ⟶ m) (π₂ : m ⟶ n) (ρ₁ : b ⟶ p) (ρ₂ : p ⟶ n) (e₂ : a ⟶ d) (t' : d ⟶ c)
    (σ₁ : d ⟶ q) (l : q ⟶ m) (σ₂ : q ⟶ x) (z : x ⟶ n) (τ₁ : a ⟶ e) (τ₂ : e ⟶ x) (l' : e ⟶ p)
    (h₁ : e₁ ≫ π₁ ≫ π₂ = ρ₁ ≫ ρ₂) (h₂ : t' ≫ π₁ = σ₁ ≫ l) (h₃ : l ≫ π₂ = σ₂ ≫ z)
    (h₄ : e₂ ≫ σ₁ ≫ σ₂ = τ₁ ≫ τ₂) (h₅ : t ≫ ρ₁ = τ₁ ≫ l') (h₆ : l' ≫ ρ₂ = τ₂ ≫ z) :
    ((t ≫ e₁) ≫ π₁) ≫ π₂ = ((e₂ ≫ t') ≫ π₁) ≫ π₂ := by
  rw [Category.assoc, Category.assoc, h₁, ← Category.assoc t, h₅, Category.assoc, h₆,
    Category.assoc e₂, h₂, Category.assoc, Category.assoc, h₃, ← Category.assoc σ₁,
    ← Category.assoc e₂, h₄, Category.assoc]

private theorem exchange_square (M M' : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) (t : M ⟶ M') (k : I)
    (r : ℕ+ᵒᵈ) :
    ((lim.map ((chartLimit I A).map t) ≫
      (limitFlipCompLimIsoLimitCompLim (Functor.curry.obj M')).hom) ≫
        limit.π (Functor.curry.obj M' ⋙ lim) k) ≫ limit.π ((Functor.curry.obj M').obj k) r =
    (((limitFlipCompLimIsoLimitCompLim (Functor.curry.obj M)).hom ≫
      lim.map ((orderLimit I A).map t)) ≫
        limit.π (Functor.curry.obj M' ⋙ lim) k) ≫ limit.π ((Functor.curry.obj M').obj k) r :=
  exchange_paste _ _ _ _ _ _ _ _ _ _ _ (t.app (k, r)) _ _ _
    (limitFlipCompLimIsoLimitCompLim_hom_π_π (Functor.curry.obj M') k r)
    (limMap_π ((orderLimit I A).map t) k) (limMap_π ((Functor.curry.map t).app k) r)
    (limitFlipCompLimIsoLimitCompLim_hom_π_π (Functor.curry.obj M) k r)
    (limMap_π ((chartLimit I A).map t) r) (limMap_π (((towerRows I A).map t).app r) k)

variable (I A)

/-- The exchange of the limit over the charts with the limit over the orders. -/
@[expose] def exchangeLimits : chartLimit I A ⋙ (lim : (ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) ⥤ _) ≅
    orderLimit I A ⋙ (lim : (I ⥤ ModuleCat.{u} A) ⥤ _) :=
  NatIso.ofComponents (fun M => limitFlipCompLimIsoLimitCompLim (Functor.curry.obj M)) (by
    intro M M' t
    refine limit.hom_ext (fun k => limit.hom_ext (fun r => ?_))
    exact exchange_square M M' t k r)

/-- The derived limit of towers. -/
@[expose] def derivedOrders : DerivedCategory.Plus (ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) ⥤
    DerivedCategory.Plus (ModuleCat.{u} A) :=
  (lim : (ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlus

/-- The exchange of the derived limit over the charts with the derived limit over the orders. -/
def exchangeDerived : derivedTower I A ⋙ derivedOrders A ≅
    (orderLimit I A).rightDerivedFunctorPlus ⋙ derivedLimit A I :=
  (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic (chartLimit I A) lim fun X hX => by
      have := chartLimit_injective X hX
      exact Functor.rightAcyclic_of_injective lim ((chartLimit I A).obj X)).symm ≪≫
    Functor.rightDerivedFunctorPlusNatIso (exchangeLimits A I) ≪≫
    Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic (orderLimit I A) lim fun X hX => by
      have := orderLimit_injective X hX
      exact Functor.rightAcyclic_of_injective lim ((orderLimit I A).obj X)

/-- The inverse of `exchangeDerived` in terms of the isomorphisms of derived functors. -/
theorem exchangeDerived_inv_app (X : DerivedCategory.Plus (I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A))
    (h : ∀ M, Injective M →
      (lim : (I ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A).rightAcyclic ((orderLimit I A).obj M)) :
    (exchangeDerived A I).inv.app X =
      ((Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic (orderLimit I A) lim h).inv.app X ≫
        (Functor.rightDerivedFunctorPlusNatIso (exchangeLimits A I)).inv.app X) ≫
          (Functor.rightDerivedFunctorPlusComp (chartLimit I A) lim).app X := by
  rfl

variable {I A}

/-- The derived limit over the orders of the tower of a complex with surjective transition maps is the
derived limit over the charts of its limit over the orders. -/
def recoverLimit (L : CochainComplex.Plus (I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)) (h : SurjectiveOrders L) :
    (derivedOrders A).obj ((derivedTower I A).obj (Plus.Q.obj L)) ≅
      (derivedLimit A I).obj (Plus.Q.obj ((orderLimit I A).mapCochainComplexPlus.obj L)) :=
  haveI := orderLimit_unit_isIso L h
  (exchangeDerived A I).app (Plus.Q.obj L) ≪≫
    (derivedLimit A I).mapIso (asIso ((orderLimit I A).rightDerivedFunctorPlusUnit.app L)).symm

/-- The inverse of `recoverLimit`. -/
theorem recoverLimit_inv (L : CochainComplex.Plus (I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A))
    (h : SurjectiveOrders L) : (recoverLimit L h).inv =
      (derivedLimit A I).map ((orderLimit I A).rightDerivedFunctorPlusUnit.app L) ≫
        (exchangeDerived A I).inv.app (Plus.Q.obj L) := by
  rfl

end Push

end Masullo.PartII.Chapter3.EtaleMixed
