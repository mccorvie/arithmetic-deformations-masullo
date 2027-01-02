module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsDerived
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsPrecision_Imports

/-!
# The limit over the precision, in the universe of the charts

Complete, Lemma II.2.1.2.1, p. 159. For a diagram on `I × ℕ+ᵒᵈ` with surjective transition maps, the
limit over the precision computes its derived functor (`precisionLimit_unit_isIso`). It carries
injective diagrams to injective diagrams in the next universe (`precisionLimit_injective`), and the
limit over all indices is the iterated limit (`iteratedLimit`). The Mittag-Leffler argument
follows `Masullo.Foundations.ChartSite.NaturalComparison`, whose lemmas are private.
-/


public section
noncomputable section

namespace Masullo.ADIV.StringCobar

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open DerivedCategory.Plus (Q)

universe u

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A]

/-! ### Injective diagrams in the next universe -/

section Injective

variable {I : Type (u + 1)} [Category.{u} I] [EssentiallySmall.{u} I]

private def csu_coind (Y : I ⥤ ModuleCat.{u} A) : I ⥤ ModuleCat.{u} A where
  obj k := ModuleCat.of A (∀ s : SmallModel.{u} I,
    (k ⟶ (equivSmallModel.{u} I).inverse.obj s) →
      (Injective.under (Y.obj ((equivSmallModel.{u} I).inverse.obj s)) : ModuleCat.{u} A))
  map g := ModuleCat.ofHom
    { toFun := fun x s h => x s (g ≫ h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id k := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => funext fun h => ?_)
    exact congrArg (x s) (Category.id_comp h)
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => funext fun h => ?_)
    exact congrArg (x s) (Category.assoc f g h)

private def csu_toCoind (Y : I ⥤ ModuleCat.{u} A) : Y ⟶ csu_coind Y where
  app k := ModuleCat.ofHom (Y := (csu_coind Y).obj k)
    { toFun := fun y s h => (Injective.ι (Y.obj ((equivSmallModel.{u} I).inverse.obj s))).hom
        ((Y.map h).hom y)
      map_add' := fun x y => funext fun s => funext fun h => by
        rw [map_add, map_add]
        rfl
      map_smul' := fun a y => funext fun s => funext fun h => by
        rw [map_smul, map_smul]
        rfl }
  naturality k k' g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => funext fun h => ?_)
    exact congrArg (Injective.ι (Y.obj _)).hom (ConcreteCategory.congr_hom (Y.map_comp g h) x).symm

private theorem csu_toCoind_mono (Y : I ⥤ ModuleCat.{u} A) : Mono (csu_toCoind Y) := by
  have (k : I) : Mono ((csu_toCoind Y).app k) := by
    refine (ModuleCat.mono_iff_injective _).mpr fun x y h => ?_
    let i := (equivSmallModel.{u} I).unitIso.app k
    have h₁ := congrFun (congrFun h ((equivSmallModel.{u} I).functor.obj k)) i.hom
    have h₂ := (ModuleCat.mono_iff_injective (Injective.ι _)).mp inferInstance h₁
    exact (ModuleCat.mono_iff_injective (Y.map i.hom)).mp inferInstance h₂
  exact NatTrans.mono_of_mono_app _

/-- Lifting the modules to the next universe preserves injective diagrams on an essentially small
category. -/
theorem lift_injective (Y : I ⥤ ModuleCat.{u} A) (hY : Injective Y) :
    Injective (Y ⋙ projectionLift A) := by
  have := csu_toCoind_mono Y
  let r := Injective.factorThru (𝟙 Y) (csu_toCoind Y)
  have hr : csu_toCoind Y ≫ r = 𝟙 Y := Injective.comp_factorThru _ _
  let S := ULift.{u + 1} (SmallModel.{u} I)
  let b (s : S) : I := (equivSmallModel.{u} I).inverse.obj s.down
  let M (s : S) : ModuleCat.{u + 1} A := (projectionLift A).obj (Injective.under (Y.obj (b s)))
  have (s : S) : Injective (M s) :=
    (inferInstance : (ModuleCat.uliftFunctor.{u + 1, u} A).PreservesInjectiveObjects).injective_obj
      inferInstance
  have hc : Injective (coRep b M) := injective_coRep
  let p : Y ⋙ projectionLift A ⟶ coRep b M :=
    { app := fun k => ModuleCat.ofHom (X := (projectionLift A).obj (Y.obj k))
          (Y := (coRep b M).obj k)
        { toFun := fun y s h => ULift.up (((csu_toCoind Y).app k).hom y.down s.down h)
          map_add' := fun x y => funext fun s => funext fun h => congrArg ULift.up
            (congrFun (congrFun (map_add ((csu_toCoind Y).app k).hom x.down y.down) s.down) h)
          map_smul' := fun a y => funext fun s => funext fun h => congrArg ULift.up
            (congrFun (congrFun (map_smul ((csu_toCoind Y).app k).hom a y.down) s.down) h) }
      naturality := fun k k' g => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => funext fun h => ?_)
        exact congrArg (fun t => ULift.up (t s.down h))
          (ConcreteCategory.congr_hom ((csu_toCoind Y).naturality g) x.down) }
  let q : coRep b M ⟶ Y ⋙ projectionLift A :=
    { app := fun k => ModuleCat.ofHom (X := (coRep b M).obj k)
          (Y := (projectionLift A).obj (Y.obj k))
        { toFun := fun x => ULift.up ((r.app k).hom fun s h => (x (ULift.up s) h).down)
          map_add' := fun x y => congrArg ULift.up (map_add (r.app k).hom
            (fun s h => (x (ULift.up s) h).down) fun s h => (y (ULift.up s) h).down)
          map_smul' := fun a y => congrArg ULift.up (map_smul (r.app k).hom a
            fun s h => (y (ULift.up s) h).down) }
      naturality := fun k k' g => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        exact congrArg ULift.up (ConcreteCategory.congr_hom (r.naturality g)
          fun s h => (x (ULift.up s) h).down) }
  have e : p ≫ q = 𝟙 _ := by
    refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app hr k) x.down)
  exact (Retract.mk p q e).injective

end Injective

/-! ### The limit over the precision -/

section Precision

attribute [local instance 2000] ChartSite.instHasLimitsModule ChartSite.instGrothendieckDiagram
  ChartSite.instLimAdditive

section Tower
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

-- Adapted from the transition splitting in GeneralBases.Sec6.
private theorem csu_split {A : Type*} [Category* A] [Abelian A]
    {I : Type (u + 1)} [Category.{u} I] [HasCoproducts.{u} A] (T : I ⥤ A) [Injective T]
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

private theorem csu_ml (T : ℕᵒᵖ ⥤ Ab.{u})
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

private theorem csu_pnat :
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

private theorem csu_surj (T : ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)
    (hT : ∀ r : ℕ+, Function.Surjective (T.map (homOfLE (PNat.lt_add_right r 1).le)))
    (d : ℕᵒᵖ ⥤ ℕ+ᵒᵈ) (hd : ∀ k, d.obj k = k.unop.succPNat) (n : ℕ) :
    Function.Surjective (T.map (d.map (homOfLE (Nat.le_succ n)).op)) := by
  generalize d.map (homOfLE (Nat.le_succ n)).op = f
  revert f
  rw [hd, hd]
  intro f
  exact hT n.succPNat

private theorem csu_tower {K L : CochainComplex.Plus (ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)}
    (i : K ⟶ L) (hi : QuasiIso i.hom)
    (hk : ∀ (n : ℤ) (r : ℕ+), Function.Surjective
      ((K.obj.X n).map (homOfLE (PNat.lt_add_right r 1).le)))
    (hl : ∀ (n : ℤ) (r : ℕ+), Function.Surjective
      ((L.obj.X n).map (homOfLE (PNat.lt_add_right r 1).le))) :
    QuasiIso ((lim.mapHomologicalComplex _).map i.hom) := by
  obtain ⟨d, m, ⟨adj⟩, hd⟩ := csu_pnat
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
      (fun n => csu_ml _ (csu_surj _ (hk n) d hd))
      (fun n => csu_ml _ (csu_surj _ (hl n) d hd))
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F).mp
  let a := NatIso.mapHomologicalComplex α (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso
    (((G ⋙ LA).mapHomologicalComplex _).map i.hom)
    (((T ⋙ F).mapHomologicalComplex _).map i.hom)
    (Arrow.isoMk (a.app K.obj) (a.app L.obj) (a.hom.naturality i.hom).symm)).mp hq

end Tower

section Push
variable {I : Type (u + 1)} [Category.{u} I]

private def csu_push : ((I × ℕ+ᵒᵈ) ⥤ ModuleCat.{u} A) ⥤ I ⥤ ModuleCat.{u} A :=
  Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj lim

private instance csu_pushAdd : (csu_push (I := I) (A := A)).Additive where
  map_add {F G f g} := by
    refine NatTrans.ext (funext fun j => ?_)
    suffices lim.map (((Functor.curry.map f).app j) + ((Functor.curry.map g).app j)) =
        lim.map ((Functor.curry.map f).app j) + lim.map ((Functor.curry.map g).app j) from this
    refine limit.hom_ext fun r => ?_
    simp only [limit.map_π, Preadditive.add_comp, Preadditive.comp_add, NatTrans.app_add]

private theorem csu_pushInjective (X : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) (hX : Injective X) :
    Injective (csu_push.obj X) :=
  ((constLimAdj (J := ℕ+ᵒᵈ) (C := ModuleCat.{u} A)).whiskerRight I).map_injective _
    (Functor.currying.symm.functor.injective_obj X)

private theorem csu_pushTransition (X : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) (hX : Injective X)
    (j : I) (r : ℕ+) : Function.Surjective
      (((Functor.curry.obj X).obj j).map (homOfLE (PNat.lt_add_right r 1).le)) := by
  let f : (j, OrderDual.toDual (r + 1)) ⟶ (j, OrderDual.toDual r) :=
    (𝟙 j, homOfLE (PNat.lt_add_right r 1).le)
  have : Epi f := by
    constructor
    intro Z p q hpq
    have e : 𝟙 j ≫ p.1 = 𝟙 j ≫ q.1 := congrArg Prod.fst hpq
    exact Prod.ext ((cancel_epi (𝟙 j)).mp e) (Subsingleton.elim _ _)
  have := csu_split X f
  exact (ModuleCat.epi_iff_surjective (X.map f)).mp inferInstance

private theorem csu_pushQuasi
    {K L : CochainComplex.Plus (I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)}
    (i : K ⟶ L) (hi : QuasiIso i.hom)
    (hk : ∀ (n : ℤ) (j : I) (r : ℕ+), Function.Surjective
      (((Functor.curry.obj (K.obj.X n)).obj j).map (homOfLE (PNat.lt_add_right r 1).le)))
    (hl : ∀ n, Injective (L.obj.X n)) :
    QuasiIso (csu_push.mapCochainComplexPlus.map i).hom := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun j => ?_
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (Prod.sectR j ℕ+ᵒᵈ)
  let k := W.mapCochainComplexPlus.map i
  have h : QuasiIso k.hom := (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    fun r => (HomologicalComplex.quasiIso_iff_evaluation _).mp hi (j,r)
  exact csu_tower k h (fun n => hk n j) (fun n => csu_pushTransition _ (hl n) j)


variable (A I) in
/-- The limit over the precision of a diagram, in the universe of the index category. -/
@[expose] def precisionLimit : (I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) ⥤ I ⥤ ModuleCat.{u + 1} A :=
  Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj (lim ⋙ projectionLift A)

/-- The limit over the precision is additive. -/
instance precisionLimit_additive : (precisionLimit A I).Additive where
  map_add {F G f g} := by
    have h := csu_pushAdd.map_add (f := f) (g := g)
    refine NatTrans.ext (funext fun j => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app h j) x.down)

/-- The limit over the precision carries injective diagrams to injective diagrams. -/
theorem precisionLimit_injective [EssentiallySmall.{u} I] (X : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)
    (hX : Injective X) : Injective ((precisionLimit A I).obj X) :=
  lift_injective _ (csu_pushInjective X hX)

private def csu_lift : (I ⥤ ModuleCat.{u} A) ⥤ I ⥤ ModuleCat.{u + 1} A :=
  (Functor.whiskeringRight _ _ _).obj (projectionLift A)

private instance csu_lift_additive : (csu_lift (A := A) (I := I)).Additive where
  map_add := by intros; exact NatTrans.ext (funext fun _ => rfl)

private theorem csu_lift_quasi {K L : CochainComplex (I ⥤ ModuleCat.{u} A) ℤ} (t : K ⟶ L)
    (ht : QuasiIso t) : QuasiIso ((csu_lift.mapHomologicalComplex (.up ℤ)).map t) := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun j => ?_
  have h := (HomologicalComplex.quasiIso_iff_evaluation _).mp ht j
  exact HomologicalComplex.quasiIso_map_of_preservesHomology
    (((evaluation I (ModuleCat.{u} A)).obj j).mapHomologicalComplex _ |>.map t) (ModuleCat.uliftFunctor.{u + 1, u} A)

/-- The surjectivity of the transition maps in the precision, for a diagram on `I × ℕ+ᵒᵈ`. -/
@[expose] def SurjectivePrecision (M : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) : Prop :=
  ∀ (j : I) (r : ℕ+), Function.Surjective
    (((Functor.curry.obj M).obj j).map (homOfLE (PNat.lt_add_right r 1).le))

private theorem csu_single (M : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) (hM : SurjectivePrecision M) (n : ℤ)
    (j : I) (r : ℕ+) : Function.Surjective (((Functor.curry.obj
      ((ChartSite.inDegreeZero M).obj.X n)).obj j).map (homOfLE (PNat.lt_add_right r 1).le)) := by
  by_cases hn : n = 0
  · subst hn
    let e := Functor.curry.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)
    let e₁ := (e.app j).app (OrderDual.toDual (r + 1))
    let e₀ := (e.app j).app (OrderDual.toDual r)
    have h := (e.hom.app j).naturality (homOfLE (PNat.lt_add_right r 1).le)
    intro y
    obtain ⟨x, hx⟩ := hM j r (e₀.hom.hom y)
    refine ⟨e₁.inv.hom x, ?_⟩
    have h₁ : e₁.hom.hom (e₁.inv.hom x) = x := ConcreteCategory.congr_hom e₁.inv_hom_id x
    have h₂ := ConcreteCategory.congr_hom h (e₁.inv.hom x)
    have h₃ (z) : e₀.inv.hom (e₀.hom.hom z) = z := ConcreteCategory.congr_hom e₀.hom_inv_id z
    refine (h₃ _).symm.trans ((congrArg e₀.inv.hom ?_).trans (h₃ y))
    exact h₂.trans ((congrArg _ h₁).trans hx)
  · have hz : IsZero ((((Functor.curry.obj ((ChartSite.inDegreeZero M).obj.X n)).obj j)).obj
        (OrderDual.toDual r)) :=
      ((evaluation _ (ModuleCat.{u} A)).obj (j, OrderDual.toDual r)).map_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M n hn)
    have hs := ModuleCat.isZero_iff_subsingleton.mp hz
    exact fun y => ⟨0, hs.elim _ _⟩

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. If the transition maps are surjective, the limit over
the precision computes its derived functor. -/
theorem precisionLimit_unit_isIso [EssentiallySmall.{u} (I × ℕ+ᵒᵈ)]
    (M : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) (hM : SurjectivePrecision M) :
    IsIso ((precisionLimit A I).rightDerivedFunctorPlusUnit.app (ChartSite.inDegreeZero M)) := by
  let i := toInjectiveModel (ChartSite.inDegreeZero M)
  have hi : QuasiIso i.hom := (exists_injectiveModel _).choose_spec.choose_spec
  exact unit_isIso_of_resolution _ i hi (isIso_unit_injectiveModel _ _)
    (csu_lift_quasi _ (csu_pushQuasi i hi (csu_single M hM) (injectiveModel_injective _)))

/-! ### The order of the two limits -/

variable [EssentiallySmall.{u} I] [EssentiallySmall.{u} (I × ℕ+ᵒᵈ)]

private theorem csu_post_isIso (F : I ⥤ ModuleCat.{u} A) :
    IsIso (limit.post F (projectionLift A)) := by
  have : PreservesLimitsOfShape I (projectionLift A) :=
    preservesLimitsOfShape_of_equiv (equivSmallModel.{u} I).symm (ModuleCat.uliftFunctor.{u + 1, u} A)
  exact (preservesLimitIso (projectionLift A) F).isIso_hom

variable (A I) in
/-- The limit over all the indices is the limit over `I` of the limits over the precision. -/
@[expose] def iteratedLimit : (lim : (I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) ⥤ _) ⋙ projectionLift A ⟶
    precisionLimit A I ⋙ lim where
  app D := (projectionLift A).map (limitIsoLimitCurryCompLim D).hom ≫
    limit.post (Functor.curry.obj D ⋙ lim) (projectionLift A)
  naturality D E f := by
    have h₁ : lim.map f ≫ (limitIsoLimitCurryCompLim E).hom =
        (limitIsoLimitCurryCompLim D).hom ≫
          limMap (Functor.whiskerRight (Functor.curry.map f) lim) := by
      refine limit.hom_ext fun j => limit.hom_ext fun r => ?_
      simp only [Category.assoc, limitIsoLimitCurryCompLim_hom_π_π, limit.map_π, limMap_π]
      change _ = _ ≫ _ ≫ lim.map ((Functor.curry.map f).app j) ≫ _
      rw [limit.map_π, limitIsoLimitCurryCompLim_hom_π_π_assoc]
      rfl
    have h₂ := limit.map_post (Functor.whiskerRight (Functor.curry.map f) lim) (projectionLift A)
    have h₃ := congrArg (projectionLift A).map h₁
    rw [Functor.map_comp, Functor.map_comp] at h₃
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

/-- The component of `iteratedLimit` at an index. -/
theorem iteratedLimit_π (D : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) (i : I) (r : ℕ+ᵒᵈ) :
    (iteratedLimit A I).app D ≫ limit.π ((precisionLimit A I).obj D) i ≫
      (projectionLift A).map (limit.π ((Functor.curry.obj D).obj i) r) =
        (projectionLift A).map (limit.π D (i, r)) := by
  have h₁ := limit.post_π (Functor.curry.obj D ⋙ lim) (projectionLift A) i
  have h₂ := congrArg (projectionLift A).map (limitIsoLimitCurryCompLim_hom_π_π D (j := i) (k := r))
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁))).trans ?_
  refine Eq.trans ?_ h₂
  rw [Functor.map_comp, Functor.map_comp]

/-- The two orders of the limits agree. -/
instance iteratedLimit_isIso : IsIso (iteratedLimit A I) := by
  have (D : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) : IsIso ((iteratedLimit A I).app D) := by
    have := csu_post_isIso (Functor.curry.obj D ⋙ lim)
    exact IsIso.comp_isIso' (Functor.map_isIso _ _) this
  exact NatIso.isIso_of_isIso_app _

end Push
end Precision
end Masullo.ADIV.StringCobar
