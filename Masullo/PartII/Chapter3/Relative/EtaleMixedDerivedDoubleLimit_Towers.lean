module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDerivedDoubleLimit_Orders
import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects

/-!
# Towers with surjective transition maps, over a category of charts

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15664–15667): "These quotients, and each tower
with `n` fixed, have surjective transition maps in the factorial order, so the limits in that order are
also derived limits."

The statement is proved for diagrams on `K × ℕ+ᵒᵈ`, where `K` is a category of charts, and for bounded
below complexes of such diagrams, over every commutative ring `R`
(`derivedOrdersUnit_isIso_of_surjective`). The proof shows that the diagrams with surjective transition
maps are adapted to the limit: every diagram embeds into one of them (`flasqueOrders`), and the limit is
exact on a short exact sequence whose first term is of this kind (`towerLimit_surjective`).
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
attribute [local instance] essentiallySmall_orders

section Surjective

variable {R : Type u} [CommRing R] {K : Type (u + 1)} [Category.{u} K] {P : Type}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The transition maps in the orders are surjective,
at every chart. -/
@[expose] def SurjectiveOrders [SmallCategory P] (E : K × P ⥤ ModuleCat.{u} R) : Prop :=
  ∀ (c : K) {p q : P} (s : p ⟶ q), Function.Surjective (E.map ((𝟙 c, s) : (c, p) ⟶ (c, q))).hom

/-- A compatible family of elements comes from an element of the limit. -/
theorem exists_limit_element {P : Type} [SmallCategory P] (F : P ⥤ ModuleCat.{u} R)
    (z : ∀ p, F.obj p) (hz : ∀ {p q : P} (s : p ⟶ q), (F.map s).hom (z p) = z q) :
    ∃ x : ↑(limit F), ∀ p, (limit.π F p).hom x = z p := by
  let t : (F ⋙ forget (ModuleCat.{u} R)).sections := ⟨z, fun {_ _} s => hz s⟩
  let h := isLimitOfPreserves (forget (ModuleCat.{u} R)) (limit.isLimit F)
  exact ⟨(Types.isLimitEquivSections h).symm t, fun p => Types.isLimitEquivSections_symm_apply h t p⟩

variable [Preorder P] (E : K × P ⥤ ModuleCat.{u} R)

/-- The diagram whose value at the order `p` is the product of the values of `E` at all orders below
`p`. Its transition maps are projections to subproducts. -/
@[expose] def flasqueOrders : K × P ⥤ ModuleCat.{u} R where
  obj i := ModuleCat.of R (∀ q : {q : P // i.2 ≤ q}, E.obj (i.1, q.val))
  map {i j} s := ModuleCat.ofHom (LinearMap.pi fun q : {q : P // j.2 ≤ q} =>
    (E.map ((s.1, 𝟙 q.val) : (i.1, q.val) ⟶ (j.1, q.val))).hom ∘ₗ
      LinearMap.proj (⟨q.val, (leOfHom s.2).trans q.property⟩ : {q : P // i.2 ≤ q}))
  map_id i := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun q =>
    ConcreteCategory.congr_hom (E.map_id (i.1, q.val)) (x q))
  map_comp {i j l} s t := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun q => by
    let a : (i.1, q.val) ⟶ (j.1, q.val) := (s.1, 𝟙 q.val)
    let b : (j.1, q.val) ⟶ (l.1, q.val) := (t.1, 𝟙 q.val)
    let c : (i.1, q.val) ⟶ (l.1, q.val) := (s.1 ≫ t.1, 𝟙 q.val)
    have h : c = a ≫ b := Prod.ext rfl (Category.comp_id (𝟙 q.val)).symm
    exact ConcreteCategory.congr_hom ((congrArg E.map h).trans (E.map_comp _ _)) _)

open scoped Classical in
/-- The transition maps of `flasqueOrders` are surjective. -/
theorem flasqueOrders_surjective : SurjectiveOrders (flasqueOrders E) := by
  intro c p q s y
  refine ⟨fun r => if h : q ≤ r.val then y ⟨r.val, h⟩ else 0, funext fun r => ?_⟩
  have h : (if h : q ≤ r.val then (show E.obj (c, r.val) from y ⟨r.val, h⟩) else 0) = y r :=
    dite_eq_left r.property
  exact (congrArg (E.map ((𝟙 c, 𝟙 r.val) : (c, r.val) ⟶ (c, r.val))).hom h).trans
    (ConcreteCategory.congr_hom (E.map_id (c, r.val)) (y r))

/-- The embedding of a diagram into `flasqueOrders` by all its transition maps. -/
@[expose] def toFlasque : E ⟶ flasqueOrders E where
  app i := ModuleCat.ofHom (LinearMap.pi fun q : {q : P // i.2 ≤ q} =>
    (E.map ((𝟙 i.1, homOfLE q.property) : i ⟶ (i.1, q.val))).hom)
  naturality i j s := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun q => by
    have h : s ≫ ((𝟙 j.1, homOfLE q.property) : j ⟶ (j.1, q.val)) =
        ((𝟙 i.1, homOfLE ((leOfHom s.2).trans q.property)) : i ⟶ (i.1, q.val)) ≫
          ((s.1, 𝟙 q.val) : (i.1, q.val) ⟶ (j.1, q.val)) :=
      Prod.ext ((Category.comp_id s.1).trans (Category.id_comp s.1).symm) (Subsingleton.elim _ _)
    exact ConcreteCategory.congr_hom ((E.map_comp _ _).symm.trans
      ((congrArg E.map h).trans (E.map_comp _ _))) x)

/-- The map `toFlasque` is a monomorphism. -/
theorem toFlasque_mono : Mono (toFlasque E) := by
  refine (NatTrans.mono_iff_mono_app _).mpr fun i => (ModuleCat.mono_iff_injective _).mpr ?_
  intro x y h
  have h' := congrFun h ⟨i.2, le_rfl⟩
  have e (x : E.obj i) : (E.map ((𝟙 i.1, homOfLE le_rfl) : i ⟶ (i.1, i.2))).hom x = x :=
    ConcreteCategory.congr_hom (E.map_id i) x
  exact (e x).symm.trans (h'.trans (e y))

end Surjective

/-! ### Exactness of the limit of a tower -/

section Exact

variable {R : Type u} [CommRing R] {X₁ X₂ X₃ : ℕ+ᵒᵈ ⥤ ModuleCat.{u} R}

/-- The transition map between two positive orders. -/
@[expose] def orderStep {m n : ℕ+} (h : n ≤ m) : OrderDual.toDual m ⟶ OrderDual.toDual n :=
  homOfLE h

private theorem correct_lift (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)
    (hg : ∀ r, Function.Surjective (g.app r).hom)
    (hfg : ∀ r (x : X₁.obj r), (g.app r).hom ((f.app r).hom x) = 0)
    (hex : ∀ r (x : X₂.obj r), (g.app r).hom x = 0 → ∃ w, (f.app r).hom w = x)
    (hs : ∀ {r r' : ℕ+ᵒᵈ} (s : r ⟶ r'), Function.Surjective (X₁.map s).hom)
    {r r' : ℕ+ᵒᵈ} (s : r ⟶ r') (y : X₃.obj r) (x' : X₂.obj r')
    (hx' : (g.app r').hom x' = (X₃.map s).hom y) :
    ∃ x : X₂.obj r, (g.app r).hom x = y ∧ (X₂.map s).hom x = x' := by
  obtain ⟨z, hz⟩ := hg r y
  have hgs := ConcreteCategory.congr_hom (g.naturality s) z
  have h₀ : (g.app r').hom (x' - (X₂.map s).hom z) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hx'.trans ((congrArg (X₃.map s).hom hz).symm.trans hgs.symm)
  obtain ⟨w, hw⟩ := hex r' _ h₀
  obtain ⟨v, rfl⟩ := hs s w
  have hfs := ConcreteCategory.congr_hom (f.naturality s) v
  refine ⟨z + (f.app r).hom v, ?_, ?_⟩
  · rw [map_add, hfg, add_zero, hz]
  · rw [map_add]
    exact (congrArg ((X₂.map s).hom z + ·) (hfs.symm.trans hw)).trans (add_sub_cancel _ _)

/-- Let `0 → X₁ → X₂ → X₃ → 0` be an exact sequence of towers such that the transition maps of `X₁` are
surjective. Then `lim X₂ → lim X₃` is surjective. -/
theorem towerLimit_surjective (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)
    (hg : ∀ r, Function.Surjective (g.app r).hom)
    (hfg : ∀ r (x : X₁.obj r), (g.app r).hom ((f.app r).hom x) = 0)
    (hex : ∀ r (x : X₂.obj r), (g.app r).hom x = 0 → ∃ w, (f.app r).hom w = x)
    (hs : ∀ {r r' : ℕ+ᵒᵈ} (s : r ⟶ r'), Function.Surjective (X₁.map s).hom) :
    Function.Surjective (limMap g).hom := by
  intro y
  let o (n : ℕ) : ℕ+ᵒᵈ := OrderDual.toDual n.succPNat
  let st (n : ℕ) : o (n + 1) ⟶ o n := orderStep (Nat.succPNat_le_succPNat.mpr (Nat.le_succ n))
  let yy (r : ℕ+ᵒᵈ) : X₃.obj r := (limit.π X₃ r).hom y
  have hy {r r' : ℕ+ᵒᵈ} (s : r ⟶ r') : (X₃.map s).hom (yy r) = yy r' :=
    ConcreteCategory.congr_hom (limit.w X₃ s) y
  let T (n : ℕ) := {x : X₂.obj (o n) // (g.app (o n)).hom x = yy (o n)}
  let next (n : ℕ) (x : T n) : {x' : T (n + 1) // (X₂.map (st n)).hom x'.val = x.val} := by
    let h := correct_lift f g hg hfg hex hs (st n) (yy (o (n + 1))) x.val
      (x.property.trans (hy (st n)).symm)
    exact ⟨⟨h.choose, h.choose_spec.1⟩, h.choose_spec.2⟩
  let x₀ : T 0 := ⟨(hg (o 0) (yy (o 0))).choose, (hg (o 0) (yy (o 0))).choose_spec⟩
  let x (n : ℕ) : T n := Nat.rec x₀ (fun n x => (next n x).val) n
  have hstep (n : ℕ) : (X₂.map (st n)).hom (x (n + 1)).val = (x n).val := (next n (x n)).property
  have hle {n m : ℕ} (h : n ≤ m) (s : o m ⟶ o n) : (X₂.map s).hom (x m).val = (x n).val := by
    induction m, h using Nat.le_induction with
    | base =>
      rw [Subsingleton.elim s (𝟙 _)]
      exact ConcreteCategory.congr_hom (X₂.map_id _) _
    | succ m h ih =>
      have e : s = st m ≫ orderStep (Nat.succPNat_le_succPNat.mpr h) := Subsingleton.elim _ _
      rw [e]
      exact (ConcreteCategory.congr_hom (X₂.map_comp _ _) _).trans
        ((congrArg (X₂.map _).hom (hstep m)).trans (ih _))
  let ι (r : ℕ+ᵒᵈ) : o (OrderDual.ofDual r).natPred ⟶ r :=
    homOfLE (PNat.succPNat_natPred (OrderDual.ofDual r)).ge
  obtain ⟨v, hv⟩ := exists_limit_element X₂ (fun r => (X₂.map (ι r)).hom (x _).val)
    fun {r r'} s => by
      let s' : o (OrderDual.ofDual r).natPred ⟶ o (OrderDual.ofDual r').natPred :=
        orderStep (Nat.succPNat_le_succPNat.mpr (PNat.natPred_le_natPred.mpr (leOfHom s)))
      have e : ι r ≫ s = s' ≫ ι r' := Subsingleton.elim _ _
      refine (ConcreteCategory.congr_hom (X₂.map_comp _ _) _).symm.trans ?_
      refine (ConcreteCategory.congr_hom (congrArg X₂.map e) _).trans ?_
      refine (ConcreteCategory.congr_hom (X₂.map_comp _ _) _).trans ?_
      exact congrArg (X₂.map (ι r')).hom (hle (PNat.natPred_le_natPred.mpr (leOfHom s)) s')
  refine ⟨v, Concrete.limit_ext X₃ _ _ fun r => ?_⟩
  refine (ConcreteCategory.congr_hom (limMap_π g r) v).trans ?_
  refine (congrArg (g.app r).hom (hv r)).trans ?_
  refine (ConcreteCategory.congr_hom (g.naturality (ι r)) _).trans ?_
  exact (congrArg (X₃.map (ι r)).hom (x _).property).trans (hy (ι r))

end Exact

/-! ### Acyclicity -/

section Acyclic

variable {R : Type u} [CommRing R] {K : Type (u + 1)} [Category.{u} K] [EssentiallySmall.{u} K]

private theorem surjective_adapted (S : ShortComplex (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R))
    (hS : S.ShortExact) (h₁ : SurjectiveOrders S.X₁) (h₂ : SurjectiveOrders S.X₂) :
    SurjectiveOrders S.X₃ ∧ (S.map (orderLimit R K ℕ+ᵒᵈ)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hi (i : K × ℕ+ᵒᵈ) : (S.map ((evaluation _ (ModuleCat.{u} R)).obj i)).ShortExact :=
    hS.map_of_exact _
  have hg (i : K × ℕ+ᵒᵈ) : Function.Surjective (S.g.app i).hom :=
    (ModuleCat.epi_iff_surjective _).mp (hi i).epi_g
  refine ⟨fun c p q s y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hg (c, q) y
    obtain ⟨z, rfl⟩ := h₂ c s x
    exact ⟨(S.g.app (c, p)).hom z,
      (ConcreteCategory.congr_hom (S.g.naturality ((𝟙 c, s) : (c, p) ⟶ (c, q))) z).symm⟩
  · have hm : Mono ((orderLimit R K ℕ+ᵒᵈ).map S.f) := inferInstance
    have he : Epi ((orderLimit R K ℕ+ᵒᵈ).map S.g) := by
      have (c : K) : Epi (((orderLimit R K ℕ+ᵒᵈ).map S.g).app c) :=
        (ModuleCat.epi_iff_surjective _).mpr (towerLimit_surjective
          ((Functor.curry.map S.f).app c) ((Functor.curry.map S.g).app c) (fun r => hg (c, r))
          (fun r x => ConcreteCategory.congr_hom (NatTrans.congr_app S.zero (c, r)) x)
          (fun r x hx => (ShortComplex.moduleCat_exact_iff _).mp (hi (c, r)).exact x hx)
          (fun s => h₁ c s))
      exact NatTrans.epi_of_epi_app _
    exact { exact := hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance
            mono_f := hm
            epi_g := he }

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. Towers with surjective transition maps, over a
category of charts, are acyclic for the limit over the orders. -/
theorem SurjectiveOrders.rightAcyclic {E : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R} (h : SurjectiveOrders E) :
    (orderLimit R K ℕ+ᵒᵈ).rightAcyclic E :=
  (orderLimit R K ℕ+ᵒᵈ).le_rightAcyclic (fun E => SurjectiveOrders E)
    (fun E => ⟨flasqueOrders E, flasqueOrders_surjective E, toFlasque E, toFlasque_mono E⟩)
    surjective_adapted E h

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "The limits in that order are also derived
limits": for a bounded below complex of towers with surjective transition maps in every degree the map
from the complex of limits to the derived limit is an isomorphism. -/
theorem derivedOrdersUnit_isIso_of_surjective
    (E : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R))
    (h : ∀ q, SurjectiveOrders (E.obj.X q)) : IsIso ((derivedOrdersUnit R K ℕ+ᵒᵈ).app E) :=
  acyclicUnit (orderLimit R K ℕ+ᵒᵈ) E fun q => (h q).rightAcyclic

variable {M : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
variable {E : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. Let `M → E(-, r)` be a compatible family of maps
of complexes which presents every term of `M` as the limit over `r`, and let the transition maps of `E`
be surjective. Then the map `M → Rlim_r E` is an isomorphism in the derived category of diagrams on the
charts. -/
theorem derivedToOrders_isIso_of_surjective
    (t : (constantOrders R K ℕ+ᵒᵈ).mapCochainComplexPlus.obj M ⟶ E)
    (ht : ∀ q, PresentsLimit (t.hom.f q)) (h : ∀ q, SurjectiveOrders (E.obj.X q)) :
    IsIso (derivedToOrders t) := by
  have h₁ := toOrderLimitPlus_isIso t fun q => (ht q).isIso
  have h₂ := derivedOrdersUnit_isIso_of_surjective E h
  exact IsIso.comp_isIso' (Plus.Q.map_isIso (toOrderLimitPlus t)) h₂

end Acyclic

end Masullo.PartII.Chapter3.EtaleMixed.DoubleLimit
