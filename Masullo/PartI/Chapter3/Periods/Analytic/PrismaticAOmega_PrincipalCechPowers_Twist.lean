module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Powers

/-!
# The Kummer action on the localized Čech powers

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5 and Proposition 9.14. Let `F` be a very small frame
of `E` and let `Γ` be the limit of the Kummer groups. A tuple `g` of `k` elements of `Γ` gives a map
from the localized tower to its Čech power with `k + 1` factors. Its components are the actions of
the partial products of `g`. This is the homogeneous form of the torsor description. We compute the
simplicial operators on these maps. The first face contains the action of the first element.

* `overTwist_one`, `overTwist_mul`: the action on the localized pro-object.
* `cechTwist`: the action of `k + 1` elements on the factors, and its compatibilities.
* `edgeTuple`, `partialProd_edge`: the effect of a map of vertices on tuples of edges.
* `cechPoint`, `cechPoint_map`: the maps given by tuples and the formula for every simplicial
  operator together with restriction to a smaller open.
* `cechPoint_first`, `cechPoint_face`: the face maps.
* `cechZeroIso`, `cechPower_zero`: the Čech power with one factor is the localized pro-object.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber TopologicalSpace
open Masullo.ADI.Scholze
open Analytification AnalyticSite AnalyticEtale ProEtale EnlargedKummer KummerTorus EtaleKummerTower
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower PrincipalOpens affineGeneric
open scoped TensorProduct NormedField Valued

section Edges

variable {G : Type*} [Group G] {k l m : ℕ}

/-- The edges of the simplex with vertices `Fin.partialProd y (σ t)`. -/
@[expose] def edgeTuple (y : Fin l → G) (σ : Fin (k+1) → Fin (l+1)) : Fin k → G := fun t =>
  (Fin.partialProd y (σ t.castSucc))⁻¹ * Fin.partialProd y (σ t.succ)

/-- The vertices of the selected simplex, up to the translation by its first vertex. -/
theorem partialProd_edge (y : Fin l → G) (σ : Fin (k+1) → Fin (l+1)) (t : Fin (k+1)) :
    Fin.partialProd y (σ t) = Fin.partialProd y (σ 0) * Fin.partialProd (edgeTuple y σ) t :=
  (congrFun (Fin.partialProd_left_inv fun t => Fin.partialProd y (σ t)) t).symm

/-- The edges and the translation are determined by the vertices. -/
theorem edgeTuple_unique (y : Fin l → G) (σ : Fin (k+1) → Fin (l+1)) (a : G) (g : Fin k → G)
    (h : ∀ t, Fin.partialProd y (σ t) = a * Fin.partialProd g t) :
    a = Fin.partialProd y (σ 0) ∧ g = edgeTuple y σ := by
  constructor
  · rw [h, Fin.partialProd_zero, mul_one]
  · funext t
    rw [edgeTuple, h, h, ← Fin.partialProd_right_inv g t]
    group

/-- The first face drops the first edge and translates by it. -/
theorem partialProd_first (y : Fin (k+1) → G) (t : Fin (k+1)) :
    Fin.partialProd y (Fin.succAbove 0 t) = y 0 * Fin.partialProd (Fin.tail y) t := by
  rw [Fin.succAbove_zero, Fin.partialProd_succ']

/-- The other faces contract two edges or drop the last one, without a translation. -/
theorem partialProd_face (y : Fin (k+1) → G) (j t : Fin (k+1)) :
    Fin.partialProd y (j.succ.succAbove t) = 1 * Fin.partialProd (j.contractNth (· * ·) y) t := by
  rw [Fin.partialProd_contractNth, one_mul, Function.comp_apply]

private theorem pred_succ {k : ℕ} (j : Fin (k+1)) (s : Fin k) : j.predAbove (j.succAbove s).succ = s.succ := by
  rcases lt_or_ge s.castSucc j with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_le_castSucc _ _ (by
      rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc]; exact h)]
    ext; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_castSucc_lt _ _ (by
      rw [Fin.lt_def, Fin.val_succ, Fin.val_succ, Fin.val_castSucc]
      have : j.val ≤ s.val := h
      omega)]
    ext; rfl

private theorem pred_castSucc {k : ℕ} (j : Fin (k+1)) (s : Fin k) : j.predAbove (j.succAbove s).castSucc = s.castSucc := by
  rcases lt_or_ge s.castSucc j with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_le_castSucc _ _ (by
      rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc]; exact h.le)]
    ext; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_castSucc_lt _ _ (by
      rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc, Fin.val_succ]
      have : j.val ≤ s.val := h
      omega)]
    ext; rfl

/-- A degeneracy inserts the unit. -/
theorem partialProd_degenerate (y : Fin k → G) (j : Fin (k+1)) (t : Fin (k+2)) :
    Fin.partialProd y (j.predAbove t) = 1 * Fin.partialProd (j.insertNth (α := fun _ => G) 1 y) t := by
  rw [one_mul]
  refine Fin.inductionOn t (by simp) fun t ht => ?_
  rw [Fin.partialProd_succ, ← ht]
  refine Fin.succAboveCases j ?_ (fun s => ?_) t
  · rw [Fin.insertNth_apply_same, mul_one, Fin.predAbove_succ_self, Fin.predAbove_castSucc_self]
  · rw [Fin.insertNth_apply_succAbove]
    rw [pred_succ, pred_castSucc, Fin.partialProd_succ]

end Edges

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap O (O ⊗[ℤ] E.obj)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "Xₐ" => affineGeneric c E
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Dₓ" => ProEtale.analyticData (affineGeneric c E) hX
local notation "Γ" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]

/-- Finite limits in the étale site of the affine generic fibre. -/
local instance twistLimits : HasFiniteLimits (AnalyticEtale (affineGeneric c E)) :=
  AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)

section Action

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj)

theorem overTowerTwist_one : overTowerTwist c F (f := f) 1 = 𝟙 _ :=
  NatTrans.ext (funext fun n => overArrow_id c F _ (localAction_model c F n.unop _)
    (RingHom.ext fun x => by
      change localStageAction c F.d F.torus f n.unop 1 x = x
      rw [map_one, AlgEquiv.one_apply]))

theorem overTowerTwist_mul (s t : Γ) : overTowerTwist c F (f := f) (s * t) =
    overTowerTwist c F s ≫ overTowerTwist c F t :=
  NatTrans.ext (funext fun n => overArrow_comp c F _ _ _ (localAction_model c F n.unop _)
    (localAction_model c F n.unop _) (localAction_model c F n.unop _) (RingHom.ext fun x => by
      change localStageAction c F.d F.torus f n.unop (s.val n.unop * t.val n.unop) x =
        localStageAction c F.d F.torus f n.unop (s.val n.unop)
          (localStageAction c F.d F.torus f n.unop (t.val n.unop) x)
      rw [map_mul, AlgEquiv.mul_apply]))

/-- The unit of the Kummer group acts as the identity on the localized pro-object. -/
theorem overTwist_one : overTwist c F (f := f) 1 = 𝟙 _ := by
  apply InducedCategory.hom_ext
  exact (towerMap_congr (overTowerTwist_one c F f)).trans (towerMap_id _)

/-- The Kummer group acts on the localized pro-object. -/
theorem overTwist_mul (s t : Γ) :
    overTwist c F (f := f) (s * t) = overTwist c F s ≫ overTwist c F t := by
  apply InducedCategory.hom_ext
  exact (towerMap_congr (overTowerTwist_mul c F f s t)).trans (towerMap_comp _ _)

variable {f} {k l : ℕ}

/-- The action of `k + 1` elements of the Kummer group on the factors of the Čech power. -/
@[expose] def cechTwist (s : Fin (k+1) → Γ) : cechObject c F f k ⟶ cechObject c F f k :=
  powerLift (cechProj_power c F f k) fun t => cechProj c F f k t ≫ overTwist c F (s t)

theorem cechTwist_proj (s : Fin (k+1) → Γ) (t : Fin (k+1)) :
    cechTwist c F s ≫ cechProj c F f k t = cechProj c F f k t ≫ overTwist c F (s t) :=
  powerLift_proj _ _ t

theorem cechTwist_one : cechTwist c F (f := f) (k := k) 1 = 𝟙 _ :=
  (cechProj_power c F f k).ext fun t => by
    rw [cechTwist_proj, Pi.one_apply, overTwist_one, Category.comp_id, Category.id_comp]

theorem cechTwist_mul (s t : Fin (k+1) → Γ) :
    cechTwist c F (f := f) (s * t) = cechTwist c F s ≫ cechTwist c F t :=
  (cechProj_power c F f k).ext fun i => by
    rw [cechTwist_proj, Pi.mul_apply, overTwist_mul, Category.assoc, cechTwist_proj,
      ← Category.assoc, ← Category.assoc, cechTwist_proj]

theorem cechTwist_open (s : Fin (k+1) → Γ) :
    cechTwist c F s ≫ cechToOpen c F f k = cechToOpen c F f k := proOpen_unique c _ _

variable {g : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj}

/-- The action on the factors is compatible with restriction and with every selection. -/
theorem cechTwist_map (i : principalOpen ψ g ≤ principalOpen ψ f) (σ : Fin (k+1) → Fin (l+1))
    (s : Fin (l+1) → Γ) : cechTwist c F s ≫ cechMap c F i σ =
      cechMap c F i σ ≫ cechTwist c F (s ∘ σ) :=
  (cechProj_power c F f k).ext fun t => by
    rw [Category.assoc, cechMap_proj, ← Category.assoc, cechTwist_proj, Category.assoc,
      overRestrict_twist, Category.assoc, cechTwist_proj, ← Category.assoc (cechMap c F i σ),
      cechMap_proj, Category.assoc, Function.comp_apply]

end Action

section Points

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj) {g : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj} {k l : ℕ}

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5. The map from the localized tower to its Čech
power given by a tuple of elements of the Kummer group. The component with index `t` is the action of
the product of the first `t` elements. -/
@[expose] def cechPoint (y : Fin k → Γ) : overObject c F f ⟶ cechObject c F f k :=
  powerLift (cechProj_power c F f k) fun t => overTwist c F (Fin.partialProd y t)

theorem cechPoint_proj (y : Fin k → Γ) (t : Fin (k+1)) :
    cechPoint c F f y ≫ cechProj c F f k t = overTwist c F (Fin.partialProd y t) :=
  powerLift_proj _ _ t

/-- The map given by a tuple on the finite levels. -/
@[expose] def cechPointStages (y : Fin k → Γ) : overTower c F f ⟶ (overPowers c F f k).W.F :=
  intoStages (Z := overObject c F f) (overPowers c F f k) (sequenceStages (overTower c F f)) fun t =>
    overTowerTwist c F (Fin.partialProd y t)

theorem cechPoint_represents (y : Fin k → Γ) : (sequenceStages (overTower c F f)).Represents
    (overPowers c F f k).W (cechPoint c F f y).hom (cechPointStages c F f y) :=
  into_represents (Z := overObject c F f) (overPowers c F f k) _ (sequenceStages (overTower c F f))
    _ fun _ => towerMap_represents _

theorem cechPoint_open (y : Fin k → Γ) :
    cechPoint c F f y ≫ cechToOpen c F f k = overToOpen c F f := proOpen_unique c _ _

variable {f}

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5. A simplicial operator on the maps given by
tuples, when the selected vertices are the translates by `a` of the vertices of `z`. -/
theorem cechPoint_select (i : principalOpen ψ g ≤ principalOpen ψ f) (σ : Fin (k+1) → Fin (l+1))
    (y : Fin l → Γ) (a : Γ) (z : Fin k → Γ)
    (h : ∀ t, Fin.partialProd y (σ t) = a * Fin.partialProd z t) :
    cechPoint c F g y ≫ cechMap c F i σ =
      overRestrict c F i ≫ overTwist c F a ≫ cechPoint c F f z :=
  (cechProj_power c F f k).ext fun t => by
    rw [Category.assoc, cechMap_proj, ← Category.assoc, cechPoint_proj, h, overRestrict_twist,
      Category.assoc, Category.assoc, cechPoint_proj, overTwist_mul]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5. The formula for every simplicial operator and
every restriction to a smaller open. -/
theorem cechPoint_map (i : principalOpen ψ g ≤ principalOpen ψ f) (σ : Fin (k+1) → Fin (l+1))
    (y : Fin l → Γ) : cechPoint c F g y ≫ cechMap c F i σ = overRestrict c F i ≫
      overTwist c F (Fin.partialProd y (σ 0)) ≫ cechPoint c F f (edgeTuple y σ) :=
  cechPoint_select c F i σ y _ _ (partialProd_edge y σ)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5. The first face map contains the Kummer action
of the first element of the tuple. -/
theorem cechPoint_first (i : principalOpen ψ g ≤ principalOpen ψ f) (y : Fin (k+1) → Γ) :
    cechPoint c F g y ≫ cechMap c F i (Fin.succAbove 0) = overRestrict c F i ≫
      overTwist c F (y 0) ≫ cechPoint c F f (Fin.tail y) :=
  cechPoint_select c F i _ y _ _ (partialProd_first y)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5. The other face maps multiply two adjacent
elements of the tuple, or drop the last element. -/
theorem cechPoint_face (i : principalOpen ψ g ≤ principalOpen ψ f) (y : Fin (k+1) → Γ)
    (j : Fin (k+1)) : cechPoint c F g y ≫ cechMap c F i j.succ.succAbove = overRestrict c F i ≫
      cechPoint c F f (j.contractNth (· * ·) y) := by
  rw [cechPoint_select c F i _ y 1 _ (partialProd_face y j), overTwist_one, Category.id_comp]

/-- The degeneracies insert the unit in the tuple. -/
theorem cechPoint_degenerate (i : principalOpen ψ g ≤ principalOpen ψ f) (y : Fin k → Γ)
    (j : Fin (k+1)) : cechPoint c F g y ≫ cechMap c F i j.predAbove = overRestrict c F i ≫
      cechPoint c F f (j.insertNth (α := fun _ => Γ) 1 y) := by
  rw [cechPoint_select c F i _ y 1 _ (partialProd_degenerate y j), overTwist_one, Category.id_comp]

/-- Restriction to a smaller open does not change the tuple. -/
theorem cechPoint_restrict (i : principalOpen ψ g ≤ principalOpen ψ f) (y : Fin k → Γ) :
    cechPoint c F g y ≫ cechMap c F i id = overRestrict c F i ≫ cechPoint c F f y := by
  rw [cechPoint_select c F i id y 1 y fun _ => (one_mul _).symm, overTwist_one, Category.id_comp]

/-- The simplicial operators of the diagram `cechDiagram` on the maps given by tuples. -/
theorem cechPoint_diagram {x x' : BasisOpens 𝓑 × SimplexCategoryᵒᵖ} (a : x ⟶ x')
    (y : Fin x.2.unop.len → Γ) :
    cechPoint c F (equation c x.1) y ≫ (cechDiagram c F).map a =
      overRestrict c F (equation_le c a.1) ≫
        overTwist c F (Fin.partialProd y (a.2.unop.toOrderHom 0)) ≫
          cechPoint c F (equation c x'.1) (edgeTuple y a.2.unop.toOrderHom) :=
  cechPoint_map c F (equation_le c a.1) a.2.unop.toOrderHom y

end Points

section Zero

/-- The Čech power with one factor is the localized pro-object. -/
@[expose] def cechZeroIso (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj) : cechObject c F f 0 ≅ overObject c F f where
  hom := cechProj c F f 0 0
  inv := cechPoint c F f Fin.elim0
  hom_inv_id := (cechProj_power c F f 0).ext fun t => by
    rw [Category.assoc, cechPoint_proj, Fin.fin_one_eq_zero t, Fin.partialProd_zero, overTwist_one,
      Category.comp_id, Category.id_comp]
  inv_hom_id := by rw [cechPoint_proj, Fin.partialProd_zero, overTwist_one]

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. In degree zero the Čech diagram is the functor of
the localized pro-objects on the principal formal opens. -/
@[expose] def cechPower_zero : (cechPower c F).obj (op (SimplexCategory.mk 0)) ≅ overObjects c F :=
  NatIso.ofComponents (fun b => cechZeroIso c F (equation c b)) fun {_ _} i =>
    cechMap_proj c F (equation_le c i) id 0

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. In degree zero the augmentation of the Čech
diagram is `overAugmentation`. -/
theorem cechPower_zero_augmentation : (cechPower_zero c F).hom ≫ overAugmentation c F =
    powerAugmentation c F (op (SimplexCategory.mk 0)) :=
  NatTrans.ext (funext fun _ => proOpen_unique c _ _)

/-- In degree zero the action on the factor is the action `overObjectsTwist`. -/
theorem cechZero_twist (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj) (s : Fin 1 → Γ) :
    cechTwist c F s ≫ (cechZeroIso c F f).hom = (cechZeroIso c F f).hom ≫ overTwist c F (s 0) :=
  cechTwist_proj c F s 0

end Zero

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
