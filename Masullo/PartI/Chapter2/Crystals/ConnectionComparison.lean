module

public import Masullo.PartI.Chapter2.Crystals.Systems
public import Masullo.PartI.Chapter2.Crystals.EdgeCoherence
import Masullo.PartI.Chapter2.Globalisation.EnvelopeMaps
import Masullo.PartI.Chapter2.Crystals.DiagonalEvaluation
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Masullo.PartII.Chapter2.UncompletedCrystals.EdgeAlgebra
import Masullo.PartI.Chapter2.Crystals.ConnectionComparison_Imports

/-! The Taylor comparison in Complete Theorem I.2.2.3.3 (pp. 61–62).
The scalar, differential and generator calculations construct the two comparison
functors and reduce their essential surjectivity to the substitution identities
and coherence of the Taylor maps. -/

public section

noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Opposite ModuleCat Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.ChartLabels
open scoped Simplicial Pointwise

section
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
variable {M N : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} (φ : M ⟶ N) (ℓ : Label R)

private theorem map_powUnit (a : ℕ) (r : ℕ+) (v : systemModule M ℓ r) :
    (pullMap (B := cosimp R (⟨ℓ, r⟩ : Chart R)) (0 : Fin (a + 1)) (φ.app (op ⟨ℓ, r⟩))).hom
      (powUnit M ℓ a r v) = powUnit N ℓ a r ((φ.app (op ⟨ℓ, r⟩)).hom v) :=
  Masullo.PartII.Chapter2.pullMap_gen _ _ v

private theorem map_pullUnitOne (r : ℕ+) (v : systemModule M ℓ r) :
    (pullMap (B := cosimp R (⟨ℓ, r⟩ : Chart R)) (1 : Fin 2) (φ.app (op ⟨ℓ, r⟩))).hom
      (pullUnitOne M ℓ r v) = pullUnitOne N ℓ r ((φ.app (op ⟨ℓ, r⟩)).hom v) :=
  Masullo.PartII.Chapter2.pullMap_gen _ _ v

private theorem condition_map (w : Exps ℓ.generators.val.card → Mlim M ℓ)
    (hw : SeriesCondition ℓ w) : SeriesCondition ℓ (fun ν => MlimMap φ ℓ (w ν)) := by
  intro r
  obtain ⟨k, hk⟩ := (SeriesCondition_def ℓ w).mp hw r
  refine ⟨k, fun ν hn => ?_⟩
  obtain ⟨y, hy⟩ := hk ν hn
  refine ⟨(φ.app (op ⟨ℓ, r⟩)).hom y, ?_⟩
  change (φ.app (op ⟨ℓ, r⟩)).hom ((w ν).1 r) = _
  rw [hy]
  let f : systemModule M ℓ r ⟶ systemModule N ℓ r := φ.app (op ⟨ℓ, r⟩)
  exact f.hom.map_smul (coeffProj ℓ r (coeffScalar ℓ (dScalar r.val))) y

private theorem map_newtonTerm (ν : Exps ℓ.generators.val.card) (r : ℕ+) (v : systemModule M ℓ r) :
    (pullMap (B := cosimp R (⟨ℓ, r⟩ : Chart R)) (0 : Fin 2) (φ.app (op ⟨ℓ, r⟩))).hom
      (newtonTerm ℓ ν r v) = newtonTerm ℓ ν r ((φ.app (op ⟨ℓ, r⟩)).hom v) := by
  let g : powModule M ℓ 1 r ⟶ powModule N ℓ 1 r :=
    pullMap (B := cosimp R (⟨ℓ, r⟩ : Chart R)) (0 : Fin 2) (φ.app (op ⟨ℓ, r⟩))
  let b : (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋1⦌ :=
    Index.res (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R) (newtonB (labelPresentation ℓ) ν)
  have h := g.hom.map_smul b (powUnit M ℓ 1 r v)
  exact h.trans (congrArg (b • ·) (map_powUnit φ ℓ 1 r v))

private theorem map_seriesAt (w : Exps ℓ.generators.val.card → Mlim M ℓ)
    (hw : SeriesCondition ℓ w) (r : ℕ+) :
    (pullMap (B := cosimp R (⟨ℓ, r⟩ : Chart R)) (0 : Fin 2) (φ.app (op ⟨ℓ, r⟩))).hom
      (seriesAt ℓ w r) = seriesAt ℓ (fun ν => MlimMap φ ℓ (w ν)) r := by
  let g : powModule M ℓ 1 r ⟶ powModule N ℓ 1 r :=
    pullMap (B := cosimp R (⟨ℓ, r⟩ : Chart R)) (0 : Fin 2) (φ.app (op ⟨ℓ, r⟩))
  have h := g.hom.toAddMonoidHom.map_finsum (seriesAt_finite ℓ w hw r)
  refine h.trans ?_
  apply congrArg finsum
  funext ν
  exact map_newtonTerm φ ℓ ν r ((w ν).1 r)

end

section
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} {ℓ : Label R}

private theorem prod_ofFn_single {G : Type*} [Monoid G] {n : ℕ}
    (g : Fin n → G) (i : Fin n) (h : ∀ j, j ≠ i → g j = 1) :
    (List.ofFn g).prod = g i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      have : (List.ofFn fun j : Fin n => g j.succ).prod = 1 :=
        List.prod_eq_one (by
          intro x hx
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
          exact h _ (Fin.succ_ne_zero j))
      rw [this, mul_one]
    | succ i' =>
      have h0 : g 0 = 1 := h 0 (Fin.succ_ne_zero i').symm
      rw [h0, one_mul]
      exact ih (fun j : Fin n => g j.succ) i' (fun j hj =>
        h _ (fun e => hj (Fin.succ_injective _ e)))

private theorem b_single_one {n : ℕ} (i : Fin n) : Exps.b (Finsupp.single i 1 : Exps n) = 1 := by
  classical
  let μ : Exps n := Finsupp.single i 1
  change μ.b = 1
  rw [Exps.b_def]
  apply Finset.prod_eq_one
  intro j _
  by_cases h : j = i
  · subst j
    rw [show μ i = 1 from Finsupp.single_eq_same]
    simp only [bScalar, Finset.Icc_eq_empty_of_lt (by decide : 1 < 2), Finset.filter_empty,
      Finset.prod_empty]
  · rw [show μ j = 0 from Finsupp.single_eq_of_ne h]
    simp only [bScalar, Finset.Icc_eq_empty_of_lt (by decide : 0 < 2), Finset.filter_empty,
      Finset.prod_empty]

private theorem powers_single {G : Type*} [Monoid G] {n : ℕ} (g : Fin n → G) (i : Fin n) :
    (List.ofFn fun j => g j ^ (Finsupp.single i 1 : Exps n) j).prod = g i := by
  rw [prod_ofFn_single _ i]
  · exact (congrArg (fun n : ℕ => g i ^ n)
      (show (Finsupp.single i 1 : Exps n) i = 1 from Finsupp.single_eq_same)).trans (pow_one _)
  · intro j hj
    rw [show (Finsupp.single i 1 : Exps n) j = 0 from Finsupp.single_eq_of_ne hj, pow_zero]

private theorem prod_step {G : Type*} [Monoid G] :
    ∀ {n : ℕ} (f g : Fin n → G) (i : Fin n) (a : G), g i = f i * a →
      (∀ j, j ≠ i → g j = f j) → (∀ j, Commute a (f j)) →
      (List.ofFn g).prod = (List.ofFn f).prod * a
  | 0, _, _, i, _, _, _, _ => i.elim0
  | n + 1, f, g, i, a, hi, ho, hc => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, mul_assoc]
    cases i using Fin.cases with
    | zero =>
      have ht : (fun j : Fin n => g j.succ) = fun j => f j.succ :=
        funext fun j => ho _ (Fin.succ_ne_zero j)
      rw [ht, hi, mul_assoc]
      congr 1
      exact (Commute.list_prod_right _ _ (by
        intro x hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        exact hc _)).eq
    | succ i =>
      rw [ho _ (Fin.succ_ne_zero i).symm]
      exact congrArg (f 0 * ·) (prod_step (fun j : Fin n => f j.succ)
        (fun j => g j.succ) i a hi (fun j hj => ho _ (fun h => hj (Fin.succ_injective _ h)))
        (fun _ => hc _))

private def unitExponent {n : ℕ} (i : Fin n) : Exps n := Finsupp.single i 1

private theorem ordered_pow_step {G : Type*} [Monoid G] {n : ℕ} (g : Fin n → G)
    (hc : ∀ i j, Commute (g i) (g j)) (ν : Exps n) (i : Fin n) :
    (List.ofFn fun j => g j ^ (ν + unitExponent i) j).prod =
      (List.ofFn fun j => g j ^ ν j).prod * g i := by
  classical
  apply prod_step _ _ i
  · rw [show (ν + unitExponent i) i = ν i + 1 by
      exact congrArg (ν i + ·) Finsupp.single_eq_same, pow_succ]
  · intro j hj
    rw [show (ν + unitExponent i) j = ν j by
      exact (congrArg (ν j + ·) (Finsupp.single_eq_of_ne hj)).trans (Nat.add_zero _)]
  · intro j
    exact (hc i j).pow_right (ν j)

private theorem first_coefficient (nab : QConnection M ℓ) (i : Fin ℓ.generators.val.card)
    (v : Mlim M ℓ) (w : Exps ℓ.generators.val.card → Mlim M ℓ)
    (hw : ∀ ν, coeffScalar ℓ ν.b • w ν = nab.pow ν v) :
    w (Finsupp.single i 1) = nab.D i v := by
  classical
  let μ : Exps ℓ.generators.val.card := Finsupp.single i 1
  have hb : μ.b = 1 := b_single_one i
  have hp : nab.pow μ = nab.op i := powers_single nab.op i
  have h := hw μ
  rw [hb, coeffScalar, map_one, map_one, one_smul, hp] at h
  exact h

private theorem series_condition (nab : QConnection M ℓ) (hq : nab.IsFactorialQN)
    (v : Mlim M ℓ) (w : Exps ℓ.generators.val.card → Mlim M ℓ)
    (hw : ∀ ν, coeffScalar ℓ ν.b • w ν = nab.pow ν v) : SeriesCondition ℓ w := by
  intro r
  obtain ⟨k, hk⟩ := hq.eventually_zero v r
  exact ⟨k, fun ν hn => hk ν hn _ (hw ν)⟩

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. A map compatible with the Taylor
isomorphisms commutes with the connections, by uniqueness of the first coefficient. -/
theorem stratified_map_commutes (P Q : ConnPair R) (φ : P.X ⟶ Q.X)
    (ℓ : Label R) (i : Fin ℓ.generators.val.card) (v : Mlim P.X.M ℓ) :
    MlimMap φ.hom ℓ ((P.nab ℓ).D i v) = (Q.nab ℓ).D i (MlimMap φ.hom ℓ v) := by
  let μ : Exps ℓ.generators.val.card := Finsupp.single i 1
  apply Subtype.ext
  funext r
  obtain ⟨s, hs⟩ := series_coefficient_continuous ℓ (TowerAt.of_finiteCartesian Q.X.cart ℓ) μ r
  obtain ⟨w, hw, hew⟩ := P.taylor ℓ s v
  obtain ⟨z, hz, hez⟩ := Q.taylor ℓ s (MlimMap φ.hom ℓ v)
  have hc := series_condition (P.nab ℓ) (P.quasiNilpotent ℓ) v w hw
  have hd := series_condition (Q.nab ℓ) (Q.quasiNilpotent ℓ) _ z hz
  have h := congrArg (fun f => f.hom (pullUnitOne P.X.M ℓ s (v.1 s))) (φ.comm ⟨ℓ, s⟩)
  change ((Q.X.strat ⟨ℓ, s⟩).ε.hom).hom
      ((pullMap (B := cosimp R ⟨ℓ, s⟩) 1 (φ.hom.app (op ⟨ℓ, s⟩))).hom
        (pullUnitOne P.X.M ℓ s (v.1 s))) =
    (pullMap (B := cosimp R ⟨ℓ, s⟩) 0 (φ.hom.app (op ⟨ℓ, s⟩))).hom
      (((P.X.strat ⟨ℓ, s⟩).ε.hom).hom (pullUnitOne P.X.M ℓ s (v.1 s))) at h
  rw [map_pullUnitOne φ.hom ℓ, hew] at h
  have hh : ((Q.X.strat ⟨ℓ, s⟩).ε.hom).hom
    (pullUnitOne Q.X.M ℓ s ((φ.hom.app (op ⟨ℓ, s⟩)).hom (v.1 s))) = seriesAt ℓ z s := hez
  have hser : seriesAt ℓ (fun ν => MlimMap φ.hom ℓ (w ν)) s = seriesAt ℓ z s :=
    (map_seriesAt φ.hom ℓ w hc s).symm.trans (h.symm.trans hh)
  have hcoef := hs (fun ν => MlimMap φ.hom ℓ (w ν)) z (condition_map φ.hom ℓ w hc) hd hser
  exact (congrArg (fun u => (MlimMap φ.hom ℓ u).1 r) (first_coefficient (P.nab ℓ) i v w hw)).symm.trans
    (hcoef.trans (congrArg (fun u => u.1 r) (first_coefficient (Q.nab ℓ) i _ z hz)))

private theorem conn_to_strat_full : (ConnPair.toStratified R).Full where
  map_surjective φ := ⟨⟨φ, stratified_map_commutes _ _ φ⟩, rfl⟩

private theorem conn_to_system_faithful : (ConnPair.toSystem R).Faithful where
  map_injective h := ConnPair.Hom.ext (Stratified.Hom.ext (congrArg System.Hom.hom h))

end

section
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} {ℓ : Label R}

-- These comparison calculations adapt the private tensor-unit API of Series.lean.
private def sw340_r39_tensor_unit {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) {P : ModuleCat.{0} A} (v : P) : (ModuleCat.extendScalars f).obj P :=
  ((ModuleCat.extendRestrictScalarsAdj f).unit.app P).hom v

private theorem sw340_r39_pullComp_unit {A B D : CommRingCat.{0}}
    (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) (h : f ≫ g = k)
    (P : ModuleCat.{0} A) (v : P) :
    (pullComp f g k h P).hom.hom (sw340_r39_tensor_unit g.hom (sw340_r39_tensor_unit f.hom v)) =
      sw340_r39_tensor_unit k.hom v := by
  subst k
  let e := (ModuleCat.extendScalarsComp f.hom g.hom).app P
  have he := ModuleCat.extendScalarsComp_hom_app_one_tmul f.hom g.hom P v
  exact (congrArg e.inv.hom he.symm).trans (e.hom_inv_id_apply _)

private theorem sw340_r39_cast_unit {A D : CommRingCat.{0}} (f g : A ⟶ D) (h : f = g)
    (P : ModuleCat.{0} A) (v : P) :
    (eqToIso (congrArg (fun k : A ⟶ D => (ModuleCat.extendScalars k.hom).obj P) h)).hom.hom
      (sw340_r39_tensor_unit f.hom v) = sw340_r39_tensor_unit g.hom v := by
  subst g
  rfl

private theorem sw340_r39_pullSwap_unit {B B' : SimplexCategory ⥤ CommRingCat.{0}} (α : B' ⟶ B)
    {n : ℕ} (i : Fin (n + 1)) (P : ModuleCat.{0} (B'.obj ⦋0⦌)) (v : P) :
    (pullSwap α i).hom.hom (sw340_r39_tensor_unit (α.app ⦋n⦌).hom
      (sw340_r39_tensor_unit (B'.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom v)) =
      sw340_r39_tensor_unit (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom
        (sw340_r39_tensor_unit (α.app ⦋0⦌).hom v) := by
  let θ := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  let f := B'.map θ
  let g := α.app ⦋n⦌
  let f' := α.app ⦋0⦌
  let g' := B.map θ
  let e := pullComp f g (f ≫ g) rfl P
  let e' := pullComp f' g' (f' ≫ g') rfl P
  let E := eqToIso (congrArg
    (fun k : B'.obj ⦋0⦌ ⟶ B.obj ⦋n⦌ => (ModuleCat.extendScalars k.hom).obj P)
    (α.naturality θ))
  let w := sw340_r39_tensor_unit g.hom (sw340_r39_tensor_unit f.hom v)
  let w' := sw340_r39_tensor_unit g'.hom (sw340_r39_tensor_unit f'.hom v)
  change e'.inv.hom (E.hom.hom (e.hom.hom w)) = w'
  have he : E.hom.hom (e.hom.hom w) = e'.hom.hom w' :=
    (congrArg E.hom.hom (sw340_r39_pullComp_unit f g (f ≫ g) rfl P v)).trans
      ((sw340_r39_cast_unit (f ≫ g) (f' ≫ g') (α.naturality θ) P v).trans
        (sw340_r39_pullComp_unit f' g' (f' ≫ g') rfl P v).symm)
  exact (congrArg e'.inv.hom he).trans (e'.hom_inv_id_apply w')

section
open Masullo.ADII.Site

/-- Base change of an edge section along an arrow of charts, using the Cartesian
identification in degree zero. -/
@[expose] def chartEdgeTrans (cart : finiteCartesian (chartRings0 R) M)
    {c c' : Chart R} (f : c ⟶ c') (i : Fin 2) :
    pull (cosimp R c') i (M.obj (op c')) →+ pull (cosimp R c) i (M.obj (op c)) :=
  ((pullSwap (cosimpMap R f) (M' := M.obj (op c')) i ≪≫
    pullMapIso (B := cosimp R c) i (cartIso cart.1 f.op)).hom.hom.toAddMonoidHom).comp
    (((extendRestrictScalarsAdj ((cosimpMap R f).app ⦋1⦌).hom).unit.app
      (pull (cosimp R c') i (M.obj (op c')))).hom.toAddMonoidHom)

private theorem chartEdgeTrans_zero (cart : finiteCartesian (chartRings0 R) M)
    {c c' : Chart R} (f : c ⟶ c') (z : powModule M c'.label 1 c'.r) :
    chartEdgeTrans cart f 0 z = powChartTrans cart f 1 z := by
  obtain ⟨ℓ₀, r₀⟩ := c
  obtain ⟨ℓ₁, r₁⟩ := c'
  rfl

private theorem chartEdgeTrans_gen (cart : finiteCartesian (chartRings0 R) M)
    {c c' : Chart R} (f : c ⟶ c') (i : Fin 2) (v : M.obj (op c')) :
    chartEdgeTrans cart f i (sw340_r39_tensor_unit
      ((cosimp R c').map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom v) =
      sw340_r39_tensor_unit ((cosimp R c).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom
        ((M.map f.op).hom v) := by
  let α := cosimpMap R f
  let p := ((cosimp R c).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom
  let P := M.obj (op c')
  let Q := M.obj (op c)
  let adj := extendRestrictScalarsAdj (α.app ⦋0⦌).hom
  let bc := (adj.homEquiv P Q).symm (M.map f.op)
  have hb : bc.hom (sw340_r39_tensor_unit (α.app ⦋0⦌).hom v) = (M.map f.op).hom v :=
    (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply bc v).symm.trans
      (congrArg (fun k => k.hom v) ((adj.homEquiv P Q).apply_symm_apply _))
  let b := (extendScalars p).map bc
  exact (congrArg b.hom (sw340_r39_pullSwap_unit α i P v)).trans
    (congrArg (sw340_r39_tensor_unit p) hb)

private theorem chartEdgeTrans_smul (cart : finiteCartesian (chartRings0 R) M)
    {c c' : Chart R} (f : c ⟶ c') (i : Fin 2)
    (b : (cosimp R c').obj ⦋1⦌) (z : pull (cosimp R c') i (M.obj (op c'))) :
    chartEdgeTrans cart f i (b • z) =
      ((cosimpMap R f).app ⦋1⦌).hom b • chartEdgeTrans cart f i z := by
  let α := cosimpMap R f
  let u := ((extendRestrictScalarsAdj (α.app ⦋1⦌).hom).unit.app
    (pull (cosimp R c') i (M.obj (op c')))).hom
  let e := (pullSwap α (M' := M.obj (op c')) i ≪≫
    pullMapIso (B := cosimp R c) i (cartIso cart.1 f.op)).hom.hom
  exact (congrArg e (u.map_smul b z)).trans (e.map_smul ((α.app ⦋1⦌).hom b) (u z))

private theorem additive_pull_eq {A B V : Type} [CommRing A] [CommRing B] [AddCommMonoid V]
    (p : A →+* B) (N : ModuleCat.{0} A) (F G : Masullo.PartII.Chapter2.Pull p N →+ V)
    (h : ∀ (b : B) (v : N), F (b • Masullo.PartII.Chapter2.pullGen p N v) =
      G (b • Masullo.PartII.Chapter2.pullGen p N v)) (z : Masullo.PartII.Chapter2.Pull p N) :
    F z = G z :=
  Masullo.PartII.Chapter2.pull_induction p N h (fun x y hx hy =>
    (F.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add x y).symm)) z

private theorem chart_natural_of_sections (cart : finiteCartesian (chartRings0 R) M)
    (s : ∀ c : Chart R, Stratification (cosimp R c) (M.obj (op c)))
    {c c' : Chart R} (f : c ⟶ c')
    (h : ∀ v : M.obj (op c'),
      (s c).ε.hom.hom (chartEdgeTrans cart f 1 (sw340_r39_tensor_unit
        ((cosimp R c').map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom v)) =
      chartEdgeTrans cart f 0 ((s c').ε.hom.hom (sw340_r39_tensor_unit
        ((cosimp R c').map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom v))) :
    (pullSwap (cosimpMap R f) (M' := M.obj (op c')) 1 ≪≫
      pullMapIso (B := cosimp R c) 1 (cartIso cart.1 f.op) ≪≫ (s c).ε).hom =
    ((extendScalars ((cosimpMap R f).app ⦋1⦌).hom).mapIso (s c').ε ≪≫
      pullSwap (cosimpMap R f) (M' := M.obj (op c')) 0 ≪≫
      pullMapIso (B := cosimp R c) 0 (cartIso cart.1 f.op)).hom := by
  let α := cosimpMap R f
  let e := (s c).ε
  let e' := (s c').ε
  apply Masullo.PartII.Chapter2.pull_hom_ext
  intro z
  let p := ((cosimp R c').map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  let F := e.hom.hom.toAddMonoidHom.comp (chartEdgeTrans cart f 1)
  let G := (chartEdgeTrans cart f 0).comp e'.hom.hom.toAddMonoidHom
  have ez : F z = G z := by
    refine additive_pull_eq p (M.obj (op c')) F G (fun b v => ?_) z
    let w := sw340_r39_tensor_unit p v
    let b' := (α.app ⦋1⦌).hom b
    have ea := (congrArg e.hom.hom (chartEdgeTrans_smul cart f 1 b w)).trans
      (e.hom.hom.map_smul b' (chartEdgeTrans cart f 1 w))
    have eb := (congrArg (chartEdgeTrans cart f 0) (e'.hom.hom.map_smul b w)).trans
      (chartEdgeTrans_smul cart f 0 b (e'.hom.hom w))
    exact ea.trans ((congrArg (b' • ·) (h v)).trans eb.symm)
  exact ez
end

private theorem edge_series (X : Stratified R) (ℓ : Label R) (v : Mlim X.M ℓ) :
    ∃! w : Exps ℓ.generators.val.card → Mlim X.M ℓ,
      SeriesCondition ℓ w ∧ ∀ r : ℕ+,
        (X.strat ⟨ℓ, r⟩).ε.hom.hom (pullUnitOne X.M ℓ r (v.1 r)) = seriesAt ℓ w r := by
  let y : ∀ r : ℕ+, powModule X.M ℓ 1 r :=
    fun r => (X.strat ⟨ℓ, r⟩).ε.hom.hom (pullUnitOne X.M ℓ r (v.1 r))
  refine series_unique_expansion ℓ (TowerAt.of_finiteCartesian X.cart ℓ) y ?_
  intro r s hrs
  let α := cosimpMap R (precisionHom ℓ hrs)
  let θ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let P := systemModule X.M ℓ s
  let Q := systemModule X.M ℓ r
  let adj := ModuleCat.extendRestrictScalarsAdj (α.app ⦋0⦌).hom
  let bc := (adj.homEquiv P Q).symm (X.M.map (precisionHom ℓ hrs).op)
  have hbc : bc.hom (sw340_r39_tensor_unit (α.app ⦋0⦌).hom (v.val s)) = v.val r :=
    (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply bc (v.val s)).symm.trans
      ((congrArg (fun k => k.hom (v.val s)) ((adj.homEquiv P Q).apply_symm_apply _)).trans
        (v.property hrs).symm)
  let b := (ModuleCat.extendScalars (B.map θ).hom).map bc
  have he := congrArg b.hom (sw340_r39_pullSwap_unit α 1 P (v.val s))
  have hv := he.trans (congrArg (fun w : Q => pullUnitOne X.M ℓ r w) hbc)
  let z := sw340_r39_tensor_unit (α.app ⦋1⦌).hom (pullUnitOne X.M ℓ s (v.val s))
  have hw := congrArg (fun k => k.hom z) (X.natural (precisionHom ℓ hrs))
  exact (congrArg (X.strat ⟨ℓ, r⟩).ε.hom.hom hv.symm).trans hw

private theorem commute_iterates {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
    {n : ℕ} (p : Fin n → AddMonoid.End A) (q : Fin n → AddMonoid.End B)
    (h : ∀ i x, f (p i x) = q i (f x)) (x : A) :
    f ((List.ofFn p).prod x) = (List.ofFn q).prod (f x) := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.prod_nil]; rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    exact (h 0 _).trans (congrArg (q 0) (ih (fun i => p i.succ) (fun i => q i.succ)
      (fun i => h i.succ)))

private theorem commute_powers {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
    (p : AddMonoid.End A) (q : AddMonoid.End B) (h : ∀ x, f (p x) = q (f x))
    (n : ℕ) (x : A) : f ((p ^ n) x) = (q ^ n) (f x) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (h _).trans (congrArg q ih)

private theorem lim_smul {N : PresheafOfModulesOfCommRing.{0} (chartRings0 R)}
    (φ : M ⟶ N) (a : coeffA ℓ) (x : Mlim M ℓ) :
    MlimMap φ ℓ (a • x) = a • MlimMap φ ℓ x := by
  refine Subtype.ext (funext fun r => ?_)
  let g : systemModule M ℓ r ⟶ systemModule N ℓ r := φ.app (op ⟨ℓ, r⟩)
  exact g.hom.map_smul (coeffProj ℓ r a) (x.val r)

private theorem b_division (hM : TowerAt M ℓ) (ν : Exps ℓ.generators.val.card) (r : ℕ+) :
    ∃ s : ℕ+, ∀ x y : Mlim M ℓ,
      (coeffScalar ℓ ν.b • x).val s = (coeffScalar ℓ ν.b • y).val s → x.val r = y.val r := by
  let U : Submonoid (Polynomial ℤ) :=
    { carrier := {p | ∀ r : ℕ+, ∃ s : ℕ+, ∀ x y : Mlim M ℓ,
        (coeffScalar ℓ p • x).val s = (coeffScalar ℓ p • y).val s → x.val r = y.val r}
      one_mem' := by
        intro r
        refine ⟨r, fun a b e => ?_⟩
        simpa only [coeffScalar, map_one, one_smul] using e
      mul_mem' := by
        intro p q hp hq r
        obtain ⟨s, hs⟩ := hq r
        obtain ⟨t, ht⟩ := hp s
        refine ⟨t, fun x y he => hs x y (ht _ _ ?_)⟩
        simpa only [coeffScalar, map_mul, mul_smul] using he }
  have hb (n : ℕ) : bScalar n ∈ U := by
    classical
    rw [bScalar]
    refine Submonoid.prod_mem _ fun m hm => Submonoid.pow_mem _ ?_ _
    exact tm_division_continuous_Mlim ℓ hM m (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hν : ν.b ∈ U := by
    rw [Exps.b_def]
    exact Submonoid.prod_mem _ fun j _ => hb (ν j)
  exact hν r

private theorem b_cancel (hM : TowerAt M ℓ) (ν : Exps ℓ.generators.val.card)
    {x y : Mlim M ℓ} (he : coeffScalar ℓ ν.b • x = coeffScalar ℓ ν.b • y) : x = y := by
  refine Subtype.ext (funext fun r => ?_)
  obtain ⟨s, hs⟩ := b_division hM ν r
  exact hs x y (congrArg (fun z : Mlim M ℓ => z.val s) he)


private theorem power_continuous (nab : QConnection M ℓ) (ν : Exps ℓ.generators.val.card) (r : ℕ+) :
    ∃ s : ℕ+, ∀ v : Mlim M ℓ, v.val s = 0 → (nab.pow ν v).val r = 0 := by
  let U : Submonoid (AddMonoid.End (Mlim M ℓ)) :=
    { carrier := {f | ∀ r : ℕ+, ∃ s : ℕ+, ∀ v : Mlim M ℓ, v.val s = 0 → (f v).val r = 0}
      one_mem' := fun r => ⟨r, fun _ h => h⟩
      mul_mem' := by
        intro f g hf hg r
        obtain ⟨s, hs⟩ := hf r
        obtain ⟨t, ht⟩ := hg s
        exact ⟨t, fun v hv => hs (g v) (ht v hv)⟩ }
  have hPow : nab.pow ν ∈ U := by
    rw [QConnection.pow_def]
    refine Submonoid.list_prod_mem _ fun f hf => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact Submonoid.pow_mem _ (nab.continuous i) _
  exact hPow r

-- The only use of lifting compatible sections in the morphism argument is to
-- test the two maps on every finite-precision generator.
private def TowerLifts (R : C ⥤ smoothRings.FullSubcategory) : Prop :=
  ∀ (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (ℓ : Label R),
    TowerAt M ℓ → ∀ (r : ℕ+) (x : systemModule M ℓ r), ∃ v : Mlim M ℓ, v.val r = x

private def TowerDensity (R : C ⥤ smoothRings.FullSubcategory) : Prop :=
  ∀ (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (ℓ : Label R),
    TowerAt M ℓ → ∀ {r s : ℕ+}, r ≤ s → ∀ v : Mlim M ℓ, v.val r = 0 →
      ∃ w : Mlim M ℓ,
        w ∈ RingHom.ker (coeffProj ℓ r) • (⊤ : Submodule (coeffA ℓ) (Mlim M ℓ)) ∧ w.val s = v.val s

variable (P Q : ConnPair R) (φ : P.X.M ⟶ Q.X.M)
private theorem commute_coefficients
    (hφ : ∀ (ℓ : Label R) i (v : Mlim P.X.M ℓ),
      MlimMap φ ℓ ((P.nab ℓ).D i v) = (Q.nab ℓ).D i (MlimMap φ ℓ v))
    (ℓ : Label R) (v : Mlim P.X.M ℓ)
    (w : Exps ℓ.generators.val.card → Mlim P.X.M ℓ)
    (z : Exps ℓ.generators.val.card → Mlim Q.X.M ℓ)
    (hw : ∀ ν, coeffScalar ℓ ν.b • w ν = (P.nab ℓ).pow ν v)
    (hz : ∀ ν, coeffScalar ℓ ν.b • z ν = (Q.nab ℓ).pow ν (MlimMap φ ℓ v)) :
    (fun ν => MlimMap φ ℓ (w ν)) = z := by
  funext ν
  apply b_cancel (TowerAt.of_finiteCartesian Q.X.cart ℓ) ν
  exact (lim_smul φ _ _).symm.trans ((congrArg (MlimMap φ ℓ) (hw ν)).trans
    ((commute_iterates (MlimMap φ ℓ) (fun i => (P.nab ℓ).op i ^ ν i)
      (fun i => (Q.nab ℓ).op i ^ ν i)
      (fun i => commute_powers _ _ _ (hφ ℓ i) (ν i)) v).trans (hz ν).symm))

private theorem system_commutes (hlift : TowerLifts R)
    (hφ : ∀ (ℓ : Label R) i (v : Mlim P.X.M ℓ),
      MlimMap φ ℓ ((P.nab ℓ).D i v) = (Q.nab ℓ).D i (MlimMap φ ℓ v))
    (c : Chart R) :
    pullMap (B := cosimp R c) 1 (φ.app (op c)) ≫ (Q.X.strat c).ε.hom =
      (P.X.strat c).ε.hom ≫ pullMap (B := cosimp R c) 0 (φ.app (op c)) := by
  obtain ⟨ℓ, r⟩ := c
  refine Masullo.PartII.Chapter2.pull_hom_ext
    (p := ((cosimp R ⟨ℓ, r⟩).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom)
    (N := systemModule P.X.M ℓ r) (L := powModule Q.X.M ℓ 1 r) (fun x => ?_)
  obtain ⟨v, hv⟩ := hlift P.X.M ℓ (TowerAt.of_finiteCartesian P.X.cart ℓ) r x
  subst x
  obtain ⟨w, hw, ew⟩ := P.taylor ℓ r v
  obtain ⟨z, hz, ez⟩ := Q.taylor ℓ r (MlimMap φ ℓ v)
  have hc := series_condition (P.nab ℓ) (P.quasiNilpotent ℓ) v w hw
  have h := commute_coefficients P Q φ hφ ℓ v w z hw hz
  let f := (pullMap (B := cosimp R (⟨ℓ, r⟩ : Chart R)) (0 : Fin 2) (φ.app (op ⟨ℓ, r⟩))).hom
  exact ((congrArg (Q.X.strat ⟨ℓ, r⟩).ε.hom.hom (map_pullUnitOne φ ℓ r (v.val r))).trans ez).trans
    (((congrArg f ew).trans ((map_seriesAt φ ℓ w hc r).trans
      (congrArg (fun u => seriesAt ℓ u r) h))).symm)

private theorem conn_to_system_full (hlift : TowerLifts R) : (ConnPair.toSystem R).Full where
  map_surjective {P Q} f :=
    ⟨⟨⟨f.hom, system_commutes P Q f.hom hlift f.comm⟩, f.comm⟩, rfl⟩

-- Restrict the last-position coefficient comparison of Series.lean to a = 0.
section
open Masullo.ADII.Site Masullo.ADII.Scholze.RelativeNerve Hab
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
variable (ℓ)
private theorem sw340_r39_coeffProj_scalar (r : ℕ+) (s : S) :
    coeffProj ℓ r (coeffScalar ℓ s) =
      Index.res (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R) (scalarB (labelPresentation ℓ) 0 s) := by
  let U := (labelPresentation ℓ).blocks 0
  let X := U.fractional
  let b := scalarB (labelPresentation ℓ) 0 s
  have hs : coeffScalar ℓ s = U.toHabiroEnvelope b :=
    (ToricPresentation.toHabiroEnvelope_algebraMap U s).symm
  rw [hs]
  have he : X.GHEquiv.symm (X.HSystem.of b) = X.GSystem.of b := by
    exact X.HSystem.map_of X.GSystem (RingHom.id _) (fun n => 3 * n)
      (fun _ _ hle => Nat.mul_le_mul_left 3 hle) X.H_three_le_G b
  exact congrArg (fun z : X.GSystem.limit => z.val r.val) he

private theorem sw340_r39_ringMap_scalar {X Y : Index R} (f : X ⟶ Y) (s : S) :
    (Index.ringMap f).hom (Y.res (algebraMap P[(Y.a.len + 1) * Y.chart.label.generators.val.card] _
      (algebraMap S P[(Y.a.len + 1) * Y.chart.label.generators.val.card] s))) =
      X.res (algebraMap P[(X.a.len + 1) * X.chart.label.generators.val.card] _
        (algebraMap S P[(X.a.len + 1) * X.chart.label.generators.val.card] s)) := by
  obtain ⟨g, _, hg⟩ := Index.ringMap_spec f
  rw [hg, Masullo.Complete.Globalisation.fractionalMap_eq_tensorMap,
    g.tensorMap_algebraMap, g.over]

private theorem sw340_r39_powUnit_smul (a : ℕ) (r : ℕ+) (s : S) (v : systemModule M ℓ r) :
    powUnit M ℓ a r (coeffProj ℓ r (coeffScalar ℓ s) • v) =
      powScalar ℓ a r s (powUnit M ℓ a r v) := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let f := (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)).hom
  let u := ((ModuleCat.extendRestrictScalarsAdj f).unit.app (systemModule M ℓ r)).hom
  let t : B.obj ⦋0⦌ := coeffProj ℓ r (coeffScalar ℓ s)
  have hf := sw340_r39_ringMap_scalar
    (Index.degMap R (⟨ℓ, r⟩ : Chart R) (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)) s
  have he : f t = Index.res (⟨⟨ℓ, r⟩, ⦋a⦌⟩ : Index R) (scalarB (labelPresentation ℓ) a s) :=
    (congrArg f (sw340_r39_coeffProj_scalar ℓ r s)).trans hf
  exact (u.map_smul t v).trans (congrArg (fun z : B.obj ⦋a⦌ => z • powUnit M ℓ a r v) he)

private theorem sw340_r39_powTrans_unit (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s)
    (v : systemModule M ℓ s) :
    powTrans ℓ hM a h (powUnit M ℓ a s v) = powUnit M ℓ a r (systemTrans M ℓ h v) := by
  let α := cosimpMap R (precisionHom ℓ h)
  let θ := SimplexCategory.const ⦋0⦌ ⦋a⦌ 0
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let P := systemModule M ℓ s
  let Q := systemModule M ℓ r
  let adj := ModuleCat.extendRestrictScalarsAdj (α.app ⦋0⦌).hom
  let bc := (adj.homEquiv P Q).symm (M.map (precisionHom ℓ h).op)
  have hbc : bc.hom (sw340_r39_tensor_unit (α.app ⦋0⦌).hom v) = systemTrans M ℓ h v :=
    (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply bc v).symm.trans
      (congrArg (fun k => k.hom v) ((adj.homEquiv P Q).apply_symm_apply _))
  let b := (ModuleCat.extendScalars (B.map θ).hom).map bc
  have he := congrArg b.hom (sw340_r39_pullSwap_unit α 0 P v)
  exact he.trans (congrArg (fun w : Q => powUnit M ℓ a r w) hbc)

private theorem sw340_r39_tensor_unit_bijective {A : Type} [CommRing A]
    (f : A →+* A) (hf : f = RingHom.id A) (P : ModuleCat.{0} A) :
    Function.Bijective (sw340_r39_tensor_unit f (P := P)) := by
  subst f
  let e := (ModuleCat.extendScalarsId A).app P
  have he : sw340_r39_tensor_unit (RingHom.id A) (P := P) = e.inv.hom :=
    funext fun x => (ModuleCat.extendScalarsId_inv_app_apply P x).symm
  rw [he]
  exact e.symm.toLinearEquiv.bijective

private theorem sw340_r39_powUnit_zero_bijective (r : ℕ+) :
    Function.Bijective (powUnit M ℓ 0 r) := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let f := B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
  have hf : f = 𝟙 (B.obj ⦋0⦌) := by
    simp only [f, SimplexCategory.const_eq_id, B.map_id]
  exact sw340_r39_tensor_unit_bijective f.hom (congrArg CommRingCat.Hom.hom hf)
    (systemModule M ℓ r)

private def sw340_r39_lift_series (v : Exps ℓ.generators.val.card → Mlim M ℓ) :
    Exps ℓ.generators.val.card → ∀ r, powModule M ℓ 0 r := fun ν r => powUnit M ℓ 0 r ((v ν).1 r)

private theorem sw340_r39_lift_series_iff (hM : TowerAt M ℓ)
    (v : Exps ℓ.generators.val.card → Mlim M ℓ) :
    LastAdmissible hM 0 (sw340_r39_lift_series ℓ v) ↔ SeriesCondition ℓ v := by
  constructor
  · intro hv r
    obtain ⟨N, hN⟩ := hv.2 r
    refine ⟨N, fun ν hν => ?_⟩
    obtain ⟨z, hz⟩ := hN ν hν
    obtain ⟨w, rfl⟩ := (sw340_r39_powUnit_zero_bijective (M := M) ℓ r).2 z
    refine ⟨w, (sw340_r39_powUnit_zero_bijective (M := M) ℓ r).1 ?_⟩
    exact hz.trans (sw340_r39_powUnit_smul ℓ 0 r (dScalar r.val) w).symm
  · intro hv
    refine ⟨fun ν r s h => ?_, fun r => ?_⟩
    · exact (congrArg (powUnit M ℓ 0 r) ((v ν).2 h)).trans
        (sw340_r39_powTrans_unit ℓ hM 0 h ((v ν).1 s)).symm
    · obtain ⟨N, hN⟩ := (SeriesCondition_def ℓ v).mp hv r
      refine ⟨N, fun ν hν => ?_⟩
      obtain ⟨w, hw⟩ := hN ν hν
      exact ⟨powUnit M ℓ 0 r w, (congrArg (powUnit M ℓ 0 r) hw).trans
        (sw340_r39_powUnit_smul ℓ 0 r (dScalar r.val) w)⟩

private theorem sw340_r39_lift_series_term (L : LastOps M ℓ 0 0)
    (v : Exps ℓ.generators.val.card → Mlim M ℓ) (r : ℕ+) (ν : Exps ℓ.generators.val.card) :
    lastTerm L r ν (sw340_r39_lift_series ℓ v ν r) = newtonTerm ℓ ν r ((v ν).1 r) := by
  have hp (a : ℕ) (w : systemModule M ℓ r) : pureB M ℓ a r 1 w = powUnit M ℓ a r w := by
    let X : Index R := ⟨⟨ℓ, r⟩, ⦋a⦌⟩
    let B := (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌
    let P : ModuleCat B := powModule M ℓ a r
    let w' : P := powUnit M ℓ a r w
    have h1 : (1 : B) • w' = w' := one_smul B w'
    exact (congrArg (fun t : B => t • w') ((Ideal.Quotient.mk
      (X.presentation.fractional.G r.val)).map_one)).trans h1
  have hi : L.inc r (powUnit M ℓ 0 r ((v ν).1 r)) = powUnit M ℓ 1 r ((v ν).1 r) := by
    rw [← hp 0, L.inc_spec, map_one, hp]
  exact congrArg (fun w : powModule M ℓ 1 r =>
    (show (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋1⦌ from
      Index.res (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R) (newtonB (labelPresentation ℓ) ν)) • w) hi

private theorem sw340_r39_lift_series_expansion (L : LastOps M ℓ 0 0)
    (v : Exps ℓ.generators.val.card → Mlim M ℓ) (y : ∀ r, powModule M ℓ 1 r)
    (hv : SeriesCondition ℓ v) :
    LastExpansion L (sw340_r39_lift_series ℓ v) y ↔ ∀ r, y r = seriesAt ℓ v r := by
  classical
  have hf (r : ℕ+) := seriesAt_finite ℓ v hv r
  have he (r : ℕ+) (t : Finset (Exps ℓ.generators.val.card)) (ht : (hf r).toFinset ⊆ t) :
      seriesAt ℓ v r = ∑ ν ∈ t, lastTerm L r ν (sw340_r39_lift_series ℓ v ν r) := by
    unfold seriesAt
    simp only [sw340_r39_lift_series_term]
    exact finsum_eq_sum_of_support_subset _ (fun ν hν => ht ((Set.Finite.mem_toFinset _).mpr hν))
  constructor
  · intro h r
    obtain ⟨s, hs⟩ := h r
    exact (hs (s ∪ (hf r).toFinset) Finset.subset_union_left).trans
      (he r _ Finset.subset_union_right).symm
  · intro h r
    exact ⟨(hf r).toFinset, fun t ht => (h r).trans (he r t ht)⟩

end

private theorem transfer_iterates {A B : Type} [AddCommGroup A] (f : A → B)
    {n : ℕ} (p : Fin n → AddMonoid.End A) (q : Fin n → Function.End B)
    (h : ∀ i x, f (p i x) = q i (f x)) (x : A) :
    f ((List.ofFn p).prod x) = (List.ofFn q).prod (f x) := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.prod_nil]; rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    exact (h 0 _).trans (congrArg (q 0) (ih (fun i => p i.succ) (fun i => q i.succ)
      (fun i => h i.succ)))

private theorem transfer_powers {A B : Type} [AddCommGroup A] (f : A → B)
    (p : AddMonoid.End A) (q : Function.End B) (h : ∀ x, f (p x) = q (f x))
    (n : ℕ) (x : A) : f ((p ^ n) x) = (q ^ n) (f x) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (h _).trans (congrArg q ih)

section
variable {A B H V : Type} [CommRing A] [CommRing B] [CommRing H]
  [AddCommGroup V] [Module H V]

private theorem descend_semilinear (p : A →+* B) (q : H →+* A) (N : ModuleCat.{0} A) (P : ModuleCat.{0} B)
    (l : V → N) (hl : Function.Surjective l) (hq : Function.Surjective q)
    (hla : ∀ v w, l (v + w) = l v + l w)
    (hls : ∀ a v, l (a • v) = q a • l v)
    (E : V → P) (hea : ∀ v w, E (v + w) = E v + E w)
    (hes : ∀ a v, E (a • v) = p (q a) • E v)
    (heq : ∀ v w, l v = l w → E v = E w) :
    ∃ f : Masullo.PartII.Chapter2.Pull p N ⟶ P,
      ∀ v, f.hom (Masullo.PartII.Chapter2.pullGen p N (l v)) = E v := by
  choose lift hs using hl
  let u : N →ₛₗ[p] P :=
    { toFun x := E (lift x)
      map_add' x y := by
        have h : l (lift (x + y)) = l (lift x + lift y) :=
          (hs _).trans ((hla _ _).trans (congrArg₂ (· + ·) (hs x) (hs y))).symm
        exact (heq _ _ h).trans (hea _ _)
      map_smul' a x := by
        obtain ⟨b, hb⟩ := hq a
        have h : l (lift (a • x)) = l (b • lift x) :=
          (hs _).trans ((hls _ _).trans (congrArg₂ (· • ·) hb (hs x))).symm
        exact (heq _ _ h).trans ((hes b (lift x)).trans
          (congrArg (fun a => p a • E (lift x)) hb)) }
  refine ⟨Masullo.PartII.Chapter2.pullLift p u, fun v => ?_⟩
  exact (Masullo.PartII.Chapter2.pullLift_gen p u (l v)).trans (heq _ _ (hs _))
end

section
variable (X : Stratified R) (ℓ : Label R)
/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The edge transport of a section
at each precision. -/
@[expose] def edgeValue (v : Mlim X.M ℓ) (r : ℕ+) : powModule X.M ℓ 1 r :=
  (X.strat ⟨ℓ, r⟩).ε.hom.hom (pullUnitOne X.M ℓ r (v.val r))


private theorem seriesCondition_add {w z : Exps ℓ.generators.val.card → Mlim M ℓ}
    (hw : SeriesCondition ℓ w) (hz : SeriesCondition ℓ z) :
    SeriesCondition ℓ (fun ν => w ν + z ν) := by
  intro r
  obtain ⟨a, ha⟩ := (SeriesCondition_def ℓ w).mp hw r
  obtain ⟨b, hb⟩ := (SeriesCondition_def ℓ z).mp hz r
  refine ⟨max a b, fun ν hν => ?_⟩
  obtain ⟨x, hx⟩ := ha ν ((le_max_left a b).trans hν)
  obtain ⟨y, hy⟩ := hb ν ((le_max_right a b).trans hν)
  refine ⟨x + y, ?_⟩
  change (w ν).val r + (z ν).val r = _
  rw [hx, hy, smul_add]

private theorem seriesAt_add {w z : Exps ℓ.generators.val.card → Mlim M ℓ}
    (hw : SeriesCondition ℓ w) (hz : SeriesCondition ℓ z) (r : ℕ+) :
    seriesAt ℓ (fun ν => w ν + z ν) r = seriesAt ℓ w r + seriesAt ℓ z r := by
  have e (ν : Exps ℓ.generators.val.card) :
      newtonTerm ℓ ν r ((w ν + z ν).val r) =
        newtonTerm ℓ ν r ((w ν).val r) + newtonTerm ℓ ν r ((z ν).val r) := by
    change newtonTerm ℓ ν r ((w ν).val r + (z ν).val r) = _
    let f := ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).hom
    let u := ((extendRestrictScalarsAdj f).unit.app (systemModule M ℓ r)).hom
    let b : (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋1⦌ :=
      Index.res (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R) (newtonB (labelPresentation ℓ) ν)
    exact (congrArg (fun z : powModule M ℓ 1 r => b • z)
      (u.map_add ((w ν).val r) ((z ν).val r))).trans
      (smul_add b (powUnit M ℓ 1 r ((w ν).val r)) (powUnit M ℓ 1 r ((z ν).val r)))
  exact (congrArg finsum (funext e)).trans
    (finsum_add_distrib (seriesAt_finite ℓ w hw r) (seriesAt_finite ℓ z hz r))

private theorem edgeValue_add (x y : Mlim X.M ℓ) (r : ℕ+) :
    edgeValue X ℓ (x + y) r = edgeValue X ℓ x r + edgeValue X ℓ y r := by
  change (X.strat ⟨ℓ, r⟩).ε.hom.hom (pullUnitOne X.M ℓ r (x.val r + y.val r)) = _
  let f := ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  let u := ((extendRestrictScalarsAdj f).unit.app (systemModule X.M ℓ r)).hom
  let e := (X.strat ⟨ℓ, r⟩).ε.hom.hom
  exact (congrArg e (u.map_add (x.val r) (y.val r))).trans
    (e.map_add (pullUnitOne X.M ℓ r (x.val r)) (pullUnitOne X.M ℓ r (y.val r)))

private theorem edgeValue_zero (r : ℕ+) : edgeValue X ℓ 0 r = 0 := by
  change (X.strat ⟨ℓ, r⟩).ε.hom.hom (pullUnitOne X.M ℓ r 0) = _
  let f := ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  let u := ((extendRestrictScalarsAdj f).unit.app (systemModule X.M ℓ r)).hom
  let e := (X.strat ⟨ℓ, r⟩).ε.hom.hom
  exact (congrArg e u.map_zero).trans e.map_zero

private def edgeCoefficients (v : Mlim X.M ℓ) : Exps ℓ.generators.val.card → Mlim X.M ℓ :=
  (edge_series X ℓ v).exists.choose

private theorem edgeCoefficients_spec (v : Mlim X.M ℓ) :
    SeriesCondition ℓ (edgeCoefficients X ℓ v) ∧
      ∀ r, edgeValue X ℓ v r = seriesAt ℓ (edgeCoefficients X ℓ v) r :=
  (edge_series X ℓ v).exists.choose_spec

private theorem edgeCoefficients_add (x y : Mlim X.M ℓ) :
    edgeCoefficients X ℓ (x + y) = fun ν => edgeCoefficients X ℓ x ν + edgeCoefficients X ℓ y ν := by
  have hx := edgeCoefficients_spec X ℓ x
  have hy := edgeCoefficients_spec X ℓ y
  apply (edge_series X ℓ (x + y)).unique (edgeCoefficients_spec X ℓ (x + y))
  refine ⟨seriesCondition_add ℓ hx.1 hy.1, fun r => ?_⟩
  exact (edgeValue_add X ℓ x y r).trans ((congrArg₂ (· + ·) (hx.2 r) (hy.2 r)).trans
    (seriesAt_add ℓ hx.1 hy.1 r).symm)

private theorem edgeCoefficients_zero :
    edgeCoefficients X ℓ 0 = fun _ => 0 :=
  (edge_series X ℓ 0).unique (edgeCoefficients_spec X ℓ 0)
    ⟨seriesCondition_zero ℓ, fun r => (edgeValue_zero X ℓ r).trans (seriesAt_zero ℓ r).symm⟩

/-- Paper: Complete Theorem I.2.2.3.3, equation (I.2.2.3.6), p. 61.
The additive operator obtained from the first Newton coefficient of the edge transport. -/
def stratificationOperator (i : Fin ℓ.generators.val.card) : Mlim X.M ℓ →+ Mlim X.M ℓ where
  toFun v := edgeCoefficients X ℓ v (Finsupp.single i 1)
  map_zero' := congrFun (edgeCoefficients_zero X ℓ) _
  map_add' x y := congrFun (edgeCoefficients_add X ℓ x y) _

private theorem stratificationOperator_continuous (i : Fin ℓ.generators.val.card) (r : ℕ+) :
    ∃ s : ℕ+, ∀ v : Mlim X.M ℓ, v.val s = 0 → (stratificationOperator X ℓ i v).val r = 0 := by
  let ν : Exps ℓ.generators.val.card := Finsupp.single i 1
  obtain ⟨s, hs⟩ := series_coefficient_continuous ℓ (TowerAt.of_finiteCartesian X.cart ℓ) ν r
  refine ⟨s, fun v hv => ?_⟩
  have e : edgeValue X ℓ v s = 0 := by
    exact (congrArg (fun x => (X.strat ⟨ℓ, s⟩).ε.hom.hom (pullUnitOne X.M ℓ s x)) hv).trans
      (edgeValue_zero X ℓ s)
  exact hs (edgeCoefficients X ℓ v) (fun _ => 0) (edgeCoefficients_spec X ℓ v).1
    (seriesCondition_zero ℓ) (((edgeCoefficients_spec X ℓ v).2 s).symm.trans
      (e.trans (seriesAt_zero ℓ s).symm))

private theorem edgeValue_compat (v : Mlim X.M ℓ) :
    powCompat ℓ (TowerAt.of_finiteCartesian X.cart ℓ) 1 (edgeValue X ℓ v) := by
  have h := edgeCoefficients_spec X ℓ v
  rw [show edgeValue X ℓ v = seriesAt ℓ (edgeCoefficients X ℓ v) from funext h.2]
  intro r s hrs
  exact seriesAt_compat ℓ _ _ h.1 hrs

private theorem stratificationOperator_from_jet (L : LastOps X.M ℓ 0 0)
    (i : Fin ℓ.generators.val.card) (v : Mlim X.M ℓ) (r : ℕ+) :
    L.ev r (L.diff i r (edgeValue X ℓ v (r + 1))) =
      powUnit X.M ℓ 0 r ((stratificationOperator X ℓ i v).val r) := by
  let μ : Exps ℓ.generators.val.card := Finsupp.single i 1
  let w := edgeCoefficients X ℓ v
  let ht := TowerAt.of_finiteCartesian X.cart ℓ
  have hw := edgeCoefficients_spec X ℓ v
  have ha := (sw340_r39_lift_series_iff ℓ ht w).mpr hw.1
  have hb := (sw340_r39_lift_series_expansion ℓ L w (edgeValue X ℓ v) hw.1).mpr hw.2
  have hj := last_extract ht L _ ha.1 _ (edgeValue_compat X ℓ v) hb μ r
  let d : Fin ℓ.generators.val.card → Function.End (∀ s, powModule X.M ℓ 1 s) :=
    fun j z s => L.diff j s (z (s + 1))
  have he : lastJet L μ (edgeValue X ℓ v) r =
      L.ev r (L.diff i r (edgeValue X ℓ v (r + 1))) :=
    congrArg (fun k : Function.End (∀ s, powModule X.M ℓ 1 s) =>
      L.ev r (k (edgeValue X ℓ v) r)) (powers_single d i)
  have hz : powScalar ℓ 0 r μ.b (powUnit X.M ℓ 0 r ((w μ).val r)) =
      powUnit X.M ℓ 0 r ((w μ).val r) := by
    let q : BV (labelPresentation ℓ) 0 →+* (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋0⦌ :=
      Ideal.Quotient.mk (((labelPresentation ℓ).blocks 0).fractional.G r.val)
    have hq : q (scalarB (labelPresentation ℓ) 0 μ.b) = 1 :=
      (congrArg (fun a => q (scalarB (labelPresentation ℓ) 0 a)) (b_single_one i)).trans
        ((congrArg q (map_one (scalarB (labelPresentation ℓ) 0))).trans (map_one q))
    exact (congrArg (fun b => b • powUnit X.M ℓ 0 r ((w μ).val r)) hq).trans (one_smul _ _)
  exact he.symm.trans (hj.trans hz)

/-- Paper: Complete Theorem I.2.2.3.3, p. 61, normalization in degree one.
Evaluating the edge transport on the diagonal recovers the original section. -/
theorem stratification_edge_evaluation (L : LastOps X.M ℓ 0 0) :
    ∀ v r, L.ev r (edgeValue X ℓ v r) = powUnit X.M ℓ 0 r (v.val r) := by
  intro v r
  exact normalized_edge_eval ℓ X L r (v.val r)

/-- Paper: Complete Theorem I.2.2.3.3, equation (I.2.2.3.7), pp. 61–62.
Differentiation of the cocycle in the last position and evaluation at the preceding
position identifies the derivative of the edge transport with transport of the first coefficient. -/
theorem stratification_edge_derivative (L : LastOps X.M ℓ 0 0) :
    ∀ i v r, L.diff i r (edgeValue X ℓ v (r + 1)) =
      edgeValue X ℓ (stratificationOperator X ℓ i v) r := by
  intro i v r
  exact differentiated_edge_cocycle ℓ X L i r (v.val (r + 1))
    ((stratificationOperator X ℓ i v).val r) (stratificationOperator_from_jet X ℓ L i v r)

private theorem edgeValue_smul (f : coeffA ℓ) (v : Mlim X.M ℓ) (r : ℕ+) :
    edgeValue X ℓ (f • v) r =
      ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
        (coeffProj ℓ r f) • edgeValue X ℓ v r := by
  let p := ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  let u := ((extendRestrictScalarsAdj p).unit.app (systemModule X.M ℓ r)).hom
  let e := (X.strat ⟨ℓ, r⟩).ε.hom.hom
  exact (congrArg e (u.map_smul (coeffProj ℓ r f) (v.val r))).trans
    (e.map_smul (p (coeffProj ℓ r f)) (pullUnitOne X.M ℓ r (v.val r)))

/-- Paper: Complete Theorem I.2.2.3.3, p. 61.
The first coefficient of the edge transport obeys the twisted scalar rule. -/
theorem stratificationOperator_leibniz (i : Fin ℓ.generators.val.card)
    (f : coeffA ℓ) (v : Mlim X.M ℓ) :
    stratificationOperator X ℓ i (f • v) =
      coeffPartial ℓ i f • v + coeffSigma ℓ i f • stratificationOperator X ℓ i v := by
  obtain ⟨L⟩ := lastOps_exists (M := X.M) (ℓ := ℓ) 0 0
  let ht := TowerAt.of_finiteCartesian X.cart ℓ
  let D := stratificationOperator X ℓ i
  apply Subtype.ext
  funext r
  apply (sw340_r39_powUnit_zero_bijective (M := X.M) ℓ r).1
  have hcompat := edgeValue_compat X ℓ v (show r ≤ r + 1 from Nat.le_succ r.val)
  rw [← stratificationOperator_from_jet X ℓ L i (f • v) r,
    edgeValue_smul X ℓ f v (r + 1), last_diff_position_smul ℓ ht L,
    ← hcompat, (L.ev r).map_add]
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let a : B.obj ⦋0⦌ := coeffProj ℓ r (coeffPartial ℓ i f)
  let b : B.obj ⦋0⦌ := coeffProj ℓ r (coeffSigma ℓ i f)
  have ea := (last_eval_position_smul ℓ L r a (edgeValue X ℓ v r)).trans
    (congrArg (a • ·) (stratification_edge_evaluation X ℓ L v r))
  have eb := (last_eval_position_smul ℓ L r b (L.diff i r (edgeValue X ℓ v (r + 1)))).trans
    (congrArg (b • ·) (stratificationOperator_from_jet X ℓ L i v r))
  let p := ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)).hom
  let u := ((extendRestrictScalarsAdj p).unit.app (systemModule X.M ℓ r)).hom
  exact (congrArg₂ (· + ·) ea eb).trans ((congrArg₂ (· + ·)
    (powUnit_zero_smul ℓ r (coeffProj ℓ r (coeffPartial ℓ i f)) (v.val r)).symm
    (powUnit_zero_smul ℓ r (coeffProj ℓ r (coeffSigma ℓ i f)) ((D v).val r)).symm).trans
      (u.map_add _ _).symm)

private theorem stratificationOperator_commute (i j : Fin ℓ.generators.val.card) (v : Mlim X.M ℓ) :
    stratificationOperator X ℓ i (stratificationOperator X ℓ j v) =
      stratificationOperator X ℓ j (stratificationOperator X ℓ i v) := by
  obtain ⟨L⟩ := lastOps_exists (M := X.M) (ℓ := ℓ) 0 0
  have hd := stratification_edge_derivative X ℓ L
  have he := stratification_edge_evaluation X ℓ L
  apply Subtype.ext
  funext r
  apply (sw340_r39_powUnit_zero_bijective (M := X.M) ℓ r).1
  let D := stratificationOperator X ℓ
  have h (i j : Fin ℓ.generators.val.card) :
      powUnit X.M ℓ 0 r ((D i (D j v)).val r) =
        L.ev r (L.diff i r (L.diff j (r + 1) (edgeValue X ℓ v (r + 1 + 1)))) :=
    (he (D i (D j v)) r).symm.trans (congrArg (L.ev r)
      ((hd i (D j v) r).symm.trans (congrArg (L.diff i r) (hd j v (r + 1)).symm)))
  exact (h i j).trans ((congrArg (L.ev r) (last_diff_commute ℓ L i j r _)).trans (h j i).symm)

private theorem stratificationOperator_habiro_linear (i : Fin ℓ.generators.val.card)
    (c : Hab.Habiro) (v : Mlim X.M ℓ) :
    stratificationOperator X ℓ i (algebraMap Hab.Habiro (coeffA ℓ) c • v) =
      algebraMap Hab.Habiro (coeffA ℓ) c • stratificationOperator X ℓ i v := by
  have h1 : coeffPartial ℓ i 1 = 0 := by
    let U := (labelPresentation ℓ).blocks 0
    let j := finProdFinEquiv ((0 : Fin 1), i)
    have hd := Masullo.ADII.Scholze.RelativeNerve.fractionPartial_coeff U j (MvPolynomial.C 1)
    rw [Masullo.ADII.Scholze.RelativeNerve.polynomial_C, map_zero] at hd
    have h0 : Masullo.ADII.Scholze.RelativeNerve.fractionPartial U j 1 = 0 := by
      have he : algebraMap (MvPolynomial (Fin ((0 + 1) * ℓ.generators.val.card)) (Polynomial ℤ))
          (U.toAmbient.Bf U.J) (MvPolynomial.C 1) = 1 := by rw [map_one, map_one]
      exact (congrArg (Masullo.ADII.Scholze.RelativeNerve.fractionPartial U j) he.symm).trans hd
    have h := Masullo.ADII.Scholze.RelativeNerve.envelopePartial_of U j 1
    exact (congrArg (Masullo.ADII.Scholze.RelativeNerve.envelopePartial U j)
      (map_one U.toHabiroEnvelope).symm).trans (h.trans ((congrArg U.toHabiroEnvelope h0).trans (map_zero _)))
  have hp : coeffPartial ℓ i (algebraMap Hab.Habiro (coeffA ℓ) c) = 0 := by
    have h := (coeffPartial ℓ i).map_smul c 1
    rw [h1, smul_zero, Algebra.smul_def, mul_one] at h
    exact h
  rw [stratificationOperator_leibniz, coeffSigma_def, hp, zero_smul, mul_zero, add_zero, zero_add]

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The connection obtained by extracting
the first Newton coefficient of the edge transport. -/
def connectionOfStratification : QConnection X.M ℓ where
  D := stratificationOperator X ℓ
  habiro_linear := stratificationOperator_habiro_linear X ℓ
  continuous := stratificationOperator_continuous X ℓ
  commute := stratificationOperator_commute X ℓ
  leibniz := stratificationOperator_leibniz X ℓ

private def differential_rule (nab : QConnection X.M ℓ) : Prop :=
  ∃ L : LastOps X.M ℓ 0 0,
    (∀ v r, L.ev r (edgeValue X ℓ v r) = powUnit X.M ℓ 0 r (v.val r)) ∧
    ∀ i v r, L.diff i r (edgeValue X ℓ v (r + 1)) = edgeValue X ℓ (nab.D i v) r

private theorem jet_recursion (nab : QConnection X.M ℓ) (L : LastOps X.M ℓ 0 0)
    (he : ∀ v r, L.ev r (edgeValue X ℓ v r) = powUnit X.M ℓ 0 r (v.val r))
    (hd : ∀ i v r, L.diff i r (edgeValue X ℓ v (r + 1)) = edgeValue X ℓ (nab.D i v) r)
    (ν : Exps ℓ.generators.val.card) (v : Mlim X.M ℓ) (r : ℕ+) :
    lastJet L ν (edgeValue X ℓ v) r = powUnit X.M ℓ 0 r ((nab.pow ν v).val r) := by
  let d (i : Fin ℓ.generators.val.card) : Function.End (∀ s, powModule X.M ℓ 1 s) :=
    fun z s => L.diff i s (z (s + 1))
  have h (i : Fin ℓ.generators.val.card) (x : Mlim X.M ℓ) :
      edgeValue X ℓ (nab.op i x) = d i (edgeValue X ℓ x) :=
    funext fun s => (hd i x s).symm
  have H := transfer_iterates (edgeValue X ℓ) (fun i => nab.op i ^ ν i) (fun i => d i ^ ν i)
    (fun i => transfer_powers _ _ _ (h i) (ν i)) v
  exact (congrArg (fun y : ∀ s, powModule X.M ℓ 1 s => L.ev r (y r)) H.symm).trans
    (he (nab.pow ν v) r)

private theorem edge_taylor (nab : QConnection X.M ℓ) (h : differential_rule X ℓ nab)
    (v : Mlim X.M ℓ) :
    ∃ w : Exps ℓ.generators.val.card → Mlim X.M ℓ, SeriesCondition ℓ w ∧
      (∀ ν, coeffScalar ℓ ν.b • w ν = nab.pow ν v) ∧
      ∀ r, edgeValue X ℓ v r = seriesAt ℓ w r := by
  obtain ⟨L, he, hd⟩ := h
  obtain ⟨w, ⟨hw, hw'⟩, _⟩ := edge_series X ℓ v
  refine ⟨w, hw, ?_, hw'⟩
  let ht := TowerAt.of_finiteCartesian X.cart ℓ
  have hY : powCompat ℓ ht 1 (edgeValue X ℓ v) := by
    have e : edgeValue X ℓ v = seriesAt ℓ w := funext hw'
    rw [e]
    intro r s h
    exact seriesAt_compat ℓ ht w hw h
  have ha := (sw340_r39_lift_series_iff ℓ ht w).mpr hw
  have hb := (sw340_r39_lift_series_expansion ℓ L w (edgeValue X ℓ v) hw).mpr hw'
  intro ν
  refine Subtype.ext (funext fun r => (sw340_r39_powUnit_zero_bijective (M := X.M) ℓ r).1 ?_)
  exact (sw340_r39_powUnit_smul ℓ 0 r ν.b ((w ν).val r)).trans
    ((last_extract ht L _ ha.1 _ hY hb ν r).symm.trans (jet_recursion X ℓ nab L he hd ν v r))

section
open Masullo.ADII.Site

private def jetAdd (L : LastOps M ℓ 0 0) (ν : Exps ℓ.generators.val.card) (r : ℕ+) :
    (∀ s, powModule M ℓ 1 s) →+ powModule M ℓ 0 r :=
  (L.ev r).comp ((Pi.evalAddMonoidHom (fun s => powModule M ℓ 1 s) r).comp
    ((List.ofFn fun i => familyDiff ℓ L i ^ ν i).prod))

private theorem jetAdd_apply (L : LastOps M ℓ 0 0) (ν : Exps ℓ.generators.val.card)
    (y : ∀ s, powModule M ℓ 1 s) (r : ℕ+) :
    jetAdd ℓ L ν r y = lastJet L ν y r := by
  let Y := ∀ s, powModule M ℓ 1 s
  let k : Fin ℓ.generators.val.card → Function.End Y := fun i w s => L.diff i s (w (s + 1))
  have h := transfer_iterates id (fun i => familyDiff ℓ L i ^ ν i) (fun i => k i ^ ν i)
    (fun i => transfer_powers id (familyDiff ℓ L i) (k i) (fun _ => rfl) (ν i)) y
  exact congrArg (fun z : Y => L.ev r (z r)) h

private theorem series_mixed_eval (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0)
    (nab : QConnection M ℓ) (v : Mlim M ℓ)
    (w : Exps ℓ.generators.val.card → Mlim M ℓ) (hw : SeriesCondition ℓ w)
    (hd : ∀ ν, coeffScalar ℓ ν.b • w ν = nab.pow ν v)
    (E : Finset (Fin ℓ.generators.val.card)) (r : ℕ+) :
    L.ev r (((E.toList.map (familyDiff ℓ L)).prod (seriesAt ℓ w)) r) =
      powUnit M ℓ 0 r (((E.toList.map nab.op).prod v).val r) := by
  classical
  let ν : Exps ℓ.generators.val.card :=
    Finsupp.equivFunOnFinite.symm (fun i => if i ∈ E then 1 else 0)
  have hν (i : Fin ℓ.generators.val.card) : ν i = if i ∈ E then 1 else 0 := rfl
  have hc (i j : Fin ℓ.generators.val.card) : Commute (familyDiff ℓ L i) (familyDiff ℓ L j) :=
    AddMonoidHom.ext fun z => funext fun s => last_diff_commute ℓ L i j s (z (s + 1 + 1))
  have hn (i j : Fin ℓ.generators.val.card) : Commute (nab.op i) (nab.op j) :=
    AddMonoidHom.ext (nab.commute i j)
  have he := subset_product_exponents (familyDiff ℓ L) hc E ν hν
  have hp := subset_product_exponents nab.op hn E ν hν
  let y := seriesAt ℓ w
  have h₁ : L.ev r (((E.toList.map (familyDiff ℓ L)).prod y) r) = lastJet L ν y r :=
    (congrArg (fun k : AddMonoid.End (∀ s, powModule M ℓ 1 s) => L.ev r (k y r)) he).trans
      (jetAdd_apply ℓ L ν y r)
  have ha := (sw340_r39_lift_series_iff ℓ hM w).mpr hw
  have hb := (sw340_r39_lift_series_expansion ℓ L w y hw).mpr (fun _ => rfl)
  have hy : powCompat ℓ hM 1 y := seriesAt_compat ℓ hM w hw
  have hj := last_extract hM L _ ha.1 y hy hb ν r
  exact h₁.trans (hj.trans ((sw340_r39_powUnit_smul ℓ 0 r ν.b ((w ν).val r)).symm.trans
    ((congrArg (fun x : Mlim M ℓ => powUnit M ℓ 0 r (x.val r)) (hd ν)).trans
      (congrArg (fun k : AddMonoid.End (Mlim M ℓ) => powUnit M ℓ 0 r ((k v).val r)) hp.symm))))

private def powUnitValue (ℓ : Label R) (r : ℕ+) : Mlim M ℓ →+ powModule M ℓ 0 r :=
  let f := ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)).hom
  let u := ((extendRestrictScalarsAdj f).unit.app (systemModule M ℓ r)).hom
  { toFun v := powUnit M ℓ 0 r (v.val r)
    map_zero' := u.map_zero
    map_add' v w := u.map_add (v.val r) (w.val r) }

private theorem collision_powUnit {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁)
    (nab : QConnection M ℓ₀) (i : Fin ℓ₁.generators.val.card) (v : Mlim M ℓ₀) (r : ℕ+) :
    powUnit M ℓ₁ 0 r ((collisionSum nab g i v).val r) =
      ∑ E ∈ (Finset.univ : Finset (Finset (Fin ℓ₀.generators.val.card))).filter
        (fun E => E.Nonempty ∧ ∀ j ∈ E, labelFun g j = i),
        (show (cosimp R (⟨ℓ₁, r⟩ : Chart R)).obj ⦋0⦌ from
          coeffProj ℓ₁ r (coeffHX ℓ₁ i ^ (E.card - 1))) •
          powUnit M ℓ₁ 0 r ((Mmap M g ((E.toList.map nab.op).prod v)).val r) := by
  let u := powUnitValue (M := M) ℓ₁ r
  change u (collisionSum nab g i v) = _
  rw [collisionSum, map_sum u]
  exact Finset.sum_congr rfl fun E _ =>
    powUnit_zero_smul ℓ₁ r (coeffProj ℓ₁ r (coeffHX ℓ₁ i ^ (E.card - 1)))
      ((Mmap M g ((E.toList.map nab.op).prod v)).val r)

end

/-- Paper: Complete Theorem I.2.2.3.3, equation (I.2.2.3.4), pp. 61–62.
For a Newton series with divided iterates as its coefficients, the first diagonal
jet after substitution of labels is the sum of the subsets of the collision fibre.
An exponent at least two contributes zero to this first jet; exponents zero or one
contribute the power of `h X'_u` attached to their support. -/
theorem substituted_series_first_jet
    (cart : Masullo.ADII.Site.finiteCartesian (chartRings0 R) M)
    {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁) (nab : QConnection M ℓ₀)
    (v : Mlim M ℓ₀) (w : Exps ℓ₀.generators.val.card → Mlim M ℓ₀)
    (hw : SeriesCondition ℓ₀ w) (hd : ∀ ν, coeffScalar ℓ₀ ν.b • w ν = nab.pow ν v)
    (L : LastOps M ℓ₁ 0 0) (i : Fin ℓ₁.generators.val.card) (r : ℕ+) :
    L.ev r (L.diff i r (chartEdgeTrans cart (labelChartHom g (r + 1)) 0 (seriesAt ℓ₀ w (r + 1)))) =
      powUnit M ℓ₁ 0 r ((collisionSum nab g i v).val r) := by
  obtain ⟨K⟩ := lastOps_exists (M := M) (ℓ := ℓ₀) 0 0
  let ht := TowerAt.of_finiteCartesian cart ℓ₀
  let y := seriesAt ℓ₀ w
  have hy : powCompat ℓ₀ ht 1 y := seriesAt_compat ℓ₀ ht w hw
  have h := powChartTrans_diff cart g K L y hy i r
  have hsum := congrArg (L.ev r) h
  rw [map_sum] at hsum
  have hterm (E : Finset (Fin ℓ₀.generators.val.card)) :
      L.ev r (((cosimp R (⟨ℓ₁, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
          (coeffProj ℓ₁ r (coeffHX ℓ₁ i ^ (E.card - 1))) •
        powChartTrans cart (labelChartHom g r) 1 (((E.toList.map (familyDiff ℓ₀ K)).prod y) r)) =
      (show (cosimp R (⟨ℓ₁, r⟩ : Chart R)).obj ⦋0⦌ from
        coeffProj ℓ₁ r (coeffHX ℓ₁ i ^ (E.card - 1))) •
        powUnit M ℓ₁ 0 r ((Mmap M g ((E.toList.map nab.op).prod v)).val r) := by
    let a : (cosimp R (⟨ℓ₁, r⟩ : Chart R)).obj ⦋0⦌ := coeffProj ℓ₁ r (coeffHX ℓ₁ i ^ (E.card - 1))
    let z := ((E.toList.map (familyDiff ℓ₀ K)).prod y) r
    have he := (powChartTrans_eval cart g K L r z).trans
      ((congrArg (powChartTrans cart (labelChartHom g r) 0)
        (series_mixed_eval ℓ₀ ht K nab v w hw hd E r)).trans
        (powChartTrans_unit cart (labelChartHom g r) 0 (((E.toList.map nab.op).prod v).val r)))
    exact (last_eval_position_smul ℓ₁ L r a _).trans (congrArg (a • ·) he)
  exact (congrArg (fun z => L.ev r (L.diff i r z))
      (chartEdgeTrans_zero cart (labelChartHom g (r + 1)) (y (r + 1)))).trans
    (hsum.trans ((Finset.sum_congr rfl fun E _ => hterm E).trans
      (collision_powUnit g nab i v r).symm))

private theorem edgeValue_chart_compat {ℓ' : Label R} (g : ℓ ⟶ ℓ') (v : Mlim X.M ℓ) (r : ℕ+) :
    chartEdgeTrans X.cart (labelChartHom g r) 0 (edgeValue X ℓ v r) =
      edgeValue X ℓ' (Mmap X.M g v) r := by
  let f := labelChartHom g r
  let α := cosimpMap R f
  let z := sw340_r39_tensor_unit (α.app ⦋1⦌).hom (pullUnitOne X.M ℓ r (v.val r))
  have e := congrArg (fun k => k.hom z) (X.natural f)
  have he : (X.strat ⟨ℓ', r⟩).ε.hom.hom
      (chartEdgeTrans X.cart f 1 (pullUnitOne X.M ℓ r (v.val r))) =
      chartEdgeTrans X.cart f 0 (edgeValue X ℓ v r) := e
  exact he.symm.trans (congrArg (X.strat ⟨ℓ', r⟩).ε.hom.hom (chartEdgeTrans_gen X.cart f 1 (v.val r)))

/-- Paper: Complete Theorem I.2.2.3.3, equation (I.2.2.3.4), p. 61 and its proof on p. 62.
The extracted operators satisfy the collision law by extracting the first jet of
the substituted Newton expansion. -/
theorem connectionOfStratification_collision {ℓ' : Label R} (g : ℓ ⟶ ℓ')
    (i : Fin ℓ'.generators.val.card) (v : Mlim X.M ℓ) :
    (connectionOfStratification X ℓ').D i (Mmap X.M g v) =
      collisionSum (connectionOfStratification X ℓ) g i v := by
  obtain ⟨L⟩ := lastOps_exists (M := X.M) (ℓ := ℓ) 0 0
  obtain ⟨w, hw, hd, he⟩ := edge_taylor X ℓ (connectionOfStratification X ℓ)
    ⟨L, stratification_edge_evaluation X ℓ L, stratification_edge_derivative X ℓ L⟩ v
  obtain ⟨K⟩ := lastOps_exists (M := X.M) (ℓ := ℓ') 0 0
  apply Subtype.ext
  funext r
  apply (sw340_r39_powUnit_zero_bijective (M := X.M) ℓ' r).1
  have h := substituted_series_first_jet X.cart g (connectionOfStratification X ℓ) v w hw hd K i r
  have e : chartEdgeTrans X.cart (labelChartHom g (r + 1)) 0 (seriesAt ℓ w (r + 1)) =
      edgeValue X ℓ' (Mmap X.M g v) (r + 1) :=
    (congrArg (chartEdgeTrans X.cart (labelChartHom g (r + 1)) 0) (he (r + 1)).symm).trans
      (edgeValue_chart_compat X ℓ g v (r + 1))
  exact (stratificationOperator_from_jet X ℓ' K i (Mmap X.M g v) r).symm.trans
    ((congrArg (fun z => K.ev r (K.diff i r z)) e.symm).trans h)

private theorem edge_qn (nab : QConnection X.M ℓ) (h : differential_rule X ℓ nab) :
    nab.IsFactorialQN where
  divisible ν v := by
    obtain ⟨w, _, hw, _⟩ := edge_taylor X ℓ nab h v
    exact ⟨w ν, hw ν⟩
  eventually_zero v r := by
    obtain ⟨w, hw, hw', _⟩ := edge_taylor X ℓ nab h v
    obtain ⟨n, hn⟩ := (SeriesCondition_def ℓ w).mp hw r
    refine ⟨n, fun ν hν y hy => ?_⟩
    have eq := b_cancel (TowerAt.of_finiteCartesian X.cart ℓ) ν (hy.trans (hw' ν).symm)
    rw [eq]
    exact hn ν hν

private def differential_data : Prop :=
  ∃ nab : ∀ ℓ : Label R, QConnection X.M ℓ, (∀ ℓ, differential_rule X ℓ (nab ℓ)) ∧
    ∀ {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ') (i : Fin ℓ'.generators.val.card) (v : Mlim X.M ℓ),
      (nab ℓ').D i (Mmap X.M g v) = collisionSum (nab ℓ) g i v

private theorem differential_data_of_stratification : differential_data X := by
  refine ⟨connectionOfStratification X, fun ℓ => ?_, fun g i v => connectionOfStratification_collision X _ g i v⟩
  obtain ⟨L⟩ := lastOps_exists (M := X.M) (ℓ := ℓ) 0 0
  exact ⟨L, stratification_edge_evaluation X ℓ L, stratification_edge_derivative X ℓ L⟩

private theorem realize_stratification (h : differential_data X) :
    ∃ P : ConnPair R, (ConnPair.toStratified R).obj P = X := by
  obtain ⟨nab, h, hc⟩ := h
  refine ⟨⟨X, nab, fun ℓ => edge_qn X ℓ _ (h ℓ), hc, ?_⟩, rfl⟩
  intro ℓ r v
  obtain ⟨w, _, hw, hw'⟩ := edge_taylor X ℓ _ (h ℓ) v
  exact ⟨w, hw, hw' r⟩

variable (T : System R)
private def divided (v : Mlim T.M ℓ) (ν : Exps ℓ.generators.val.card) : Mlim T.M ℓ :=
  ((T.quasiNilpotent ℓ).divisible ν v).choose

private theorem divided_spec (v : Mlim T.M ℓ) (ν : Exps ℓ.generators.val.card) :
    coeffScalar ℓ ν.b • divided ℓ T v ν = (T.nab ℓ).pow ν v :=
  ((T.quasiNilpotent ℓ).divisible ν v).choose_spec

private theorem taylor_section (v : Mlim T.M ℓ) :
    powCompat ℓ (TowerAt.of_finiteCartesian T.cart ℓ) 1 (seriesAt ℓ (divided ℓ T v)) :=
  seriesAt_compat ℓ _ _ (series_condition (T.nab ℓ) (T.quasiNilpotent ℓ) v _
    (divided_spec ℓ T v))

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. The finite-precision Taylor
transport realizes the prescribed series on all sections. -/
private def taylor_data : Prop :=
  ∃ s : ∀ c : Chart R, Stratification (cosimp R c) (T.M.obj (op c)),
    StratNatural T.M T.cart s ∧ ∀ (ℓ : Label R) (v : Mlim T.M ℓ) (r : ℕ+),
      (s ⟨ℓ, r⟩).ε.hom.hom (pullUnitOne T.M ℓ r (v.val r)) = seriesAt ℓ (divided ℓ T v) r


/-- Paper: Complete Theorem I.2.2.3.3, equation (I.2.2.3.5), p. 61.
The finite-precision section defined by the divided connection iterates. -/
def taylorValue (v : Mlim T.M ℓ) (r : ℕ+) : powModule T.M ℓ 1 r :=
  seriesAt ℓ (divided ℓ T v) r

private theorem divided_add (v w : Mlim T.M ℓ) :
    divided ℓ T (v + w) = fun ν => divided ℓ T v ν + divided ℓ T w ν := by
  funext ν
  apply b_cancel (TowerAt.of_finiteCartesian T.cart ℓ) ν
  rw [divided_spec, smul_add, divided_spec, divided_spec, map_add]

private theorem taylorValue_add (v w : Mlim T.M ℓ) (r : ℕ+) :
    taylorValue ℓ T (v + w) r = taylorValue ℓ T v r + taylorValue ℓ T w r := by
  change seriesAt ℓ (divided ℓ T (v + w)) r = _
  rw [divided_add]
  exact seriesAt_add ℓ
    (series_condition (T.nab ℓ) (T.quasiNilpotent ℓ) v _ (divided_spec ℓ T v))
    (series_condition (T.nab ℓ) (T.quasiNilpotent ℓ) w _ (divided_spec ℓ T w)) r

private theorem taylorValue_evaluation (L : LastOps T.M ℓ 0 0)
    (v : Mlim T.M ℓ) (r : ℕ+) :
    L.ev r (taylorValue ℓ T v r) = powUnit T.M ℓ 0 r (v.val r) := by
  let w := divided ℓ T v
  have hw := series_condition (T.nab ℓ) (T.quasiNilpotent ℓ) v w (divided_spec ℓ T v)
  change L.ev r (seriesAt ℓ w r) = _
  have hterm (ν : Exps ℓ.generators.val.card) (x : systemModule T.M ℓ r) :
      L.ev r (newtonTerm ℓ ν r x) = if ν.deg = 0 then powUnit T.M ℓ 0 r x else 0 := by
    have h := L.ev_spec r ν 1 x
    rw [map_one, one_mul] at h
    by_cases hn : ν.deg = 0
    · rw [ite_eq_left hn] at h ⊢
      exact h.trans (one_smul _ _)
    · rw [ite_eq_right hn] at h ⊢
      exact h
  rw [seriesAt, AddMonoidHom.map_finsum _ (seriesAt_finite ℓ w hw r), finsum_eq_single _ 0]
  · have hb : (0 : Exps ℓ.generators.val.card).b = 1 := by
      simp [Exps.b_def, Exps.zero_apply, bScalar]
    have hp : (T.nab ℓ).pow 0 = 1 := by
      rw [QConnection.pow_def]
      apply List.prod_eq_one
      intro z hz
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
      rw [Exps.zero_apply, pow_zero]
    have hv := divided_spec ℓ T v 0
    rw [hb, coeffScalar, map_one, map_one, one_smul, hp] at hv
    exact (hterm 0 ((w 0).val r)).trans ((ite_eq_left (Exps.deg_zero _)).trans
      (congrArg (fun x : Mlim T.M ℓ => powUnit T.M ℓ 0 r (x.val r)) hv))
  · intro ν hν
    have hd : ν.deg ≠ 0 := by
      intro he
      rw [Exps.deg_def, Finset.sum_eq_zero_iff] at he
      exact hν (DFunLike.ext _ _ fun i => he i (Finset.mem_univ _))
    exact (hterm ν ((w ν).val r)).trans (ite_eq_right hd)

private theorem taylorValue_jet (L : LastOps T.M ℓ 0 0)
    (v : Mlim T.M ℓ) (ν : Exps ℓ.generators.val.card) (r : ℕ+) :
    lastJet L ν (taylorValue ℓ T v) r = powUnit T.M ℓ 0 r (((T.nab ℓ).pow ν v).val r) := by
  let w := divided ℓ T v
  let ht := TowerAt.of_finiteCartesian T.cart ℓ
  have hw := series_condition (T.nab ℓ) (T.quasiNilpotent ℓ) v w (divided_spec ℓ T v)
  have ha := (sw340_r39_lift_series_iff ℓ ht w).mpr hw
  have hb := (sw340_r39_lift_series_expansion ℓ L w (taylorValue ℓ T v) hw).mpr (fun _ => rfl)
  exact (last_extract ht L _ ha.1 _ (taylor_section ℓ T v) hb ν r).trans
    ((sw340_r39_powUnit_smul ℓ 0 r ν.b ((w ν).val r)).symm.trans
      (congrArg (fun x : Mlim T.M ℓ => powUnit T.M ℓ 0 r (x.val r)) (divided_spec ℓ T v ν)))

private theorem lastJet_step (L : LastOps T.M ℓ 0 0) (i : Fin ℓ.generators.val.card)
    (ν : Exps ℓ.generators.val.card) (y : ∀ r, powModule T.M ℓ 1 r) (r : ℕ+) :
    lastJet L (ν + unitExponent i) y r =
      lastJet L ν (fun s => L.diff i s (y (s + 1))) r := by
  let d : Fin ℓ.generators.val.card → Function.End (∀ s, powModule T.M ℓ 1 s) :=
    fun j z s => L.diff j s (z (s + 1))
  have hc (j k : Fin ℓ.generators.val.card) : Commute (d j) (d k) :=
    funext fun z => funext fun s => last_diff_commute ℓ L j k s (z (s + 1 + 1))
  exact congrArg (fun k : Function.End (∀ s, powModule T.M ℓ 1 s) => L.ev r (k y r))
    (ordered_pow_step d hc ν i)

private theorem taylorValue_derivative (L : LastOps T.M ℓ 0 0)
    (i : Fin ℓ.generators.val.card) (v : Mlim T.M ℓ) (r : ℕ+) :
    L.diff i r (taylorValue ℓ T v (r + 1)) = taylorValue ℓ T ((T.nab ℓ).D i v) r := by
  let ht := TowerAt.of_finiteCartesian T.cart ℓ
  have he : (fun s => L.diff i s (taylorValue ℓ T v (s + 1))) =
      taylorValue ℓ T ((T.nab ℓ).D i v) := by
    apply last_ext ht L _ _ (last_diff_compat ℓ ht L i _ (taylor_section ℓ T v))
      (taylor_section ℓ T ((T.nab ℓ).D i v))
    intro ν s
    let nab := T.nab ℓ
    have hc (j k : Fin ℓ.generators.val.card) : Commute (nab.op j) (nab.op k) :=
      AddMonoidHom.ext (nab.commute j k)
    have hp : nab.pow (ν + unitExponent i) v =
        nab.pow ν (nab.D i v) :=
      congrArg (fun d : AddMonoid.End (Mlim T.M ℓ) => d v) (ordered_pow_step nab.op hc ν i)
    exact (lastJet_step ℓ T L i ν (taylorValue ℓ T v) s).symm.trans
      ((taylorValue_jet ℓ T L v (ν + unitExponent i) s).trans
        ((congrArg (fun z : Mlim T.M ℓ => powUnit T.M ℓ 0 s (z.val s)) hp).trans
          (taylorValue_jet ℓ T L (nab.D i v) ν s).symm))
  exact congrFun he r

private theorem lastJet_add (L : LastOps T.M ℓ 0 0) (ν : Exps ℓ.generators.val.card)
    (y z : ∀ s, powModule T.M ℓ 1 s) (r : ℕ+) :
    lastJet L ν (y + z) r = lastJet L ν y r + lastJet L ν z r := by
  let Y := ∀ s, powModule T.M ℓ 1 s
  let d (i : Fin ℓ.generators.val.card) : AddMonoid.End Y :=
    { toFun := fun w s => L.diff i s (w (s + 1))
      map_zero' := funext fun s => (L.diff i s).map_zero
      map_add' := fun x y => funext fun s => (L.diff i s).map_add (x (s + 1)) (y (s + 1)) }
  let k : Fin ℓ.generators.val.card → Function.End Y := fun i w s => L.diff i s (w (s + 1))
  let P := (List.ofFn fun i => d i ^ ν i).prod
  have he (w : Y) : P w = (List.ofFn fun i => k i ^ ν i).prod w :=
    transfer_iterates id (fun i => d i ^ ν i) (fun i => k i ^ ν i)
      (fun i => transfer_powers id (d i) (k i) (fun _ => rfl) (ν i)) w
  have h (w : Y) : lastJet L ν w r = L.ev r (P w r) :=
    congrArg (fun x : Y => L.ev r (x r)) (he w).symm
  rw [h, h, h, map_add P]
  exact (L.ev r).map_add _ _

private theorem lastJet_zero (L : LastOps T.M ℓ 0 0) (y : ∀ s, powModule T.M ℓ 1 s) (r : ℕ+) :
    lastJet L (0 : Exps ℓ.generators.val.card) y r = L.ev r (y r) := by
  let d : Fin ℓ.generators.val.card → Function.End (∀ s, powModule T.M ℓ 1 s) :=
    fun j w s => L.diff j s (w (s + 1))
  have h : (List.ofFn fun j => d j ^ ((0 : Exps ℓ.generators.val.card) j)).prod = 1 := by
    apply List.prod_eq_one
    intro z hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    rw [Exps.zero_apply, pow_zero]
  exact congrArg (fun k : Function.End (∀ s, powModule T.M ℓ 1 s) => L.ev r (k y r)) h

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. Induction on the last-position Jackson
derivatives, using the twisted Leibniz rule and their determination of the Newton coefficients,
gives the scalar rule for the Taylor series at each precision. -/
theorem taylorValue_smul (a : coeffA ℓ) (v : Mlim T.M ℓ) (r : ℕ+) :
    taylorValue ℓ T (a • v) r =
      ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
        (coeffProj ℓ r a) • taylorValue ℓ T v r := by
  obtain ⟨L⟩ := lastOps_exists (M := T.M) (ℓ := ℓ) 0 0
  let ht := TowerAt.of_finiteCartesian T.cart ℓ
  let E := taylorValue ℓ T
  let Y := ∀ s, powModule T.M ℓ 1 s
  let p (s : ℕ+) := ((cosimp R (⟨ℓ, s⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  let mul (a : coeffA ℓ) (y : Y) : Y := fun s => p s (coeffProj ℓ s a) • y s
  let nab := T.nab ℓ
  have hj : ∀ (ν : Exps ℓ.generators.val.card) (a : coeffA ℓ) (v : Mlim T.M ℓ) (s : ℕ+),
      lastJet L ν (E (a • v)) s = lastJet L ν (mul a (E v)) s := by
    intro ν
    refine (measure (fun ν : Exps ℓ.generators.val.card => ν.deg)).wf.induction
      (C := fun ν => ∀ (a : coeffA ℓ) (v : Mlim T.M ℓ) (s : ℕ+),
        lastJet L ν (E (a • v)) s = lastJet L ν (mul a (E v)) s) ν ?_
    intro ν ih a v s
    by_cases hν : ν = 0
    · subst ν
      rw [lastJet_zero ℓ T L, lastJet_zero ℓ T L]
      change L.ev s (E (a • v) s) = L.ev s (p s (coeffProj ℓ s a) • E v s)
      let b : (cosimp R (⟨ℓ, s⟩ : Chart R)).obj ⦋0⦌ := coeffProj ℓ s a
      exact (taylorValue_evaluation ℓ T L (a • v) s).trans
        ((powUnit_zero_smul ℓ s (coeffProj ℓ s a) (v.val s)).trans
          ((congrArg (b • ·) (taylorValue_evaluation ℓ T L v s).symm).trans
            (last_eval_position_smul ℓ L s b (E v s)).symm))
    have hi : ∃ i : Fin ℓ.generators.val.card, ν i ≠ 0 := by
      by_contra h
      push Not at h
      exact hν (DFunLike.ext _ _ h)
    obtain ⟨i, hi⟩ := hi
    let μ : Exps ℓ.generators.val.card := ν.dec i
    have hν' : ν = μ + unitExponent i := by
      refine DFunLike.ext _ _ fun j => ?_
      change ν j = μ j + (unitExponent i) j
      by_cases hj : j = i
      · subst j
        rw [show μ i = ν i - 1 by rw [Exps.dec_apply, ite_eq_left rfl],
          show unitExponent i i = 1 from Finsupp.single_eq_same]
        omega
      · rw [show μ j = ν j by rw [Exps.dec_apply, ite_eq_right hj],
          show (unitExponent i) j = 0 from Finsupp.single_eq_of_ne hj, add_zero]
    have hlt : μ.deg < ν.deg := by
      have he : ν.deg = μ.deg + 1 := by
        rw [hν', Exps.deg_def, Exps.deg_def]
        change (∑ j : Fin ℓ.generators.val.card, (μ j + (unitExponent i) j)) = _
        rw [Finset.sum_add_distrib]
        congr 1
        exact (Finset.sum_eq_single i (fun j _ hj => Finsupp.single_eq_of_ne hj)
          (fun h => (h (Finset.mem_univ _)).elim)).trans Finsupp.single_eq_same
      omega
    have hE (x : Mlim T.M ℓ) : (fun s => L.diff i s (E x (s + 1))) = E (nab.D i x) :=
      funext (taylorValue_derivative ℓ T L i x)
    have hM : (fun s => L.diff i s (mul a (E v) (s + 1))) =
        mul (coeffPartial ℓ i a) (E v) + mul (coeffSigma ℓ i a) (E (nab.D i v)) := by
      funext t
      change L.diff i t (p (t + 1) (coeffProj ℓ (t + 1) a) • E v (t + 1)) =
        p t (coeffProj ℓ t (coeffPartial ℓ i a)) • E v t +
          p t (coeffProj ℓ t (coeffSigma ℓ i a)) • E (nab.D i v) t
      exact (last_diff_position_smul ℓ ht L i t a (E v (t + 1))).trans
        (congrArg₂ (· + ·)
          (congrArg (p t (coeffProj ℓ t (coeffPartial ℓ i a)) • ·)
            (taylor_section ℓ T v (show t ≤ t + 1 from Nat.le_succ t.val)).symm)
          (congrArg (p t (coeffProj ℓ t (coeffSigma ℓ i a)) • ·)
            (taylorValue_derivative ℓ T L i v t)))
    let a₁ := coeffPartial ℓ i a
    let a₂ := coeffSigma ℓ i a
    let w := nab.D i v
    have ha : E (nab.D i (a • v)) = E (a₁ • v) + E (a₂ • w) :=
      (congrArg E (nab.leibniz i a v)).trans (funext (taylorValue_add ℓ T _ _))
    let J := fun y : Y => lastJet L μ y s
    have e₁ : lastJet L ν (E (a • v)) s = J (E (a₁ • v)) + J (E (a₂ • w)) :=
      (congrArg (fun n => lastJet L n (E (a • v)) s) hν').trans
        ((lastJet_step ℓ T L i μ (E (a • v)) s).trans
          ((congrArg J ((hE (a • v)).trans ha)).trans (lastJet_add ℓ T L μ _ _ s)))
    have e₂ : lastJet L ν (mul a (E v)) s = J (mul a₁ (E v)) + J (mul a₂ (E w)) :=
      (congrArg (fun n => lastJet L n (mul a (E v)) s) hν').trans
        ((lastJet_step ℓ T L i μ (mul a (E v)) s).trans
          ((congrArg J hM).trans (lastJet_add ℓ T L μ _ _ s)))
    exact e₁.trans ((congrArg₂ (· + ·) (ih μ hlt a₁ v s) (ih μ hlt a₂ w s)).trans e₂.symm)
  have he := last_ext ht L (E (a • v)) (mul a (E v)) (taylor_section ℓ T (a • v))
    (powCompat_position_smul ℓ ht a _ (taylor_section ℓ T v)) (fun ν s => hj ν a v s)
  exact congrFun he r


private theorem divided_continuous (ν : Exps ℓ.generators.val.card) (r : ℕ+) :
    ∃ s : ℕ+, ∀ v w : Mlim T.M ℓ, v.val s = w.val s →
      (divided ℓ T v ν).val r = (divided ℓ T w ν).val r := by
  obtain ⟨t, ht⟩ := b_division (TowerAt.of_finiteCartesian T.cart ℓ) ν r
  obtain ⟨s, hs⟩ := power_continuous (T.nab ℓ) ν t
  refine ⟨s, fun v w h => ht _ _ ?_⟩
  have he := hs (v - w) (sub_eq_zero.mpr h)
  have he' : ((T.nab ℓ).pow ν v).val t = ((T.nab ℓ).pow ν w).val t :=
    sub_eq_zero.mp ((congrArg (fun z : Mlim T.M ℓ => z.val t) (map_sub ((T.nab ℓ).pow ν) v w)).symm.trans he)
  exact (congrArg (fun z : Mlim T.M ℓ => z.val t) (divided_spec ℓ T v ν)).trans
    (he'.trans (congrArg (fun z : Mlim T.M ℓ => z.val t) (divided_spec ℓ T w ν)).symm)

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. Scalar-kernel density and continuity
of division imply that the Taylor section descends to the finite-precision module. -/
private theorem taylorValue_descends (hdensity : TowerDensity R)
    (v w : Mlim T.M ℓ) (r : ℕ+) (h : v.val r = w.val r) :
    taylorValue ℓ T v r = taylorValue ℓ T w r := by
  let I := RingHom.ker (coeffProj ℓ r)
  let P := I • (⊤ : Submodule (coeffA ℓ) (Mlim T.M ℓ))
  have hP (x : Mlim T.M ℓ) (hx : x ∈ P) : taylorValue ℓ T x r = 0 := by
    refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) (fun x y hx hy => ?_)
    · exact (taylorValue_smul ℓ T a y r).trans ((congrArg
        (fun a => ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom a
          • taylorValue ℓ T y r) (RingHom.mem_ker.mp ha)).trans
          (by rw [map_zero, zero_smul]))
    · exact (taylorValue_add ℓ T x y r).trans (by rw [hx, hy, add_zero])
  let z := v - w
  have hz : z.val r = 0 := sub_eq_zero.mpr h
  have hterm (ν : Exps ℓ.generators.val.card) : newtonTerm ℓ ν r ((divided ℓ T z ν).val r) = 0 := by
    obtain ⟨s, hs⟩ := divided_continuous ℓ T ν r
    let t := max r s
    obtain ⟨u, hu, hut⟩ := hdensity T.M ℓ (TowerAt.of_finiteCartesian T.cart ℓ) (le_max_left r s) z hz
    have hus : u.val s = z.val s :=
      (u.property (le_max_right r s)).trans
        ((congrArg (systemTrans T.M ℓ (le_max_right r s)) hut).trans (z.property (le_max_right r s)).symm)
    exact (congrArg (newtonTerm ℓ ν r) (hs u z hus).symm).trans
      (seriesAt_term_zero ℓ r _ (series_condition (T.nab ℓ) (T.quasiNilpotent ℓ) u _
        (divided_spec ℓ T u)) (hP u hu) ν)
  have hzero : taylorValue ℓ T z r = 0 := by
    change (∑ᶠ ν, newtonTerm ℓ ν r ((divided ℓ T z ν).val r)) = 0
    rw [show (fun ν => newtonTerm ℓ ν r ((divided ℓ T z ν).val r)) = fun _ => 0 from funext hterm,
      finsum_zero]
  exact (congrArg (fun z => taylorValue ℓ T z r) (sub_add_cancel v w).symm).trans
    ((taylorValue_add ℓ T z w r).trans ((congrArg (· + taylorValue ℓ T w r) hzero).trans (zero_add _)))

private theorem coeffProj_surjective (r : ℕ+) : Function.Surjective (coeffProj ℓ r) := by
  intro a
  obtain ⟨b, hb⟩ := Index.res_surjective (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R) a
  let U := (labelPresentation ℓ).blocks 0
  refine ⟨U.fractional.GHEquiv (U.fractional.GSystem.of b), ?_⟩
  change (U.fractional.GHEquiv.symm (U.fractional.GHEquiv (U.fractional.GSystem.of b))).val r.val = a
  rw [RingEquiv.symm_apply_apply]
  exact hb

private theorem taylor_finite_map (hlift : TowerLifts R) (hdensity : TowerDensity R) (r : ℕ+) :
    ∃ e : pull (cosimp R (⟨ℓ, r⟩ : Chart R)) (1 : Fin 2) (systemModule T.M ℓ r) ⟶
        powModule T.M ℓ 1 r,
      ∀ v : Mlim T.M ℓ, e.hom (pullUnitOne T.M ℓ r (v.val r)) = taylorValue ℓ T v r := by
  let p := ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  exact descend_semilinear p (coeffProj ℓ r) (systemModule T.M ℓ r) (powModule T.M ℓ 1 r)
    (fun v : Mlim T.M ℓ => v.val r) (hlift T.M ℓ (TowerAt.of_finiteCartesian T.cart ℓ) r)
    (coeffProj_surjective ℓ r) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun v => taylorValue ℓ T v r) (fun v w => taylorValue_add ℓ T v w r)
    (fun a v => taylorValue_smul ℓ T a v r) (fun v w h => taylorValue_descends ℓ T hdensity v w r h)

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. On a fixed label, the compatible finite-precision
Taylor maps satisfy the cocycle as linear maps on the triple diagonal. The calculation compares
iterated last-position derivatives evaluated at the middle position. -/
theorem taylor_edge_cocycle_hom
    (hlift : ∀ (r : ℕ+) (x : systemModule T.M ℓ r), ∃ v : Mlim T.M ℓ, v.val r = x)
    (hcompat : ∀ v, powCompat ℓ (TowerAt.of_finiteCartesian T.cart ℓ) 1 (taylorValue ℓ T v))
    (hderiv : ∀ (L : LastOps T.M ℓ 0 0) (i : Fin ℓ.generators.val.card) (v : Mlim T.M ℓ) (r : ℕ+),
      L.diff i r (taylorValue ℓ T v (r + 1)) = taylorValue ℓ T ((T.nab ℓ).D i v) r)
    (heval : ∀ (L : LastOps T.M ℓ 0 0) (v : Mlim T.M ℓ) (r : ℕ+),
      L.ev r (taylorValue ℓ T v r) = powUnit T.M ℓ 0 r (v.val r))
    (e : ∀ r : ℕ+, pull (cosimp R (⟨ℓ, r⟩ : Chart R)) (1 : Fin 2) (systemModule T.M ℓ r) ⟶
      powModule T.M ℓ 1 r)
    (he : ∀ (r : ℕ+) (v : Mlim T.M ℓ), (e r).hom (pullUnitOne T.M ℓ r (v.val r)) =
      taylorValue ℓ T v r) :
    ∀ r, EdgeHomCocycle (e r) := by
  obtain ⟨L⟩ := lastOps_exists (M := T.M) (ℓ := ℓ) 0 0
  exact edge_family_cocycle ℓ (TowerAt.of_finiteCartesian T.cart ℓ) (fun i x => (T.nab ℓ).D i x)
    (taylorValue ℓ T) hlift hcompat L (hderiv L) (heval L) e he

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. The normalized Taylor cocycle is invertible
by the two finite-set substitutions identifying the first and last positions. -/
theorem taylor_edge_cocycle_iso
    (hlift : ∀ (r : ℕ+) (x : systemModule T.M ℓ r), ∃ v : Mlim T.M ℓ, v.val r = x)
    (hcompat : ∀ v, powCompat ℓ (TowerAt.of_finiteCartesian T.cart ℓ) 1 (taylorValue ℓ T v))
    (hderiv : ∀ (L : LastOps T.M ℓ 0 0) (i : Fin ℓ.generators.val.card) (v : Mlim T.M ℓ) (r : ℕ+),
      L.diff i r (taylorValue ℓ T v (r + 1)) = taylorValue ℓ T ((T.nab ℓ).D i v) r)
    (heval : ∀ (L : LastOps T.M ℓ 0 0) (v : Mlim T.M ℓ) (r : ℕ+),
      L.ev r (taylorValue ℓ T v r) = powUnit T.M ℓ 0 r (v.val r))
    (e : ∀ r : ℕ+, pull (cosimp R (⟨ℓ, r⟩ : Chart R)) (1 : Fin 2) (systemModule T.M ℓ r) ⟶
      powModule T.M ℓ 1 r)
    (he : ∀ (r : ℕ+) (v : Mlim T.M ℓ), (e r).hom (pullUnitOne T.M ℓ r (v.val r)) =
      taylorValue ℓ T v r) :
    ∃ ε : ∀ r : ℕ+, pull (cosimp R ⟨ℓ, r⟩) (1 : Fin 2) (systemModule T.M ℓ r) ≅ powModule T.M ℓ 1 r,
      (∀ r, (ε r).hom = e r) ∧ ∀ r, StratCocycle (cosimp R ⟨ℓ, r⟩) (ε r) := by
  have hn (r : ℕ+) : EdgeHomNormalized (e r) := by
    obtain ⟨L⟩ := lastOps_exists (M := T.M) (ℓ := ℓ) 0 0
    apply normalized_edgeHom_of_eval ℓ L r
    intro x
    obtain ⟨v, rfl⟩ := hlift r x
    exact (congrArg (L.ev r) (he r v)).trans (heval L v r)
  have hc := taylor_edge_cocycle_hom ℓ T hlift hcompat hderiv heval e he
  choose ε hε hco using fun r => edge_iso_of_cocycle ℓ r (e r) (hn r) (hc r)
  exact ⟨ε, hε, hco⟩

private theorem taylor_edge_coherence (hlift : TowerLifts R)
    (e : ∀ r : ℕ+, pull (cosimp R (⟨ℓ, r⟩ : Chart R)) (1 : Fin 2) (systemModule T.M ℓ r) ⟶
      powModule T.M ℓ 1 r)
    (he : ∀ (r : ℕ+) (v : Mlim T.M ℓ), (e r).hom (pullUnitOne T.M ℓ r (v.val r)) =
      taylorValue ℓ T v r) :
    ∃ s : ∀ r : ℕ+, Stratification (cosimp R ⟨ℓ, r⟩) (systemModule T.M ℓ r),
      ∀ r, (s r).ε.hom = e r := by
  have hl := hlift T.M ℓ (TowerAt.of_finiteCartesian T.cart ℓ)
  obtain ⟨ε, hε, hc⟩ := taylor_edge_cocycle_iso ℓ T hl (taylor_section ℓ T)
    (taylorValue_derivative ℓ T) (taylorValue_evaluation ℓ T) e he
  have hn (r : ℕ+) : StratNormalized (cosimp R ⟨ℓ, r⟩) (ε r) := by
    obtain ⟨L⟩ := lastOps_exists (M := T.M) (ℓ := ℓ) 0 0
    apply normalized_of_edge_eval ℓ L r (ε r)
    intro x
    obtain ⟨v, rfl⟩ := hl r x
    exact (congrArg (fun z => L.ev r (z.hom (pullUnitOne T.M ℓ r (v.val r)))) (hε r)).trans
      ((congrArg (L.ev r) (he r v)).trans (taylorValue_evaluation ℓ T L v r))
  exact ⟨fun r => ⟨ε r, hn r, hc r⟩, hε⟩

section
private def scaleFamily (a : coeffA ℓ) (y : ∀ r, powModule T.M ℓ 1 r) :
    ∀ r, powModule T.M ℓ 1 r :=
  fun r => ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
    (coeffProj ℓ r a) • y r

private theorem scaleFamily_one (y : ∀ r, powModule T.M ℓ 1 r) :
    scaleFamily ℓ T 1 y = y := by
  funext r
  let p := ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  have h : p (coeffProj ℓ r 1) = 1 :=
    (congrArg p (map_one (coeffProj ℓ r))).trans (map_one p)
  exact (congrArg (fun t => t • y r) h).trans (one_smul _ _)

private theorem scaleFamily_sum {I : Type} (a : coeffA ℓ) (s : Finset I)
    (y : I → ∀ r, powModule T.M ℓ 1 r) :
    scaleFamily ℓ T a (∑ j ∈ s, y j) = ∑ j ∈ s, scaleFamily ℓ T a (y j) := by
  funext r
  simp only [scaleFamily, Finset.sum_apply, Finset.smul_sum]

private theorem scaleFamily_mul (a b : coeffA ℓ) (y : ∀ r, powModule T.M ℓ 1 r) :
    scaleFamily ℓ T a (scaleFamily ℓ T b y) = scaleFamily ℓ T (a * b) y := by
  funext r
  let p := ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  have h : p (coeffProj ℓ r (a * b)) = p (coeffProj ℓ r a) * p (coeffProj ℓ r b) :=
    (congrArg p ((coeffProj ℓ r).map_mul a b)).trans (p.map_mul _ _)
  exact (smul_smul _ _ _).trans (congrArg (fun t => t • y r) h.symm)

private theorem scaleFamily_derivative (K : LastOps T.M ℓ 0 0)
    (y : ∀ r, powModule T.M ℓ 1 r)
    (hy : powCompat ℓ (TowerAt.of_finiteCartesian T.cart ℓ) 1 y)
    (i : Fin ℓ.generators.val.card) (a : coeffA ℓ) :
    familyDiff ℓ K i (scaleFamily ℓ T a y) =
      scaleFamily ℓ T (coeffPartial ℓ i a) y +
      scaleFamily ℓ T (coeffSigma ℓ i a) (familyDiff ℓ K i y) := by
  funext r
  let p := ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  have h := last_diff_position_smul ℓ (TowerAt.of_finiteCartesian T.cart ℓ) K i r a (y (r + 1))
  exact h.trans (congrArg₂ (· + ·)
    (congrArg (p (coeffProj ℓ r (coeffPartial ℓ i a)) • ·)
      (hy (show r ≤ r + 1 from Nat.le_succ r.val)).symm) rfl)

private theorem scaled_derivative {V I : Type} (K : LastOps T.M ℓ 0 0)
    (F : V → ∀ r, powModule T.M ℓ 1 r)
    (hf : ∀ x, powCompat ℓ (TowerAt.of_finiteCartesian T.cart ℓ) 1 (F x))
    (s : Fin ℓ.generators.val.card → Finset I) (b : Fin ℓ.generators.val.card → I → coeffA ℓ)
    (D : Fin ℓ.generators.val.card → I → V → V)
    (hd : ∀ i x, familyDiff ℓ K i (F x) = ∑ j ∈ s i, scaleFamily ℓ T (b i j) (F (D i j x)))
    (i : Fin ℓ.generators.val.card) (a : coeffA ℓ) (x : V) :
    familyDiff ℓ K i (scaleFamily ℓ T a (F x)) =
      scaleFamily ℓ T (coeffPartial ℓ i a) (F x) +
      ∑ j ∈ s i, scaleFamily ℓ T (coeffSigma ℓ i a * b i j) (F (D i j x)) := by
  rw [scaleFamily_derivative ℓ T K (F x) (hf x), hd, scaleFamily_sum]
  exact congrArg (scaleFamily ℓ T (coeffPartial ℓ i a) (F x) + ·)
    (Finset.sum_congr rfl fun j _ => scaleFamily_mul ℓ T (coeffSigma ℓ i a) (b i j) (F (D i j x)))

private theorem scaled_jet_ext {V I : Type} (K : LastOps T.M ℓ 0 0)
    (F G : V → ∀ r, powModule T.M ℓ 1 r)
    (hf : ∀ x, powCompat ℓ (TowerAt.of_finiteCartesian T.cart ℓ) 1 (F x))
    (hg : ∀ x, powCompat ℓ (TowerAt.of_finiteCartesian T.cart ℓ) 1 (G x))
    (he : ∀ x r, K.ev r (F x r) = K.ev r (G x r))
    (s : Fin ℓ.generators.val.card → Finset I) (b : Fin ℓ.generators.val.card → I → coeffA ℓ)
    (D : Fin ℓ.generators.val.card → I → V → V)
    (hFd : ∀ i x, familyDiff ℓ K i (F x) = ∑ j ∈ s i, scaleFamily ℓ T (b i j) (F (D i j x)))
    (hGd : ∀ i x, familyDiff ℓ K i (G x) = ∑ j ∈ s i, scaleFamily ℓ T (b i j) (G (D i j x)))
    (x : V) : F x = G x := by
  let ht := TowerAt.of_finiteCartesian T.cart ℓ
  let J := jetAdd (M := T.M) ℓ K
  have hj : ∀ (ν : Exps ℓ.generators.val.card) (a : coeffA ℓ) (x : V) (r : ℕ+),
      J ν r (scaleFamily ℓ T a (F x)) = J ν r (scaleFamily ℓ T a (G x)) := by
    intro ν
    refine (measure (fun ν : Exps ℓ.generators.val.card => ν.deg)).wf.induction
      (C := fun ν => ∀ a x r, J ν r (scaleFamily ℓ T a (F x)) = J ν r (scaleFamily ℓ T a (G x))) ν ?_
    intro ν ih a x r
    by_cases hν : ν = 0
    · subst ν
      change jetAdd ℓ K 0 r _ = jetAdd ℓ K 0 r _
      rw [jetAdd_apply, jetAdd_apply, lastJet_zero, lastJet_zero]
      let b₀ : (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋0⦌ := coeffProj ℓ r a
      exact (last_eval_position_smul ℓ K r b₀ (F x r)).trans
        ((congrArg (b₀ • ·) (he x r)).trans
          (last_eval_position_smul ℓ K r b₀ (G x r)).symm)
    have hi : ∃ i : Fin ℓ.generators.val.card, ν i ≠ 0 := by
      by_contra h
      push Not at h
      exact hν (DFunLike.ext _ _ h)
    obtain ⟨i, hi⟩ := hi
    let μ : Exps ℓ.generators.val.card := ν.dec i
    have hν' : ν = μ + unitExponent i := by
      refine DFunLike.ext _ _ fun j => ?_
      change ν j = μ j + (unitExponent i) j
      by_cases hj : j = i
      · subst j
        rw [show μ i = ν i - 1 by rw [Exps.dec_apply, ite_eq_left rfl],
          show unitExponent i i = 1 from Finsupp.single_eq_same]
        omega
      · rw [show μ j = ν j by rw [Exps.dec_apply, ite_eq_right hj],
          show (unitExponent i) j = 0 from Finsupp.single_eq_of_ne hj, add_zero]
    have hlt : μ.deg < ν.deg := by
      have he : ν.deg = μ.deg + 1 := by
        rw [hν', Exps.deg_def, Exps.deg_def]
        change (∑ j : Fin ℓ.generators.val.card, (μ j + (unitExponent i) j)) = _
        rw [Finset.sum_add_distrib]
        congr 1
        exact (Finset.sum_eq_single i (fun j _ hj => Finsupp.single_eq_of_ne hj)
          (fun h => (h (Finset.mem_univ _)).elim)).trans Finsupp.single_eq_same
      omega
    have hstep (y : ∀ r, powModule T.M ℓ 1 r) : J ν r y = J μ r (familyDiff ℓ K i y) :=
      (jetAdd_apply ℓ K ν y r).trans
        ((congrArg (fun n => lastJet K n y r) hν').trans
          ((lastJet_step ℓ T K i μ y r).trans (jetAdd_apply ℓ K μ _ r).symm))
    rw [hstep, hstep,
      scaled_derivative ℓ T K F hf s b D hFd i a x, scaled_derivative ℓ T K G hg s b D hGd i a x,
      map_add, map_add, map_sum, map_sum]
    exact congrArg₂ (· + ·) (ih μ hlt (coeffPartial ℓ i a) x r)
      (Finset.sum_congr rfl fun j _ => ih μ hlt (coeffSigma ℓ i a * b i j) (D i j x) r)
  apply last_ext ht K _ _ (hf x) (hg x)
  intro ν r
  have h := hj ν 1 x r
  rw [scaleFamily_one, scaleFamily_one] at h
  exact (jetAdd_apply ℓ K ν (F x) r).symm.trans (h.trans (jetAdd_apply ℓ K ν (G x) r))

private theorem taylor_mixed_family (K : LastOps T.M ℓ 0 0)
    (l : List (Fin ℓ.generators.val.card)) (v : Mlim T.M ℓ) :
    (l.map (familyDiff ℓ K)).prod (taylorValue ℓ T v) =
      taylorValue ℓ T ((l.map (T.nab ℓ).op).prod v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    exact (congrArg (familyDiff ℓ K i) ih).trans (funext (taylorValue_derivative ℓ T K i _))

private def taylorFamilyAdd : Mlim T.M ℓ →+ (∀ r, powModule T.M ℓ 1 r) :=
  AddMonoidHom.mk' (taylorValue ℓ T) (fun v w => funext (taylorValue_add ℓ T v w))

private def labelTaylor {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁) (x : Mlim T.M ℓ₀) :
    ∀ r, powModule T.M ℓ₁ 1 r :=
  fun r => powChartTrans T.cart (labelChartHom g r) 1 (taylorValue ℓ₀ T x r)

private def mappedTaylor {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁) (x : Mlim T.M ℓ₀) :
    ∀ r, powModule T.M ℓ₁ 1 r :=
  taylorValue ℓ₁ T (Mmap T.M g x)

private def collisionIndices {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁) (i : Fin ℓ₁.generators.val.card) :
    Finset (Finset (Fin ℓ₀.generators.val.card)) :=
  Finset.univ.filter (fun E => E.Nonempty ∧ ∀ j ∈ E, labelFun g j = i)

private def collisionWeight {ℓ₀ ℓ₁ : Label R} (i : Fin ℓ₁.generators.val.card)
    (E : Finset (Fin ℓ₀.generators.val.card)) : coeffA ℓ₁ :=
  coeffHX ℓ₁ i ^ (E.card - 1)

private def collisionProduct (ℓ₀ : Label R) (E : Finset (Fin ℓ₀.generators.val.card))
    (x : Mlim T.M ℓ₀) : Mlim T.M ℓ₀ :=
  (E.toList.map (T.nab ℓ₀).op).prod x

private theorem labelTaylor_compat {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁) (x : Mlim T.M ℓ₀) :
    powCompat ℓ₁ (TowerAt.of_finiteCartesian T.cart ℓ₁) 1 (labelTaylor T g x) :=
  powChartTrans_compat T.cart g 1 (taylorValue ℓ₀ T x) (taylor_section ℓ₀ T x)

private theorem labelTaylor_eval {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁)
    (L : LastOps T.M ℓ₀ 0 0) (K : LastOps T.M ℓ₁ 0 0) (x : Mlim T.M ℓ₀) (r : ℕ+) :
    K.ev r (labelTaylor T g x r) = K.ev r (mappedTaylor T g x r) :=
  (powChartTrans_eval T.cart g L K r (taylorValue ℓ₀ T x r)).trans
    ((congrArg (powChartTrans T.cart (labelChartHom g r) 0) (taylorValue_evaluation ℓ₀ T L x r)).trans
      ((powChartTrans_unit T.cart (labelChartHom g r) 0 (x.val r)).trans
        (taylorValue_evaluation ℓ₁ T K (Mmap T.M g x) r).symm))

private theorem labelTaylor_mixedTerm {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁)
    (L : LastOps T.M ℓ₀ 0 0) (i : Fin ℓ₁.generators.val.card)
    (E : Finset (Fin ℓ₀.generators.val.card)) (x : Mlim T.M ℓ₀) (r : ℕ+) :
    ((cosimp R (⟨ℓ₁, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
      (coeffProj ℓ₁ r (collisionWeight i E)) •
      powChartTrans T.cart (labelChartHom g r) 1 (((E.toList.map (familyDiff ℓ₀ L)).prod (taylorValue ℓ₀ T x)) r) =
        scaleFamily ℓ₁ T (collisionWeight i E) (labelTaylor T g (collisionProduct T ℓ₀ E x)) r := by
  let p := ((cosimp R (⟨ℓ₁, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  exact congrArg (fun z : powModule T.M ℓ₀ 1 r =>
    p (coeffProj ℓ₁ r (collisionWeight i E)) • powChartTrans T.cart (labelChartHom g r) 1 z)
    (congrFun (taylor_mixed_family ℓ₀ T L E.toList x) r)

private theorem labelTaylor_diff_at {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁)
    (L : LastOps T.M ℓ₀ 0 0) (K : LastOps T.M ℓ₁ 0 0) (i : Fin ℓ₁.generators.val.card)
    (x : Mlim T.M ℓ₀) (r : ℕ+) :
    K.diff i r (labelTaylor T g x (r + 1)) =
      ∑ E ∈ collisionIndices g i,
        scaleFamily ℓ₁ T (collisionWeight i E) (labelTaylor T g (collisionProduct T ℓ₀ E x)) r :=
  (powChartTrans_diff T.cart g L K (taylorValue ℓ₀ T x) (taylor_section ℓ₀ T x) i r).trans
    (Finset.sum_congr rfl fun E _ => labelTaylor_mixedTerm T g L i E x r)

private theorem labelTaylor_diff {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁)
    (L : LastOps T.M ℓ₀ 0 0) (K : LastOps T.M ℓ₁ 0 0) (i : Fin ℓ₁.generators.val.card)
    (x : Mlim T.M ℓ₀) :
    familyDiff ℓ₁ K i (labelTaylor T g x) = ∑ E ∈ collisionIndices g i,
      scaleFamily ℓ₁ T (collisionWeight i E) (labelTaylor T g (collisionProduct T ℓ₀ E x)) := by
  funext r
  exact (labelTaylor_diff_at T g L K i x r).trans
    (Finset.sum_apply r (collisionIndices g i)
      (fun E => scaleFamily ℓ₁ T (collisionWeight i E) (labelTaylor T g (collisionProduct T ℓ₀ E x)))).symm

private theorem taylor_collision_expansion {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁)
    (i : Fin ℓ₁.generators.val.card) (x : Mlim T.M ℓ₀) :
    taylorValue ℓ₁ T (collisionSum (T.nab ℓ₀) g i x) = ∑ E ∈ collisionIndices g i,
      scaleFamily ℓ₁ T (collisionWeight i E) (mappedTaylor T g (collisionProduct T ℓ₀ E x)) := by
  let u := taylorFamilyAdd ℓ₁ T
  have h : u (collisionSum (T.nab ℓ₀) g i x) =
      ∑ E ∈ collisionIndices g i, u (collisionWeight i E • Mmap T.M g (collisionProduct T ℓ₀ E x)) :=
    map_sum u _ _
  exact h.trans (Finset.sum_congr rfl fun E _ => funext
    (taylorValue_smul ℓ₁ T (collisionWeight i E) (Mmap T.M g (collisionProduct T ℓ₀ E x))))

private theorem mappedTaylor_diff {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁)
    (K : LastOps T.M ℓ₁ 0 0) (i : Fin ℓ₁.generators.val.card) (x : Mlim T.M ℓ₀) :
    familyDiff ℓ₁ K i (mappedTaylor T g x) = ∑ E ∈ collisionIndices g i,
      scaleFamily ℓ₁ T (collisionWeight i E) (mappedTaylor T g (collisionProduct T ℓ₀ E x)) :=
  (funext (taylorValue_derivative ℓ₁ T K i (Mmap T.M g x))).trans
    ((congrArg (taylorValue ℓ₁ T) (T.collision g i x)).trans (taylor_collision_expansion T g i x))

private theorem taylor_label_section {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁)
    (v : Mlim T.M ℓ₀) (r : ℕ+) :
    powChartTrans T.cart (labelChartHom g r) 1 (taylorValue ℓ₀ T v r) =
      taylorValue ℓ₁ T (Mmap T.M g v) r := by
  obtain ⟨L⟩ := lastOps_exists (M := T.M) (ℓ := ℓ₀) 0 0
  obtain ⟨K⟩ := lastOps_exists (M := T.M) (ℓ := ℓ₁) 0 0
  have h := scaled_jet_ext ℓ₁ T K (labelTaylor T g) (mappedTaylor T g)
    (labelTaylor_compat T g) (fun x => taylor_section ℓ₁ T (Mmap T.M g x))
    (labelTaylor_eval T g L K) (collisionIndices g) collisionWeight
    (fun _ E x => collisionProduct T ℓ₀ E x) (labelTaylor_diff T g L K) (mappedTaylor_diff T g K) v
  exact congrFun h r

end

section
private theorem chart_label_factor {ℓ₀ ℓ₁ : Label R} {r₀ r₁ : ℕ+}
    (f : (⟨ℓ₁, r₁⟩ : Chart R) ⟶ ⟨ℓ₀, r₀⟩) :
    labelChartHom f.hom r₁ ≫ precisionHom ℓ₀ f.precision = f :=
  Chart.Hom.ext (Category.id_comp _)

private theorem presheaf_comp_value {D : Type} [SmallCategory D] {B : Dᵒᵖ ⥤ CommRingCat.{0}}
    (N : PresheafOfModulesOfCommRing.{0} B) {c c' c'' : D}
    (f : c ⟶ c') (g : c' ⟶ c'') (k : c ⟶ c'') (hk : f ≫ g = k)
    (x : N.obj (op c'')) :
    (N.map f.op).hom ((N.map g.op).hom x) = (N.map k.op).hom x := by
  have h : g.op ≫ f.op = k.op := by rw [← op_comp, hk]
  exact (PresheafOfModules.map_comp_apply N g.op f.op x).symm.trans
    (N.congr_map_apply h x)

private theorem Mmap_chart_value {ℓ₀ ℓ₁ : Label R} {r₀ r₁ : ℕ+}
    (f : (⟨ℓ₁, r₁⟩ : Chart R) ⟶ ⟨ℓ₀, r₀⟩) (v : Mlim T.M ℓ₀) :
    (Mmap T.M f.hom v).val r₁ = (T.M.map f.op).hom (v.val r₀) := by
  let a := labelChartHom f.hom r₁
  let b := precisionHom ℓ₀ f.precision
  have h₁ : (Mmap T.M f.hom v).val r₁ =
      (T.M.map a.op).hom ((T.M.map b.op).hom (v.val r₀)) :=
    congrArg (T.M.map a.op).hom (v.property f.precision)
  exact h₁.trans (presheaf_comp_value T.M a b f (chart_label_factor f) (v.val r₀))

private theorem taylor_chart_transport {ℓ₀ ℓ₁ : Label R} {r₀ r₁ : ℕ+}
    (f : (⟨ℓ₁, r₁⟩ : Chart R) ⟶ ⟨ℓ₀, r₀⟩) (v : Mlim T.M ℓ₀) :
    powChartTrans T.cart f 1 (taylorValue ℓ₀ T v r₀) =
      taylorValue ℓ₁ T (Mmap T.M f.hom v) r₁ := by
  have h := powChartTrans_factor T.cart f 1 (taylorValue ℓ₀ T v) (taylor_section ℓ₀ T v)
  exact h.trans (taylor_label_section T f.hom v r₁)

end

/-- Paper: Complete Theorem I.2.2.3.3, equation (I.2.2.3.4), pp. 61–62.
The Taylor series evaluated at the image of a section agrees with the section
obtained by substituting the generators and reducing precision. The coefficient
calculation uses the collision law of the system. -/
theorem taylor_chart_section
    (hdesc : ∀ (ℓ : Label R) (v w : Mlim T.M ℓ) (r : ℕ+),
      v.val r = w.val r → taylorValue ℓ T v r = taylorValue ℓ T w r)
    {c c' : Chart R} (f : c ⟶ c')
    (v : Mlim T.M c'.label) (w : Mlim T.M c.label)
    (hw : w.val c.r = (T.M.map f.op).hom (v.val c'.r)) :
    chartEdgeTrans T.cart f 0 (taylorValue c'.label T v c'.r) = taylorValue c.label T w c.r := by
  obtain ⟨ℓ₁, r₁⟩ := c
  obtain ⟨ℓ₀, r₀⟩ := c'
  exact (chartEdgeTrans_zero T.cart f (taylorValue ℓ₀ T v r₀)).trans
    ((taylor_chart_transport T f v).trans
      (hdesc ℓ₁ (Mmap T.M f.hom v) w r₁ ((Mmap_chart_value T f v).trans hw.symm)))

/-- Paper: Complete Theorem I.2.2.3.3, pp. 61–62. Compatibility of the Taylor
stratifications for all chart arrows follows from the substitution identity on
sections, since these sections generate the pullback modules. -/
theorem taylor_stratification_natural
    (hdesc : ∀ (ℓ : Label R) (v w : Mlim T.M ℓ) (r : ℕ+),
      v.val r = w.val r → taylorValue ℓ T v r = taylorValue ℓ T w r)
    (hlift : ∀ (ℓ : Label R) (r : ℕ+) (x : systemModule T.M ℓ r), ∃ v : Mlim T.M ℓ, v.val r = x)
    (s : ∀ c : Chart R, Stratification (cosimp R c) (T.M.obj (op c)))
    (he : ∀ (ℓ : Label R) (v : Mlim T.M ℓ) (r : ℕ+),
      (s ⟨ℓ, r⟩).ε.hom.hom (pullUnitOne T.M ℓ r (v.val r)) = taylorValue ℓ T v r) :
    StratNatural T.M T.cart s := by
  intro c c' f
  apply chart_natural_of_sections T.cart s f
  intro x
  obtain ⟨v, hv⟩ := hlift c'.label c'.r x
  subst x
  obtain ⟨w, hw⟩ := hlift c.label c.r ((T.M.map f.op).hom (v.val c'.r))
  have h₁ := (chartEdgeTrans_gen T.cart f 1 (v.val c'.r)).trans
    (congrArg (sw340_r39_tensor_unit ((cosimp R c).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom) hw.symm)
  exact (congrArg (s c).ε.hom.hom h₁).trans
    ((he c.label w c.r).trans ((taylor_chart_section T hdesc f v w hw).symm.trans
      (congrArg (chartEdgeTrans T.cart f 0) (he c'.label v c'.r).symm)))

private theorem taylor_data_of_system (hlift : TowerLifts R) (hdensity : TowerDensity R) : taylor_data T := by
  have hex (ℓ : Label R) : ∃ s : ∀ r : ℕ+, Stratification (cosimp R ⟨ℓ, r⟩) (systemModule T.M ℓ r),
      ∀ (v : Mlim T.M ℓ) (r : ℕ+), (s r).ε.hom.hom (pullUnitOne T.M ℓ r (v.val r)) =
        taylorValue ℓ T v r := by
    choose e he using fun r => taylor_finite_map ℓ T hlift hdensity r
    obtain ⟨s, hs⟩ := taylor_edge_coherence ℓ T hlift e he
    exact ⟨s, fun v r => (congrArg (fun f => f.hom (pullUnitOne T.M ℓ r (v.val r))) (hs r)).trans (he r v)⟩
  choose s hs using hex
  let tr (c : Chart R) : Stratification (cosimp R c) (T.M.obj (op c)) := s c.label c.r
  exact ⟨tr, taylor_stratification_natural T (fun ℓ => taylorValue_descends ℓ T hdensity) (fun ℓ => hlift T.M ℓ
    (TowerAt.of_finiteCartesian T.cart ℓ)) tr hs, hs⟩

private theorem realize_system (h : taylor_data T) :
    ∃ P : ConnPair R, (ConnPair.toSystem R).obj P = T := by
  obtain ⟨s, hs, ht⟩ := h
  exact ⟨⟨⟨T.M, T.cart, s, hs⟩, T.nab, T.quasiNilpotent, T.collision,
    fun ℓ r v => ⟨divided ℓ T v, divided_spec ℓ T v, ht ℓ v r⟩⟩, rfl⟩

end

/-- Paper: Complete Theorem I.2.2.3.3, pp. 61–62. Given surjective projections of
compatible finite projective module towers, the two forgetful comparisons are equivalences. -/
theorem connection_equivalences
    (hlift : ∀ (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (ℓ : Label R),
      TowerAt M ℓ → ∀ (r : ℕ+) (x : systemModule M ℓ r), ∃ v : Mlim M ℓ, v.val r = x)
    (hdensity : ∀ (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (ℓ : Label R),
      TowerAt M ℓ → ∀ {r s : ℕ+}, r ≤ s → ∀ v : Mlim M ℓ, v.val r = 0 →
        ∃ w : Mlim M ℓ,
          w ∈ RingHom.ker (coeffProj ℓ r) • (⊤ : Submodule (coeffA ℓ) (Mlim M ℓ)) ∧ w.val s = v.val s) :
    (ConnPair.toStratified R).IsEquivalence ∧ (ConnPair.toSystem R).IsEquivalence := by
  refine ⟨⟨inferInstance, conn_to_strat_full, ⟨fun X => ?_⟩⟩,
    ⟨conn_to_system_faithful, conn_to_system_full hlift, ⟨fun T => ?_⟩⟩⟩
  · obtain ⟨P, hp⟩ := realize_stratification X (differential_data_of_stratification X)
    exact ⟨P, ⟨eqToIso hp⟩⟩
  · obtain ⟨P, hp⟩ := realize_system T (taylor_data_of_system T hlift hdensity)
    exact ⟨P, ⟨eqToIso hp⟩⟩
end
end Masullo.Complete.Crystals
