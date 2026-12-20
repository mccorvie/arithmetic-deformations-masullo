module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Nerve
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Jet

/-! # Retraction on positive-degree forms

Fold the doubled simplex on coefficients, and apply the first-order
component on differential factors. This retracts the first inclusion
up to precision change, and kills the second in every positive degree.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.PDNerve
open CategoryTheory CategoryTheory.Limits Opposite Crystalline AlgebraicGeometry OrderDual
open FactorialTower TransportTests AffineEvaluation ADIV.ChartDescent ADIV.FibreConnection
open ADIV.AllOrders ADIV.CompletionBridge
open scoped TensorProduct
universe u
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : Normalized G) (k : Choice)
local notation "S₀" => A ⧸ G.I
local notation "Pairs" => Chart f × SimplexCategory
local notation "Grid" => (Pairs) × ℕᵒᵈ
attribute [local instance] ft

variable (F : (IsFacCrystal f N k).FullSubcategory)

open Double
variable {i j : (Chart f × SimplexCategory) × ℕᵒᵈ}

private def r (i : Grid) := Slot.res (E F i.1.1) (fold f i)

private theorem r_inc (i : Grid) (s : WalkingPair) (m) :
    r f N k F i (sections f N k F (insert f s i) m) = sections f N k F (down f i) m := by
  let a : T f ((next f).obj i) ⟶ T f ((double f).obj i) := sub i.1.1 (incl i.1.2 s) (le_refl (ofDual i.2+1))
  let b := sub i.1.1 (𝟙 i.1.2) (Nat.le_succ (ofDual i.2))
  refine (congrArg (r f N k F i)
    (fixed_sections f N k F (C := i.1.1) (incl i.1.2 s) (le_refl (ofDual i.2+1)) m)).trans ?_
  refine ((E F i.1.1).obj.map_comp_apply a.op.op (fold f i).op.op m).symm.trans ?_
  exact (congrArg (fun t : T f ((next f).obj i) ⟶ T f i =>
      (E F i.1.1).obj.map t.op.op m) (fold_incl f i s)).trans
    (fixed_sections f N k F (C := i.1.1) (𝟙 i.1.2) (Nat.le_succ _) m).symm

private theorem r_comm_gen (g : i ⟶ j) (x) :
    sections f N k F g (r f N k F i (sections f N k F (insert f .left i) x)) =
      r f N k F j (sections f N k F ((double f).map g) (sections f N k F (insert f .left i) x)) := by
  rw [r_inc, ← sections_comp, ← sections_comp, insert_comm, down_comm, sections_comp,
    sections_comp, r_inc]

private theorem r_comm (g : i ⟶ j) (m) :
    sections f N k F g (r f N k F i m) =
      r f N k F j (sections f N k F ((double f).map g) m) := by
  let a : T f ((next f).obj i) ⟶ T f ((double f).obj i) := sub i.1.1 (incl i.1.2 .left) (le_refl (ofDual i.2+1))
  let := a.hom.toRingHom.toAlgebra
  obtain ⟨e,he⟩ := Slot.crystalBaseChange (E F i.1.1) a a.hom.toRingHom rfl
  obtain ⟨z,rfl⟩ := e.surjective m
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => erw [map_add, map_add, map_add, map_add, map_add, hx, hy]
  | tmul b x =>
    have h : e (b ⊗ₜ[(T f ((next f).obj i)).B] x) =
        b • sections f N k F (insert f .left i) x :=
      (he b x).trans (congrArg (b • ·)
        (fixed_sections f N k F (C := i.1.1) (incl i.1.2 .left)
          (le_refl (ofDual i.2+1)) x).symm)
    obtain ⟨τ,ht⟩ := FactorialForms.omegaMap (X := T f i) (Y := T f j) (alg f g) (on_generators f g).1
    erw [h, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ]
    exact congrArg₂ (fun z : (T f j).B => fun v : (E F j.1.1).value (T f j) => z • v)
      (natural f g τ ht b).1 (r_comm_gen f N k F g x)

private theorem tangent (i : Grid) :
    ∃ t : (T f ((double f).obj i)).Omega →ₛₗ[(fold f i).hom.toRingHom] (T f i).Omega,
      ∀ x, t ((T f ((double f).obj i)).d x) = component f i x := by
  obtain ⟨u,hu⟩ := FactorialForms.omegaMap (X := T f ((double f).obj i)) (Y := (T f i).firstOrder)
    (jet f i).hom (jet f i).pd
  obtain ⟨v,hv⟩ := FactorialForms.vertical (T f i)
  let t : (T f ((double f).obj i)).Omega →ₛₗ[(fold f i).hom.toRingHom] (T f i).Omega :=
    { toFun := fun y => v (u y)
      map_add' := by intro x y; rw [map_add,map_add]
      map_smul' := fun b x => (congrArg v (u.map_smulₛₗ b x)).trans (v.map_smulₛₗ ((jet f i).hom b) (u x)) }
  exact ⟨t, fun x => (congrArg v (hu x)).trans (hv _)⟩

private theorem exists_retract (i : Grid) (p : ℕ) :
    ∃ t : (forms f N k F ((double f).obj i)).X p ⟶ (forms f N k F i).X p,
      ∀ m (v : Fin p → (T f ((double f).obj i)).B),
      t (word f N k F ((double f).obj i) m v) =
        r f N k F i m ⊗ₜ[(T f i).B] (T f i).wedge (component f i ∘ v) := by
  obtain ⟨u,hu⟩ := tangent f i
  obtain ⟨t,h⟩ := FactorialForms.rowMap (X := T f ((double f).obj i)) (Y := T f i)
    (E F i.1.1) (E F i.1.1) (fold f i).hom (r f N k F i) u p
  exact ⟨t, fun m v => (h m (fun j => (T f ((double f).obj i)).d (v j))).trans
    (congrArg (fun w => r f N k F i m ⊗ₜ[(T f i).B] (T f i).wedge w)
      (funext fun j => hu (v j)))⟩

@[expose] public def row (p : ℕ) := diagram f N k F ⋙ HomologicalComplex.eval _ _ p

public def retract (i : Grid) (p : ℕ) :
    (row f N k F p).obj ((double f).obj i) ⟶ (row f N k F p).obj i :=
  (exists_retract f N k F i p).choose

private theorem row_apply (g : i ⟶ j) (p : ℕ)
    (τ : (T f i).Omega →ₛₗ[ring f g] (T f j).Omega)
    (ht : ∀ x, τ ((T f i).d x) = (T f j).d (ring f g x)) (m) (w : Fin p → (T f i).Omega) :
    (row f N k F p).map g (m ⊗ₜ[(T f i).B] (T f i).wedge w) =
      sections f N k F g m ⊗ₜ[(T f j).B] (T f j).wedge (τ ∘ w) := by
  obtain ⟨a,ha⟩ := FactorialForms.rowMap (X := T f i) (Y := T f j)
    (E F i.1.1) (E F j.1.1) (alg f g) (sections f N k F g) τ p
  have h : (row f N k F p).map g = a := by
    apply ext f N k F (i := i) (p := p)
    intro n v
    exact (map_word f N k F g p n v).trans ((ha n (fun t => (T f i).d (v t))).trans
      (congrArg (fun x => sections f N k F g n ⊗ₜ[(T f j).B] (T f j).wedge x)
        (funext fun t => ht (v t)))).symm
  exact (congrArg (fun b : (row f N k F p).obj i ⟶ (row f N k F p).obj j =>
    b (m ⊗ₜ[(T f i).B] (T f i).wedge w)) h).trans (ha _ _)

public theorem retract_nat (g : i ⟶ j) (p : ℕ) :
    retract f N k F i p ≫ (row f N k F p).map g =
      (row f N k F p).map ((double f).map g) ≫ retract f N k F j p := by
  obtain ⟨τ,ht⟩ := FactorialForms.omegaMap (X := T f i) (Y := T f j) (alg f g) (on_generators f g).1
  apply ext f N k F (i := (double f).obj i) (p := p)
  intro m v
  refine (congrArg ((row f N k F p).map g) ((exists_retract f N k F i p).choose_spec m v)).trans
    ((row_apply f N k F g p τ ht _ _).trans ?_)
  symm
  refine (congrArg (retract f N k F j p) (map_word f N k F ((double f).map g) p m v)).trans
    (((exists_retract f N k F j p).choose_spec _ _).trans ?_)
  exact congrArg₂ (fun y : (E F j.1.1).value (T f j) => fun w : Fin p → (T f j).Omega =>
    y ⊗ₜ[(T f j).B] (T f j).wedge w) (r_comm f N k F g m).symm
      (funext fun a => (natural f g τ ht (v a)).2.symm)

private theorem cmp_incl (i : Grid) (s : WalkingPair) (x) :
    component f i (ring f (insert f s i) x) =
      s.casesOn ((T f i).d (ring f (down f i) x)) 0 :=
  congrArg Prod.snd ((congrArg (T f i).exists_principalParts_coordinates.choose
    (jet_ring f i s x)).trans (FactorialForms.coord _ s _))

public theorem retract_left (i : Grid) (p : ℕ) :
    (row f N k F p).map (insert f .left i) ≫ retract f N k F i p =
      (row f N k F p).map (down f i) := by
  apply ext f N k F (i := (next f).obj i) (p := p)
  intro m v
  refine (congrArg (retract f N k F i p) (map_word f N k F (insert f .left i) p m v)).trans
    (((exists_retract f N k F i p).choose_spec _ _).trans
      (Eq.trans ?_ (map_word f N k F (down f i) p m v).symm))
  exact congrArg₂ (fun y : (E F i.1.1).value (T f i) => fun w : Fin p → (T f i).Omega =>
    y ⊗ₜ[(T f i).B] (T f i).wedge w) (r_inc f N k F i .left m)
      (funext fun a => cmp_incl f i .left (v a))

public theorem retract_right (i : Grid) (p : ℕ) (hp : 0 < p) :
    (row f N k F p).map (insert f .right i) ≫ retract f N k F i p = 0 := by
  apply ext f N k F (i := (next f).obj i) (p := p)
  intro m v
  refine (congrArg (retract f N k F i p) (map_word f N k F (insert f .right i) p m v)).trans
    (((exists_retract f N k F i p).choose_spec _ _).trans ?_)
  let w : Fin p → (T f i).Omega := component f i ∘ ring f (insert f .right i) ∘ v
  obtain ⟨a,ha⟩ := Slot.formsEquivExteriorPower (T f i) p
  have h : (T f i).wedge w = 0 := by
    apply a.injective
    rw [ha, map_zero]
    exact (exteriorPower.ιMulti (T f i).B p).map_coord_zero ⟨0,hp⟩ (cmp_incl f i .right _)
  exact (congrArg (fun z => r f N k F i (sections f N k F (insert f .right i) m) ⊗ₜ[(T f i).B] z) h).trans
    (TensorProduct.tmul_zero _ _)

end Masullo.PartII.Chapter2.PDNerve
