module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTrace_Powers
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTrace_Residue

/-!
# The contracting homotopy on the augmented singleton complex

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1, Lemma 4.10.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity TowerGeometry

open Stacks.CechSite
open scoped NormedField Valued
attribute [local instance] singleProducts Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic finite_change tower_composition

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {A : Set C} {X Y : C} {d : X ⟶ Y}
  {U V : (objects S).FullSubcategory} {a : V ⟶ (ν S).obj X} {q : V ⟶ U}
  {b : U ⟶ (ν S).obj Y}
local notation "L" => integralPresheaf S Γ

variable (E : Over U)
local notation "copies" Z:max n:max => fun _ : Fin (n+1) => Z
local notation "P" Z:max n:max => ∏ᶜ (copies Z n)
variable [∀ n : ℕ, HasProduct (copies E n)]
  {l : E.left ⟶ (ν S).obj X}

section Projections

private theorem charts_tower (G : Geometry S) (M : Charts S A)
    (f : V ⟶ U) (hf : FiniteEtaleTower S f.hom) (hu : U ∈ charts S A) :
    V ∈ charts S A := by
  obtain ⟨I, _, _, B, hB, hb⟩ := hu
  let i : I := Classical.choice IsCofiltered.nonempty
  obtain ⟨J, _, _, T, hT, ht⟩ := over_leg S G M.laws f hf B hB i
  refine ⟨J, inferInstance, inferInstance, T, hT, fun j => ?_⟩
  obtain ⟨e, he, _⟩ := ht j
  exact M.transition e he (hb i)

private theorem tower (s : Square S A d l E.hom b) : FiniteEtaleTower S E.hom.hom :=
  singleTower S ((relative_iff _ _).mpr ⟨_, _, d, l.hom, b.hom, s.trans, s.pb⟩)

private theorem above (G : Geometry S) (M : Charts S A)
    (s : Square S A d l E.hom b) (n : ℕ) :
    Square S A d (first E (n+1) ≫ l) (face E n 0) ((P E n).hom ≫ b) := by
  have ht := tower E s
  have := (covering_pullback S G E.hom (P E n).hom (finite_pro S ht)).2
  exact ⟨s.trans, charts_tower G M _ (product_hom S G.products (FiniteEtaleTower S)
    (fun _ _ _ h => finite_pro S h) (tower_iso S) n (copies E n) (fun _ => ht)) s.chart,
    ((first_pullback E n).map (objects S).ι).paste_horiz s.pb⟩

private theorem bottom (G : Geometry S) (s : Square S A d l E.hom b) :
    Square S A d (first E 0 ≫ l) (P E 0).hom b := by
  have := (covering_pullback S G E.hom (𝟙 U) (finite_pro S (tower E s))).2
  have h := ((first_zero E).map (objects S).ι).paste_horiz s.pb
  erw [(objects S).ι.map_id, Category.id_comp] at h
  exact ⟨s.trans, s.chart, h⟩

end Projections

variable (p : ℕ) [Fact p.Prime]
local notation "M" => modPresheaf S Γ p
local notation "B" => additivePresheaf (M)

/-- Weighted trace along deletion of the first coordinate. -/
def lower (G : Geometry S) (K : Charts S A) (t : Transfers S Γ A)
    (s : Square S A d l E.hom b) (w : (L).obj (op E.left)) (n : ℕ) :
    (M).obj (op (P E (n+1)).left) →+ (M).obj (op (P E n).left) :=
  weighted p G t (above E G K s n) ((L).map (first E (n+1)).op w)

/-- Weighted trace from the one-factor power to the original base. -/
def augment (G : Geometry S) (t : Transfers S Γ A)
    (s : Square S A d l E.hom b) (w : (L).obj (op E.left)) :
    (M).obj (op (P E 0).left) →+ (M).obj (op U) :=
  weighted p G t (bottom E G s) ((L).map (first E 0).op w)

theorem lower_first (G : Geometry S) (K : Charts S A) (t : Transfers S Γ A)
    (s : Square S A d l E.hom b) (w : (L).obj (op E.left)) (n : ℕ)
    (z : (M).obj (op (P E n).left)) :
    lower E p G K t s w n ((M).map (face E n 0).op z) =
      modClass S Γ p _ ((L).map (P E n).hom.op (trace G t s w)) * z := by
  rw [lower, weighted_proj, baseChange G t s (above E G K s n) _ (P E n).hom rfl rfl
    (first_pullback E n).w]

theorem lower_face (G : Geometry S) (K : Charts S A) (t : Transfers S Γ A)
    (s : Square S A d l E.hom b) (w : (L).obj (op E.left)) (n : ℕ) (i : Fin (n+2))
    (z : (M).obj (op (P E (n+1)).left)) :
    lower E p G K t s w (n+1) ((M).map (face E (n+1) i.succ).op z) =
      (M).map (face E n i).op (lower E p G K t s w n z) := by
  have h := weighted_change p G t (above E G K s n) (above E G K s (n+1))
    (face E (n+1) i.succ) (face E n i)
    (by rw [← Category.assoc, face_first]) (by rw [← Category.assoc, face_over])
    (face_square E n i) ((L).map (first E (n+1)).op w) z
  rw [← Functor.map_comp_apply, ← op_comp, face_first] at h
  exact h

theorem lower_zero (G : Geometry S) (K : Charts S A) (t : Transfers S Γ A)
    (s : Square S A d l E.hom b) (w : (L).obj (op E.left)) (i : Fin 1)
    (z : (M).obj (op (P E 0).left)) :
    lower E p G K t s w 0 ((M).map (face E 0 i.succ).op z) =
      (M).map (P E 0).hom.op (augment E p G t s w z) := by
  have h := weighted_change p G t (bottom E G s) (above E G K s 0)
    (face E 0 i.succ) (P E 0).hom
    (by rw [← Category.assoc, face_first]) rfl
    ((face_over E 0 i.succ).trans (face_over E 0 0).symm) ((L).map (first E 0).op w) z
  rw [← Functor.map_comp_apply, ← op_comp, face_first] at h
  exact h

/-- The homotopy at the augmented term itself is multiplication by the same trace. -/
theorem augment_restrict (G : Geometry S) (t : Transfers S Γ A)
    (s : Square S A d l E.hom b) (w : (L).obj (op E.left)) (z : (M).obj (op U)) :
    augment E p G t s w ((M).map (P E 0).hom.op z) = modClass S Γ p _ (trace G t s w) * z := by
  rw [augment, weighted_proj, baseChange G t s (bottom E G s) _ (𝟙 U) rfl
    (Category.id_comp _) (first_zero E).w, op_id, (L).map_id, ConcreteCategory.id_apply]

section Alternating

private theorem contract {Z T : Type 1} [AddCommGroup Z] [AddCommGroup T]
    (n : ℕ) (h : Z →+ T) (f : Fin (n+2) → Z) (g : Fin (n+1) → T)
    (e : ∀ i, h (f i.succ) = g i) :
    h (∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • f i) +
      ∑ i : Fin (n+1), (-1 : ℤ) ^ (i : ℕ) • g i = h (f 0) := by
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, map_add, map_sum, add_assoc]
  simp only [map_neg, map_zsmul, e, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
    neg_add_cancel, add_zero]

private theorem differential (n : ℕ) (z : (cechComplex (PreZeroHypercover.singleton.{1} E.hom) (B)).X n) :
    value (B) E (n+1) ((cechComplex (PreZeroHypercover.singleton.{1} E.hom) (B)).d n (n+1) z) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) •
        (M).map (face E n i).op (value (B) E n z) :=
  Amitsur.differential_apply (PreZeroHypercover.singleton.{1} E.hom) (B) n (fun _ => PUnit.unit) z

private theorem restrict_value (x : (B).obj (op U)) :
    value (B) E 0 (restrictCochain (PreZeroHypercover.singleton.{1} E.hom) (B) x) = (B).map (P E 0).hom.op x := by
  unfold value restrictCochain
  erw [familyToCochain_π]
  have h := (B).map_comp E.hom.op
    (Amitsur.projection (PreZeroHypercover.singleton.{1} E.hom) (fun _ : Fin 1 => PUnit.unit) 0).op
  erw [← op_comp, Amitsur.projection_w] at h
  exact ConcreteCategory.congr_hom h.symm x

/-- Multiplication in the ring of residue sections on a power. -/
@[expose] def scale (n : ℕ) (a : (L).obj (op U)) (z : (M).obj (op (P E n).left)) :
    (M).obj (op (P E n).left) :=
  modClass S Γ p _ ((L).map (P E n).hom.op a) * z

/-- The homotopy equation in positive degree on the unique components. -/
theorem homotopy (G : Geometry S) (K : Charts S A) (t : Transfers S Γ A)
    (s : Square S A d l E.hom b) (w : (L).obj (op E.left)) (n : ℕ)
    (z : (cechComplex (PreZeroHypercover.singleton.{1} E.hom) (B)).X (n+1)) :
    lower E p G K t s w (n+1)
      (value (B) E (n+2) ((cechComplex (PreZeroHypercover.singleton.{1} E.hom) (B)).d (n+1) (n+2) z)) +
      (∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • (M).map (face E n i).op
        (lower E p G K t s w n (value (B) E (n+1) z))) =
      scale E p (n+1) (trace G t s w) (value (B) E (n+1) z) := by
  unfold scale
  erw [differential, ← lower_first E p G K t s w]
  exact contract (n+1) (lower E p G K t s w (n+1)) (fun i => (M).map (face E (n+1) i).op (value (B) E (n+1) z))
    (fun i => (M).map (face E n i).op (lower E p G K t s w n (value (B) E (n+1) z)))
    (fun i => lower_face E p G K t s w n i _)

/-- The homotopy equation at degree zero, with the actual restriction from U. -/
theorem homotopy_zero (G : Geometry S) (K : Charts S A) (t : Transfers S Γ A)
    (s : Square S A d l E.hom b) (w : (L).obj (op E.left))
    (z : (cechComplex (PreZeroHypercover.singleton.{1} E.hom) (B)).X 0) :
    lower E p G K t s w 0 (value (B) E 1 ((cechComplex (PreZeroHypercover.singleton.{1} E.hom) (B)).d 0 1 z)) +
      (M).map (P E 0).hom.op (augment E p G t s w (value (B) E 0 z)) =
      scale E p 0 (trace G t s w) (value (B) E 0 z) := by
  unfold scale
  erw [differential, ← lower_first E p G K t s w]
  have h := contract 0 (lower E p G K t s w 0)
    (fun i => (M).map (face E 0 i).op (value (B) E 0 z))
    (fun _ => (M).map (P E 0).hom.op (augment E p G t s w (value (B) E 0 z)))
    (fun i => lower_zero E p G K t s w i _)
  erw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul] at h
  exact h

end Alternating

section Exactness
variable {r : Nat.Primes} [hr : Fact r.val.Prime] (c : Cyclo r)
    (k : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))
local notation "F" => additivePresheaf (modPresheaf S Γ r.val)
local notation "φ" => presheafAction (residueScalars S Γ c k)

private theorem value_action (x : 𝒪[c.C]) (n : ℕ)
    (z : (cechComplex (PreZeroHypercover.singleton.{1} E.hom) (F)).X n) :
    value (F) E n (cochainMap (PreZeroHypercover.singleton.{1} E.hom) ((φ) x) n z) =
      ((φ) x).app _ (value (F) E n z) :=
  cochainMap_apply (PreZeroHypercover.singleton.{1} E.hom) ((φ) x) n (fun _ => PUnit.unit) z

private theorem action_eq (x : 𝒪[c.C]) (n : ℕ)
    (y : (modPresheaf S Γ r.val).obj (op (P E n).left)) :
    ((φ) x).app (op (P E n).left) y =
      modClass S Γ r.val (op (P E n).left) (constantAt S Γ _ (k x)) * y := by
  change modClass S Γ r.val _ (((integralBase S Γ c k).app _).hom x) * y = _
  rw [integralBase_constant]

/-- Exactness up to a prescribed trace, including the lift to the unchanged base. -/
theorem exact_of_trace (G : Geometry S) (K : Charts S A) (t : Transfers S Γ A)
    (s : Square S A d l E.hom b) (w : (L).obj (op E.left)) (x : 𝒪[c.C])
    (hw : trace G t s w = constantAt S Γ U (k x)) :
    Exact S Γ c k E x := by
  constructor
  · intro n z hz
    obtain ⟨y, hy⟩ := (value_bijective (F) E n).surjective
      (lower E r.val G K t s w n (value (F) E (n+1) z))
    refine ⟨y, (value_bijective (F) E (n+1)).injective ?_⟩
    have h := homotopy E r.val G K t s w n z
    unfold scale at h
    erw [hz, map_zero, map_zero, zero_add, hw, constantAt_map_apply] at h
    rw [differential, hy, value_action]
    exact h.trans (action_eq E c k x _ _).symm
  · intro z hz
    refine ⟨augment E r.val G t s w (value (F) E 0 z),
      (value_bijective (F) E 0).injective ?_⟩
    have h := homotopy_zero E r.val G K t s w z
    unfold scale at h
    erw [hz, map_zero, map_zero, @zero_add ((modPresheaf S Γ r.val).obj (op (P E 0).left)) _, hw,
      constantAt_map_apply] at h
    erw [restrict_value E r.val, value_action E c k]
    exact h.trans (action_eq E c k x _ _).symm

end Exactness

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
