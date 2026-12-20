module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Slot
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Primitive
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedFibre

/-! # Coordinate changes, relative constants and primitives in the PD nerve -/

noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve

open CategoryTheory Crystalline DividedPowers HomologicalComplex exteriorPower
open ADIV ADIV.PrimeComparison.Poincare
open scoped Classical TensorProduct Simplicial
attribute [local instance] dpMorphismRingHomClass ADIV.AllOrders.Presentation.pdLimitAlgebra

universe u
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
local notation "B" => (A ⧸ G.I)
variable (V : Presentation (A ⧸ G.I))
local notation "E(" V "," n ")" => ADIV.AllOrders.Presentation.pdEnvelope (chart (G := G) V n)
local notation "T(" V "," n ")" => Masullo.System.limit
  (ADIV.AllOrders.Presentation.pdLevels (chart (G := G) V n))

open SimplexCategory
variable {V} {W Z : Presentation (A ⧸ G.I)} {n m l : ℕ}

/-- The induced function of the finite sets of generators. -/
@[expose] public def relabel (g : V ⟶ W) (i : V.V) : W.V :=
  ⟨SmoothAlgebra.map g.base i.val, g.labels _ i.property⟩

/-- Reindexing by a map of generators and a map of vertices. -/
@[expose] public def reindex (g : V ⟶ W) (θ : ⦋n⦌ ⟶ ⦋m⦌) : T(V,n) →ₐ[B] T(W,m) :=
  (substitution g θ).pdLimitMap

/-- Identify the reindexing of the nerve with the actual substitution. -/
public theorem reindex_coord (g : V ⟶ W) (θ : ⦋n⦌ ⟶ ⦋m⦌)
    (x : ((diagram G).obj V).obj ⦋n⦌) :
    reindex g θ ((coord V ⦋n⦌).hom.hom x) =
      (coord W ⦋m⦌).hom.hom ((((diagram G).obj W).map θ).hom
        ((((diagram G).map g).app ⦋n⦌).hom x)) :=
  congrArg (fun f => CommAlgCat.Hom.hom f x) (coord_map g θ).symm

/-- Successive reindexings compose. -/
public theorem reindex_comp (g : V ⟶ W) (h : W ⟶ Z)
    (θ : ⦋n⦌ ⟶ ⦋m⦌) (φ : ⦋m⦌ ⟶ ⦋l⦌) (x : T(V,n)) :
    reindex h φ (reindex g θ x) = reindex (g ≫ h) (θ ≫ φ) x := by
  obtain ⟨x,rfl⟩ := (CommAlgCat.algEquivOfIso (coord V ⦋n⦌)).surjective x
  change reindex h φ (reindex g θ ((coord V ⦋n⦌).hom.hom x)) =
    reindex (g ≫ h) (θ ≫ φ) ((coord V ⦋n⦌).hom.hom x)
  rw [reindex_coord, reindex_coord, reindex_coord]
  have H := ((diagram G).map h).naturality θ
  rw [(diagram G).map_comp, NatTrans.comp_app, ((diagram G).obj Z).map_comp]
  simp only [CommAlgCat.hom_comp, AlgHom.comp_apply]
  exact congrArg (fun f => (coord Z ⦋l⦌).hom.hom ((((diagram G).obj Z).map φ).hom
    (CommAlgCat.Hom.hom f ((((diagram G).map g).app ⦋n⦌).hom x)))) H

/-- Reindexing by identities. -/
public theorem reindex_id (x : T(V,n)) : reindex (𝟙 V) (𝟙 ⦋n⦌) x = x := by
  obtain ⟨x,rfl⟩ := (CommAlgCat.algEquivOfIso (coord V ⦋n⦌)).surjective x
  change reindex (𝟙 V) (𝟙 ⦋n⦌) ((coord V ⦋n⦌).hom.hom x) = (coord V ⦋n⦌).hom.hom x
  rw [reindex_coord, (diagram G).map_id, ((diagram G).obj V).map_id]
  rfl


open MvPolynomial

private theorem subst_spec (g : V ⟶ W) (θ : ⦋n⦌ ⟶ ⦋m⦌) :
    let P := E(V,n)
    let Q := E(W,m)
    let φ := DPMorphism.mk' (substitution g θ).pdMap_isDPMorphism
    φ.comp P.structureMap = Q.structureMap ∧
      ∀ i : Fin (n+1) × V.V,
        φ (P.algebraMap.toRingHom (X i)) =
          Q.algebraMap.toRingHom (X (θ.toOrderHom i.1, relabel g i.2)) := by
  refine ⟨DPMorphism.ext (funext fun r => (substitution g θ).pdMap_structureMap r), fun i => ?_⟩
  refine (RingHom.congr_fun (substitution g θ).pdMap_comp_algebraMap (X i)).trans ?_
  exact congrArg (E(W,m)).algebraMap.toRingHom (sub_X g θ i)

private theorem chain (g : V ⟶ W) (θ : ⦋n⦌ ⟶ ⦋m⦌) (j : W.V) (x : T(V,n)) :
    partialLast W m j (reindex g θ x) =
      ∑ k : Fin (n+1), ∑ i : V.V,
        if θ.toOrderHom k = Fin.last m ∧ relabel g i = j then
          reindex g θ (PDCoordinate.deriv (A := botDPRing B)
            (ι := Fin (n+1) × V.V) E(V,n) (k,i) x) else 0 := by
  have h := PDCoordinate.deriv_rename (A := botDPRing B) (ι := Fin (n+1) × V.V)
    (κ := Fin (m+1) × W.V) E(V,n) E(W,m)
    (DPMorphism.mk' (substitution g θ).pdMap_isDPMorphism)
    (fun i => (θ.toOrderHom i.1, relabel g i.2)) (subst_spec g θ).1 (subst_spec g θ).2
    (Fin.last m, j) x
  rw [Fintype.sum_prod_type] at h
  refine h.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_)
  simp only [Prod.mk.injEq]
  split <;> rfl

/-- A simplex missing the last vertex gives relative constants. -/
public theorem partial_skip (θ : ⦋n⦌ ⟶ ⦋m⦌) (h : ∀ k, θ.toOrderHom k ≠ Fin.last m)
    (j : V.V) (x : T(V,n)) : partialLast V m j (reindex (𝟙 V) θ x) = 0 := by
  rw [chain]
  simp only [h, false_and, ite_false, Finset.sum_const_zero]

/-- Chain rule for simplex maps whose final fibre is the final vertex. -/
public theorem partial_reindex (g : V ⟶ W) (θ : ⦋n⦌ ⟶ ⦋m⦌)
    (h : ∀ k, θ.toOrderHom k = Fin.last m ↔ k = Fin.last n)
    (j : W.V) (x : T(V,n)) : partialLast W m j (reindex g θ x) =
      ∑ i : V.V, if relabel g i = j then reindex g θ (partialLast V n i x) else 0 := by
  rw [chain, Fin.sum_univ_castSucc]
  simp only [h, Fin.castSucc_ne_last, false_and, ite_false, Finset.sum_const_zero, true_and,
    zero_add]
  rfl

/-- Such simplex maps preserve the partial derivatives. -/
public theorem partial_simplex (θ : ⦋n⦌ ⟶ ⦋m⦌)
    (h : ∀ k, θ.toOrderHom k = Fin.last m ↔ k = Fin.last n)
    (j : V.V) (x : T(V,n)) : partialLast V m j (reindex (𝟙 V) θ x) =
      reindex (𝟙 V) θ (partialLast V n j x) := by
  rw [partial_reindex _ _ h]
  have hi (i : V.V) : relabel (𝟙 V) i = i := rfl
  simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable (V)
local notation "Y" n:arg => envelopeCoord (A := botDPRing B)
  (ι := Fin (n+2) × V.V) (E(V,n+1))

private theorem chart_diff_mem (n : ℕ) (k l : Fin (n+2)) (i : V.V) :
    (Y n) (k,i) - (Y n) (l,i) ∈ (E(V,n+1)).object.ideal := by
  let P := E(V,n+1)
  change P.algebraMap.toRingHom _ - P.algebraMap.toRingHom _ ∈ _
  erw [← map_sub]
  apply P.algebraMap.ideal_comp
  apply Ideal.mem_map_of_mem
  erw [RingHom.mem_ker, map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', sub_self]

/-- Integration along a line from the first vertex to the last. -/
public theorem last_primitive (n : ℕ) (i : V.V) :
    ∃ H : T(V,n+1) →ₗ[B] T(V,n+1),
      (∀ x, partialLast V (n+1) i (H x) = x) ∧
      ∀ j, i ≠ j → ∀ x, partialLast V (n+1) j (H x) = H (partialLast V (n+1) j x) := by
  let s := (Y n) (0,i) - (Y n) (Fin.last (n+1),i)
  have hd (j : V.V) : envelopeDelta (A := botDPRing B) (ι := Fin (n+2) × V.V)
      (E(V,n+1)) (Fin.last (n+1),j) s = -(if j = i then 1 else 0) := by
    have he := envelopeDelta_coord (A := botDPRing B) (ι := Fin (n+2) × V.V) (E(V,n+1))
    simp only [s, map_sub, he, Prod.mk.injEq,
      show Fin.last (n+1) ≠ 0 by simp, false_and, ite_false, true_and, zero_sub]
  obtain ⟨H,hL,hH,hc⟩ := PDCoordinate.primitive (A := botDPRing B) (ι := Fin (n+2) × V.V)
    (E(V,n+1)) (Fin.last (n+1),i) s (chart_diff_mem V n _ _ i) (by rw [hd, ite_eq_left rfl])
  exact ⟨{ H with map_smul' := hL }, hH,
    fun j h => hc (Fin.last (n+1),j) (by rw [hd, ite_eq_right (Ne.symm h), neg_zero])⟩

private theorem chart_fixed (n : ℕ) (x : T(V,n+1))
    (hx : ∀ i, partialLast V (n+1) i x = 0) :
    reindex (𝟙 V) (σ (Fin.last n) ≫ δ (Fin.last (n+1))) x = x := by
  let θ := σ (Fin.last n) ≫ δ (Fin.last (n+1))
  let q := DPMorphism.mk' (substitution (𝟙 V) θ).pdMap_isDPMorphism
  have hv := (subst_spec (𝟙 V) θ).2
  let S := Finset.univ.image (fun i : V.V => (Fin.last (n+1),i))
  have hm (k : Fin (n+2)) (i : V.V) : (k,i) ∈ S ↔ k = Fin.last (n+1) := by
    simp [S, eq_comm]
  apply PDCoordinate.fixed (A := botDPRing B) (ι := Fin (n+2) × V.V)
    E(V,n+1) S q (subst_spec (𝟙 V) θ).1
  · rintro ⟨k,i⟩ hk
    refine (hv (k,i)).trans ?_
    apply congrArg (fun l => (Y n) (l,i))
    change (Fin.last (n+1)).succAbove ((Fin.last n).predAbove k) = k
    have h := mt (hm k i).mpr hk
    rw [Fin.succAbove_last_apply, Fin.predAbove_last_of_ne_last h, Fin.castSucc_castPred]
  · rintro ⟨k,i⟩ _
    refine ⟨(θ.toOrderHom k,i), mt (hm _ i).mp ?_, hv (k,i)⟩
    change (Fin.last (n+1)).succAbove ((Fin.last n).predAbove k) ≠ _
    rw [Fin.succAbove_last_apply]
    exact Fin.castSucc_ne_last _
  · rintro ⟨k,i⟩
    exact (congrArg (fun a => a - (Y n) (k,i)) (hv (k,i))).symm ▸
      chart_diff_mem V n (θ.toOrderHom k) k i
  · rintro ⟨k,i⟩ hk
    obtain rfl := (hm k i).mp hk
    exact hx i

/-- Constants in the last set of variables are the image of the last coface. -/
public theorem last_constants (n : ℕ) (x : T(V,n+1)) :
    (∀ i, partialLast V (n+1) i x = 0) ↔
      ∃ y, reindex (𝟙 V) (δ (Fin.last (n+1))) y = x := by
  constructor
  · intro hx
    refine ⟨reindex (𝟙 V) (σ (Fin.last n)) x, ?_⟩
    rw [reindex_comp, Category.id_comp]
    exact chart_fixed V n x hx
  · rintro ⟨y,rfl⟩ i
    exact partial_skip _ (fun k => by
      change (Fin.last (n+1)).succAbove k ≠ _
      rw [Fin.succAbove_last_apply]
      exact Fin.castSucc_ne_last _) i y

variable {V}

/-- Evaluation on the zero simplex commutes with change of generators. -/
public theorem aug_natural (g : V ⟶ W) (x : T(V,0)) :
    aug W (reindex g (𝟙 ⦋0⦌) x) = SmoothAlgebra.map g.base (aug V x) := by
  obtain ⟨z,hz⟩ := represents_exists V x
  let s := substitution g (𝟙 ⦋0⦌)
  have h : Represents W (reindex g (𝟙 ⦋0⦌) x) (s.reducedHom z) := by
    change Ideal.quotientMap _ s.pdMap (pd_le s.pdMap_isDPMorphism 1) (x.val 1) =
      Ideal.Quotient.mk _ ((E(W,0)).algebraMap.toRingHom (s.reducedHom z))
    unfold Represents at hz
    erw [hz, Ideal.quotientMap_mk]
    exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun s.pdMap_comp_algebraMap z)
  rw [aug_apply _ _ _ h, aug_apply _ _ _ hz]
  let ev (U : Presentation (A ⧸ G.I)) :=
    (aeval (R := B) (fun i : Fin (0+1) × U.V => i.2.val)).toRingHom
  have he : (ev W).comp s.reducedHom = (SmoothAlgebra.map g.base).toRingHom.comp (ev V) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · erw [RingHom.comp_apply, s.reducedHom_C, RingHom.comp_apply]
      dsimp only [ev, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      erw [aeval_C, aeval_C, AlgHom.commutes]
    · erw [RingHom.comp_apply, sub_X g (𝟙 ⦋0⦌) i, RingHom.comp_apply]
      dsimp only [ev, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      erw [aeval_X, aeval_X]
      rfl
  exact RingHom.congr_fun he z

end Masullo.PartII.Chapter2.FactorialNerve
