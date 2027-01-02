module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofTiles
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Sum

/-!
# Alternating unions of bands

The two sides of the cover exchange roles every time a new band is
attached. The integer kept in the induction is the number of overlap
pieces minus the total number of pieces on the two sides.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open TopologicalSpace

section
variable {X I J : Type} [TopologicalSpace X] {V W : Opens X} {P : I → Opens X}
  {Q : J → Opens X}

theorem Tiles.sum (h : Tiles V P) (k : Tiles W Q) (d : Disjoint V W) :
    Tiles (V ⊔ W) (Sum.elim P Q) := by
  obtain ⟨he, hc, hd⟩ := h
  obtain ⟨ke, kc, kd⟩ := k
  have hp (i : I) : P i ≤ V := he.symm ▸ le_iSup P i
  have hq (i : J) : Q i ≤ W := ke.symm ▸ le_iSup Q i
  refine ⟨?_, ?_, ?_⟩
  · refine le_antisymm (sup_le ?_ ?_) (iSup_le ?_)
    · rw [he]
      exact iSup_le fun i => le_iSup (Sum.elim P Q) (Sum.inl i)
    · rw [ke]
      exact iSup_le fun j => le_iSup (Sum.elim P Q) (Sum.inr j)
    rintro (i|j)
    · exact (hp i).trans le_sup_left
    · exact (hq j).trans le_sup_right
  · rintro (i|j)
    · exact hc i
    · exact kc j
  rintro (i|j) (a|b) ne
  · exact hd (fun e => ne (congrArg Sum.inl e))
  · exact d.mono (hp i) (hq b)
  · exact d.symm.mono (hq j) (hp a)
  · exact kd (fun e => ne (congrArg Sum.inr e))

/-- The second open avoids the prescribed end of the domain. -/
@[expose] def Bands (B Z : Opens X) (k : ℤ) : Prop :=
  ∃ (I J E : Type) (V W : Opens X) (O : I → Opens X) (P : J → Opens X) (Q : E → Opens X),
    Finite I ∧ Finite J ∧ Finite E ∧ Nonempty I ∧ V ⊔ W = B ∧ Disjoint W Z ∧
    Tiles V O ∧ Tiles W P ∧ Tiles (V ⊓ W) Q ∧
    (Nat.card E : ℤ) - Nat.card I - Nat.card J = k

private theorem no_pieces : Tiles (⊥ : Opens X) (fun i : Empty => i.elim) :=
  ⟨by simp, fun i => i.elim, fun i => i.elim⟩

theorem Bands.single [Finite I] [Nonempty I] (h : Tiles V P) (Z : Opens X) :
    Bands V Z (-(Nat.card I : ℤ)) := by
  refine ⟨I, Empty, Empty, V, ⊥, P, _, fun e => e.elim, inferInstance, inferInstance,
    inferInstance, inferInstance, sup_bot_eq _, disjoint_bot_left, h, no_pieces, ?_, ?_⟩
  · rw [inf_bot_eq]
    exact no_pieces
  · simp

/-- The new band intersects only the first open, so both the vertices
and the overlap pieces are added by disjoint sums. -/
theorem Bands.attach {B Z R T : Opens X} {k : ℤ} (h : Bands B Z k)
    [Finite I] [Finite J] [Nonempty I] (hr : R ≤ Z) (hd : Disjoint B T)
    (a : Tiles R P) (b : Tiles (B ⊓ R) Q) :
    Bands (B ⊔ R) T (k + (Nat.card J : ℤ) - Nat.card I) := by
  obtain ⟨L, M, E, V, W, F, G, H, _, _, _, _, rfl, hz, hf, hg, hh, eq⟩ := h
  let := Fintype.ofFinite M
  let := Fintype.ofFinite I
  let := Fintype.ofFinite E
  let := Fintype.ofFinite J
  have hwr : Disjoint W R := hz.mono_right hr
  have e : (V ⊔ W) ⊓ R = R ⊓ V := by
    rw [inf_comm, inf_sup_left, hwr.symm.eq_bot, sup_bot_eq]
  have hu : Disjoint (V ⊓ W) ((V ⊔ W) ⊓ R) := hwr.mono inf_le_right inf_le_right
  refine ⟨M ⊕ I, L, E ⊕ J, W ⊔ R, V, Sum.elim G P, F, Sum.elim H Q, inferInstance,
    inferInstance, inferInstance, ?_, ?_, hd.mono_left le_sup_left, hg.sum a hwr, hf, ?_, ?_⟩
  · exact ⟨Sum.inr (Classical.arbitrary I)⟩
  · rw [sup_comm _ V, sup_assoc]
  · have hm : (W ⊔ R) ⊓ V = (V ⊓ W) ⊔ ((V ⊔ W) ⊓ R) := by
      rw [e, inf_sup_right, inf_comm W]
    rw [hm]
    exact hh.sum b hu
  · rw [Nat.card_sum, Nat.card_sum]
    omega

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
