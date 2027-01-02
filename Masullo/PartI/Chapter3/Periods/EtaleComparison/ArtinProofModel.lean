module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofLocalPatches
public import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# From individual fibres to local decompositions

The topological input on the fibre concerns only contractibility of
open sets. Local triviality transports this across a contractible
neighbourhood on the base. The goodness hypotheses for the singular
comparison follow from metrizability and local contractibility.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Topology TopologicalSpace EtaleToClassicalSite

local notation "Loc(" X ")" => localHomeo.Over ⊤ X

/-- Two contractible opens with n+1 disjoint contractible overlap pieces. -/
@[expose] def Shape (F : Type) [TopologicalSpace F] (n : ℕ) : Prop :=
  ∃ (V W : Opens F) (O : Option (Fin n) → Opens F),
    V ⊔ W = ⊤ ∧ ContractibleSpace V ∧ ContractibleSpace W ∧ V ⊓ W = ⨆ i, O i ∧
    (∀ i, ContractibleSpace (O i)) ∧ Pairwise (fun i j => Disjoint (O i) (O j))

/-- A pair of discs is the case of one piece on each side. -/
theorem Shape.tiled {F : Type} [TopologicalSpace F] {n : ℕ} (h : Shape F n) : Tiled F n := by
  obtain ⟨V, W, O, he, hv, hw, ho, hc, hd⟩ := h
  have one (U : Opens F) [ContractibleSpace U] : Tiles U (fun _ : Unit => U) :=
    ⟨by simp, fun _ => inferInstance, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  refine ⟨Unit, Unit, Option (Fin n), V, W, _, _, O, inferInstance, inferInstance,
    inferInstance, inferInstance, he, one V, one W, ⟨ho, hc, hd⟩, ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin, Fintype.card_unit,
    add_assoc, le_refl]

section
variable {E : TopCat.{0}} {F B : Type} [TopologicalSpace F] [TopologicalSpace B]

private def prod_piece (e : E ≃ₜ B × F) (V : Opens F) :
    (Opens.comap (ContinuousMap.snd.comp e.toContinuousMap) V) ≃ₜ B × V :=
  (e.subtype (q := fun z => z.2 ∈ V) (fun _ => Iff.rfl)).trans {
    toFun z := (z.val.1, ⟨z.val.2, z.property⟩)
    invFun z := ⟨(z.1, z.2.val), z.2.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- Product with a contractible base preserves the required cover. -/
theorem Shape.patches [ContractibleSpace B] [MetrizableSpace B] [MetrizableSpace F]
    [StronglyLocallyContractibleSpace B] [StronglyLocallyContractibleSpace F]
    {n : ℕ} (h : Shape F n) (e : E ≃ₜ B × F) : Patches E n := by
  have : MetrizableSpace E := e.isEmbedding.metrizableSpace
  have : StronglyLocallyContractibleSpace E := e.isOpenEmbedding.stronglyLocallyContractibleSpace
  have good (V : Opens E) : SingularSheafComparison.Good (TopCat.of V) := by
    have := V.isOpen.stronglyLocallyContractibleSpace
    have : MetrizableSpace (TopCat.of V) := V.isOpenEmbedding.isEmbedding.metrizableSpace
    exact SingularSheafComparison.Good.of_metrizable (X := TopCat.of V)
      (StronglyLocallyContractibleSpace.locallyContractible (X := V))
  let r := Opens.comap (ContinuousMap.snd.comp e.toContinuousMap)
  have ctr (V : Opens F) [ContractibleSpace V] : ContractibleSpace (r V) :=
    (prod_piece e V).contractibleSpace
  obtain ⟨V, W, O, he, hv, hw, ho, hc, hd⟩ := h
  refine ⟨r V, r W, fun i => r (O i), ?_, good _, ctr V, good _, ctr W,
    ?_, fun _ => good _, fun i => ctr (O i), ?_⟩
  · rw [← map_sup, he, map_top]
  · rw [← map_inf, ho, map_iSup]
  · intro i j hij
    rw [disjoint_iff, ← map_inf, (hd hij).eq_bot, map_bot]

/-- Products with a contractible base retain the same incidence count. -/
theorem Tiled.patches [ContractibleSpace B] [MetrizableSpace B] [MetrizableSpace F]
    [StronglyLocallyContractibleSpace B] [StronglyLocallyContractibleSpace F]
    {n : ℕ} (h : Tiled F n) (e : E ≃ₜ B × F) : Tiled E n ∧ GoodOpens E := by
  have : MetrizableSpace E := e.isEmbedding.metrizableSpace
  have : StronglyLocallyContractibleSpace E := e.isOpenEmbedding.stronglyLocallyContractibleSpace
  have good (V : Opens E) : SingularSheafComparison.Good (TopCat.of V) := by
    have := V.isOpen.stronglyLocallyContractibleSpace
    have : MetrizableSpace (TopCat.of V) := V.isOpenEmbedding.isEmbedding.metrizableSpace
    exact SingularSheafComparison.Good.of_metrizable (X := TopCat.of V)
      (StronglyLocallyContractibleSpace.locallyContractible (X := V))
  let r := Opens.comap (ContinuousMap.snd.comp e.toContinuousMap)
  have ctr (V : Opens F) [ContractibleSpace V] : ContractibleSpace (r V) :=
    (prod_piece e V).contractibleSpace
  have lift {I : Type} {V : Opens F} {O : I → Opens F} (h : Tiles V O) :
      Tiles (r V) (fun i => r (O i)) := by
    obtain ⟨he, hc, hd⟩ := h
    refine ⟨by rw [he, map_iSup], fun i => ctr (O i), ?_⟩
    intro i j hij
    rw [disjoint_iff, ← map_inf, (hd hij).eq_bot, map_bot]
  obtain ⟨I, J, D, V, W, O, P, Q, hi, hj, hd, hn, he, hv, hw, hq, hc⟩ := h
  refine ⟨⟨I, J, D, r V, r W, _, _, fun i => r (Q i), hi, hj, hd, hn,
    ?_, lift hv, lift hw, ?_, hc⟩, good⟩
  · rw [← map_sup, he, map_top]
  · rw [← map_inf]
    exact lift hq

end

section
variable {E S : TopCat.{0}} (p : E ⟶ S)

/-- Small, metrizable, contractible opens around all points. -/
@[expose] def BallBasis (S : TopCat.{0}) : Prop :=
  ∀ (x : S) (O : Opens S), x ∈ O → ∃ B : Opens S, x ∈ B ∧ B ≤ O ∧
    MetrizableSpace B ∧ ContractibleSpace B ∧ StronglyLocallyContractibleSpace B

private def over_open (B : Opens S) :
    (pullback B.inclusion' p : TopCat) ≃ₜ (p ⁻¹' (B : Set S)) := by
  have he : IsEmbedding B.inclusion' := B.isOpenEmbedding.isEmbedding
  have hr : Set.range (pullback.snd B.inclusion' p) = p ⁻¹' (B : Set S) := by
    have h := Types.range_snd_of_isPullback
      ((IsPullback.of_hasPullback B.inclusion' p).map (forget TopCat))
    exact h.trans (congrArg (fun Z : Set S => p ⁻¹' Z) (Subtype.range_val (s := (B : Set S))))
  exact (TopCat.snd_isEmbedding_of_left he p).toHomeomorph.trans (Homeomorph.setCongr hr)

/-- Each base point has a trivialization with a fibre admitting the
stated decomposition. The model can depend on the point. -/
@[expose] def TrivialPatches (n : ℕ) : Prop :=
  ∀ y : S, ∃ (F : TopCat.{0}) (e : Bundle.Trivialization F p), y ∈ e.baseSet ∧
    MetrizableSpace F ∧ StronglyLocallyContractibleSpace F ∧ Shape F n

/-- Local triviality with a model decomposed into two unions of discs. -/
@[expose] def TrivialTiles (n : ℕ) : Prop :=
  ∀ y : S, ∃ (F : TopCat.{0}) (e : Bundle.Trivialization F p), y ∈ e.baseSet ∧
    MetrizableSpace F ∧ StronglyLocallyContractibleSpace F ∧ Tiled F n

theorem TrivialTiles.local_patches {n : ℕ} (h : TrivialTiles p n) (b : BallBasis S) :
    LocalPatches p n := by
  intro V x
  obtain ⟨F, e, he, hm, hc, hs⟩ := h (V.hom x)
  have hV : IsLocalHomeomorph V.hom := V.prop
  let d := hV.localInverseAt x
  let O : Opens S := ⟨d.source ∩ e.baseSet, d.open_source.inter e.open_baseSet⟩
  obtain ⟨B, hx, hB, hmet, hcon, hstrong⟩ := b (V.hom x) O
    ⟨hV.apply_self_mem_localInverseAt_source, he⟩
  have hb : (B : Set S) ⊆ d.source := fun _ h => (hB h).1
  let j : TopCat.of B ⟶ V.left :=
    TopCat.ofHom ⟨fun z => d z.val,
      continuousOn_iff_continuous_domRestrict.mp (d.continuousOn.mono hb)⟩
  let Z := (openBasis S).obj B
  have hj : j ≫ V.hom = Z.hom := TopCat.ext fun z => hV.apply_localInverseAt_of_mem (hb z.property)
  refine ⟨Z, MorphismProperty.Over.homMk j hj trivial, ⟨(⟨V.hom x, hx⟩ : B), ?_⟩,
    inferInstanceAs (PreconnectedSpace B), ?_⟩
  · exact hV.localInverseAt_apply_self
  · exact hs.patches ((over_open p B).trans (e.preimageHomeomorph (fun _ h => (hB h).2)))

theorem TrivialPatches.local_patches {n : ℕ} (h : TrivialPatches p n) (b : BallBasis S) :
    LocalPatches p n := by
  apply TrivialTiles.local_patches _ _ b
  intro y
  obtain ⟨F, e, he, hm, hc, ht⟩ := h y
  exact ⟨F, e, he, hm, hc, ht.tiled⟩

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
