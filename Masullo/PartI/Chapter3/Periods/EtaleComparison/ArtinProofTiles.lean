module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofDeck
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofParts

/-!
# Trivializing coverings over disjoint unions of contractible opens
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open TopologicalSpace Topology

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {I : Type}
  {V : Opens X} {O : I → Opens X}

/-- An open partition with nonempty contractible pieces. -/
@[expose] def Tiles (V : Opens X) (O : I → Opens X) : Prop :=
  V = ⨆ i, O i ∧ (∀ i, ContractibleSpace (O i)) ∧ Pairwise (fun i j => Disjoint (O i) (O j))

/-- Read off the unique index of the piece containing a point. -/
theorem Tiles.labels (h : Tiles V O) :
    ∃ v : LocallyConstant V I, Function.Surjective v ∧ ∀ x, x.val ∈ O (v x) := by
  obtain ⟨he, hc, hd⟩ := h
  choose v hv using fun x : V => Opens.mem_iSup.mp (show x.val ∈ ⨆ i, O i from he ▸ x.property)
  have hm (x : V) (i : I) : v x = i ↔ x.val ∈ O i := by
    refine ⟨fun e => e ▸ hv x, fun hx => ?_⟩
    by_contra hn
    have hy : x.val ∈ O (v x) ⊓ O i := ⟨hv x, hx⟩
    rw [(hd hn).eq_bot] at hy
    exact hy
  have hl : IsLocallyConstant v := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro i
    have e : v ⁻¹' {i} = Subtype.val ⁻¹' (O i : Set X) := Set.ext fun x => hm x i
    rw [e]
    exact (O i).isOpen.preimage continuous_subtypeVal
  refine ⟨⟨v, hl⟩, ?_, hv⟩
  intro i
  let x : O i := Classical.arbitrary _
  have hi : O i ≤ V := he.symm ▸ le_iSup O i
  exact ⟨⟨x.val, hi x.property⟩, (hm _ i).mpr x.property⟩

/-- A covering has a continuous section on each such union. -/
theorem Tiles.lift (h : Tiles V O) (p : C(Y, X)) (hp : IsCoveringMap p)
    (hs : Function.Surjective p) :
    ∃ s : C(V, Y), ∀ z, p (s z) = z.val := by
  obtain ⟨v, -, hv⟩ := h.labels
  obtain ⟨-, hc, -⟩ := h
  choose s es using fun i => lift_contraction p hp hs
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(O i, X))
  let k (z : V) := s (v z) ⟨z.val, hv z⟩
  refine ⟨⟨k, ?_⟩, fun z => es _ _⟩
  apply continuous_of_cover_nhds (s := fun i => v ⁻¹' {i})
    (fun z => ⟨v z, (v.isLocallyConstant.isOpen_fiber _).mem_nhds rfl⟩)
  intro i
  let u : (v ⁻¹' {i}) → O i := fun z =>
    ⟨z.val.val,
      Eq.rec (motive := fun j _ => z.val.val ∈ O j) (hv z.val) (show v z.val = i from z.property)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have ek (z : V) (j : I) (e : v z = j) (hz : z.val ∈ O j) : k z = s j ⟨z.val, hz⟩ := by
    subst j
    rfl
  have e : Set.domRestrict (v ⁻¹' {i}) k = s i ∘ u := by
    funext z
    have hz : v z.val = i := z.property
    exact ek z.val i hz (u z).property
  rw [e]
  exact (s i).continuous.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)

end

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (p : C(Y, X)) (D : Type*) [AddCommGroup D]

variable (V W : Opens X)
local notation "r" => Opens.comap p


/-- Trivialize the covering separately on each piece, then split the
transition function using all the characters. -/
theorem Translations.split_tiles [PreconnectedSpace Y] {I J E : Type} [Finite I]
    [Finite J] [Finite E] [Nonempty I] {n : ℕ} {A : Type*} [AddCommGroup A] [Finite A]
    (χ : (Fin n → A) ↪ (D →+ A))
    (hp : IsLocalHomeomorph p) (hs : Function.Surjective p) (tr : Translations p D)
    {O : I → Opens X} {P : J → Opens X} (hV : Tiles V O) (hW : Tiles W P)
    (h : V ⊔ W = ⊤) (z : E → (V ⊓ W : Opens X))
    (hz : ∀ f g : LocallyConstant (V ⊓ W : Opens X) A, (∀ j, f (z j) = g (z j)) → f = g)
    (hn : Nat.card E + 1 ≤ n + (Nat.card I + Nat.card J))
    (f : LocallyConstant (V ⊓ W : Opens X) A) :
    ∃ (g : LocallyConstant ((r) V) A) (k : LocallyConstant ((r) W) A),
      ∀ y : ((r) V ⊓ (r) W : Opens Y),
        f ⟨p y.val, y.property⟩ = g ⟨y.val, y.property.1⟩ - k ⟨y.val, y.property.2⟩ := by
  have hc := tr.cover p D hp hs
  obtain ⟨σ, _, hadd, he, hu⟩ := tr
  let k (U : Opens X) : C((r) U, Y) := ⟨Subtype.val, continuous_subtypeVal⟩
  let q (U : Opens X) : C((r) U, U) :=
    ⟨fun y => ⟨p y.val, y.property⟩,
      (p.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  obtain ⟨s, es⟩ := hV.lift p hc hs
  obtain ⟨t, et⟩ := hW.lift p hc hs
  obtain ⟨a, ha⟩ := difference_map p hp σ he hu (k V) (s.comp (q V))
    (fun y => (es (q V y)).symm)
  obtain ⟨b, hb⟩ := difference_map p hp σ he hu (k W) (t.comp (q W))
    (fun y => (et (q W y)).symm)
  let l : C((V ⊓ W : Opens X), V) :=
    ⟨fun x => ⟨x.val, x.property.1⟩, continuous_subtypeVal.subtype_mk _⟩
  let m : C((V ⊓ W : Opens X), W) :=
    ⟨fun x => ⟨x.val, x.property.2⟩, continuous_subtypeVal.subtype_mk _⟩
  obtain ⟨d, hd⟩ := difference_map p hp σ he hu (t.comp m) (s.comp l)
    (fun x => (et (m x)).trans (es (l x)).symm)

  obtain ⟨v, hv, -⟩ := hV.labels
  obtain ⟨w, hw, -⟩ := hW.labels
  have sur (U : Opens X) (s₁ : C(U, Y)) (h₁ : ∀ z, p (s₁ z) = z.val)
      (d₁ : LocallyConstant ((r) U) D) (hd₁ : ∀ y, σ (d₁ y) (s₁ (q U y)) = y.val)
      (x : U) (c : D) : ∃ y, q U y = x ∧ d₁ y = c := by
    let y := σ c (s₁ x)
    have hy : p y = x.val := (he c _).trans (h₁ x)
    let u : (r) U := ⟨y, show p y ∈ U from hy.symm ▸ x.property⟩
    have eq : q U u = x := Subtype.ext hy
    refine ⟨u, eq, (hu y (s₁ x) (he c _)).unique ?_ rfl⟩
    rw [← eq]
    exact hd₁ u
  refine split_parts p V W χ h z hz hn a b v w ?_ ?_ d ?_ f
  · intro i c
    obtain ⟨x, rfl⟩ := hv i
    obtain ⟨y, hy, e⟩ := sur V s es a ha x c
    exact ⟨y, congrArg v hy, e⟩
  · intro j
    obtain ⟨x, rfl⟩ := hw j
    obtain ⟨y, hy, e⟩ := sur W t et b hb x 0
    exact ⟨y, congrArg w hy, e⟩
  intro y
  let x : (V ⊓ W : Opens X) := ⟨p y.val, y.property⟩
  let u : (r) V := ⟨y.val, y.property.1⟩
  let v : (r) W := ⟨y.val, y.property.2⟩
  have hdx : σ (d x) (s (l x)) = t (m x) := hd x
  have heq : b v + d x = a u := by
    apply (hu y.val (s (l x)) (es (l x)).symm).unique _ (ha u)
    rw [hadd, hdx]
    exact hb v
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans heq)

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
