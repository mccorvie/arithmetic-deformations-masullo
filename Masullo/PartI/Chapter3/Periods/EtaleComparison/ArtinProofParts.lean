module

public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.Sets.Opens
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Basic

/-!
# Characters on covers with several pieces on either side

One value at a lifted vertex compensates for the simultaneous constant
shift of the vertex labels.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open TopologicalSpace

section
variable {Y A : Type*} [TopologicalSpace Y] {V W : Opens Y}

private theorem agree_on_parts [PreconnectedSpace Y] (h : V ⊔ W = ⊤)
    (g : LocallyConstant V A) (k : LocallyConstant W A)
    (he : ∀ y : (V ⊓ W : Opens Y), g ⟨y.val, y.property.1⟩ = k ⟨y.val, y.property.2⟩)
    (c : A) (y : V) (hy : g y = c) : (∀ x, g x = c) ∧ ∀ x, k x = c := by
  let B (U : Opens Y) (f : LocallyConstant U A) (s : Set A) :=
    Subtype.val '' (f ⁻¹' s)
  have ho (U : Opens Y) (f : LocallyConstant U A) (s : Set A) :
      IsOpen (B U f s) := U.isOpen.isOpenMap_subtypeVal _ (f.isLocallyConstant s)
  let P (s : Set A) := B V g s ∪ B W k s
  have hp (s : Set A) : IsOpen (P s) := (ho _ _ _).union (ho _ _ _)
  have v (s : Set A) (x : V) : x.val ∈ P s ↔ g x ∈ s := by
    constructor
    · rintro (⟨z, hz, eq⟩|⟨w, hw, eq⟩)
      · exact (Subtype.ext eq : z = x) ▸ (show g z ∈ s from hz)
      · have hw₁ : x.val ∈ W := eq ▸ w.property
        rw [show g x = k ⟨x.val, hw₁⟩ from he ⟨x.val, x.property, hw₁⟩,
          show (⟨x.val, hw₁⟩ : W) = w from Subtype.ext eq.symm]
        exact hw
    · exact fun hz => Or.inl ⟨x, hz, rfl⟩
  have w (s : Set A) (x : W) : x.val ∈ P s ↔ k x ∈ s := by
    constructor
    · rintro (⟨z, hz, eq⟩|⟨u, hu, eq⟩)
      · have hz₁ : x.val ∈ V := eq ▸ z.property
        rw [show k x = g ⟨x.val, hz₁⟩ from (he ⟨x.val, hz₁, x.property⟩).symm,
          show (⟨x.val, hz₁⟩ : V) = z from Subtype.ext eq.symm]
        exact hz
      · exact (Subtype.ext eq : u = x) ▸ (show k u ∈ s from hu)
    · exact fun hz => Or.inr ⟨x, hz, rfl⟩
  have hc : (P {c})ᶜ = P {c}ᶜ := by
    ext x
    have hx : x ∈ V ⊔ W := by rw [h]; trivial
    rcases (show x ∈ V ∨ x ∈ W from hx) with hm|hm
    · exact (not_congr (v {c} ⟨x, hm⟩)).trans (v {c}ᶜ ⟨x, hm⟩).symm
    · exact (not_congr (w {c} ⟨x, hm⟩)).trans (w {c}ᶜ ⟨x, hm⟩).symm
  have hc₁ : IsClopen (P {c}) := ⟨isOpen_compl_iff.mp (hc.symm ▸ hp _), hp _⟩
  have hall := hc₁.eq_univ ⟨y.val, (v _ y).mpr hy⟩
  exact ⟨fun x => (v {c} x).mp (hall.symm ▸ Set.mem_univ _),
    fun x => (w {c} x).mp (hall.symm ▸ Set.mem_univ _)⟩

end

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {A D : Type*} [AddCommGroup A] [AddCommGroup D] (p : C(Y, X)) (V W : Opens X)
local notation "r" => Opens.comap p

/-- On each member of a finite partition the constant term is allowed
to vary. One value on the total space fixes their common shift. -/
theorem split_parts [PreconnectedSpace Y] [Finite A] {I J E : Type} [Finite I]
    [Finite J] [Finite E] [Nonempty I] {n : ℕ}
    (χ : (Fin n → A) ↪ (D →+ A))
    (h : V ⊔ W = ⊤) (z : E → (V ⊓ W : Opens X))
    (hz : ∀ f g : LocallyConstant (V ⊓ W : Opens X) A, (∀ j, f (z j) = g (z j)) → f = g)
    (hn : Nat.card E + 1 ≤ n + (Nat.card I + Nat.card J))
    (a : LocallyConstant ((r) V) D) (b : LocallyConstant ((r) W) D)
    (v : LocallyConstant V I) (w : LocallyConstant W J)
    (ha : ∀ i d, ∃ y : (r) V, v ⟨p y.val, y.property⟩ = i ∧ a y = d)
    (hb : ∀ j, ∃ y : (r) W, w ⟨p y.val, y.property⟩ = j ∧ b y = 0)
    (t : LocallyConstant (V ⊓ W : Opens X) D)
    (ht : ∀ y : ((r) V ⊓ (r) W : Opens Y),
      t ⟨p y.val, y.property⟩ = a ⟨y.val, y.property.1⟩ - b ⟨y.val, y.property.2⟩)
    (f : LocallyConstant (V ⊓ W : Opens X) A) :
    ∃ (g : LocallyConstant ((r) V) A) (k : LocallyConstant ((r) W) A),
      ∀ y : ((r) V ⊓ (r) W : Opens Y),
        f ⟨p y.val, y.property⟩ = g ⟨y.val, y.property.1⟩ - k ⟨y.val, y.property.2⟩ := by
  let q (U : Opens X) : C((r) U, U) :=
    ⟨fun y => ⟨p y.val, y.property⟩, (p.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let l : C((V ⊓ W : Opens X), V) :=
    ⟨fun x => ⟨x.val, x.property.1⟩, continuous_subtypeVal.subtype_mk _⟩
  let m : C((V ⊓ W : Opens X), W) :=
    ⟨fun x => ⟨x.val, x.property.2⟩, continuous_subtypeVal.subtype_mk _⟩
  let P := (Fin n → A) × (I → A) × (J → A)
  let g (u : P) := a.map (χ u.1) + (v.comap (q V)).map u.2.1
  let k (u : P) := b.map (χ u.1) + (w.comap (q W)).map u.2.2
  let F (u : P) := t.map (χ u.1) + (v.comap l).map u.2.1 - (w.comap m).map u.2.2
  have eq (u : P) (y : ((r) V ⊓ (r) W : Opens Y)) :
      F u ⟨p y.val, y.property⟩ = g u ⟨y.val, y.property.1⟩ - k u ⟨y.val, y.property.2⟩ := by
    dsimp only [F, g, k, LocallyConstant.add_apply, LocallyConstant.sub_apply,
      LocallyConstant.map_apply, Function.comp_apply]
    rw [ht y, map_sub, sub_add_eq_add_sub, ← sub_add_eq_sub_sub]
    rfl
  let i₀ := Classical.arbitrary I
  obtain ⟨x, -, -⟩ := ha i₀ 0
  let e (u : P) := ((fun j => F u (z j)), g u x)
  have hr : (r) V ⊔ (r) W = ⊤ := by rw [← map_sup, h, map_top]
  have he : Function.Injective e := by
    intro u u₁ hu
    have hf := hz (F u) (F u₁) (congrFun (congrArg Prod.fst hu))
    have hx : g u x = g u₁ x := congrArg Prod.snd hu
    have hh (y : ((r) V ⊓ (r) W : Opens Y)) :
        (g u - g u₁) ⟨y.val, y.property.1⟩ = (k u - k u₁) ⟨y.val, y.property.2⟩ := by
      have hh₀ := (eq u y).symm.trans ((congrArg
        (fun α : LocallyConstant (V ⊓ W : Opens X) A => α ⟨p y.val, y.property⟩) hf).trans (eq u₁ y))
      exact sub_eq_sub_iff_sub_eq_sub.mp hh₀
    obtain ⟨hg, hk⟩ := agree_on_parts hr _ _ hh 0 x (sub_eq_zero.mpr hx)
    have hv (i : I) (d : D) : χ u.1 d + u.2.1 i = χ u₁.1 d + u₁.2.1 i := by
      obtain ⟨y, hy, hy₁⟩ := ha i d
      rw [← hy, ← hy₁]
      exact sub_eq_zero.mp (hg y)
    have hw (j : J) : u.2.2 j = u₁.2.2 j := by
      obtain ⟨y, hy, hy₁⟩ := hb j
      have eq₁ : χ u.1 (b y) + u.2.2 j = χ u₁.1 (b y) + u₁.2.2 j := by
        rw [← hy]
        exact sub_eq_zero.mp (hk y)
      rwa [hy₁, map_zero, map_zero, zero_add, zero_add] at eq₁
    have hi (i : I) : u.2.1 i = u₁.2.1 i := by
      simpa only [map_zero, zero_add] using hv i 0
    refine Prod.ext (χ.injective ?_) (Prod.ext (funext hi) (funext hw))
    ext d
    exact add_right_cancel ((hv i₀ d).trans (congrArg (_ + ·) (hi i₀).symm))
  have hc : Nat.card ((E → A) × A) ≤ Nat.card P := by
    dsimp only [P]
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
      Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_succ, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right Nat.card_pos hn
  obtain ⟨u, hu⟩ := (he.bijective_of_nat_card_le hc).surjective ((fun j => f (z j)), 0)
  have hh := hz (F u) f (congrFun (congrArg Prod.fst hu))
  exact ⟨g u, k u, hh ▸ eq u⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
