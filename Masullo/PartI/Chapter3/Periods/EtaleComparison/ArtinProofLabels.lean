module

public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.Sets.Opens
import Mathlib.Data.Fintype.Option

/-!
# Counting independent changes of labels

Trivializations of a connected covering on two opens give a
transition function with values in an abelian group. The characters
of this group, together with the constant functions, are independent
on the overlap. If there are enough characters, every locally constant
function on the overlap comes from such a change of labels.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open TopologicalSpace

section
variable {X : Type*} [TopologicalSpace X] {A : Type*}

private theorem glue_constant [PreconnectedSpace X] {V W : Opens X}
    (h : V ⊔ W = ⊤) (f : LocallyConstant V A) (g : LocallyConstant W A)
    (e : ∀ x : (V ⊓ W : Opens X), f ⟨x.val, x.property.1⟩ = g ⟨x.val, x.property.2⟩)
    (x y : V) : f x = f y := by
  classical
  have hw (z : X) (hz : z ∉ V) : z ∈ W :=
    (show z ∈ V ∨ z ∈ W from show z ∈ V ⊔ W by rw [h]; trivial).resolve_left hz
  let m (z : X) := if hz : z ∈ V then f ⟨z, hz⟩ else g ⟨z, hw z hz⟩
  have h₁ (z : V) : m z.val = f z := dite_eq_left z.property
  have h₂ (z : W) : m z.val = g z := by
    by_cases hz : z.val ∈ V
    · exact (dite_eq_left hz).trans (e ⟨z.val, hz, z.property⟩)
    · exact dite_eq_right hz
  have hm : IsLocallyConstant m := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro a
    have eq : {z | m z = a} =
        Subtype.val '' {z | f z = a} ∪ Subtype.val '' {z | g z = a} := by
      ext z
      constructor
      · intro hz
        by_cases hv : z ∈ V
        · exact Or.inl ⟨⟨z, hv⟩, (h₁ ⟨z, hv⟩).symm.trans hz, rfl⟩
        · exact Or.inr ⟨⟨z, hw z hv⟩, (h₂ ⟨z, hw z hv⟩).symm.trans hz, rfl⟩
      · rintro (⟨v, hv, rfl⟩ | ⟨w, hw₁, rfl⟩)
        · exact (h₁ v).trans hv
        · exact (h₂ w).trans hw₁
    change IsOpen {z | m z = a}
    rw [eq]
    exact (V.isOpen.isOpenMap_subtypeVal _ (f.isLocallyConstant.isOpen_fiber a)).union
      (W.isOpen.isOpenMap_subtypeVal _ (g.isLocallyConstant.isOpen_fiber a))
  exact (h₁ x).symm.trans ((hm.apply_eq_of_preconnectedSpace _ _).trans (h₁ y))

end

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {A D : Type*} [AddCommGroup A] [AddCommGroup D]
  (p : C(Y, X)) (V W : Opens X)
local notation "r" => Opens.comap p

/-- On a connected covering, enough independent characters suffice to
split every locally constant function on the overlap. Only the number
of points required to detect such functions enters the inequality. -/
theorem split_of_labels [PreconnectedSpace Y] [Finite A] {ι : Type} [Finite ι]
    (χ : (ι → A) ↪ (D →+ A))
    (h : V ⊔ W = ⊤) (z : Option ι → (V ⊓ W : Opens X))
    (hz : ∀ f g : LocallyConstant (V ⊓ W : Opens X) A, (∀ j, f (z j) = g (z j)) → f = g)
    (a : LocallyConstant ((r) V) D) (b : LocallyConstant ((r) W) D)
    (ha : Function.Surjective a) (t : LocallyConstant (V ⊓ W : Opens X) D)
    (ht : ∀ y : ((r) V ⊓ (r) W : Opens Y),
      t ⟨p y.val, y.property⟩ = a ⟨y.val, y.property.1⟩ - b ⟨y.val, y.property.2⟩)
    (f : LocallyConstant (V ⊓ W : Opens X) A) :
    ∃ (g : LocallyConstant ((r) V) A) (k : LocallyConstant ((r) W) A),
      ∀ y : ((r) V ⊓ (r) W : Opens Y),
        f ⟨p y.val, y.property⟩ = g ⟨y.val, y.property.1⟩ - k ⟨y.val, y.property.2⟩ := by
  let l (u : Option ι → A) := χ (fun j => u (some j))
  let F (u : Option ι → A) := t.map (fun d => l u d + u none)
  let e (u : Option ι → A) (j : Option ι) := F u (z j)
  have hr : (r) V ⊔ (r) W = ⊤ := by rw [← map_sup, h, map_top]
  have he : Function.Injective e := by
    intro u v huv
    have hf := hz (F u) (F v) (congrFun huv)
    let g := a.map (fun d => l u d + u none - (l v d + v none))
    let k := b.map (fun d => l u d - l v d)
    have hh (y : ((r) V ⊓ (r) W : Opens Y)) :
        g ⟨y.val, y.property.1⟩ = k ⟨y.val, y.property.2⟩ := by
      have eq : l u (t ⟨p y.val, y.property⟩) + u none =
          l v (t ⟨p y.val, y.property⟩) + v none :=
        congrArg (fun q : LocallyConstant _ A => q ⟨p y.val, y.property⟩) hf
      rw [ht y, map_sub, map_sub] at eq
      dsimp only [g, k, LocallyConstant.map_apply, Function.comp_apply]
      exact sub_eq_sub_iff_add_eq_add.mpr (by
        rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_eq_sub_iff_add_eq_add] at eq
        exact eq.trans (add_comm _ _))
    have eq : l u = l v := by
      ext d
      obtain ⟨x, hx⟩ := ha d
      obtain ⟨y, hy⟩ := ha 0
      have hg := glue_constant hr g k hh x y
      dsimp only [g, LocallyConstant.map_apply, Function.comp_apply] at hg
      rw [hx, hy, map_zero, map_zero, zero_add, zero_add] at hg
      rw [← sub_add_sub_comm] at hg
      exact sub_eq_zero.mp (add_right_cancel (hg.trans (zero_add _).symm))
    have ej := χ.injective eq
    funext j
    cases j with
    | some j => exact congrFun ej j
    | none =>
      have hh₀ : l u (t (z none)) + u none = l v (t (z none)) + v none := congrFun huv none
      rw [eq] at hh₀
      exact add_left_cancel hh₀
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective he (fun j => f (z j))
  have hh := hz (F u) f (congrFun hu)
  refine ⟨a.map (fun d => l u d + u none), b.map (l u), ?_⟩
  intro y
  rw [← hh]
  dsimp only [F, LocallyConstant.map_apply, Function.comp_apply]
  rw [ht y, map_sub, sub_add_eq_add_sub]

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
