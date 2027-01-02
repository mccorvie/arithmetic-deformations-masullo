module

public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# A site containing two sites related by functions

Paper: Complete Theorem I.3.5.3.2, p. 103. An étale space `V` over an affinoid and an étale
scheme `U` over the spectrum of its ring are related by the morphisms from the spectrum of the
functions on `V` to `U`. We join the two sites along these morphisms. Both sites sit inside the
result, and a base object of the algebraic site stays terminal. Cohomology can then be restricted
from the algebraic site to the analytic one without choosing algebraic models of étale spaces.
-/

public section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits Opposite
universe v u₁ u₂ u₃

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
  {S : Type u₃} [Category.{v} S]

/-- Objects of either of two categories over a common category. -/
inductive Bridge (a : C ⥤ S) (b : D ⥤ S) : Type max u₁ u₂
  | first (x : C) : Bridge a b
  | second (y : D) : Bridge a b

namespace Bridge
variable {a : C ⥤ S} {b : D ⥤ S}

/-- Morphisms inside each category, and from an object of the first to one of the second. -/
@[expose] def Hom : Bridge a b → Bridge a b → Type v
  | first x, first y => x ⟶ y
  | first x, second y => a.obj x ⟶ b.obj y
  | second _, first _ => PEmpty
  | second x, second y => x ⟶ y

/-- Composition through the common category. -/
@[expose] def comp : ∀ {x y z : Bridge a b}, Hom x y → Hom y z → Hom x z
  | first _, first _, first _, f, g => (f ≫ g : _ ⟶ _)
  | first _, first _, second _, f, g => (a.map f ≫ g : _ ⟶ _)
  | first _, second _, second _, f, g => (f ≫ b.map g : _ ⟶ _)
  | second _, second _, second _, f, g => (f ≫ g : _ ⟶ _)

instance bridgeCategory : Category.{v} (Bridge a b) where
  Hom := Hom
  id | first x => 𝟙 x
     | second y => 𝟙 y
  comp := comp
  id_comp := by
    rintro (_ | _) (_ | _) f
    · exact Category.id_comp (X := _) f
    · exact (congrArg (· ≫ _) (a.map_id _)).trans (Category.id_comp _)
    · exact f.elim
    · exact Category.id_comp (X := _) f
  comp_id := by
    rintro (_ | _) (_ | _) f
    · exact Category.comp_id (X := _) f
    · exact (congrArg (_ ≫ ·) (b.map_id _)).trans (Category.comp_id _)
    · exact f.elim
    · exact Category.comp_id (X := _) f
  assoc := by
    rintro (_ | _) (_ | _) (_ | _) (_ | _) f g h
    · exact Category.assoc (W := _) f g h
    · exact (congrArg (· ≫ _) (a.map_comp _ _)).trans (Category.assoc _ _ _)
    · exact h.elim
    · exact Category.assoc _ _ _
    · exact g.elim
    · exact g.elim
    · exact h.elim
    · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (b.map_comp _ _).symm)
    · exact f.elim
    · exact f.elim
    · exact f.elim
    · exact f.elim
    · exact g.elim
    · exact g.elim
    · exact h.elim
    · exact Category.assoc (W := _) f g h

variable (a b)

/-- The inclusion of the first category. -/
@[expose] def inFirst : C ⥤ Bridge a b where
  obj := first
  map f := f

/-- The inclusion of the second category. -/
@[expose] def inSecond : D ⥤ Bridge a b where
  obj := second
  map f := f

variable {a b}

/-- A morphism of the common category gives one from the first category to the second. -/
@[expose] def across {x : C} {y : D} (f : a.obj x ⟶ b.obj y) :
    (inFirst a b).obj x ⟶ (inSecond a b).obj y := f

theorem across_surjective {x : C} {y : D} (f : (inFirst a b).obj x ⟶ (inSecond a b).obj y) :
    ∃ g : a.obj x ⟶ b.obj y, across g = f := ⟨f, rfl⟩

theorem map_across {x x' : C} {y : D} (g : x' ⟶ x) (f : a.obj x ⟶ b.obj y) :
    (inFirst a b).map g ≫ across f = across (a.map g ≫ f) := rfl

theorem across_map {x : C} {y y' : D} (f : a.obj x ⟶ b.obj y) (g : y ⟶ y') :
    across f ≫ (inSecond a b).map g = across (f ≫ b.map g) := rfl

theorem across_injective {x : C} {y : D} {f g : a.obj x ⟶ b.obj y}
    (h : across (a := a) (b := b) f = across g) : f = g := h

instance inFirst_full : (inFirst a b).Full := ⟨fun f ↦ ⟨f, rfl⟩⟩
instance inFirst_faithful : (inFirst a b).Faithful := ⟨fun h ↦ h⟩
instance inSecond_full : (inSecond a b).Full := ⟨fun f ↦ ⟨f, rfl⟩⟩
instance inSecond_faithful : (inSecond a b).Faithful := ⟨fun h ↦ h⟩

/-- A terminal object of the second category whose image is terminal stays terminal. -/
@[expose] def secondTerminal {t : D} (ht : IsTerminal t) (hb : IsTerminal (b.obj t)) :
    IsTerminal ((inSecond a b).obj t) :=
  IsTerminal.ofUniqueHom
    (fun | first x => hb.from (a.obj x) | second y => ht.from y)
    (fun | first _ => fun _ ↦ hb.hom_ext _ _ | second _ => fun _ ↦ ht.hom_ext _ _)

private theorem unique_lift {p x y z : D} {q : p ⟶ x} {r : p ⟶ y} {f : x ⟶ z} {g : y ⟶ z}
    (h : IsPullback q r f g) (h' : IsPullback (b.map q) (b.map r) (b.map f) (b.map g)) :
    ∀ (T : Bridge a b) (s : T ⟶ (inSecond a b).obj x) (t : T ⟶ (inSecond a b).obj y),
      s ≫ (inSecond a b).map f = t ≫ (inSecond a b).map g →
      ∃! l : T ⟶ (inSecond a b).obj p,
        l ≫ (inSecond a b).map q = s ∧ l ≫ (inSecond a b).map r = t
  | first _, s, t, e => ⟨h'.lift s t e, ⟨h'.lift_fst s t e, h'.lift_snd s t e⟩, fun _ hm ↦
      h'.hom_ext (hm.1.trans (h'.lift_fst s t e).symm) (hm.2.trans (h'.lift_snd s t e).symm)⟩
  | second _, s, t, e => ⟨h.lift s t e, ⟨h.lift_fst s t e, h.lift_snd s t e⟩, fun _ hm ↦
      h.hom_ext (hm.1.trans (h.lift_fst s t e).symm) (hm.2.trans (h.lift_snd s t e).symm)⟩

/-- A square in the second category which stays cartesian in the common category is cartesian. -/
theorem second_isPullback {p x y z : D} {q : p ⟶ x} {r : p ⟶ y} {f : x ⟶ z} {g : y ⟶ z}
    (h : IsPullback q r f g) (h' : IsPullback (b.map q) (b.map r) (b.map f) (b.map g)) :
    IsPullback ((inSecond a b).map q) ((inSecond a b).map r)
      ((inSecond a b).map f) ((inSecond a b).map g) := by
  have w : (inSecond a b).map q ≫ (inSecond a b).map f =
      (inSecond a b).map r ≫ (inSecond a b).map g := by
    rw [← Functor.map_comp, h.w, Functor.map_comp]
  choose l hl hu using fun s : PullbackCone ((inSecond a b).map f) ((inSecond a b).map g) ↦
    unique_lift h h' s.pt s.fst s.snd s.condition
  exact ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w l (fun s ↦ (hl s).1) (fun s ↦ (hl s).2)
    fun s m h₁ h₂ ↦ hu s m ⟨h₁, h₂⟩⟩⟩

/-- The second inclusion preserves fibre products preserved by its functor to the common
category. -/
instance inSecond_pullbacks [PreservesLimitsOfShape WalkingCospan b] :
    PreservesLimitsOfShape WalkingCospan (inSecond a b) := by
  apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro x y z f g _
  have h := IsPullback.of_hasPullback f g
  exact ⟨_, _, _, h, second_isPullback h (h.map b)⟩

/-- The second inclusion preserves finite limits if its functor to the common category does. -/
theorem inSecond_finite [HasFiniteLimits D] [PreservesFiniteLimits b] :
    PreservesFiniteLimits (inSecond a b) := by
  have : PreservesLimit (Functor.empty.{0} D) (inSecond a b) :=
    preservesLimit_of_preserves_limit_cone terminalIsTerminal
      ((isLimitMapConeEmptyConeEquiv _ _).symm (secondTerminal terminalIsTerminal
        (terminalIsTerminal.isTerminalObj b _)))
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (inSecond a b)
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

section Topology
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- Coverings on the second site give coverings on the first by local lifting: near each covering
of `y`, a morphism from the function space of `x` lifts after a covering of `x`. -/
@[expose] def LiftsLocally (a : C ⥤ S) (b : D ⥤ S) : Prop :=
  ∀ ⦃x : C⦄ ⦃y : D⦄ (f : a.obj x ⟶ b.obj y) (R : Sieve y), R ∈ K y →
    ∃ T ∈ J x, ∀ ⦃z : C⦄ (g : z ⟶ x), T g →
      ∃ (w : D) (r : w ⟶ y) (l : a.obj z ⟶ b.obj w), R r ∧ l ≫ b.map r = a.map g ≫ f

variable {J K}

/-- The topology whose coverings are tested in the category of the object. -/
@[expose] def topology (h : LiftsLocally J K a b) : GrothendieckTopology (Bridge a b) where
  sieves
    | first x => {R | R.functorPullback (inFirst a b) ∈ J x}
    | second y => {R | R.functorPullback (inSecond a b) ∈ K y}
  top_mem' := by
    rintro (x | y)
    · exact J.top_mem x
    · exact K.top_mem y
  pullback_stable' := by
    rintro (x | x) (y | y) R f hR
    · exact J.pullback_stable (X := x) (Y := y) f hR
    · exact f.elim
    · obtain ⟨T, hT, hl⟩ := h f _ hR
      refine J.superset_covering ?_ hT
      intro z g hg
      obtain ⟨w, r, l, hr, e⟩ := hl g hg
      have hd := R.downward_closed hr (across (a := a) (b := b) l)
      exact (congrArg (fun k ↦ R k) (show across (a := a) (b := b) l ≫ (inSecond a b).map r =
        (inFirst a b).map g ≫ f from e)).mp hd
    · exact K.pullback_stable (X := x) (Y := y) f hR
  transitive' := by
    rintro (x | y) R hR T hT
    · exact J.transitive hR _ fun z g hg ↦ hT hg
    · exact K.transitive hR _ fun z g hg ↦ hT hg

theorem mem_first (h : LiftsLocally J K a b) {x : C} (R : Sieve ((inFirst a b).obj x)) :
    R ∈ topology h ((inFirst a b).obj x) ↔ R.functorPullback (inFirst a b) ∈ J x := Iff.rfl

theorem mem_second (h : LiftsLocally J K a b) {y : D} (R : Sieve ((inSecond a b).obj y)) :
    R ∈ topology h ((inSecond a b).obj y) ↔ R.functorPullback (inSecond a b) ∈ K y := Iff.rfl

theorem inFirst_cocontinuous (h : LiftsLocally J K a b) :
    (inFirst a b).IsCocontinuous J (topology h) :=
  ⟨fun hR ↦ hR⟩

theorem inSecond_cocontinuous (h : LiftsLocally J K a b) :
    (inSecond a b).IsCocontinuous K (topology h) :=
  ⟨fun hR ↦ hR⟩

private theorem first_down {x : C} : ∀ {t : Bridge a b} (_ : t ⟶ (inFirst a b).obj x),
    Nonempty (Σ x', (inFirst a b).obj x' ≅ t)
  | first x', _ => ⟨x', Iso.refl _⟩
  | second _, f => f.elim

theorem inFirst_continuous (h : LiftsLocally J K a b) :
    (inFirst a b).IsContinuous J (topology h) := by
  refine Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed (inFirst a b) (K := topology h) fun f ↦
      (first_down f).some) ⟨fun {x R} hR ↦ ?_⟩
  exact J.superset_covering (fun z g hg ↦ ⟨z, g, 𝟙 _, hg, (Category.id_comp _).symm⟩) hR

theorem inSecond_continuous (h : LiftsLocally J K a b)
    [HasPullbacks D] [PreservesLimitsOfShape WalkingCospan b] :
    (inSecond a b).IsContinuous K (topology h) := by
  refine Functor.isContinuous_of_coverPreserving ⟨?_⟩ ⟨fun {x R} hR ↦ ?_⟩
  · intro F z T s hs y₁ y₂ t f₁ f₂ g₁ g₂ hg₁ hg₂ e
    have hp := (IsPullback.of_hasPullback g₁ g₂).map (inSecond a b)
    obtain ⟨l, rfl, rfl⟩ : ∃ l, l ≫ (inSecond a b).map (pullback.fst g₁ g₂) = f₁ ∧
        l ≫ (inSecond a b).map (pullback.snd g₁ g₂) = f₂ :=
      ⟨hp.lift f₁ f₂ e, hp.lift_fst _ _ _, hp.lift_snd _ _ _⟩
    simp only [op_comp, F.obj.map_comp, types_comp_apply]
    exact congrArg _ (hs _ _ hg₁ hg₂ (IsPullback.of_hasPullback g₁ g₂).w)
  · exact K.superset_covering (fun z g hg ↦ ⟨z, g, 𝟙 _, hg, (Category.id_comp _).symm⟩) hR

end Topology
end Bridge
end Masullo.Complete.BettiLattices.FormalGluing
