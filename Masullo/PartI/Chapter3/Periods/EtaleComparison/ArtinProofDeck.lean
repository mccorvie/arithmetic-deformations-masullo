module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofLabels
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Covering.Basic

/-!
# Regular coverings of a union of two contractible opens

For a locally homeomorphic map a free transitive action on the fibres
gives a covering. Lift a contraction to obtain sections, then read the
transition function using the action.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open TopologicalSpace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (p : C(Y, X)) (D : Type*) [AddCommGroup D]

/-- Continuous translations simply transitive on each nonempty fibre.
The expression uses no ambient action on the total space. -/
@[expose] def Translations : Prop :=
  ∃ σ : D → C(Y, Y), (∀ y, σ 0 y = y) ∧ (∀ a b y, σ (a+b) y = σ a (σ b y)) ∧
    (∀ a y, p (σ a y) = p y) ∧ (∀ y z, p y = p z → ∃! a, σ a z = y)

theorem Translations.cover (h : Translations p D) (hp : IsLocalHomeomorph p)
    (hs : Function.Surjective p) : IsCoveringMap p := by
  obtain ⟨σ, h₀, hadd, he, hu⟩ := h
  let deckAction : AddAction D Y := {
    vadd a y := σ a y
    zero_vadd := h₀
    add_vadd := hadd }
  have hq : IsAddQuotientCoveringMap p D := {
    toIsQuotientMap := hp.isOpenMap.isQuotientMap p.continuous hs
    continuous_const_vadd := fun a => (σ a).continuous
    apply_eq_iff_mem_orbit := by
      intro y z
      exact ⟨fun e => (hu y z e).exists, fun ⟨a, e⟩ => e ▸ he a z⟩
    disjoint := by
      intro y
      obtain ⟨V, ho, hy, hV⟩ := hp.isLocallyInjective y
      refine ⟨V, ho.mem_nhds hy, ?_⟩
      rintro a ⟨_, ⟨z, hz, rfl⟩, hw⟩
      exact (hu z z rfl).unique (hV hw hz (he a z)) (h₀ z) }
  exact hq.isCoveringMap

section
variable {D} {Z : Type*} [TopologicalSpace Z]

/-- A covering over a contractible space admits a section. -/
theorem lift_contraction (hp : IsCoveringMap p) (hs : Function.Surjective p)
    [ContractibleSpace Z] (g : C(Z, X)) : ∃ s : C(Z, Y), ∀ z, p (s z) = g z := by
  obtain ⟨z, h⟩ := id_nullhomotopic Z
  obtain ⟨H⟩ := h.symm
  obtain ⟨y, hy⟩ := hs (g z)
  let F := g.comp H.toContinuousMap
  have h₀ (w : Z) : F (0, w) = p ((ContinuousMap.const Z y) w) :=
    (congrArg g (H.apply_zero w)).trans hy.symm
  let K := hp.liftHomotopy F (ContinuousMap.const Z y) h₀
  exact ⟨⟨fun w => K (1, w), K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun w => (congrFun (hp.liftHomotopy_lifts F _ h₀) (1, w)).trans
      (congrArg g (H.apply_one w))⟩

/-- Read off the unique translation relating two continuous lifts
of a single map. It varies locally constantly. -/
theorem difference_map (hp : IsLocalHomeomorph p) (σ : D → C(Y, Y))
    (he : ∀ a y, p (σ a y) = p y) (hu : ∀ y z, p y = p z → ∃! a, σ a z = y)
    (f g : C(Z, Y)) (h : ∀ z, p (f z) = p (g z)) :
    ∃ a : LocallyConstant Z D, ∀ z, σ (a z) (g z) = f z := by
  choose a ha using fun z => (hu _ _ (h z)).exists
  refine ⟨⟨a, IsLocallyConstant.iff_isOpen_fiber.mpr ?_⟩, ha⟩
  intro d
  have eq : a ⁻¹' {d} = {z | σ d (g z) = f z} := by
    ext z
    exact ⟨fun e => (show a z = d from e) ▸ ha z, fun e => (hu _ _ (h z)).unique (ha z) e⟩
  rw [eq]
  exact hp.isLocallyInjective.isOpen_eqLocus ((σ d).continuous.comp g.continuous) f.continuous
    (funext fun z => (he d _).trans (h z).symm)

end

variable (V W : Opens X)
local notation "r" => Opens.comap p

/-- Trivialize a regular covering on the two contractible opens and
apply the counting argument to the transition between the sections. -/
theorem Translations.split [PreconnectedSpace Y] {ι : Type} [Finite ι]
    {A : Type*} [AddCommGroup A] [Finite A] (χ : (ι → A) ↪ (D →+ A))
    (hp : IsLocalHomeomorph p) (hs : Function.Surjective p) (tr : Translations p D)
    [ContractibleSpace V] [ContractibleSpace W]
    (h : V ⊔ W = ⊤) (z : Option ι → (V ⊓ W : Opens X))
    (hz : ∀ f g : LocallyConstant (V ⊓ W : Opens X) A, (∀ j, f (z j) = g (z j)) → f = g)
    (f : LocallyConstant (V ⊓ W : Opens X) A) :
    ∃ (g : LocallyConstant ((r) V) A) (k : LocallyConstant ((r) W) A),
      ∀ y : ((r) V ⊓ (r) W : Opens Y),
        f ⟨p y.val, y.property⟩ = g ⟨y.val, y.property.1⟩ - k ⟨y.val, y.property.2⟩ := by
  have hc := tr.cover p D hp hs
  obtain ⟨σ, _, hadd, he, hu⟩ := tr
  let j (U : Opens X) : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let k (U : Opens X) : C((r) U, Y) := ⟨Subtype.val, continuous_subtypeVal⟩
  let q (U : Opens X) : C((r) U, U) :=
    ⟨fun y => ⟨p y.val, y.property⟩,
      (p.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  obtain ⟨s, es⟩ := lift_contraction p hc hs (j V)
  obtain ⟨t, et⟩ := lift_contraction p hc hs (j W)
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
  have hsur : Function.Surjective a := by
    intro c
    let x := l (z none)
    let y := σ c (s x)
    have hy : p y = x.val := (he c _).trans (es x)
    let u : (r) V := ⟨y, show p y ∈ V from hy.symm ▸ x.property⟩
    have eq : q V u = x := Subtype.ext hy
    refine ⟨u, (hu y (s x) (he c _)).unique ?_ rfl⟩
    rw [← eq]
    exact ha u
  refine split_of_labels p V W χ h z hz a b hsur d ?_ f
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
