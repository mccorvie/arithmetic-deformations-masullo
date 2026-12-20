module

public import Masullo.PartII.Chapter2.UncompletedCrystals.StratifyMonoidal

/-! # Invertibility of a transport

Complete, Part II, Theorem II.2.2.2.2 (proof), p. 162. "Why is `T` necessarily invertible? The
substitution of positions `(0,1,0)` for `(0,1,2)` defines a ring map `B^2 → B^1`", and applying it
to the cocycle identity gives `T₀₁T₁₀ = 1`; the substitution `(1,0,1)` gives `T₁₀T₀₁ = 1`. The
argument is given here for an arbitrary diagram of rings with these two maps. -/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open CategoryTheory MonoidalCategory Opposite ModuleCat Masullo.ADIV
open scoped TensorProduct

universe u v w

section Edge

variable {S T T' T'' : Type u} [CommRing S] [CommRing T] [CommRing T'] [CommRing T'']

/-- Base change of rings is transitive. -/
theorem pullBase_comp {p : S →+* T} {q : S →+* T'} {q' : S →+* T''} (t : T →+* T')
    (h : t.comp p = q) (t' : T' →+* T'') (h' : t'.comp q = q') (h'' : (t'.comp t).comp p = q')
    (N : ModuleCat.{u} S) (x : Pull p N) :
    pullBase t' h' N (pullBase t h N x) = pullBase (t'.comp t) h'' N x := by
  refine pull_induction p N (P := fun x => pullBase t' h' N (pullBase t h N x) =
    pullBase (t'.comp t) h'' N x) (fun b v => ?_) (fun x y hx hy => ?_) x
  · simp only [map_smulₛₗ, pullBase_gen, RingHom.comp_apply]
  · rw [map_add, map_add, map_add, hx, hy]

/-- Base change along the identity is the identity. -/
theorem pullBase_id {p : S →+* T} (t : T →+* T) (ht : t = RingHom.id T) (h : t.comp p = p)
    (N : ModuleCat.{u} S) (x : Pull p N) : pullBase t h N x = x := by
  subst ht
  refine pull_induction p N (P := fun x => pullBase (RingHom.id T) h N x = x) (fun b v => ?_)
    (fun x y hx hy => ?_) x
  · rw [map_smulₛₗ, pullBase_gen, RingHom.id_apply]
  · rw [map_add, hx, hy]

variable {p₀ p₁ : S →+* T} {q₀ q₁ : S →+* T'} {q₀' q₁' : S →+* T''}

/-- Pullback of transports is transitive. -/
theorem pullBase_edgePull (t : T →+* T') (h₀ : t.comp p₀ = q₀) (h₁ : t.comp p₁ = q₁)
    (t' : T' →+* T'') (h₀' : t'.comp q₀ = q₀') (h₁' : t'.comp q₁ = q₁') {N : ModuleCat.{u} S}
    (ε : Pull p₁ N ⟶ Pull p₀ N) (s : T →+* T'') (hs : t'.comp t = s) (k₀ : s.comp p₀ = q₀')
    (k₁ : s.comp p₁ = q₁') (x : Pull q₁ N) :
    pullBase t' h₀' N (edgePull t h₀ h₁ ε x) = edgePull s k₀ k₁ ε (pullBase t' h₁' N x) := by
  subst hs
  refine pull_induction q₁ N (P := fun x => pullBase t' h₀' N (edgePull t h₀ h₁ ε x) =
    edgePull (t'.comp t) k₀ k₁ ε (pullBase t' h₁' N x)) (fun b v => ?_) (fun x y hx hy => ?_) x
  · rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, pullBase_gen, edgePull_gen, edgePull_gen,
      pullBase_comp t h₀ t' h₀' k₀]
  · rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The pullback of `ε` along the identity is `ε`. -/
theorem edgePull_id (t : T →+* T) (ht : t = RingHom.id T) (h₀ : t.comp p₀ = p₀)
    (h₁ : t.comp p₁ = p₁) {N : ModuleCat.{u} S} (ε : Pull p₁ N ⟶ Pull p₀ N) :
    edgePull t h₀ h₁ ε = ε :=
  pull_hom_ext fun v => (edgePull_gen t h₀ h₁ ε v).trans (pullBase_id t ht h₀ N _)

end Edge

variable {K : Type v} [Category.{w} K] {O : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u}}

/-- The maps of rings `B^1 → B^1` and `B^2 → B^1` given by the substitutions `(1,0)`, `(0,1,0)` and
`(1,0,1)` of positions, which do not preserve the order. -/
structure PositionSwaps (O : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u}) (c : K) where
  /-- The substitution `(1,0)` for `(0,1)`. -/
  swap : degRing O c 1 →+* degRing O c 1
  /-- The substitution `(0,1,0)` for `(0,1,2)`. -/
  left : degRing O c 2 →+* degRing O c 1
  /-- The substitution `(1,0,1)` for `(0,1,2)`. -/
  right : degRing O c 2 →+* degRing O c 1
  swap_zero : swap.comp (posMap O c 1 0) = posMap O c 1 1
  swap_one : swap.comp (posMap O c 1 1) = posMap O c 1 0
  left_zero : left.comp (edgeMap O c 0) = swap
  left_one : left.comp (edgeMap O c 1) = (posMap O c 1 0).comp (degenMap O c)
  left_two : left.comp (edgeMap O c 2) = RingHom.id _
  right_zero : right.comp (edgeMap O c 0) = RingHom.id _
  right_one : right.comp (edgeMap O c 1) = (posMap O c 1 1).comp (degenMap O c)
  right_two : right.comp (edgeMap O c 2) = swap

namespace Transport

variable (X : Transport O) (c : K)

/-- The pullback of `ε` along a degenerate edge is the identity on generators. -/
theorem edgePull_degenerate (i : Fin 2) (t : degRing O c 1 →+* degRing O c 1)
    (ht : t = (posMap O c 1 i).comp (degenMap O c)) (h₀ : t.comp (posMap O c 1 0) = posMap O c 1 i)
    (h₁ : t.comp (posMap O c 1 1) = posMap O c 1 i) :
    edgePull t h₀ h₁ (X.map c) = 𝟙 _ := by
  subst ht
  refine pull_hom_ext fun v => ?_
  refine (edgePull_gen _ h₀ h₁ (X.map c) v).trans ?_
  have h := congrArg (fun t => t.hom (pullGen _ _ v)) (X.unit c)
  refine (pullBase_comp (degenMap O c) (degenMap_posMap O c 0) (posMap O c 1 i)
    (RingHom.comp_id _) h₀ _ _).symm.trans ?_
  refine (congrArg _ ((edgePull_gen _ _ (degenMap_posMap O c 1) (X.map c) v).symm.trans h)).trans ?_
  exact pullBase_gen _ _ _ v

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. "We obtain `T₀₁T₁₀ = 1` and similarly, by
substituting `(1,0,1)`, `T₁₀T₀₁ = 1`. Thus `T` is a stratification." -/
theorem isIso_of_positionSwaps (h : PositionSwaps O c) : IsIso (X.map c) := by
  let U : Pull (posMap O c 1 0) (X.system.value c) ⟶ Pull (posMap O c 1 1) (X.system.value c) :=
    edgePull h.swap h.swap_zero h.swap_one (X.map c)
  have l₀ : h.left.comp (posMap O c 2 0) = posMap O c 1 0 := by
    rw [← edgeMap_posMap O c 2 0 (l := 0) rfl, ← RingHom.comp_assoc, h.left_two, RingHom.id_comp]
  have l₁ : h.left.comp (posMap O c 2 1) = posMap O c 1 1 := by
    rw [← edgeMap_posMap O c 2 1 (l := 1) rfl, ← RingHom.comp_assoc, h.left_two, RingHom.id_comp]
  have l₂ : h.left.comp (posMap O c 2 2) = posMap O c 1 0 := by
    rw [← edgeMap_posMap O c 0 1 (l := 2) rfl, ← RingHom.comp_assoc, h.left_zero, h.swap_one]
  have r₀ : h.right.comp (posMap O c 2 0) = posMap O c 1 1 := by
    rw [← edgeMap_posMap O c 2 0 (l := 0) rfl, ← RingHom.comp_assoc, h.right_two, h.swap_zero]
  have r₁ : h.right.comp (posMap O c 2 1) = posMap O c 1 0 := by
    rw [← edgeMap_posMap O c 2 1 (l := 1) rfl, ← RingHom.comp_assoc, h.right_two, h.swap_one]
  have r₂ : h.right.comp (posMap O c 2 2) = posMap O c 1 1 := by
    rw [← edgeMap_posMap O c 0 1 (l := 2) rfl, ← RingHom.comp_assoc, h.right_zero, RingHom.id_comp]
  have dg (i j : Fin 2) : ((posMap O c 1 i).comp (degenMap O c)).comp (posMap O c 1 j) =
      posMap O c 1 i := by rw [RingHom.comp_assoc, degenMap_posMap, RingHom.comp_id]
  have hc (v) := congrArg (fun t => t.hom (pullGen _ _ v)) (X.cocycle c)
  refine ⟨U, pull_hom_ext fun v => ?_, pull_hom_ext fun v => ?_⟩
  · have e := congrArg (pullBase h.right r₀ _) (hc v)
    refine Eq.trans (Eq.symm ?_) (e.trans ?_)
    · refine (pullBase_edgePull (edgeMap O c 2) (edgeMap_posMap O c 2 0 (l := 0) rfl)
        (edgeMap_posMap O c 2 1 (l := 1) rfl)
        h.right r₀ r₁ (X.map c) h.swap h.right_two h.swap_zero
        h.swap_one _).trans (congrArg U ?_)
      refine (pullBase_edgePull (edgeMap O c 0) (edgeMap_posMap O c 0 0 (l := 1) rfl)
        (edgeMap_posMap O c 0 1 (l := 2) rfl)
        h.right r₁ r₂ (X.map c) _ h.right_zero (RingHom.id_comp _)
        (RingHom.id_comp _) _).trans ?_
      rw [edgePull_id _ rfl, pullBase_gen]
      rfl
    · refine (pullBase_edgePull (edgeMap O c 1) (edgeMap_posMap O c 1 0 (l := 0) rfl)
        (edgeMap_posMap O c 1 1 (l := 2) rfl)
        h.right r₀ r₂ (X.map c) _ h.right_one (dg 1 0)
        (dg 1 1) _).trans ?_
      rw [X.edgePull_degenerate c 1 _ rfl, pullBase_gen]
  · have e := congrArg (pullBase h.left l₀ _) (hc v)
    refine Eq.trans (Eq.symm ?_) (e.trans ?_)
    · refine (pullBase_edgePull (edgeMap O c 2) (edgeMap_posMap O c 2 0 (l := 0) rfl)
        (edgeMap_posMap O c 2 1 (l := 1) rfl)
        h.left l₀ l₁ (X.map c) _ h.left_two (RingHom.id_comp _)
        (RingHom.id_comp _) _).trans ?_
      rw [edgePull_id _ rfl]
      refine congrArg (X.map c) ?_
      refine (pullBase_edgePull (edgeMap O c 0) (edgeMap_posMap O c 0 0 (l := 1) rfl)
        (edgeMap_posMap O c 0 1 (l := 2) rfl)
        h.left l₁ l₂ (X.map c) h.swap h.left_zero h.swap_zero
        h.swap_one _).trans (congrArg U ?_)
      exact pullBase_gen _ _ _ v
    · refine (pullBase_edgePull (edgeMap O c 1) (edgeMap_posMap O c 1 0 (l := 0) rfl)
        (edgeMap_posMap O c 1 1 (l := 2) rfl)
        h.left l₀ l₂ (X.map c) _ h.left_one (dg 0 0)
        (dg 0 1) _).trans ?_
      rw [X.edgePull_degenerate c 0 _ rfl, pullBase_gen]

end Transport

end Masullo.PartII.Chapter2
