module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCircleIso_Powers
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Sites.Continuous

/-!
# Galois coverings from torsors over the base

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 §3 and Theorem 9.3.

* `LocalTorsor`: a finite set of endomorphisms of an object `T'` acts simply transitively on the morphisms to `T'`,
  locally on a site, and `T'` has local sections.
* `LocalTorsor.map`: torsors are preserved by continuous functors which preserve finite limits. The covering sieves are
  pulled back from the universal cases.
* `LocalTorsor.galoisCover`: an equivariant morphism `T' ⟶ T` between torsors under `Γ' → Γ` is a Galois covering
  under the kernel. This gives the coverings between two levels of a tower of torsors.
-/

public section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
open CategoryTheory CategoryTheory.Limits

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. Endomorphisms `s g` of `T'` which are locally simply
transitive on the morphisms to `T'`, where `T'` has local sections. -/
structure LocalTorsor {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (T' : C) (Γ : Type)
    (s : Γ → (T' ⟶ T')) : Prop where
  sections (X : C) : ∃ R ∈ J X, ∀ ⦃Y : C⦄ (k : Y ⟶ X), R k → Nonempty (Y ⟶ T')
  transitive {X : C} (x y : X ⟶ T') : ∃ R ∈ J X, ∀ ⦃Y : C⦄ (k : Y ⟶ X), R k → ∃ g, k ≫ y = k ≫ x ≫ s g
  free {X : C} (x : X ⟶ T') {g g' : Γ} (hg : g ≠ g') (h : x ≫ s g = x ≫ s g') : ⊥ ∈ J X

namespace LocalTorsor
variable {C E : Type 1} [Category.{0} C] [Category.{0} E] {J : GrothendieckTopology C}
  {L : GrothendieckTopology E} {T' T : C} {Γ' Γ : Type} {s' : Γ' → (T' ⟶ T')} {s : Γ → (T ⟶ T)}

/-- A covering sieve of `X` gives one on every object over the image of `X`. -/
private theorem exists_pullback (F : C ⥤ E) [F.IsContinuous J L] {X : C} {R : Sieve X} (hR : R ∈ J X) {Z : E}
    (z : Z ⟶ F.obj X) : ∃ S ∈ L Z, ∀ ⦃Y : E⦄ (k : Y ⟶ Z), S k →
      ∃ (W : C) (r : W ⟶ X) (l : Y ⟶ F.obj W), R r ∧ k ≫ z = l ≫ F.map r := by
  refine ⟨_, L.pullback_stable z ((CoverPreserving.of_isContinuous F J L).cover_preserve hR), ?_⟩
  rintro Y k ⟨W, r, l, hr, e⟩
  exact ⟨W, r, l, hr, e⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Torsors are preserved by morphisms of sites. -/
theorem map (h : LocalTorsor J T' Γ' s') (F : C ⥤ E) [F.IsContinuous J L] [HasFiniteLimits C]
    [PreservesFiniteLimits F] : LocalTorsor L (F.obj T') Γ' fun g ↦ F.map (s' g) where
  sections Z := by
    obtain ⟨R, hR, hs⟩ := h.sections (⊤_ C)
    obtain ⟨S, hS, hl⟩ := exists_pullback (L := L) F hR
      ((IsTerminal.isTerminalObj F _ terminalIsTerminal).from Z)
    refine ⟨S, hS, fun Y k hk ↦ ?_⟩
    obtain ⟨W, r, l, hr, _⟩ := hl k hk
    exact ⟨l ≫ F.map (hs r hr).some⟩
  transitive {Z} x y := by
    obtain ⟨R, hR, hs⟩ := h.transitive (X := T' ⨯ T') prod.fst prod.snd
    let c := isLimitMapConeBinaryFanEquiv F prod.fst prod.snd (isLimitOfPreserves F (prodIsProd T' T'))
    obtain ⟨z, hx, hy⟩ := BinaryFan.IsLimit.lift' c x y
    obtain ⟨S, hS, hl⟩ := exists_pullback (L := L) F hR z
    refine ⟨S, hS, fun Y k hk ↦ ?_⟩
    obtain ⟨W, r, l, hr, e⟩ := hl k hk
    obtain ⟨g, hg⟩ := hs r hr
    have hx' : z ≫ F.map prod.fst = x := hx
    have hy' : z ≫ F.map prod.snd = y := hy
    refine ⟨g, ?_⟩
    calc k ≫ y = (k ≫ z) ≫ F.map prod.snd := by rw [Category.assoc, hy']
      _ = l ≫ F.map (r ≫ prod.snd) := by rw [e, Category.assoc, F.map_comp]
      _ = (k ≫ z) ≫ F.map prod.fst ≫ F.map (s' g) := by rw [hg, e, F.map_comp, F.map_comp, Category.assoc]
      _ = k ≫ x ≫ F.map (s' g) := by rw [← hx', Category.assoc, Category.assoc]
  free {Z} x g g' hg e := by
    have hE := h.free (equalizer.ι (s' g) (s' g')) hg (equalizer.condition _ _)
    let c := isLimitForkMapOfIsLimit F _ (equalizerIsEqualizer (s' g) (s' g'))
    obtain ⟨z, _⟩ := Fork.IsLimit.lift' c x e
    obtain ⟨S, hS, hl⟩ := exists_pullback (L := L) F hE z
    refine L.superset_covering (fun Y k hk ↦ ?_) hS
    obtain ⟨_, _, _, hr, _⟩ := hl k hk
    exact hr

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. **Coverings between levels.** An equivariant morphism between
two torsors whose map of groups is surjective is a Galois covering under the elements which act trivially on the
target. -/
theorem galoisCover [One Γ] (h' : LocalTorsor J T' Γ' s') (h : LocalTorsor J T Γ s) (t : T' ⟶ T) (π : Γ' → Γ)
    (hπ : Function.Surjective π) (h₁ : s 1 = 𝟙 T) (e : ∀ g, s' g ≫ t = t ≫ s (π g)) :
    GaloisCover J t {g // π g = 1} fun g ↦ s' g.val where
  over g := by rw [e, g.property, h₁, Category.comp_id]
  covers := by
    obtain ⟨R, hR, hs⟩ := h'.sections T
    refine J.transitive hR _ fun Y k hk ↦ ?_
    obtain ⟨x⟩ := hs k hk
    obtain ⟨S, hS, hl⟩ := h.transitive (x ≫ t) k
    refine J.superset_covering (fun Z l hl' ↦ ?_) hS
    obtain ⟨g, hg⟩ := hl l hl'
    obtain ⟨g, rfl⟩ := hπ g
    exact ⟨T', l ≫ x ≫ s' g, t, ⟨⟩, by rw [hg, Category.assoc, Category.assoc, Category.assoc, e]⟩
  transitive {X} x y hxy := by
    obtain ⟨R, hR, hl⟩ := h'.transitive x y
    let S : Sieve X := { arrows := fun Y k ↦ ∃ g : {g // π g = 1}, k ≫ y = k ≫ x ≫ s' g.val
                         downward_closed := by
                          rintro Y Z k ⟨g, hg⟩ l
                          exact ⟨g, by rw [Category.assoc, hg, Category.assoc]⟩ }
    refine ⟨S, J.transitive hR S fun Y k hk ↦ ?_, fun _ _ hk ↦ hk⟩
    obtain ⟨g, hg⟩ := hl k hk
    by_cases hg₁ : π g = 1
    · exact J.superset_covering (fun Z l _ ↦ S.downward_closed (Z := Z) ⟨⟨g, hg₁⟩, hg⟩ l) (J.top_mem Y)
    · refine J.superset_covering bot_le (h.free (k ≫ x ≫ t) hg₁ ?_)
      rw [h₁, Category.comp_id, Category.assoc, Category.assoc, ← e, hxy, ← Category.assoc x, ← Category.assoc k, ← hg,
        Category.assoc]
  free x g g' hg hx := h'.free x (fun hh ↦ hg (Subtype.ext hh)) hx

end LocalTorsor
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
