module

public import Masullo.Foundations.PrismaticSite.EtaleDirectImage
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance.MorphismDescent
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceThickening

/-!
# Maps into formal étale charts

Used for Complete, Theorem II.3.8.4.1, p. 211. A formal étale chart of a formal target is given by its
reductions modulo all powers of `p`. We prove that a map into such a chart is determined by its
reduction modulo `p`, and that every map modulo `p` over the base lifts.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyCoverage

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

section Square

variable {S₀ S V₀ V Z₀ Z : Scheme.{u}} {i : S₀ ⟶ S} {p : V ⟶ S} {p₀ : V₀ ⟶ S₀} {j : V₀ ⟶ V}
  {q : Z ⟶ S} {q₀ : Z₀ ⟶ S₀} {k : Z₀ ⟶ Z}

/-- A map into an étale scheme over `S` is given by its base change along a universal
homeomorphism. -/
theorem existsUnique_square_lift (hi : UniversalHomeomorphism i) (hp : Etale p)
    (hV : IsPullback j p₀ p i) (hZ : IsPullback k q₀ q i) (g₀ : Z₀ ⟶ V₀) (h₀ : g₀ ≫ p₀ = q₀) :
    ∃! g : Z ⟶ V, g ≫ p = q ∧ k ≫ g = g₀ ≫ j := by
  let a : pullback q i ⟶ pullback p i := hZ.isoPullback.inv ≫ g₀ ≫ hV.isoPullback.hom
  have ha : a ≫ pullback.snd p i = pullback.snd q i := by
    simp only [a, Category.assoc, IsPullback.isoPullback_hom_snd, h₀, IsPullback.isoPullback_inv_snd]
  obtain ⟨g, hg, hg'⟩ := Stacks.Etale.exists_hom_of_pullbackHom_of_universalHomeomorphism i q p a ha
  have hk (t : Z ⟶ V) : k ≫ t = g₀ ≫ j ↔ pullback.fst q i ≫ t = a ≫ pullback.fst p i := by
    rw [← cancel_epi hZ.isoPullback.inv]
    simp only [a, Category.assoc, IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_inv_fst_assoc]
  refine ⟨g, ⟨hg, (hk g).mpr hg'⟩, fun t ht => ?_⟩
  have : Etale (Over.mk p).hom := hp
  have h := Stacks.Etale.injective_baseChange_hom_of_universalHomeomorphism i (Over.mk p) (Over.mk q)
    (a₁ := Over.homMk t ht.1) (a₂ := Over.homMk g hg) ?_
  · exact congrArg (fun z => z.left) h
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simpa [Over.pullback_map_left, pullback.lift_fst] using ((hk t).mp ht.2).trans hg'.symm
    · simp [Over.pullback_map_left]

end Square

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}

/-- The transition between two reductions of the base is a universal homeomorphism. -/
theorem baseStep_homeomorphism (n : ℕ) : UniversalHomeomorphism (baseStep P n) := by
  let I : Ideal (P.obj.carrier ⧸ P.obj.prism.ideal) := Ideal.span {(p : P.obj.carrier ⧸ P.obj.prism.ideal)}
  let t : (_ ⧸ I ^ (n + 1 + 1)) →+* _ ⧸ I ^ (n + 1) :=
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))
  have ht : Function.Surjective t := Ideal.Quotient.factor_surjective _
  have hc : IsClosedImmersion (baseStep P n) := IsClosedImmersion.spec_of_surjective _ ht
  refine Stacks.Etale.universalHomeomorphism_of_isClosedImmersion_of_surjective _ fun x => ?_
  have hx : x ∈ Set.range (PrimeSpectrum.comap t) := by
    rw [range_comap_of_surjective _ _ ht]
    intro y hy
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h : y ∈ I ^ (n + 1) := Ideal.Quotient.eq_zero_iff_mem.mp hy
    refine x.2.mem_of_pow_mem 2 ?_
    have h' : y ^ 2 ∈ I ^ (n + 1 + 1) := by
      refine Ideal.pow_le_pow_right (by omega : n + 1 + 1 ≤ (n + 1) * 2) ?_
      rw [pow_mul]
      exact Ideal.pow_mem_pow h 2
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr h']
    exact x.asIdeal.zero_mem
  exact hx

variable {X : PadicFormalTarget P}

theorem step_homeomorphism (X : PadicFormalTarget P) (n : ℕ) : UniversalHomeomorphism (X.step n) := by
  have := baseStep_homeomorphism (P := P) n
  exact Stacks.Etale.universalHomeomorphism_of_isPullback (X.cartesian n)

/-- Every map of formal targets is Cartesian over the transitions. -/
theorem cartesian_over {Y Z : PadicFormalTarget P} (f : Y ⟶ Z) (n : ℕ) :
    IsPullback (Y.step n) (f.app n) (f.app (n + 1)) (Z.step n) := by
  apply IsPullback.of_bot _ (f.naturality n) (Z.cartesian n)
  rw [f.over, f.over]
  exact Y.cartesian n

variable (V : FormalEt X) {Z : PadicFormalTarget P} (z : Z ⟶ X)

private theorem existsUnique_step (n : ℕ) (g : Z.level n ⟶ V.obj.level n) (h : g ≫ V.hom.app n = z.app n) :
    ∃! t : Z.level (n + 1) ⟶ V.obj.level (n + 1),
      t ≫ V.hom.app (n + 1) = z.app (n + 1) ∧ Z.step n ≫ t = g ≫ V.obj.step n :=
  existsUnique_square_lift (step_homeomorphism X n) (V.etale (n + 1)) (V.cartesian n)
    (cartesian_over z n) g h

private def liftLevel (g₀ : Z.level 0 ⟶ V.obj.level 0) (h₀ : g₀ ≫ V.hom.app 0 = z.app 0) :
    ∀ n, {g : Z.level n ⟶ V.obj.level n // g ≫ V.hom.app n = z.app n}
  | 0 => ⟨g₀, h₀⟩
  | n + 1 => ⟨(existsUnique_step V z n _ (liftLevel g₀ h₀ n).2).choose,
      (existsUnique_step V z n _ (liftLevel g₀ h₀ n).2).choose_spec.1.1⟩

/-- Used for Complete, Theorem II.3.8.4.1, p. 211. A map from a formal target over `X` to a formal étale
chart of `X` is uniquely determined by its reduction modulo `p`, which is arbitrary. -/
theorem existsUnique_chart_lift (g₀ : Z.level 0 ⟶ V.obj.level 0) (h₀ : g₀ ≫ V.hom.app 0 = z.app 0) :
    ∃! g : Z ⟶ V.obj, g ≫ V.hom = z ∧ g.app 0 = g₀ := by
  let L := liftLevel V z g₀ h₀
  have hs (n : ℕ) : Z.step n ≫ (L (n + 1)).1 = (L n).1 ≫ V.obj.step n :=
    (existsUnique_step V z n _ (L n).2).choose_spec.1.2
  refine ⟨⟨fun n => (L n).1, fun n => ?_, hs⟩, ⟨PadicFormalTarget.Hom.ext (funext fun n => (L n).2), rfl⟩, ?_⟩
  · rw [← V.hom.over, ← Category.assoc, (L n).2, z.over]
  · rintro g ⟨hg, hg₀⟩
    refine PadicFormalTarget.Hom.ext (funext fun n => ?_)
    have hn (n : ℕ) : g.app n ≫ V.hom.app n = z.app n := congrArg (fun t => t.app n) hg
    induction n with
    | zero => exact hg₀
    | succ n ih =>
      exact (existsUnique_step V z n _ (L n).2).unique ⟨hn (n + 1), (g.naturality n).trans
        (congrArg (· ≫ _) ih)⟩ ⟨(L (n + 1)).2, hs n⟩

end Masullo.Foundations.PrismaticSite.NearbyCoverage
