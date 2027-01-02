module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicConstants_Covers

/-!
# Representable rational bounds on charts

Complete, Theorem II.3.8.4.1, p. 211. The representing property is stated for
a specified numerator and denominator. Mere rationality of the map would
forget which inequalities it represents.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory Opposite AlgebraicGeometry

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {X : PadicFormalTarget P}
  {T A B : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

/-- The rational domain where the image of f divides the given power of p. -/
@[expose] def Bound (a : T ⟶ A) (f : T) (k : ℕ) : Prop :=
  PlusRing p A ∧ a.hom f ∣ (p : A) ^ k ∧
    ∀ (B : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)), PlusRing p B →
      ∀ h : T ⟶ B, h.hom f ∣ (p : B) ^ k → ∃! l : A ⟶ B, a ≫ l = h

theorem Bound.rational {a : T ⟶ A} {f : T} {k : ℕ} (h : Bound a f k) :
    RationalChart (P := P) a := by
  refine ⟨h.1, 1, fun _ ↦ (p : T) ^ k, f, k,
    Ideal.subset_span (.inr ⟨0, rfl⟩), fun _ ↦ ?_, ?_⟩
  · rw [map_pow, map_natCast]
    exact h.2.1
  · intro D hd g hg
    apply h.2.2 D hd g
    simpa only [map_pow, map_natCast] using hg 0

/-- A point satisfying the bound factors through its representative. -/
theorem Bound.lift {a : T ⟶ A} {f : T} {k : ℕ} (h : Bound a f k)
    {W : Type u} [CommRing W] (hw : PlusRing p W) (x : T →+* W) (hx : x f ∣ (p : W) ^ k) :
    ∃ y : A →+* W, y.comp a.hom.toRingHom = x := by
  let : Algebra (P.obj.carrier ⧸ P.obj.prism.ideal) W := (x.comp (algebraMap _ T)).toAlgebra
  let t : T ⟶ CommAlgCat.of (P.obj.carrier ⧸ P.obj.prism.ideal) W :=
    CommAlgCat.ofHom { x with commutes' := fun _ ↦ rfl }
  obtain ⟨l, hl, -⟩ := h.2.2 _ hw t hx
  exact ⟨l.hom.toRingHom, congrArg (fun g ↦ g.hom.toRingHom) hl⟩

/-- The last operation in one of the presentations witnessing basis membership. -/
@[expose] def LastChart (U : AdicEt (eta X)) (c : T ⟶ (ULift.down U.unop).obj.obj) : Prop :=
  ∃ (R V : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
    (j : (models P).obj (op R) ⟶ X), IsAdicComplete (Ideal.span {(p : R)}) R ∧
    (∀ n, IsOpenImmersion (j.app n)) ∧ ∃ (a : R ⟶ V) (b : V ⟶ T),
      RationalChart (P := P) a ∧ FiniteEtaleChart (P := P) b ∧ RationalChart (P := P) c ∧
      (models P).map (a ≫ b ≫ c).op ≫ j = (ULift.down U.unop).obj.val

/-- Every chart has such a presentation by definition of the basis. -/
theorem exists_lastChart (U : AdicEt (eta X)) :
    ∃ (T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
      (c : T ⟶ (ULift.down U.unop).obj.obj), LastChart U c := by
  obtain ⟨R, V, T, j, hr, hj, a, b, c, ha, hb, hc, he⟩ := (ULift.down U.unop).property
  exact ⟨T, c, R, V, j, hr, hj, a, b, ha, hb, hc, he⟩

/-- Replace the last rational chart by another with the same source. -/
theorem LastChart.refine {U : AdicEt (eta X)} {c : T ⟶ (ULift.down U.unop).obj.obj}
    (h : LastChart U c) (d : (ULift.down U.unop).obj.obj ⟶ A)
    (hd : RationalChart (P := P) (c ≫ d)) : InBasis U d := by
  obtain ⟨R, V, j, hr, hj, a, b, ha, hb, -, he⟩ := h
  refine ⟨R, V, T, j, hr, hj, a, b, c ≫ d, ha, hb, hd, ?_⟩
  change _ = (models P).map d.op ≫ (ULift.down U.unop).obj.val
  rw [← he, ← Category.assoc, ← Functor.map_comp, ← op_comp, Category.assoc, Category.assoc]

/-- Geometric input for rational refinements of a chart. Only a single bound
at a time is needed. Its representative must still be in the stated basis. -/
@[expose] def HasBounds (U : AdicEt (eta X)) : Prop :=
  ∀ (f : (ULift.down U.unop).obj.obj) (k : ℕ),
    ∃ (A : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
      (a : (ULift.down U.unop).obj.obj ⟶ A), Bound a f k ∧ InBasis U a

/-- Zariski coverings pull back to analytic coverings on charts admitting
the indicated rational refinements. No quasi-compactness or rank cutoff is used. -/
theorem cover_of_zariski (U : AdicEt (eta X)) (hb : HasBounds U)
    (S : Sieve ((generic X).obj U)) (hs : S ∈ Scheme.zariskiTopology _) :
    S.functorPullback (generic X) ∈ JAdic (eta X) U := by
  apply cover_of_points U S
  intro W _ _ _ _ hw _ x
  have : IsAdicComplete (Ideal.span {(p : W)}) W := hw.1
  have hp : (p : W) ≠ 0 := fun h ↦ zero_ne_one (hw.2.1.left (by simp only [h, zero_mul]))
  obtain ⟨f, k, hx, ht⟩ := zariski_bound p S hs x hp
  obtain ⟨A, a, ha, he⟩ := hb f k
  exact ⟨A, a, he, ht a.hom.toRingHom ha.2.1, ha.lift hw x hx⟩

end Masullo.Foundations.PrismaticSite.AdicConstants
