module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Affine
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Shift
public import Mathlib.NumberTheory.Padics.Complex

/-!
# Analytification of étale maps in mixed characteristic

Paper: Complete Theorem I.3.5.3.2, p. 103. On bounded charts perturb the
standard equation, restrict the target to the separable locus, and identify
a neighbourhood of the source with an open in the resulting finite étale cover.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open Masullo.Foundations.PrismaticSite.Analytification
open CategoryTheory TauCeti Huber Polynomial PreAdicSpace Filter
open AlgebraicGeometry (Scheme Spec)

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

variable {K R S : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

private theorem chart_properties (P : Presentation K R) (n : ℕ) :
    IsTateRing (P.chart n).R ∧ IsStronglyNoetherian (P.chart n).R :=
  ⟨inferInstanceAs (IsTateRing (_ ⧸ P.relations n)),
    IsStronglyNoetherian.quotient (P.relations n) (P.closed_relations n)⟩

private theorem affine_analytic (P : Presentation K R) : P.affine.IsAnalytic := by
  refine .of_jointly_surjective P.incl (fun n => ?_) P.cover
  have := (chart_properties P n).1
  exact .ofPair (P.chart n).pair (P.chart n).sheaf

private theorem chart_pseudo {p : ℕ} (hp : IsPseudoUniformizer (p : K))
    (P : Presentation K R) (n : ℕ) : IsPseudoUniformizer (p : (P.chart n).R) := by
  obtain ⟨c, _⟩ := P.point_over n
  simpa only [map_natCast] using hp.map c.continuous_toRingHom

section Equation

variable [Algebra R S] (P : Presentation K R) (Q : Presentation K S) (u : R →ₐ[K] S)
    {B D : Test}

private theorem refine_chart {L : Test} (a : B.space ⟶ D.space)
    (v : L.space ⟶ D.space) [IsOpenImmersion v.hom] {y : B.space.obj}
    (hy : a.hom.base y ∈ Set.range v.hom.base) :
    ∃ (A : Test) (b : A.space ⟶ B.space) (c : A.space ⟶ L.space),
      IsOpenImmersion b.hom ∧ y ∈ Set.range b.hom.base ∧ b ≫ a = c ≫ v := by
  obtain ⟨A, b, c, hb, h, he⟩ := Local.refineAt B.space.property a.hom v.hom hy
  exact ⟨A, ObjectProperty.homMk b, ObjectProperty.homMk c, hb, h, ObjectProperty.hom_ext _ he⟩

private theorem chart_on_restriction {p : ℕ} (hp : IsPseudoUniformizer (p : D.R))
    (hu : u.toRingHom = algebraMap R S) (T : StandardEtalePresentation R S)
    (a : B.space ⟶ D.space) (i : B.space ⟶ Q.affine) [IsOpenImmersion i.hom]
    (v : D.space ⟶ P.affine) [IsOpenImmersion v.hom] (e : i ≫ P.map Q u = a ≫ v)
    {A L : Test} (b : A.space ⟶ B.space) [IsOpenImmersion b.hom] (c : A.space ⟶ L.space)
    (l : L.space ⟶ D.space) [IsOpenImmersion l.hom] (h : b ≫ a = c ≫ l)
    (H : D.R[X]) (W : RootChart L (H.map ρ(l))) (r : D.R)
    (hs : SimpleDisc B p ((T.f.map (P.functions v)).map ρ(a)) (Q.functions i T.x) (ρ(a) r))
    (ht : SimpleDisc B p (H.map ρ(a)) (Q.functions i T.x) (ρ(a) r)) :
    ∃ j : A.space ⟶ W.W.space, IsOpenImmersion j.hom ∧
      (b ≫ i) ≫ P.map Q u = j ≫ W.π ≫ l ≫ v := by
  have he : (b ≫ i) ≫ P.map Q u = c ≫ l ≫ v := by
    rw [Category.assoc, e, ← Category.assoc, h, Category.assoc]
  obtain ⟨hx, hg, _⟩ := standard_solution P Q u hu T c (b ≫ i) (l ≫ v) he
  have hs' := hs.map b
  have ht' := ht.map b
  dsimp only at hs' ht'
  rw [map_pull_comp, ← pull_comp_apply, h, pull_comp_apply, ← map_pull_comp] at hs' ht'
  obtain ⟨j, hj, hj'⟩ := open_chart (pseudo_pull hp l) (b ≫ i) c _ _ _ W _ (ρ(l) r)
    (standard_equation P Q u hu T c (b ≫ i) (l ≫ v) he) hx hg
    (by rw [P.functions_comp, Q.functions_comp, ← Polynomial.map_map]; exact hs')
    (by rw [Q.functions_comp]; exact ht')
  exact ⟨j, hj, by rw [← Category.assoc j, hj', he]⟩

private theorem chart_at [IsTateRing D.R] [IsStronglyNoetherian D.R]
    {p : ℕ} (hp : IsPseudoUniformizer (p : D.R)) (hu : u.toRingHom = algebraMap R S)
    (T : StandardEtalePresentation R S)
    (a : B.space ⟶ D.space) (i : B.space ⟶ Q.affine) [IsOpenImmersion i.hom]
    (v : D.space ⟶ P.affine) [IsOpenImmersion v.hom] (e : i ≫ P.map Q u = a ≫ v)
    (y : B.space.obj) :
    ∃ (A L W : AdicSpace.{0}) (b : A ⟶ Q.affine) (l : L ⟶ P.affine)
      (j : A ⟶ W) (g : W ⟶ L), IsOpenImmersion b.hom ∧ i.hom.base y ∈ Set.range b.hom.base ∧
        IsOpenImmersion l.hom ∧ IsOpenImmersion j.hom ∧ AdicSpace.IsFiniteEtale g ∧
          b ≫ P.map Q u = j ≫ g ≫ l := by
  let F := T.f.map (P.functions v)
  let x := Q.functions i T.x
  obtain ⟨hx, _, hd⟩ := standard_solution P Q u hu T a i v e
  have hp' := pseudo_pull hp a
  obtain ⟨k, hs⟩ := simpleDisc_exists (B := B) (F := F.map ρ(a)) (x := x) hp' hx hd
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.perturb hp')
  obtain ⟨L, hl, hl', l, m, ho, hy, hm, hmon, hsep⟩ :=
    separable_near hp a y F (T.monic_f.map _) x hd N
  obtain ⟨A, b, c, hb, ⟨z, hz⟩, h⟩ := refine_chart a l hy
  let H := F - C ((p : D.R) ^ m)
  obtain ⟨W⟩ := rootChart_exists L (H.map ρ(l)) hmon hsep
  obtain ⟨j, hj, e'⟩ := chart_on_restriction P Q u hp hu T a i v e b c l h H W
    ((p : D.R) ^ k) (by rw [map_pow, map_natCast]; exact hs)
    (by rw [show H = _ from rfl, Polynomial.map_sub, map_C, map_pow ρ(a), map_natCast ρ(a),
      map_pow ρ(a), map_natCast ρ(a)]; exact hN m hm)
  exact ⟨A.space, L.space, W.W.space, b ≫ i, l ≫ v, j, W.π, inferInstance,
    ⟨z, by change i.hom.base (b.hom.base z) = _; rw [hz]⟩, inferInstance, hj, W.finite, e'⟩

end Equation

/-- Analytification of a standard étale affine in mixed characteristic. -/
theorem standardCharts {p : ℕ} (hp : IsPseudoUniformizer (p : K)) : StandardCharts K := by
  intro R S _ _ _ _ P Q u h
  let := u.toRingHom.toAlgebra
  obtain ⟨T⟩ := h.nonempty_standardEtalePresentation
  apply (AdicSpace.isEtaleLocalDescription_iff _).mpr
  refine ⟨affine_analytic P, affine_analytic Q, fun y => ?_⟩
  obtain ⟨n, x, rfl⟩ := Q.cover y
  obtain ⟨m, a, ha⟩ := P.factor (Q.incl n ≫ P.map Q u)
  obtain ⟨_, _⟩ := chart_properties P m
  exact chart_at P Q u (chart_pseudo hp P m) rfl T a (Q.incl n) (P.incl m) ha.symm x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Every algebraic étale arrow
over the p-adic complex numbers has the analytic local étale description. -/
instance padicGeometry {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    {s : X ⟶ Spec (CommRingCat.of ℂ_[p])} (D : SchemeCover s) : Geometry D := by
  refine geometry_of_standard (standardCharts (p := p) ?_) D
  rw [isPseudoUniformizer_iff_norm_lt_one]
  refine ⟨Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero (Fact.out : p.Prime)), ?_⟩
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap, norm_one, mul_one]
  exact Padic.norm_p_lt_one (p := p)

end Masullo.Complete.BettiLattices.ProperBeta
