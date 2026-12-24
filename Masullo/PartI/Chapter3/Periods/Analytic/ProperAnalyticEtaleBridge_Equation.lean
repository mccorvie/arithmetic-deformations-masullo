module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Disc
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Affine
public import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Standard étale equations on analytified affines

A solution gives an algebra map out of the standard étale algebra, hence
a morphism to its analytification. The statement works for arbitrary
affinoid opens in the analytic base.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open Masullo.Foundations.PrismaticSite.Analytification
open CategoryTheory TauCeti Huber Polynomial PreAdicSpace

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

variable {K R S : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S]

private theorem algebra_solution (T : StandardEtalePresentation R S) {E : Type}
    [CommRing E] (a : R →+* E) (y : E)
    (hy : (T.f.map a).eval y = 0) (hg : IsUnit ((T.g.map a).eval y)) :
    ∃! l : S →+* E, l.comp (algebraMap R S) = a ∧ l T.x = y := by
  let := a.toAlgebra
  rw [eval_map] at hy hg
  have h : T.P.HasMap y := ⟨hy, hg⟩
  let l := (T.lift y h).comp T.equivRing.toAlgHom
  have hl : l T.x = y := by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, T.equivRing_x, StandardEtalePair.lift_X]
  refine ⟨l.toRingHom, ⟨RingHom.ext l.commutes, hl⟩, ?_⟩
  intro m hm
  let t : S →ₐ[R] E := { __ := m, commutes' := RingHom.congr_fun hm.1 }
  exact congrArg AlgHom.toRingHom (show t = l from T.hom_ext (hm.2.trans hl.symm))

private theorem hom_ext (T : StandardEtalePresentation R S) {E : Type} [CommRing E]
    {a b : S →+* E} (h : a.comp (algebraMap R S) = b.comp (algebraMap R S))
    (hx : a T.x = b T.x) : a = b := by
  let := (b.comp (algebraMap R S)).toAlgebra
  let l : S →ₐ[R] E := { __ := a, commutes' := RingHom.congr_fun h }
  let m : S →ₐ[R] E := { __ := b, commutes' := fun _ => rfl }
  exact congrArg AlgHom.toRingHom (show l = m from T.hom_ext hx)

variable (P : Presentation K R) (Q : Presentation K S) (u : R →ₐ[K] S)
  {B D : Test}

private theorem over_base (a : B.space ⟶ D.space) (i : B.space ⟶ Q.affine)
    (v : D.space ⟶ P.affine) (e : i ≫ P.map Q u = a ≫ v) :
    (Q.functions i).comp u.toRingHom = ρ(a).comp (P.functions v) := by
  rw [← P.functions_map Q, e, P.functions_comp]

theorem standard_solution (hu : u.toRingHom = algebraMap R S)
    (T : StandardEtalePresentation R S) (a : B.space ⟶ D.space) (i : B.space ⟶ Q.affine)
    (v : D.space ⟶ P.affine) (e : i ≫ P.map Q u = a ≫ v) :
    let F := (T.f.map (P.functions v)).map ρ(a)
    let G := (T.g.map (P.functions v)).map ρ(a)
    let x := Q.functions i T.x
    F.eval x = 0 ∧ IsUnit (G.eval x) ∧ IsUnit (F.derivative.eval x) := by
  dsimp only
  rw [Polynomial.map_map, Polynomial.map_map, ← over_base P Q u a i v e, hu,
    ← Polynomial.map_map, ← Polynomial.map_map, derivative_map, eval_map_apply, eval_map_apply,
    eval_map_apply, derivative_map, eval_map, eval_map, eval_map]
  exact ⟨(congrArg (Q.functions i) T.hasMap.1).trans (map_zero _),
    T.hasMap.2.map _, T.hasMap.isUnit_derivative_f.map _⟩

theorem standard_equation (hu : u.toRingHom = algebraMap R S)
    (T : StandardEtalePresentation R S) (a : B.space ⟶ D.space) (i : B.space ⟶ Q.affine)
    (v : D.space ⟶ P.affine) [IsOpenImmersion v.hom] (e : i ≫ P.map Q u = a ≫ v) :
    ChartEquation i a (T.f.map (P.functions v)) (T.g.map (P.functions v)) (Q.functions i T.x) := by
  intro L d y hy hg
  rw [Polynomial.map_map] at hy hg
  obtain ⟨l, ⟨hl, hx⟩, _⟩ := algebra_solution T _ y hy hg
  have h : OverField (K := K) L l := by
    obtain ⟨c, hc⟩ := P.functions_over (d ≫ v)
    rw [P.functions_comp] at hc
    refine ⟨c, fun k => ?_⟩
    rw [← hc, ← hl, ← hu, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, u.commutes]
  obtain ⟨g, hgl, _⟩ := Q.universal l h
  have eg : g ≫ P.map Q u = d ≫ v := by
    apply P.functions_injective
    rw [P.functions_map, hgl, hu, hl, P.functions_comp]
  refine ⟨g, fun M b c => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · constructor
    · apply (cancel_mono v).mp
      rw [Category.assoc, Category.assoc, ← e, ← eg, ← Category.assoc, hb, Category.assoc]
    · have he := congrArg (fun f : M.space ⟶ Q.affine => Q.functions f T.x) hb
      rw [Q.functions_comp, Q.functions_comp, hgl, RingHom.comp_apply, RingHom.comp_apply, hx] at he
      exact he
  · apply Q.functions_injective
    apply hom_ext T
    · rw [← hu, ← P.functions_map Q, ← P.functions_map Q, Category.assoc, Category.assoc,
        e, eg, ← Category.assoc, ← Category.assoc, hb.1]
    · rw [Q.functions_comp, Q.functions_comp, hgl, RingHom.comp_apply, RingHom.comp_apply, hx]
      exact hb.2

end Masullo.Complete.BettiLattices.ProperBeta
