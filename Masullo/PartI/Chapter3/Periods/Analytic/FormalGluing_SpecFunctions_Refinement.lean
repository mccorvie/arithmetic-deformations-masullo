module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Site
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_SpecFunctions_Approximation
import TauCeti.AlgebraicGeometry.AdicSpace.Cont.DominatingUnit
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Refining a lift on a rational chart over the original analytic base

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The local description of an étale
map uses an open in a finite étale space. An étale neighbourhood of this open
must still give an object over the original base. Approximate a simple equation
by an equation on the finite chart, spread the latter over the base, then solve
the original equation on the resulting neighbourhood.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open TauCeti.ValuationSpectrum PreAdicSpace Polynomial Filter Topology
open scoped AlgebraicGeometry

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

section Refinement
variable {L B D E : Test} [IsTateRing L.R] [IsStronglyNoetherian L.R] {p : ℕ}

private theorem spread_value (hp : IsPseudoUniformizer (p : L.R))
    (q : B.space ⟶ L.space) (hq : ρ(q).Etale) (a : E.space ⟶ B.space)
    (t : E.space.obj) (H : B.R[X]) (hm : H.Monic) (z : E.R)
    (hz : (H.map ρ(a)).eval z = 0) (hd : IsUnit ((H.map ρ(a)).derivative.eval z)) :
    ∃ (V A : Test) (v : V.space ⟶ L.space) (b : A.space ⟶ E.space) (j : A.space ⟶ V.space)
      (w : V.R), IsEtaleLocalDescription v ∧ t ∈ Set.range b.hom.base ∧
        j ≫ v = b ≫ a ≫ q ∧ ρ(j) w = ρ(b) z := by
  let T : StandardEtalePair B.R := ⟨H, hm, H.derivative, 1, 0, 1, by simp⟩
  let _ := ρ(a).toAlgebra
  rw [eval_map] at hz
  rw [derivative_map, eval_map] at hd
  let l := T.lift z (show T.HasMap z from ⟨hz, hd⟩)
  let r := algebraMap B.R T.Ring
  have hr : Etale (sp r) := (AlgebraicGeometry.HasRingHomProperty.Spec_iff
    (P := @Etale.{0})).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have hq : Etale (sp ρ(q)) := (AlgebraicGeometry.HasRingHomProperty.Spec_iff
    (P := @Etale.{0})).mpr hq
  have e : sp l.toRingHom ≫ sp r ≫ sp ρ(q) = sp ρ(a ≫ q) := by
    rw [← Category.assoc, ← sp_comp, Test.pull_comp, Pair.Hom.toRingHom_comp, sp_comp ρ(a)]
    exact congrArg (fun k ↦ sp k ≫ sp ρ(q)) (RingHom.ext l.commutes)
  obtain ⟨V, A, v, b, j, m, hv, -, ht, hj, -, h⟩ :=
    section_factors hp (a ≫ q) t (sp r ≫ sp ρ(q)) inferInstance (sp l.toRingHom) e
  obtain ⟨k, rfl⟩ := AlgebraicGeometry.Spec.map_surjective m
  have he : ρ(j).comp k.hom = ρ(b).comp l.toRingHom := by
    apply sp_inj
    rw [sp_comp, sp_comp]
    exact h
  refine ⟨V, A, v, b, j, k.hom T.X, hv, ht, hj, ?_⟩
  exact (RingHom.congr_fun he T.X).trans (congrArg ρ(b) (T.lift_X z _))

private theorem product_chart (f : D.space ⟶ L.space) (hf : IsEtaleLocalDescription f)
    {V A : Test} (v : V.space ⟶ L.space) (hv : IsEtaleLocalDescription v)
    (a : A.space ⟶ D.space) (j : A.space ⟶ V.space) (e : j ≫ v = a ≫ f) (t : A.space.obj) :
    ∃ (N M : Test) (m : M.space ⟶ A.space) (b : M.space ⟶ N.space)
      (i : N.space ⟶ D.space) (k : N.space ⟶ V.space), IsEtaleLocalDescription (i ≫ f) ∧
        t ∈ Set.range m.hom.base ∧ b ≫ i = m ≫ a ∧ b ≫ k = m ≫ j := by
  have hL := test_noetherian L
  have := hasPullback_etale f (hf.isLocallyNoetherianAnalytic_source hL) hv
  have hP := etale_product (IsPullback.of_hasPullback f v) hL hf hv
  let z := pullback.lift a j e.symm
  obtain ⟨N, u, hu, ht, -⟩ := Local.near (pullback f v).property isOpen_univ
    (Set.mem_univ (z.hom.base t))
  let n : N.space ⟶ pullback f v := ObjectProperty.homMk u
  obtain ⟨M, m, b, -, ht, h⟩ := Local.refineAt A.space.property z.hom u ht
  let α : M.space ⟶ A.space := ObjectProperty.homMk m
  let β : M.space ⟶ N.space := ObjectProperty.homMk b
  have h : α ≫ z = β ≫ n := ObjectProperty.hom_ext _ h
  refine ⟨N, M, α, β, n ≫ pullback.fst f v, n ≫ pullback.snd f v, ?_, ht, ?_, ?_⟩
  · rw [Category.assoc]
    exact hP.isOpenImmersion_comp n
  · rw [← Category.assoc, ← h, Category.assoc, pullback.lift_fst]
  · rw [← Category.assoc, ← h, Category.assoc, pullback.lift_snd]

private theorem approximate_value (hp : IsPseudoUniformizer (p : L.R))
    (q : B.space ⟶ L.space) (hq : ρ(q).Etale) (i : D.space ⟶ B.space)
    (hi : ∃ (s : B.R) (e : Localization.Away s →+* D.R), DenseRange e ∧
      e.comp (algebraMap B.R (Localization.Away s)) = ρ(i))
    (hf : IsEtaleLocalDescription (i ≫ q)) (a : E.space ⟶ D.space)
    (t : E.space.obj) (F : D.R[X]) (x r : E.R) (hs : SimpleDisc E p (F.map ρ(a)) x r) :
    ∃ (N M : Test) (m : M.space ⟶ E.space) (b : M.space ⟶ N.space)
      (u : N.space ⟶ D.space) (w : N.R), IsEtaleLocalDescription (u ≫ i ≫ q) ∧
        t ∈ Set.range m.hom.base ∧ b ≫ u = m ≫ a ∧ Near M p (ρ(m) r) (ρ(m) x) (ρ(b) w) := by
  obtain ⟨s, e, he, hi⟩ := hi
  obtain ⟨H, z, hm, hn, hz, hd⟩ := approximate_disc s e he ρ(a) (Test.pull a).continuous_toRingHom
    (pseudo_pull hp q).isUnit (pseudo_pull hp (a ≫ i ≫ q)) F x r hs
  have heq : (ρ(a).comp e).comp (algebraMap B.R (Localization.Away s)) = ρ(a ≫ i) := by
    rw [RingHom.comp_assoc, hi, Test.pull_comp, Pair.Hom.toRingHom_comp]
  rw [heq] at hz hd
  obtain ⟨V, A, v, g, j, y, hv, ⟨t, rfl⟩, hj, hy⟩ :=
    spread_value hp q hq (a ≫ i) t H hm z hz hd
  obtain ⟨N, M, m, b, u, k, hu, ⟨w, hw⟩, hb, hk⟩ :=
    product_chart (i ≫ q) hf v hv (g ≫ a) j (by rw [hj]; simp only [Category.assoc]) t
  refine ⟨N, M, m ≫ g, b, u, ρ(k) y, hu, ⟨w, ?_⟩, hb.trans (Category.assoc _ _ _).symm, ?_⟩
  · rw [comp_hom_base_apply, hw]
  · rw [← pull_comp_apply, hk, pull_comp_apply m j, hy, ← pull_comp_apply]
    exact hn.map _


private theorem recover_root (hp : IsPseudoUniformizer (p : L.R))
    (q : B.space ⟶ L.space) (hq : ρ(q).Etale) (i : D.space ⟶ B.space)
    (hi : ∃ (s : B.R) (e : Localization.Away s →+* D.R), DenseRange e ∧
      e.comp (algebraMap B.R (Localization.Away s)) = ρ(i))
    (hf : IsEtaleLocalDescription (i ≫ q)) (a : E.space ⟶ D.space)
    (t : E.space.obj) (F G : D.R[X]) (x : E.R)
    (hx : (F.map ρ(a)).eval x = 0) (hg : IsUnit ((G.map ρ(a)).eval x))
    (hd : IsUnit ((F.map ρ(a)).derivative.eval x)) :
    ∃ (V : Test) (v : V.space ⟶ D.space) (y : V.R), IsEtaleLocalDescription (v ≫ i ≫ q) ∧
      a.hom.base t ∈ Set.range v.hom.base ∧
      (F.map ρ(v)).eval y = 0 ∧ IsUnit ((G.map ρ(v)).eval y) := by
  obtain ⟨k, hs⟩ := simpleDisc_exists (pseudo_pull hp (a ≫ i ≫ q)) hx hd
  obtain ⟨N, M, m, b, u, w, hu, ⟨z, rfl⟩, hb, hn⟩ :=
    approximate_value hp q hq i hi hf a t F x _ hs
  have hs := hs.map m
  dsimp only at hs
  rw [map_pull_comp] at hs
  rw [map_pow, map_natCast] at hs hn
  obtain ⟨V, j, g, y, hj, hjg, hy, hyG, -, -⟩ :=
    root_along (pseudo_pull hp (u ≫ i ≫ q)) b (F.map ρ(u)) (G.map ρ(u)) w
      ((p : N.R) ^ k) (ρ(m) x)
      (by rw [map_pull_comp, hb, ← map_pull_comp, eval_map_apply, hx, map_zero])
      (by rw [map_pull_comp, hb, ← map_pull_comp, eval_map_apply]; exact hg.map _)
      (by rw [map_pull_comp, hb, map_pow, map_natCast]; exact hs)
      (by rw [map_pow, map_natCast]; exact hn)
  rw [map_pull_comp] at hy hyG
  refine ⟨V, j ≫ u, y, ?_, ⟨g.hom.base z, ?_⟩, hy, hyG⟩
  · rw [Category.assoc]
    exact hu.isOpenImmersion_comp j
  · rw [← comp_hom_base_apply, ← Category.assoc, hjg, hb, comp_hom_base_apply]

variable (q : B.space ⟶ L.space) (i : D.space ⟶ B.space)

private theorem invert_near (x : B.space.obj) (s : B.R)
    (hs : s ∉ (B.valuations x).val.supp) :
    ∃ (C : Test) (u : C.space ⟶ B.space), IsOpenImmersion u.hom ∧
      x ∈ Set.range u.hom.base ∧ IsUnit (ρ(u) s) := by
  obtain ⟨C, u, hu, hx, hr⟩ := Local.near B.space.property
    ((isOpen_setOf_notMem_supp B.pair.plus s).preimage B.valuations.continuous) (x := x) hs
  let f : C.space ⟶ B.space := ObjectProperty.homMk u
  refine ⟨C, f, hu, hx, (isUnit_iff_forall_mem_spa_notMem_supp C.pair.plus
    C.pair.isRingOfIntegralElements _).mpr ?_⟩
  intro v hv
  obtain ⟨y, hy⟩ := C.valuations.surjective ⟨v, hv⟩
  have hh : s ∉ (B.valuations (f.hom.base y)).val.supp := hr ⟨y, rfl⟩
  rw [Test.valuations_apply, hy, Pair.Hom.spaComap_val, supp_comap] at hh
  exact hh

private theorem refine_algebra
    (hp : IsPseudoUniformizer (p : L.R)) (hq : ρ(q).Etale)
    (hi : ∃ (s : B.R) (e : Localization.Away s →+* D.R), DenseRange e ∧
      e.comp (algebraMap B.R (Localization.Away s)) = ρ(i))
    (hf : IsEtaleLocalDescription (i ≫ q)) {S : Type} [CommRing S] [Algebra D.R S]
    [Algebra.Etale D.R S] (a : E.space ⟶ D.space) (c : E.space.obj) (l : S →+* E.R)
    (hl : l.comp (algebraMap D.R S) = ρ(a)) :
    ∃ (V : Test) (v : V.space ⟶ D.space) (m : S →+* V.R), IsEtaleLocalDescription (v ≫ i ≫ q) ∧
      a.hom.base c ∈ Set.range v.hom.base ∧ m.comp (algebraMap D.R S) = ρ(v) := by
  let P := (E.valuations c).val.supp.comap l
  obtain ⟨b, hb, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := D.R) P
  obtain ⟨T⟩ := hstd.nonempty_standardEtalePresentation
  obtain ⟨A, u, _, ⟨t, rfl⟩, hu⟩ := invert_near c (l b) hb
  let n : Localization.Away b →+* A.R := Localization.awayLift (ρ(u).comp l) b hu
  have hn : n.comp (algebraMap S (Localization.Away b)) = ρ(u).comp l :=
    IsLocalization.Away.lift_comp b hu
  have hnD : n.comp (algebraMap D.R (Localization.Away b)) = ρ(u ≫ a) := by
    rw [IsScalarTower.algebraMap_eq D.R S (Localization.Away b), ← RingHom.comp_assoc, hn,
      RingHom.comp_assoc, hl, Test.pull_comp, Pair.Hom.toRingHom_comp]
  have ev (P : D.R[X]) : (P.map ρ(u ≫ a)).eval (n T.x) = n (P.eval₂ (algebraMap _ _) T.x) := by
    rw [← hnD, ← Polynomial.map_map, eval_map_apply, eval_map]
  obtain ⟨V, v, z, hv, ht, hz, hg⟩ :=
    recover_root hp q hq i hi hf (u ≫ a) t T.f T.g (n T.x)
      (by rw [ev]; exact (congrArg n T.hasMap.1).trans (map_zero _))
      (by rw [ev]; exact T.hasMap.2.map _)
      (by rw [derivative_map, ev]; exact T.hasMap.isUnit_derivative_f.map _)
  let _ := ρ(v).toAlgebra
  rw [eval_map] at hz hg
  let m := (T.lift z ⟨hz, hg⟩).comp T.equivRing.toAlgHom
  refine ⟨V, v, m.toRingHom.comp (algebraMap S _), hv, ?_, ?_⟩
  · rw [comp_hom_base_apply] at ht
    exact ht
  · rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
    exact RingHom.ext m.commutes

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Suppose a rational chart lies in a
finite étale chart over an affinoid base. An étale scheme over the rational
chart admitting a lift at a test point admits a lift on a neighbourhood of
that point which is étale over the base. -/
theorem refine_section
    (hp : IsPseudoUniformizer (p : L.R)) (hq : ρ(q).Etale)
    (hi : ∃ (s : B.R) (e : Localization.Away s →+* D.R), DenseRange e ∧
      e.comp (algebraMap B.R (Localization.Away s)) = ρ(i))
    (hf : IsEtaleLocalDescription (i ≫ q))
    (a : E.space ⟶ D.space) (c : E.space.obj) {Y : Scheme.{0}}
    (f : Y ⟶ Spec (CommRingCat.of D.R)) (het : Etale f) (l : Spec (CommRingCat.of E.R) ⟶ Y)
    (hl : l ≫ f = sp ρ(a)) :
    ∃ (V : Test) (v : V.space ⟶ D.space) (m : Spec (CommRingCat.of V.R) ⟶ Y),
      IsEtaleLocalDescription (v ≫ i ≫ q) ∧ a.hom.base c ∈ Set.range v.hom.base ∧
      m ≫ f = sp ρ(v) := by
  obtain ⟨z, hz⟩ := Y.affineOpenCover.covers (l (supportPoint E c))
  let j := Y.affineOpenCover.f (Y.affineOpenCover.idx (l (supportPoint E c)))
  obtain ⟨C, u, hu, ⟨t, rfl⟩, hr⟩ := shrink_into c (l ⁻¹ᵁ j.opensRange) ⟨z, hz⟩
  let k := AlgebraicGeometry.IsOpenImmersion.lift j (sp ρ(u) ≫ l) (by
    rintro _ ⟨z, rfl⟩
    exact hr z)
  have hk : k ≫ j = sp ρ(u) ≫ l := AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
  obtain ⟨r, hr⟩ := AlgebraicGeometry.Spec.map_surjective (j ≫ f)
  obtain ⟨n, hn⟩ := AlgebraicGeometry.Spec.map_surjective k
  let := r.hom.toAlgebra
  have : Algebra.Etale D.R (Y.affineOpenCover.X (Y.affineOpenCover.idx (l (supportPoint E _)))) :=
    RingHom.etale_algebraMap.mp ((AlgebraicGeometry.HasRingHomProperty.Spec_iff
      (P := @Etale.{0})).mp (by rw [hr]; infer_instance))
  have hln : n.hom.comp (algebraMap D.R _) = ρ(u ≫ a) := by
    apply sp_inj
    rw [sp_comp, Test.pull_comp, Pair.Hom.toRingHom_comp, sp_comp, ← hl]
    refine (congrArg₂ (· ≫ ·) hn hr).trans ?_
    rw [← Category.assoc, hk, Category.assoc]
  obtain ⟨V, v, m, hv, ht, hm⟩ := refine_algebra q i hp hq hi hf (u ≫ a) t n.hom hln
  rw [comp_hom_base_apply] at ht
  refine ⟨V, v, sp m ≫ j, hv, ht, ?_⟩
  rw [Category.assoc, ← hr, ← hm, sp_comp]
  rfl

end Refinement
end Masullo.Complete.BettiLattices.FormalGluing
